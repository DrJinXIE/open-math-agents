-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0093
import OAI.Fused.W0077
import OAI.Fused.W0140
import OAI.Fused.W0144
import OAI.Fused.W0141
import OAI.Fused.W0136
import OAI.Fused.W0142
import OAI.Fused.W0145
import OAI.Fused.W0057
import OAI.Fused.W0038
import OAI.Computability.BorderVNP.PackedNativeDemandPlacement
import OAI.Fused.W0138
import OAI.Fused.W0126
import OAI.Fused.W0084
import OAI.Fused.W0060
import OAI.Fused.B0374x0
import OAI.Fused.W0139
import OAI.Fused.W0110

-- SOURCE OAI.Computability.BorderVNP.DiagonalRestoredPinStates
section
/-! # The native state shared by a published pin and its returning site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta PackedHistoryCircuit RoutingISA RoutingISA.Evaluator SignedPrep
open TeamContraction.ProcessorSlots

/-- Equalities from the physical publication to the state on which its registered site starts. -/
structure RestoredPinEvidence where
  /-- The installed instruction libraries coincide. -/
  macros : Expr
  /-- The register bank is the register projection of the same pin return. -/
  registers : Expr
  /-- The memory is the memory projection of the same pin return. -/
  memory : Expr

private def pinParameters (proof : Expr) (record : Name) : MetaM (NameMap Expr) := do
  let some instanceType ← whnfUntil (← inferType proof) record |
    throwError "expected an original {record}"
  let mut signature := (← getConstInfo record).type
  let mut fields := {}
  for value in instanceType.getAppArgs do
    fields := fields.insert signature.bindingName! value
    signature := signature.bindingBody!
  return fields

private def parameter (fields : NameMap Expr) (name : Name) : MetaM Expr := do
  let some value := fields.find? name | throwError "missing original pin coordinate {name}"
  return value

private def projectedData (record accessor : Name) (index : Nat) (field : Expr) : MetaM Expr := do
  if field.isAppOf accessor then
    return field.getAppArgs.back!
  if let .proj parent position value := field then
    if parent == record && position == index then return value
  throwError "expected the native projection {accessor}"

/-- Read the pointed equivalence from the register bank of the pin return:
the trace and state are paired, and the state consists of registers and memory. -/
private def pointedPins (registers : Expr) : MetaM (Expr × Expr) := do
  let pair ← projectedData ``Prod ``Prod.fst 0 registers
  let path ← projectedData ``Prod ``Prod.snd 1 pair
  let app ← projectedData ``Subtype ``Subtype.val 0 path
  unless app.isAppOfArity ``DFunLike.coe 6 do
    throwError "expected the actual application of the native pin equivalence"
  return (app.getAppArgs[4]!, app.getAppArgs[5]!)

private def stateProjection (pins guess : Expr) (index : Nat) : Expr :=
  let path := mkApp (mkProj ``Equiv 0 pins) guess
  mkProj ``Prod index (mkProj ``Prod 1 (mkProj ``Subtype 0 path))

private def sameProjection (published registered : Expr) : MetaM Expr := do
  unless (← isDefEq published registered) do throwError "different native pin endpoints"
  mkExpectedTypeHint (← mkEqRefl published) (← mkEq published registered)

private def stateEquality (oldPins newPins samePins guess : Expr) (index : Nat)
    (physical registered : Expr) : MetaM Expr := do
  let read ← withLocalDeclD `pins (← inferType oldPins) fun e =>
    mkLambdaFVars #[e] (stateProjection e guess index)
  let original ← sameProjection physical (stateProjection oldPins guess index)
  let actual ← sameProjection (stateProjection newPins guess index) registered
  mkEqTrans original (← mkEqTrans (← mkCongrArg read samePins) actual)

/-- Recover the actual installed-library equality and both state coordinates at a
published native return. The two pin equivalences are compared before applying
them to the common guess, keeping the large dependent return type abstract. -/
def restoredPinEvidence (site published : Expr) : MetaM RestoredPinEvidence := do
  let atSite ← pinParameters site ``CandidateSite
  let atPin ← pinParameters published ``PublishedPin
  let siteRegisters ← parameter atSite `reg
  let pinRegisters ← parameter atPin `postPin
  let (oldPins, guess) ← pointedPins pinRegisters
  let (newPins, given) ← pointedPins siteRegisters
  unless (← isDefEq guess given) do throwError "the registered site has a different pin guess"
  let samePins ← sameProjection oldPins newPins
  let registers ← stateEquality oldPins newPins samePins guess 0 pinRegisters siteRegisters
  let memory ← stateEquality oldPins newPins samePins guess 1
    (← parameter atPin `pinMem) (← parameter atSite `mem)
  unless newPins.isAppOf ``BootedPinStart.pins do throwError "expected the booted site's own pin equivalence"
  let node := newPins.getAppArgs.back!
  let some boot ← whnfUntil (← inferType node) ``BootedPinStart |
    throwError "missing the boot of the returned site"
  let macros := mkAppN (← mkConstWithLevelParams ``BootedPinStart.installed_routines_at) (boot.getAppArgs.push node)
  let some eqn ← whnfUntil (← inferType macros) ``Eq | throwError "expected the installed library equality"
  unless (← isDefEq eqn.getAppArgs[1]! (← parameter atPin `mac)) &&
         (← isDefEq eqn.getAppArgs[2]! (← parameter atSite `mac)) do
    throwError "the native library does not match its registered boot"
  return ⟨macros, registers, memory⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRestoredPublicationState
section
/-! # The native publication at the pin state of its registered site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta PackedHistoryCircuit RoutingISA.Evaluator.SignedPrep

universe u v w

private theorem onReturnedState {M : Sort u} {B : Sort v} {R : Sort w}
    (P : M → B → R → Prop) {mac mac' : M} {bank bank' : B} {ram ram' : R}
    (hm : mac=mac') (hb : bank=bank') (hr : ram=ram') (publication : P mac bank ram) :
    P mac' bank' ram' := by
  cases hm; cases hb; cases hr
  exact publication

private def stateIndex (application : Expr) (name : Name) : MetaM Nat := do
  let mut signature := (← getConstInfo application.getAppFn.constName!).type
  for i in [:application.getAppNumArgs] do
    let .forallE n _ body _ := signature | throwError "missing the pin-state argument {name}"
    if n == name then return i
    signature := body
  throwError "the native pin has no argument named {name}"

/-- The original publication with its registered processor fields, macro
library, register bank and memory. All four equalities come from this
return's chosen fields and the boot node that actually ran the pin. -/
def restorePublicationOnReturn (receipt site : Expr) : MetaM Expr := do
  let published ← restorePublicationFields receipt site
  let same ← restoredPinEvidence site receipt
  let some pin ← whnfUntil (← inferType published) ``PublishedPin
    | throwError "expected the restored physical publication"
  let some candidate ← whnfUntil (← inferType site) ``CandidateSite
    | throwError "expected the site of the original return"
  let macroIndex ← stateIndex pin `mac
  let bankIndex ← stateIndex pin `postPin
  let ramIndex ← stateIndex pin `pinMem
  let oldMacro := pin.getAppArgs[macroIndex]!
  let oldBank := pin.getAppArgs[bankIndex]!
  let oldRam := pin.getAppArgs[ramIndex]!
  let newMacro := candidate.getAppArgs[← stateIndex candidate `mac]!
  let newBank := candidate.getAppArgs[← stateIndex candidate `reg]!
  let newRam := candidate.getAppArgs[← stateIndex candidate `mem]!
  let M ← inferType oldMacro
  let B ← inferType oldBank
  let R ← inferType oldRam
  let family ← withLocalDeclD `mac M fun mac =>
    withLocalDeclD `bank B fun bank =>
      withLocalDeclD `ram R fun ram => do
        let args := (pin.getAppArgs.set! macroIndex mac).set! bankIndex bank |>.set! ramIndex ram
        mkLambdaFVars #[mac,bank,ram] (mkAppN pin.getAppFn args)
  return mkAppN (mkConst ``onReturnedState [← getLevel M,← getLevel B,← getLevel R])
    #[M,B,R,family,oldMacro,newMacro,oldBank,newBank,oldRam,newRam,
      same.macros,same.registers,same.memory,published]

/-- The publication at its selected site's native fields, instruction library
and pin-return state. -/
elab (name := publicationOnRegisteredReturn) "restoredPublicationOnReturn%" receipt:term:max site:term:max : term => do
  restorePublicationOnReturn (← Elab.Term.elabTerm receipt none) (← Elab.Term.elabTerm site none)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedArgumentWindow
section
/-! # Paying for the argument phase of the selected signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow ScheduleClock _root_.OAI.Computability.BorderVNP.Cube CubeArena
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra}

open private logWidth_pos from OAI.Fused.B0224x1

/-- The threshold precedes all substituted input bytes, public geometry
outputs and received rows. The actual emitter pays the two packet sections
and both control directories; the counted power positions can be any part
of one stretched batch. -/
theorem JointSchedule.eventually_published_argument_window (b : JointSchedule s (E+1) d Q A B j)
    (degree fixed emitted H : ℕ) (exponent : E+2≤degree) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let X := exterior ((s.τ:ℝ)/5) r n
      let a := cube.pred+1
      let bitWidth := Tally.selectorWidth cube.pred cube.copies cube.h
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let J := (epochCopies S)^T*V
      let P := RoutingISA.Evaluator.publicWork a s.α r n R
      let windows := s.signedWindows degree (512*(a+bitWidth+1)) fixed emitted H n r
      ∀ desc base reserve gates field p q live controls,
        let dir := ExternalSew.freeDirectory (b.physical.teamsPred n) r (literal s.α n) (b.physical.link n)
          V (blockWidth (r*n) V) J desc
        let sizes := selectedSizes base (Cube.alphabet s.α n) (R*X) cells cables dir.candidates R r n reserve
        let ar := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        let outputs := PackedHistoryCircuit.TerminalCells.signedGridOutputCount cables cells J live controls (CellPacketGeometry.Total p q)
        ∀ pp lp frame axis powers (after : ℕ → ℕ),
          let rows := dir.directory pp lp
          let l := LabelIndex.layout frame after
          let g := weightLayout ar frame axis
          let t := teamLayout ar (b.physical.teamsPred n)
          ar.stop < 2^w → l.cells=ar.cells → l.cableCount=ar.cables → l.deliveryCount=rows.length → l.labels=ar.alphabet →
          1≤field → (GeometryAdviceRate.ticks gates reserve outputs field w : ℝ)≤P → powers≤r →
          fixed+argumentDirectory ar.cells J+32*descriptorTicks l after (ar.alphabet-1) a g t+
            (82*l.cableCount+emitted*(ar.alphabet^2+X+1))+cellWork w (2^p+2^q) powers X ≤ windows.argumentsCalls := by
  filter_upwards [b.eventually_published_source_windows cube degree fixed emitted H exponent,
    b.eventually_word_capacity 1 1,eventually_ge_atTop 1] with n windowsAt word npos
  intro r R w X a bitWidth start V T cells cables J P windows desc base reserve gates field p q live controls
    dir sizes ar outputs pp lp frame axis powers after rows l g t room cellCount cableCount deliveryCount labels
    fieldPos geometry powerCap
  have logPos := logWidth_pos npos (stretch_one b.ρ n)
  have wPos : 1≤w := logPos.trans word.1
  have measured := signed_emitted_and_report_words (reportWords:=0) wPos fieldPos (by simp) geometry
  have words : (w+1)*(2^p+2^q)≤⌈P⌉₊ := by simpa using measured.1
  have cellsOut : cells≤outputs := by unfold outputs PackedHistoryCircuit.TerminalCells.signedGridOutputCount; omega
  have originalsOut : J≤outputs := by unfold outputs PackedHistoryCircuit.TerminalCells.signedGridOutputCount; omega
  have powersFit := powerCap.trans (Nat.le_mul_of_pos_right r logPos)
  have bound := windowsAt desc base reserve gates outputs field pp lp frame 0 axis (2^p+2^q) 0 powers 0 0 after
    room cellCount cableCount deliveryCount labels words measured.2 geometry cellsOut originalsOut powersFit (by omega) (Nat.zero_le _)
  have result := bound.2.2.1
  change fixed+argumentDirectory cells J+32*descriptorTicks l after (ar.alphabet-1) a g t+
    (82*cables+emitted*(ar.alphabet^2+X+1))+cellWork w (2^p+2^q) powers X ≤ windows.argumentsCalls at result
  rw [cableCount]
  exact result

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenSeedReportSource
section
/-! # The source record of each original verifier on a genuine routed core -/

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
    {R r pins link k d a regs rw ec width s copies T w : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) =>
      copies*GridHosts.inputBlockWidth r (k+1) (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Boundary.Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Boundary.Good budget 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := w) budget
local notation "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local notation "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation "M" => C.machine
local notation "rows" => C.privateSiteRows key seeds
local notation "oldPorts" => privatePorts S key
local notation "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      C.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local notation3 (prettyPrint := false) "lastProgs" => C.machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local notation3 (prettyPrint := false) "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local notation3 (prettyPrint := false) "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)


open BorderVNP.Cube.Physical BorderVNP.Cube GridHosts CellAddresses BottomReports DiagonalTallyCellReports CellSparse
open Packing.Inherited.Site.Programs

local notation3 (prettyPrint := false) "edge₁" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local notation "port₁" => finProdFinEquiv.toEmbedding
local notation "chan₀" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G₀ axes d order position copies)
local notation "group₀" => Equiv.toEmbedding (Equiv.refl (Fin (GridHosts.tileCount (Fintype.card (Cube D)) d)))
local notation3 (prettyPrint := false) "birthWidth₀" => frozenSigned_birthWidth p fit W position code sites edges ports table
  C words good seeds free count pos num hp q
local notation3 (prettyPrint := false) "model₀" => frozenSigned_tagModels p fit W position code sites edges ports table
  C words good seeds free count y hy pos num hp q
local notation3 (prettyPrint := false) "tags₀" => fun c =>
  @Tracked.tags _ _ _ (Port (fan S) (Fin copies × Unit) T) _ _
    (Replay.batchFinite (fan S) (Fin copies × Unit) T) inferInstance _ _
    (EnrichedTape.tags p fit W position free count M leaf rfl y hy pos hp.block q (hidden c))
local notation3 (prettyPrint := false) "size" => placedSize net programs

/-- A routed core and the physically ordered returning reports yield the actual
source record for every original seed. It suffices to read each bundle's true
offset, actual pre-call bank size and augmented guard on its receiving cell. -/
theorem frozenSigned_reportSource {countCells numSites cn cd blocks cb ch ck cs nrows : ℕ} {Team : Type}
    (cell : (net).Site → Fin countCells) (siteID : (net).Site ↪ Fin numSites)
    (owners : (Packet cn cd blocks → Selector cn ck ch) → Fin cd → Team)
    (slot : LiveBit net cell ↪ Physical.Slot cn cd blocks (ch*cb))
    (bank : Ports (fun _ : FreeBlock R tiles => GridHosts.inputBlockWidth r (k+1) axes d))
    (routed : Routed (b:=cb) (s:=cs) owners) (raw : (c : Fin countCells) → Fin (externalBase net cell c size) → Bool)
    (origin : Fin nrows ≃ Fin ((fan S)^T) × (Fin axes → Deck (d+2))) (boxSlot offset : Fin nrows → ℕ)
    {l : ReportLayout} (out : Fin countCells → ReportCell l) (D₀ : Fin countCells → CellSparse.Directory) :
    let supply := pathSupply net cell edge₁ port₁ owners slot bank
    let home := fun j => cell (host (origin j))
    let pre := fun c => CellAddresses.bank net cell c size (privateWires net cell size c (raw c))
      (privateStaging net cell size c (raw c)) (supply routed c)
    let physical := fun j => lookup (pre (home j) ++ (out (home j)).bits)
    let originalRow := fun j => W.seedUseBundle position code sites edges ports chan₀ group₀ (origin j).2
      (boxSlot j) (offset j) copies (lookup (pre (home j)))
    let bundle := fun j => W.seedCoreBundle position code sites edges ports (origin j).2 (boxSlot j) (offset j) copies
    let z := extractBottom net cell siteID size owners slabs (fun _ => copies)
      (fun _ j => retainedLocation net programs host slabs (fun _ => copies) birthWidth₀ j) routed raw
    let a := rawPath net cell edge₁ programs owners routed raw
    CorePassed net cell siteID edge₁ port₁ programs host slabs (fun _ => copies) birthWidth₀ owners slot bank num tags₀ model₀ routed raw →
    (∀ c,(out c).bundles=(BundleDirectory.sourceRows home c.val).map originalRow) →
    (∀ c,(pre c).length=(out c).privateWires+(out c).supplied) →
    (∀ j,offset j=siteBase net cell (home j) siteID size ⟨host (origin j),rfl⟩) →
    (∀ c, ∃ os,(appendRows (D₀ c) (supplements ((pre c).length+l.gadgets*l.countWidth)
      ((BundleDirectory.sourceRows home c.val).map bundle))).guardedObservations (lookup (pre c++(out c).bits))=some os) →
    ∀ j,C.sourceRecordAt p fit W position code sites edges ports table words good seeds (num ∘ pos) free count
      hp q (hidden z) slot a bank origin boxSlot offset physical l j (host (origin j)) := by
  intro supply home pre physical originalRow bundle z a core grouped extent base accepted j
  let row := fun j : Fin nrows => W.seedUseBundle position code sites edges ports chan₀ group₀ (origin j).2
      (boxSlot j) (offset j) copies (physical j)
  let v := host (origin j)
  let c := home j
  let fine := W.seedSlab position code sites edges ports (origin j).2
  have sizes (i : Fin nrows) : (row i).useCount=(bundle i).useBits :=
    W.seedUseBundle_count position code sites edges ports chan₀ group₀ (origin i).2
      (boxSlot i) (offset i) copies (physical i)
  have sameRows : row=originalRow := by
    funext t
    let vt := host (origin t)
    let ct := cell vt
    let L := programs vt
    have width : copies*(W.seedSlab position code sites edges ports (origin t).2).stride ≤ size vt :=
      (Eq.mp (congrArg (fun n => n ≤ size vt) (birthWidth₀ (origin t)))
        (L.retention.work_le.trans (Nat.le_add_right _ _)))
    have site := siteBase_fits net cell ct siteID size ⟨vt,rfl⟩
    have cap : externalBase net cell ct size ≤ (pre ct).length := by
      simp only [pre,CellAddresses.bank,List.length_append,List.length_ofFn,externalBase]
      omega
    apply W.seedUseBundle_append
    rw [base t]
    exact (Nat.add_le_add_left width _).trans (site.trans cap)
  have typedRows : (out c).bundles=(BundleDirectory.sourceRows home c.val).map row := by
    rw [sameRows]
    exact grouped c
  obtain ⟨os,returned⟩ := accepted c
  have result := CorePassed.groupedSeedReport net cell siteID edge₁ port₁ programs host slabs
    (fun _ => copies) birthWidth₀ owners slot bank num tags₀ model₀ routed raw core origin j (D₀ c) bundle row (out c)
    sizes typedRows (extent c) ⟨base j,rfl,rfl,rfl⟩ os returned
  let input := inputWords net edge₁ port₁ v (pathEdges slot a v) (fun f => bank f.val) ∘ Fin.cast (programs v).size
  let work := rawBirth net cell siteID programs raw v
  let original := Inherited.bits work ((programs v).retention.readInput input)
  have sameBirth : (programs v).birth=(baseProg (origin j).2).birth :=
    (M).terminalPrivatePrograms_birth rows (num ∘ pos) leaf baseProg q (origin j).1 (origin j).2
  have actual : (programs v).birth=W.seedBorn position code sites edges ports chan₀ group₀ (origin j).2 copies := sameBirth
  have guesses (i : Fin copies) : ((guessedWords (W.routedFine position) (GridPlacement.cell position W.route)
      (origin j).2 edges).symm (hidden z (origin j).1 i (origin j).2)) = z (origin j) i := by
    rw [W.bottomChoicesEquiv_read position edges slabs (fun _ => rfl),Equiv.symm_apply_apply]
    rfl
  have chosen : (fun i => (guessedWords (W.routedFine position) (GridPlacement.cell position W.route)
      (origin j).2 edges).symm (hidden z (origin j).1 i (origin j).2)) = z (origin j) := funext guesses
  refine ⟨work,?_⟩
  let x := atPathHost net slot a bank v
  have sameInput : (inputWords net edge₁ port₁ v (fun u => x.edges u.val) (fun u => x.ports u.val)
      ∘ Fin.cast (programs v).size) = input := by
    have wires : (fun u : Incident net v => x.edges u.val) = pathEdges slot a v := funext (atPathHost_edges net slot a bank v)
    rw [wires]
    rfl
  change Nonempty (W.CheckedBirthData position code sites edges ports chan₀ group₀ (origin j).2
    (physical j) (boxSlot j) (offset j) (hidden z (origin j).1) l
    (Inherited.bits work ((programs v).retention.readInput _)))
  rw [sameInput]
  unfold WiredWitness.CheckedBirthData
  rw [chosen,←actual]
  let family (atBase : ℕ) := Nonempty (WiredWitness.SeedBirthReceipt copies atBase fine
    (programs v).birth (bundle j).factors (row j) (physical j) (z (origin j)) l original)
  exact (congrArg family (base j)).mpr result

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedBroadcastChecks
section
/-! # One parsed processor authenticates the raw broadcast before route replay -/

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
local notation3 (prettyPrint := false) "lib" => install SparseExterior.driver n B.start.routines
local notation3 (prettyPrint := false) "frame₀" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "fields₀" => G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "Full" => Returns (withStartup pinGeometry) (pub u) lib (reg u)
  (processorMemory fields₀ w)
variable {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout} {mid : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {width : I → ℕ}
    (writer : SlottedWriter ar dir pp lp pins (pub u) mid base host key width)
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ)
    (word : List Bool) (claims : List (List Bool)) (pad : ℕ) (raw : Broadcast ar.n ar.header.d ar.header.cap) (X : ℕ)
    (input : PinnedRawInput (ar:=ar) (D:=dir) (pp:=pp) (lp:=lp) (pub:=pub u) (slotted:=mid) (base:=base)
      (G.transferFrame u (args u).header (args u).dst) old fresh gates outputs bitWidth off ell controls word claims pad raw R X)

local notation3 (prettyPrint := false) "dd" => dir.directory pp lp
local notation3 (prettyPrint := false) "pubMem" => Directory.ISA.publish mid (pub u 0).val base dd
local notation3 (prettyPrint := false) "sizes" => fun i : Fin (dd).length => (dd)[i.val].width

include writer input in
set_option maxRecDepth 5500 in
/-- The early returned frozen row image and its true pinned writer imply
the two declaration tests on every returning prefix at the same sampled pin.
The other processors' executions can be chosen afterwards. -/
theorem published_broadcast_checks (g : Fin B.start.guessWidth → Bool)
    (profile : (Fin B.start.guessWidth → Bool) ≃ Full)
    (spelling : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) (pub u) lib (profile g).val.2.1 (profile g).val.2.2)
    (stored : scan.val.2.2=pubMem)
    {dim : ℕ} {Names : Type*} {bits : Names → ℕ} (N : Network dim Names bits)
    (tile : N.Site → Fin ar.cells) (recv : Fin (dd).length → Fin ar.cells)
    (placed : PublishedRowPlacement N tile recv sizes (pub u 0).val scan.val.2.2) (hd : 0<ar.header.d) :
    let label := meanPackedLabel N tile recv sizes (List.finRange ar.cells) ar.n ar.header.d hd
    ∀ code : B.start.Prefix id, code.1=g →
      declarationInRange raw ∧ broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv sizes raw := by
  intro label code chosenGuess
  have directory : Runs (pub u) lib (.seq PrivatePlacement.program Directory.ISA.program)
      (profile g).val.2.1 (profile g).val.2.2 scan.val.1 scan.val.2.1 pubMem := by
    rw [←stored]
    exact scan.property
  have boot := B.boot
  rw [siteLibrary_installed SparseExterior.driver n] at boot
  rw [stored] at placed
  obtain ⟨_,_,_,_,placement⟩ := placed
  subst g
  exact prepared_allowed frame₀ boot B.stable B.positive B.pins (fun v => (B.outputs v).1)
    profile spelling writer old fresh gates outputs bitWidth off ell controls word claims pad raw R X input
    id code.1 code.2 directory N tile recv sizes placement hd

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativePublishedBroadcastChecks
section
/-! # Broadcast validation on the installed native program -/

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
local notation3 (prettyPrint := false) "frame₀" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "fields₀" => G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "Full" => Returns (withStartup pinGeometry) (pub u) lib (reg u)
  (processorMemory fields₀ w)
variable {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout} {mid : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {width : I → ℕ}
    (writer : SlottedWriter ar dir pp lp pins (pub u) mid base host key width)
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ)
    (word : List Bool) (claims : List (List Bool)) (pad : ℕ) (raw : Broadcast ar.n ar.header.d ar.header.cap) (X : ℕ)
    (input : PinnedRawInput (ar:=ar) (D:=dir) (pp:=pp) (lp:=lp) (pub:=pub u) (slotted:=mid) (base:=base)
      (G.transferFrame u (args u).header (args u).dst) old fresh gates outputs bitWidth off ell controls word claims pad raw R X)

local notation3 (prettyPrint := false) "dd" => dir.directory pp lp
local notation3 (prettyPrint := false) "pubMem" => Directory.ISA.publish mid (pub u 0).val base dd
local notation3 (prettyPrint := false) "sizes" => fun i : Fin (dd).length => (dd)[i.val].width

include writer input in
set_option maxRecDepth 5500 in
/-- The early checker uses the native installed library at the original
startup, for arbitrary substituted bits on this team. -/
theorem published_native_broadcast_checks (g : Fin B.start.guessWidth → Bool) :
    ∀ (profile : (Fin B.start.guessWidth → Bool) ≃ Full)
    (_spelling : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) (pub u) lib (profile g).val.2.1 (profile g).val.2.2)
    (_stored : scan.val.2.2=pubMem)
    {dim : ℕ} {Names : Type*} {bits : Names → ℕ} (N : Network dim Names bits)
    (tile : N.Site → Fin ar.cells) (recv : Fin (dd).length → Fin ar.cells)
    (_placed : PublishedRowPlacement N tile recv sizes (pub u 0).val scan.val.2.2) (hd : 0<ar.header.d),
    let label := meanPackedLabel N tile recv sizes (List.finRange ar.cells) ar.n ar.header.d hd
    ∀ code : B.start.Prefix id, code.1=g →
      declarationInRange raw ∧ broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv sizes raw := by
  rw [← B.installed_routines]
  exact published_broadcast_checks id B writer old fresh gates outputs bitWidth off ell controls word claims pad raw X input g

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointPublishedPinWriter
section
/-! # The admitted writer and scan on the published pin of a joint return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex Cube.MeanChoice Cube.Tally Directory.PrivateBank
open RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow CubeHeaderInstall TeamContraction JointHeader ProcessorSlots VPVNP.BurstRAM
open RoutingISA.CompactMachine
open scoped Classical

set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {w dim s p depth k b d : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
  (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w)
  (old : Fin 81 → Word w) (raw team subtotal fresh gates outputs width off ell origin gap : ℕ)
  (profile : List Bool) (claims : List (List Bool)) (pad : ℕ)
  (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
  {R : ℕ} (X : ℕ)
  {P : Type} [Fintype P] {bits : P → ℕ} (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
  (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
  {σ : Type*} [Fintype σ] (F : Fields s task.cube.cables p task.cube.cells depth k b σ) {x : σ → Bool}
  (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
  (liveWidth : ∀ q, bits (live q)=dir.block) (bounds : dir.DestinationBounds) {ad : AdviceLayout}

local notation "ar" => SignedTaskArena.Layout.cube task
local notation "B" => a.operands u slot packet
local notation3 (prettyPrint := false) "installedPub" => (B).bank (core (withDemandBase (task.routeBank a.frame other) a.next)
  origin (ar).cables (ar).cells)
local notation3 (prettyPrint := false) "control" => controlsBase origin (ar).cables (ar).cells dir.entries (dir.teams*dir.sites)
local notation3 (prettyPrint := false) "tabs" => bases origin (ar).cables (ar).cells dir.entries
local notation3 (prettyPrint := false) "prev" => routingExtension (task.extension raw team subtotal old) dir origin (ar).cables (ar).cells
local notation3 (prettyPrint := false) "ext" => signedProfileExtension task old dir origin (ar).cables (ar).cells raw team subtotal
  fresh profile.length gates outputs width off ell
local notation3 (prettyPrint := false) "copy" => padded (spelling (profile++DeclarationBits.spelling word) claims) pad

local notation3 (prettyPrint := false) "supply" => Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
local notation3 (prettyPrint := false) "sWidth" => Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
local notation3 (prettyPrint := false) "sId" => reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)
local notation3 (prettyPrint := false) "host" => Sum.elim supply (cell ∘ original)
local notation3 (prettyPrint := false) "key" => numbered sId
local notation3 (prettyPrint := false) "sizes" => Sum.elim sWidth (fun _ : Fin dir.entries => dir.description)

local notation3 (prettyPrint := false) "rep" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "liveRep" => NativeDemands.livePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "rr" => NativeDemands.rows N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds
local notation3 (prettyPrint := false) "dataBits" => fun i : Fin (rr).length => (rr)[i.val].width
local notation3 (prettyPrint := false) "axis" => Fin.ofNat ((ar).n+1) (readCode ((ar).n+1) word.1)
local notation3 (prettyPrint := false) "decl" => Prod.mk axis (fun (p : Sym2 (Fin (ar).header.d)) (j : Fin ((ar).n+1)) =>
  readCode ((ar).header.cap+1) (word.2 p j))

variable {r t link inner n : ℕ} {Edge : Type} {machine : Wiring R r t d link inner n Edge}
    {pubs : Fin (R+1) → Arg → Word w} {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {col : Fin d → Bool} {wire : Exterior R r link → Bool}
    (index : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ)
    (crew : ∀ i, BootedPinStart SparseExterior.driver machine pubs regs args col wire i)
    (tuple : PinStart.JointPrefix index (fun i => (crew i).start)) (i : Fin (R+1))
local notation3 (prettyPrint := false) "lib" => install SparseExterior.driver n (crew i).start.routines
local notation3 (prettyPrint := false) "f₀" => machine.transferFrame i (args i).header (args i).dst
local notation3 (prettyPrint := false) "initial" => processorMemory
  (machine.processorFields i col wire (args i).ibase (args i).hbase (args i).starbase) w
local notation3 (prettyPrint := false) "Full" => Returns (withStartup pinGeometry) (pubs i) lib (regs i) initial
local notation3 (prettyPrint := false) "sub" => (tuple i).1
local notation3 (prettyPrint := false) "pinRun" => (crew i).pins sub
local notation3 (prettyPrint := false) "used" => (crew i).used+traceCost (pinRun).val.1

include liveWidth in
/-- The actual booted pin and its seven-word directory scan suffice for admission.
The returned writer and its charge use the same output registers and memory as
that scan, starting at the dictionary entry of the original prefix. -/
theorem joint_published_pin_writer
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (hb : b≤w) (positive : 0<(ar).cells)
    (fields : 0<dir.fields)
    (tail : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    {pf : Pins.ProcessorFields (B).layout}
    (pubEq : pubs i=installedPub)
    (paths : (Fin (crew i).start.guessWidth → Bool) ≃ Full)
    (spells : ∀ v,(paths v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (ret : Full) (digits : ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn sub)
    (kept : BootResidence (F:=pf) a u slot packet f₀ ad (pubs i) lib copy initial (regs i) sub ret.val.2.2)
    (pubRun : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f₀ copy pf (pubs i) lib
      sub (pinRun).val.2.1 (pinRun).val.2.2 ret.val.2.1 ret.val.2.2 used (traceCost ret.val.1))
    (installed : packet.extension=ext) (dst : (f₀).dst=a.broadcastBase) (len : (copy).length=a.header) (operands : (B).Fits w)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings ret.val.2.2))
    (gapControl : ∀ i : Fin 28, readings ret.val.2.2 (control+i.val)=task.controls i.val)
    (span : a.next+7*dir.candidates≤origin) (controlLo : control+28≤(ar).header.header)
    (dimension : dir.teams=(B).layout.teams ∧ dir.processors=(B).layout.processors ∧
      dir.literal=(B).layout.literal ∧ dir.link=(B).layout.link)
    (room : Directory.ISA.wordBound (Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride)<2^w)
    (sh : (ar).header=geometryInputs fresh profile.length gates outputs width w (ar).header.d (ar).n (ar).header.blocks (ar).b (ar).h (ar).s)
    (two : 2≤(ar).header.d) (replay : (ar).ReplayRoom w a.frame)
    (teams : (ar).teams=R+1) (budget : (prev 0).val=X)
    (million : 1000000<2^w) (scaled : 1000000*X*(R+1)<2^w)
    (proc : 0<dir.processors)
    (rawSpace : 1000000*((ar).stop+3*dir.teams*(dir.processors*dir.literal))+2*(ar).stop<2^w)
    {α ξ : ℝ} (route : Diagonal.RouteTableInputs ar dir α ξ n w a.frame link)
    (envelope : LabelIndex.wordEnvelope (ar).alphabet (Diagonal.ExternalSew.intercellWidth N cell+
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w) :
    let label := meanPackedLabel N cell recv dataBits (List.finRange (ar).cells) (ar).n (ar).header.d (Nat.zero_lt_of_lt two)
    let mass := declarationWeight (ar).header.blocks (ar).b (ar).K (ar).h decl label recv dataBits
    let group := fun j : Fin (ar).header.d => TeamNative.owner R mass j.val
    let owner := fun c : ℕ => if h:c<(ar).cells then group (label ⟨c,h⟩ axis) else 0
    paths sub=ret ∧ declarationInRange word ∧
      broadcastAllowed R X (ar).header.blocks (ar).b (ar).K (ar).h label recv dataBits word ∧
    ∃ (epoch : Returns epochPlacement (pubs i) lib (pinRun).val.2.1 (pinRun).val.2.2)
      (published : Returns Directory.ISA.program (pubs i) lib epoch.val.2.1 epoch.val.2.2) (mid : Memory w)
      (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) (pubs i) lib
        (paths sub).val.2.1 (paths sub).val.2.2),
      let L := LabelIndex.layout a.frame (readings scan.val.2.2)
      epoch.val.2.2=mid ∧ published.val.2.2=Directory.ISA.publish mid (pubs i 0).val a.next rr ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧
      used+traceCost epoch.val.1+traceCost published.val.1≤traceCost ret.val.1+deliveryScanTicks dir.entries dir.teams dir.sites ∧
      scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks dir.entries dir.teams dir.sites ∧
      ProfileRouteInputs pf f₀ (pubs i) (Pins.extendGuess sub) published.val.2.2 ∧
      pf.header.length=(pubs i 0).val ∧ (∀ count,TablePointers ((ar).table a.frame count) (readings published.val.2.2)) ∧
      Nonempty (SlottedWriter ar dir rep liveRep (B).layout (pubs i) mid a.next host key sizes) ∧
      SignedPrep.PinnedRawInput («ar»:=ar) (D:=dir) (pp:=rep) (lp:=liveRep) (pub:=pubs i) (slotted:=mid) (base:=a.next)
        f₀ prev fresh gates outputs width off ell control profile claims pad word R X ∧
      PublishedRowPlacement N cell recv dataBits (pubs i 0).val scan.val.2.2 ∧
      Nonempty (SignedPrep.HeaderWriterReceipt ar dir rep liveRep owner decl group (B).layout f₀ (pubs i) lib
        scan.val.2.1 scan.val.2.2) ∧
      L.cells=(ar).cells ∧ L.cableCount=(ar).cables ∧ L.deliveryCount=(rr).length ∧ L.labels=(ar).alphabet := by
  intro label mass group owner
  have normalizedKept : BootResidence (F:=pf) a u slot packet f₀ ad installedPub lib copy initial
      (regs i) sub ret.val.2.2 := by rw [←pubEq]; exact kept
  have normalizedRun : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap
      f₀ copy pf installedPub lib sub (pinRun).val.2.1 (pinRun).val.2.2 ret.val.2.1 ret.val.2.2 used
      (traceCost ret.val.1) := by rw [←pubEq]; exact pubRun
  let ref := NativeDemands.referenceBank N cell edgeID portID dir original live gap liveWidth
  have keys := NativeDemands.referenceBank_key N cell edgeID portID dir original live gap liveWidth
  have rcv := NativeDemands.receiver_val N cell edgeID portID dir original live gap bounds
  have fixed := signed_published_row_input task dir a u slot packet other old raw team subtotal fresh gates outputs
    width off ell origin gap profile claims pad word R X ret.val.2.2 N cell aux siteID edgeID portID F original live
    rep liveRep ref recv net ids wireFit hk hb positive liveWidth bounds fields tail sub lib (pinRun).val.2.1 (pinRun).val.2.2
    ret.val.2.1 used (traceCost ret.val.1) normalizedKept normalizedRun installed dst len operands img gapControl span controlLo
    dimension room sh two replay rfl teams budget million scaled proc rawSpace route envelope keys rcv
  rw [←pubEq] at fixed
  obtain ⟨epoch,published,mid,atEpoch,pubAt,empty,paid,sources,header,pointers,⟨writer⟩,input,placed,⟨scan,endState,time⟩,_,dims⟩ := fixed
  have memory := congrArg Prod.snd endState
  rw [←memory] at placed dims
  obtain ⟨eqn,valid,allowed,receipt⟩ := BootedPinStart.joint_published_admission index crew tuple i writer prev
    fresh gates outputs width off ell control profile claims pad word X input paths spells ret digits scan (memory.trans pubAt)
    N cell recv placed (Nat.zero_lt_of_lt two)
  subst ret
  exact ⟨rfl,valid,allowed,epoch,published,mid,scan,atEpoch,pubAt,empty,paid,endState,time,sources,header,pointers,
    ⟨writer⟩,input,placed,receipt,dims⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenPublishedPin
section
/-! # Admitting a returned pin of the deployed signed reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation3 (prettyPrint := false) "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation3 (prettyPrint := false) "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

open Packing.RoutingOutputs CubeHeaderInstall
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally Cube.LabelIndex Cube.MeanChoice Crossing Packing CellAddresses
open Directory.PrivateBank CellAddressPhysical CellAddressCircuit RoutingISA.Evaluator LocalRow TeamContraction.JointHeader CompactMachine

set_option maxHeartbeats 2400000 in
/-- A returned dictionary pin on this reader's deployed site table has an
allowed raw declaration and a measured writer on the original selected bank.
The limit, labels, driver and all pointer words refer to this same return. -/
theorem ChosenReader.deployedFrozenSites_pin_writer :
    let tiles := GridHosts.tileCount axes d
    let capacity := seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
    let desc := seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
    let A₀ := reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
    let dir := freeDirectory R r (StartupArena.literal A₀) link tiles
      (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
    let gap := 7*(Directory.Layout.candidates dir)
    let fresh := StartupArena.next A₀+gap
    let origin := Allocation.dest fresh reserve (Table.size t) o field
    let query := Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
    let guesses := Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
      (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
    let _ordinary := SignedTaskArena.withOrdinary S (fun _ => task) A₀
      (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
    let routed := routingExtension (signedBudgetWords rw exteriorBudget)
      dir origin task.cube.cables task.cube.cells
    let places := fun u : Fin (R+1) => reader.frozenTaskPlacement task A₀ u routed
    let pinned := fun u : Fin (R+1) => CubeHeaderInstall.pinFields (places u).extension
      (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
      (task.cube.h*task.cube.b) task.cube.header.blocks reserve
      (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
    let off := StartupArena.literal A₀/4
    let ell := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
    let sitePlace := fun u : Fin (R+1) => ReaderPlacement.inArena A₀
      (places u).valuation (places u).entry (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
    let deployed := reader.deployedFrozenSites physical P S fit W pos sites edges ports
      copies bundles headerFactor L t task exteriorBudget
    let slot₀ := adviceOffsetWith physical r 32 64 rw (k+1)
    let packet₀ := fun u : Fin (R+1) => reader.packetAt (sitePlace u)
    let op₀ := fun u : Fin (R+1) => (A₀).operands u slot₀ (packet₀ u)
    let args := fun u : Fin (R+1) => (A₀).unitAddresses slot₀ (packet₀ u)
    let machine := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let pub := (deployed).publicWords
    let registers := (deployed).registers
    let ar := task.cube
    let raw := SignedTaskArena.rawAddress A₀ (ar).header.profile (ar).n (ar).header.d (ar).header.cap
    let ctl := controlsBase origin (ar).cables (ar).cells (dir).entries ((dir).teams*(dir).sites)
    let tabs := bases origin (ar).cables (ar).cells (dir).entries
    ∀ (profile : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast (ar).n (ar).header.d (ar).header.cap)
    {dim nSites nPorts wordDepth portWidth bitWidth : ℕ} {Port σ : Type} [Fintype Port] [Fintype σ] {bits : Port → ℕ}
    (N : Network dim Port bits) (cell : N.Site → Fin (ar).cells) (amount : N.Site → ℕ)
    (siteID : N.Site ↪ Fin nSites) (edgeID : N.Edge ↪ Fin (ar).cables) (portID : Port ↪ Fin nPorts)
    (F : Fields nSites (ar).cables nPorts (ar).cells wordDepth portWidth bitWidth σ) {z : σ → Bool}
    (original : Fin (dir).entries ↪ N.Site) (live : (Fin (dir).teams × Fin (dir).sites) ↪ Port)
    (_liveWidth : ∀ l, bits (live l)=(dir).block) (bounds : dir.DestinationBounds)
    {col : Fin indexWidth → Bool} {extWire : Exterior R r link → Bool}
    (index : TableEntry (ar).n (ar).b (ar).h (ar).K (ar).s → ℕ)
    (crew : ∀ i, BootedPinStart SparseExterior.driver
      machine pub registers args col extWire i)
    (tuple : PinStart.JointPrefix index (fun i => (crew i).start)) (u : Fin (R+1)),
    let dataGap := task.p.privateGap
    let rr := NativeDemands.rows N cell edgeID portID dir original live dataGap
    let rcv := NativeDemands.receiver N cell edgeID portID dir original live dataGap bounds
    let sz := fun i : Fin (rr).length => (rr)[i.val].width
    let rowPriv := NativeDemands.privatePair N cell edgeID portID dir original live dataGap
    let rowLive := NativeDemands.livePair N cell edgeID portID dir original live dataGap
    let f₀ := (machine).transferFrame u ((args) u).header ((args) u).dst
    let sub := (tuple u).1
    let subRun := (crew u).pins sub
    let used := (crew u).used+traceCost (subRun).val.1
    let mac := install SparseExterior.driver (k+1) (crew u).start.routines
    let init := processorMemory
      ((machine).processorFields u col extWire ((args) u).ibase ((args) u).hbase ((args) u).starbase) rw
    let Full := Returns (withStartup pinGeometry) ((pub) u) mac ((registers) u) init
    let header := padded (spelling (profile++DeclarationBits.spelling word) claims) pad
    let axis := Fin.ofNat ((ar).n+1) (readCode ((ar).n+1) word.1)
    let decl := Prod.mk axis (fun (p : Sym2 (Fin (ar).header.d)) (j : Fin ((ar).n+1)) =>
      readCode ((ar).header.cap+1) (word.2 p j))
    let supply := Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
    let sWidth := Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => dataGap)
    let sId := reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)
    let host := Sum.elim supply (cell ∘ original)
    let key := numbered sId
    let sizes := Sum.elim sWidth (fun _ : Fin (dir).entries => (dir).description)
    let previous := routingExtension (task.extension raw u.val rw (signedBudgetWords rw exteriorBudget)) dir origin (ar).cables (ar).cells
    ∀ (_net : Represents N cell amount siteID edgeID portID F z) (_ids : ∀ c,(F.cells c).val=c.val)
    (_wireFit : ∀ c, guessedSize N cell c+siteSize N cell c amount+suppliedSize N cell c<2^bitWidth)
    (_hk : portWidth≤bitWidth) (_hb : bitWidth≤rw) (_positive : 0<(ar).cells)
    (_privateTail : (dir).entries*(dir).description≤(dir).teams*(dir).processors*((dir).literal/2))
    {pf : Pins.ProcessorFields (op₀ u).layout} {ad : AdviceLayout}
    (paths : (Fin (crew u).start.guessWidth → Bool) ≃ Full)
    (_spells : ∀ v,(paths v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (ret : Full) (_digits : ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn sub)
    (_kept : BootResidence (F:=pf) A₀ u slot₀ (packet₀ u) f₀ ad ((pub) u) mac header init ((registers) u) sub ret.val.2.2)
    (_published : PublishedPin task dir N cell edgeID portID original live A₀ u slot₀ (packet₀ u) origin dataGap f₀ header pf
      ((pub) u) mac sub (subRun).val.2.1 (subRun).val.2.2 ret.val.2.1 ret.val.2.2 used (traceCost ret.val.1))
    (_img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) z origin (readings ret.val.2.2))
    (_controls : ∀ j : Fin 37, readings ret.val.2.2 (ctl+j.val)=task.controls j.val)
    (_shape : profile.length=reserve) (_length : (header).length=L.header) (_fitted : (op₀ u).Fits rw)
    (_ends : ctl+28≤(ar).header.header)
    (_words : Directory.ISA.wordBound (Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride)<2^rw)
    (_teamCount : (ar).teams=R+1) (_processors : 0<r)
    (guard : SelectedRawWriterRoom ar dir rw exteriorBudget (A₀).next reserve (Table.size t) o field)
    (_sparse : ExternalSew.intercellWidth N cell≤2*(dir).teams*exteriorBudget)
    {α ξ : ℝ} (_table : RouteTableInputs ar dir α ξ (k+1) rw (A₀).frame link),
    let label := meanPackedLabel N cell rcv sz (List.finRange (ar).cells) (ar).n (ar).header.d (Nat.zero_lt_of_lt guard.two)
    let mass := declarationWeight (ar).header.blocks (ar).b (ar).K (ar).h decl label rcv sz
    let group := fun j : Fin (ar).header.d => TeamNative.owner R mass j.val
    let owner := fun c : ℕ => if h:c<(ar).cells then group (label ⟨c,h⟩ axis) else 0
    paths sub=ret ∧ declarationInRange word ∧
      broadcastAllowed R exteriorBudget (ar).header.blocks (ar).b (ar).K (ar).h label rcv sz word ∧
    ∃ (epoch : Returns epochPlacement ((pub) u) mac (subRun).val.2.1 (subRun).val.2.2)
      (published : Returns Directory.ISA.program ((pub) u) mac epoch.val.2.1 epoch.val.2.2) (mid : Memory rw)
      (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) ((pub) u) mac
        (paths sub).val.2.1 (paths sub).val.2.2),
      let L := LabelIndex.layout (A₀).frame (readings scan.val.2.2)
      epoch.val.2.2=mid ∧ published.val.2.2=Directory.ISA.publish mid ((pub) u 0).val (A₀).next rr ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧
      used+traceCost epoch.val.1+traceCost published.val.1≤traceCost ret.val.1+deliveryScanTicks (dir).entries (dir).teams (dir).sites ∧
      scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks (dir).entries (dir).teams (dir).sites ∧
      ProfileRouteInputs pf f₀ ((pub) u) (Pins.extendGuess sub) published.val.2.2 ∧
      pf.header.length=((pub) u 0).val ∧ (∀ count,TablePointers ((ar).table (A₀).frame count) (readings published.val.2.2)) ∧
      Nonempty (SlottedWriter ar dir rowPriv rowLive (op₀ u).layout ((pub) u) mid (A₀).next host key sizes) ∧
      SignedPrep.PinnedRawInput («ar»:=ar) (D:=dir) (pp:=rowPriv) (lp:=rowLive) («pub»:=(pub) u) (slotted:=mid) (base:=(A₀).next)
        f₀ previous fresh (Table.size t) o field off ell ctl profile claims pad word R exteriorBudget ∧
      PublishedRowPlacement N cell rcv sz ((pub) u 0).val scan.val.2.2 ∧
      Nonempty (SignedPrep.HeaderWriterReceipt ar dir rowPriv rowLive owner decl group (op₀ u).layout f₀ ((pub) u) mac
        scan.val.2.1 scan.val.2.2) ∧
      L.cells=(ar).cells ∧ L.cableCount=(ar).cables ∧ L.deliveryCount=(rr).length ∧ L.labels=(ar).alphabet := by
  intro tiles capacity desc A₀ dir gap fresh origin query guesses ordinary routed places pinned off ell sitePlace deployed slot₀ packet₀ op₀ args machine pub registers ar raw ctl tabs
    profile claims pad word dim nSites nPorts wordDepth portWidth bitWidth Port σ _ _ bits
    N cell amount siteID edgeID portID F z original live liveWidth bounds col extWire index crew tuple u
    dataGap rr rcv sz rowPriv rowLive f₀ sub subRun used mac init Full header axis decl supply sWidth sId host key sizes previous
    net ids wireFit hk hb positive privateTail pf ad paths spells ret digits kept published img controls shape length fitted ends words teamCount processors guard sparse α ξ table
    label mass group owner
  have sun : exteriorBudget<2^rw := by
    calc exteriorBudget ≤ 1000000*exteriorBudget := Nat.le_mul_of_pos_left _ (by decide)
         _ ≤ 1000000*exteriorBudget*(R+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos R)
         _ < 2^rw := guard.scaled
  obtain ⟨pubEq,installed,budget,teams,procs,lit,links,dst,team⟩ := reader.deployedFrozenSites_publication physical P S fit W pos
    sites edges ports copies bundles headerFactor L t task exteriorBudget u sun
  have span : (A₀).next+7*(dir).candidates≤origin := by
    change fresh ≤ Allocation.dest fresh reserve (Table.size t) o field
    unfold Allocation.dest Allocation.temp
    omega
  exact joint_published_pin_writer task dir A₀ u slot₀ (packet₀ u) ((ordinary).publicWords u)
      (signedBudgetWords rw exteriorBudget) raw u.val rw fresh (Table.size t) o field off ell origin dataGap
      profile claims pad word exteriorBudget N cell amount siteID edgeID portID F original live liveWidth bounds
      index crew tuple u net ids wireFit hk hb positive (by decide : 0<2) privateTail pubEq paths spells ret digits
      kept published (by simpa only [shape] using installed) dst length fitted img (fun j => controls (j.castLE (by decide))) span ends
      ⟨teams,procs,lit,links⟩ words (by simpa only [shape] using guard.template) guard.two (guard.replay _ table.frameBefore) teamCount budget
      guard.million guard.scaled processors guard.rawSpace table (guard.labels _ sparse)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalParsedBroadcastAdmission
section
/-! # The checked broadcast recovered from a parsed physical preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine SignedPrep Routing
open RoutingISA.LocalRow Transmission ProcessorSlots JointHeader PackedHistoryCircuit Packing Crossing
open BorderVNP.Cube Physical MeanChoice LabelIndex CellMacro.Generator

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (ar : CubeArena.Layout) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (args : Fin (R+1) → UnitAddresses) (live : Fin d → Bool) (L : WireLayout (R+1) r link)
    (fixed : Block (R+1)) (hw : 0<w) (size : ∀ j, (args j).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ j, (G.transferFrame j (args j).header (args j).dst).Fits w (base j))
    (width : L.header=PositiveFields.width reserve ar.n ar.header.d ar.header.cap (R+1) dim tally)
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    (B : (z : {ext // PositiveExterior G args live w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args live z.val u)
    (i : Fin d → Bool) (p : PositiveFields reserve ar.n ar.header.d ar.header.cap (R+1) dim tally)

set_option quotPrecheck false
local notation3 (prettyPrint := false) "starts" => fun z u => (B z u).start
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation3 (prettyPrint := false) "parsed" => ParsedPreCall G args live L fixed hw size base fit width starts ib hb sb
  (fun _ _ => rfl) id i p
local notation3 (prettyPrint := false) "sub(" u ")" => ((G.jointGuess ib hb sb).symm i u)
local notation3 (prettyPrint := false) "key(" witness ")" =>
  (positiveExteriorFieldsEquiv G args live L fixed hw size base fit width).symm ⟨p,(witness).1⟩

/-- Recover the original joint tuple and its exact substituted raw pin before
using the directory row image to read the gates of the broadcast validator. -/
noncomputable def restoredParsedBootPrefix (z : parsed) :
    PinStart.JointPrefix id (fun u => (B (key(z)) u).start) :=
  fun u => ⟨sub(u),z.2 u⟩

/-- Apply the deployed frozen tuple checker at precisely the exterior of the
parsed input. The retained public bits and the original private pins select
the same physical tuple on every processor. -/
theorem checkedParsedBootPrefix (allowed : Broadcast ar.n ar.header.d ar.header.cap → Prop)
    (deployed : ∀ ex : {ext // PositiveExterior G args live w ext},
      (∀ b, JointHeader.observed L ex.val b=p.bits) → PinStart.JointPrefix id (fun u => (B ex u).start) →
        declarationInRange p.cube ∧ allowed p.cube) (z : parsed) :
    declarationInRange p.cube ∧ allowed p.cube :=
  deployed (key(z)) z.1.property (restoredParsedBootPrefix G ar id args live L fixed hw size base fit width B i p z)

/-- A checked prefix reaches the lead processor's actual publication on the
same exterior and precisely the lead component of its substituted pin. -/
theorem checkedParsedLead (allowed : Broadcast ar.n ar.header.d ar.header.cap → Prop)
    (scanned : ∀ e : HeaderExterior L p.bits,
      let ex := (positiveExteriorFieldsEquiv G args live L fixed hw size base fit width).symm ⟨p,e⟩
      ∀ code : (B ex 0).start.Prefix id, code.1=sub(0) →
        declarationInRange p.cube ∧ allowed p.cube) (z : parsed) :
    declarationInRange p.cube ∧ allowed p.cube :=
  scanned z.1 ⟨sub(0),z.2 0⟩ rfl

variable {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout} {middle : Memory w} {rawBase : ℕ}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {number : I ↪ ℕ} {sizes : I → ℕ}
local notation "rr" => dir.directory pp lp
local notation3 (prettyPrint := false) "mac(" z "," u ")" => install SparseExterior.driver n (B (key(z)) u).start.routines
local notation3 (prettyPrint := false) "fields(" z "," u ")" =>
  G.processorFields u live (key(z)).val (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "Full(" z "," u ")" => Returns (withStartup pinGeometry) (pub u)
  (mac(z,u)) (reg u) (processorMemory (fields(z,u)) w)

set_option maxHeartbeats 1500000 in
/-- The actual parsed preparation supplies the scan other than the public
geometry and the emitted demand-row directory. The latter are available
before any range or capacity comparison, even on malformed broadcasts. -/
theorem parsedBroadcast_admission (z : parsed) (u : Fin (R+1))
    (writer : SlottedWriter ar dir pp lp pins (pub u) middle rawBase host number sizes)
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ)
    (profile : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (room : PinnedRawInput (ar:=ar) (D:=dir) (pp:=pp) (lp:=lp) (pub:=pub u) (slotted:=middle) (base:=rawBase)
      (G.transferFrame u (args u).header (args u).dst) old fresh gates outputs bitWidth off ell controls profile claims pad p.cube R X)
    (paths : (Fin (B (key(z)) u).start.guessWidth → Bool) ≃ Full(z,u))
    (spelling : ∀ rawPin, (paths rawPin).val.1.flatMap TeamRAM.Event.choices=List.ofFn rawPin)
    (ret : Full(z,u)) (digits : ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn (sub(u)))
    (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) (pub u) (mac(z,u)) ret.val.2.1 ret.val.2.2)
    (stored : scan.val.2.2=Directory.ISA.publish middle (pub u 0).val rawBase rr)
    {axes : ℕ} {Port : Type*} {bits : Port → ℕ} (N : Network axes Port bits) (cell : N.Site → Fin ar.cells)
    (recv : Fin (rr).length → Fin ar.cells)
    (placed : PublishedRowPlacement N cell recv (fun j : Fin (rr).length => rr[j.val].width) (pub u 0).val scan.val.2.2)
    (hd : 0<ar.header.d) :
    declarationInRange p.cube ∧ broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h
      (meanPackedLabel N cell recv (fun j : Fin (rr).length => rr[j.val].width) (List.finRange ar.cells) ar.n ar.header.d hd)
      recv (fun j : Fin (rr).length => rr[j.val].width) p.cube := by
  let tuple := restoredParsedBootPrefix G ar id args live L fixed hw size base fit width B i p z
  have tested := BootedPinStart.joint_published_admission id (B (key(z))) tuple u writer old fresh gates outputs
    bitWidth off ell controls profile claims pad p.cube X room paths spelling ret digits scan stored N cell recv placed hd
  exact ⟨tested.2.1,tested.2.2.1⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame
section
/-! # The issued report frame on the original frozen signed publisher -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally ScheduleClock Packing GeometryAdvice
open TeamContraction TeamContraction.ProcessorSlots DiagonalTallyAllocation DiagonalTallyCellReports

variable {w R n : ℕ} (a : SignedTaskArena.Layout) (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (u : Fin (R+1)) (active : (U u).Prefix a.id) {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {slotted : Memory w} {next : ℕ}
    {I : Type*} [Fintype I] {host : I → Fin a.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    (slot : SlottedWriter a.cube dir pp lp pins (U u).pub slotted next host key sizes)
    {head : ℕ} (atHead : head=readings (U u).pub 0)
    {frame : BroadcastFrame} {old : Fin 81 → Word w} {gates bits off ell tail depth : ℕ}
    {history : List Bool} {claims : List (List Bool)} {pad : ℕ} {raw : Broadcast a.cube.n a.cube.header.d a.cube.header.cap}
    {X : ℕ}

local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "vr" => visits a.id U active
local notation3 (prettyPrint := false) "fresh" => next+7*dir.candidates
local notation3 (prettyPrint := false) "live" => dir.teams*dir.sites
local notation3 (prettyPrint := false) "ordinary" => PackedHistoryCircuit.TerminalCells.signedGridOutputCount
  a.cube.cables a.cube.cells dir.entries live 37 tail
local notation3 (prettyPrint := false) "words" => ordinary+(2^depth+2^depth)
local notation3 (prettyPrint := false) "dest" => Allocation.dest fresh history.length gates words bits
local notation3 (prettyPrint := false) "ctl" => RoutingOutputs.controlsBase dest a.cube.cables a.cube.cells dir.entries live
local notation3 (prettyPrint := false) "offsets" => (RoutingOutputs.bases dest a.cube.cables a.cube.cells dir.entries).ends
local notation3 (prettyPrint := false) "rows" => (dir.directory pp lp).length
local notation3 (prettyPrint := false) "installed" => Directory.ISA.publish slotted head next (dir.directory pp lp)

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

include atHead slot in
/-- Apply the arbitrary-prefix opening on the same publisher that ran at
this team. The frozen packet includes the two marked banks after its
ordinary sections. Its native slot pointer, size and endpoints all come
from the returned source before the report was guessed. -/
theorem issued_from_pinned_writer
    (room : SignedPrep.PinnedRawInput (ar:=a.cube) (D:=dir) (pp:=pp) (lp:=lp) («pub»:=pub)
      (slotted:=slotted) (base:=next) frame old fresh gates words bits off ell ctl history claims pad raw R X)
    {inputs guesses readerGates : ℕ} (endFits : a.endAddress w inputs guesses readerGates < 2^w)
    {L : ReportLayout} {cs : List (ReportCell L)} {cur : ReportCursor} {description : ℕ} {bl : CellBanks.Layout}
    (seed : PreparedReportInput pub (vr).controls.val.2.2 cs cur description)
    (alloc : ReportAllocation a.before a.after bl L cs cur) (bank : bl.bankStart=a.cube.cellBank)
    (opening : ∀ prof gateBound outputs outWidth suffix query guess read : ℕ,
      dest=Allocation.dest fresh prof gateBound outputs outWidth →
      a.cube.header.header=Allocation.stop fresh prof gateBound outputs outWidth w →
      PackedHistoryCircuit.TerminalCells.signedGridOutputCount a.cube.cables a.cube.cells dir.entries live 37 suffix ≤ outputs →
      a.endAddress w query guess read < 2^w → readings slotted (head+8)=next →
      rows+a.cube.header.d.choose 2 ≤ a.cube.maxRows →
      LabelIndex.Endpoints (LabelIndex.layout head (readings installed)) (readings installed) →
      ∀ {b : CellBanks.Layout} {l : ReportLayout} {cells : List (ReportCell l)} {cursor : ReportCursor} {desc : ℕ},
        PreparedReportInput pub (vr).controls.val.2.2 cells cursor desc →
        ReportAllocation a.before a.after b l cells cursor → b.bankStart=a.cube.cellBank →
        IssuedReportFrame a pub (vr).reports.val.2.2 offsets ctl rows) :
    IssuedReportFrame a pub (vr).reports.val.2.2 offsets ctl rows ∧ rows ≤ a.cube.maxRows := by
  have count : rows+a.cube.header.d.choose 2 ≤ a.cube.maxRows := room.records
  refine ⟨?_,(Nat.le_add_right ..).trans count⟩
  apply opening history.length gates words bits tail inputs guesses readerGates rfl
    (congrArg CubeHeaderInstall.Inputs.header room.geometry) (Nat.le_add_right ..) endFits _ count _ seed alloc bank
  · rw [atHead]
    exact slot.pointers.1
  · rw [atHead]
    exact room.labels.endpoints

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootLookupOwnedHeader
section
/-! # The real copied subtotal at the recovered table lookup's own source -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace TeamContraction

open PackedHistoryCircuit
open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (sa : SignedTaskArena.Layout) {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w}
    {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks →
      Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1)}
    (S : SourceReports sa.cube owners) (F : PreparationFrame G L sa.cube decl header pin pub mac reg mem)
    (B : F.Builders fixed sa.id owners) (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared sa.cube owners decl // S.pins v.val}) (reports : S.actual q.val.val)

local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "raw" => declaredWords sa.cube owners decl q.val
local notation3 (prettyPrint := false) "z" => F.replay fixed raw
local notation3 (prettyPrint := false) "physical" => (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
local notation3 (prettyPrint := false) "family" => ownedHistory sa.cube (pub z.1) (mac z.1)
  (fun u => ((B raw).constants u).val.2.1) (fun u => ((B raw).constants u).val.2.2) physical
local notation3 (prettyPrint := false) "visited" => fun u =>
  (visitsEquiv sa.id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)

local notation3 (prettyPrint := false) "data" => bankData q.val.val.2 sa.cube.header.packetBase sa.cube.singleBank
local notation3 (prettyPrint := false) "numbering" => Fin.valEmbedding ∘ owners q.val.val.1

open PackedHistoryCircuit SignedTaskArena

/-- The header seed and reader words belong to the same restored native
visit as the gadget deck. Its single lookup witness supplies the original
boot, the public publisher, the source writer and the ownership scanner. -/
theorem PreparationFrame.BootLookupAt.ownedReadback {u : Fin (R+1)}
    (h : F.BootLookupAt sa fixed S B q u)
    (p : PositiveFields sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap sa.cube.teams sa.dim w)
    (observedHeader : p.bits=observed L z.1.val fixed)
    (broadcast : (h.args u).dst=h.arena.broadcastBase)
    (size : h.arena.header=PositiveFields.width sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap
      sa.cube.teams sa.dim w)
    (teams : sa.cube.teams=R+1) (teamFit : R+1<2^w) (hw : 0<w)
    {queries guesses gates : ℕ} (endFit : sa.endAddress w queries guesses gates<2^w)
    {entries indices : ℕ} (copies : entries*w≤h.arena.copied) (index : indices≤h.arena.count) :
    ReaderKept h.arena entries indices h.boot.memory (h.boot.pins h.sub).val.2.2 (visited u).owned.val.2.2 ∧
      HeaderSeed sa p (pub full.1 u)
        (rawAddress h.arena sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap)
        u.val (visited u).owned.val.2.2 := by
  let P := h.publication
  have seed := h.boot.taskHeader sa h.arena p h.packet h.old P.directory h.dest sa.cube.cables sa.cube.cells
    h.fresh h.reserve h.gates h.outputs h.fieldWidth h.offset h.stride h.literal
    (by simpa only [observedHeader] using h.loaded) broadcast size teams h.secondary endFit teamFit le_rfl hw
  have source := P.projection.sourceBanks G L sa.cube P.directory P.privatePlacement P.livePlacement P.owner decl
    P.group P.frame header pin P.guess P.dst P.ib P.hb P.sb pub mac reg mem P.epoch P.published P.endReg P.out
    P.events P.history F z.1 u h.arena sa rfl p h.hardware h.args h.boot h.sub h.memAt copies index h.row h.col
    h.head size seed h.geometry h.sourceRoom h.outputRoom h.placement h.publishedAt h.emitted h.secondary
  have observed := F.replay_observed_owned sa fixed S B q h.template h.slots h.delivery h.writer h.rows h.handoff h.groupMap
  exact F.sourceEquiv_owned_banks sa fixed S B agree q reports h.template h.slots h.delivery h.writer h.rows
    h.handoff ⟨_,observed⟩ h.arena p u _ _ _ source.1 source.2.1 source.2.2 h.head h.secondary copies index size

/-- The subtotal header for a semantic finish needs no capacity premise on
the independent reader destination. -/
theorem PreparationFrame.BootLookupAt.ownedHeader {u : Fin (R+1)}
    (h : F.BootLookupAt sa fixed S B q u)
    (p : PositiveFields sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap sa.cube.teams sa.dim w)
    (observedHeader : p.bits=observed L z.1.val fixed)
    (broadcast : (h.args u).dst=h.arena.broadcastBase)
    (size : h.arena.header=PositiveFields.width sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap
      sa.cube.teams sa.dim w)
    (teams : sa.cube.teams=R+1) (teamFit : R+1<2^w) (hw : 0<w)
    {queries guesses gates : ℕ} (endFit : sa.endAddress w queries guesses gates<2^w) :
    HeaderSeed sa p (pub full.1 u) (rawAddress h.arena sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap)
      u.val (visited u).owned.val.2.2 :=
  (h.ownedReadback sa fixed S F B agree q reports p observedHeader broadcast size teams teamFit hw endFit
    (entries:=0) (indices:=0) (by simp) (Nat.zero_le _)).2

end TeamContraction

end BorderVNP
end Computability
end OAI
end
