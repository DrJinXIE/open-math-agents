-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0146
import OAI.Computability.BorderVNP.DiagonalSignedReportEntry
import OAI.Fused.W0142
import OAI.Fused.W0124
import OAI.Fused.W0149
import OAI.Fused.W0150
import OAI.Fused.W0148
import OAI.Fused.W0147
import OAI.Fused.W0138
import OAI.Fused.W0104b
import OAI.Fused.W0127b
import OAI.Fused.W0095
import OAI.Fused.W0117

-- SOURCE OAI.Computability.BorderVNP.DiagonalActualSourceCellAllocation
section
/-! # Allocation of the original signed report rows in the installed cell banks -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace RoutingISA.SignedTaskArena

open Packing BundleDirectory DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory
open private sourceLocalOrder from OAI.Fused.W0146

variable (t : Layout) {frame control bundles : ℕ}
    (home : Fin bundles → Fin t.cube.cells) (source : Fin bundles → ReportBundle)
    (team : Fin t.cube.cells → Fin t.cube.teams) (who : ℕ → ℕ)
    (assigned : ∀ c : Fin t.cube.cells, who c.val=(team c).val) (supply privateWidth : ℕ → ℕ)
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
local notation "chart" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "bank" => fun c => t.cube.cellBank+c*t.cube.cellStride

include assigned in
/-- The stable original-bundle grouping fits the physical report allocation on
each selected team, including a team with an empty ownership fiber. -/
theorem Layout.sourceCellsAllocation (u : Fin t.cube.teams) (axis : Fin (t.cube.n+1))
    (frameBefore : frame+96 ≤ t.cube.cellBank) (cells : t.cube.cells ≤ t.p.report.cells)
    (bundlesFit : bundles ≤ t.p.report.bundles)
    (receive : ∀ c : Fin t.cube.cells, supply c.val+
      (t.p.report.gadgets*t.p.report.countWidth+weightedCopies ((sourceRows home c.val).map source)) ≤ t.cube.cellStride)
    (supp : ∀ c : Fin t.cube.cells, supplementWords ((sourceRows home c.val).map source) ≤ t.p.report.supplementStride)
    (marks : ∀ j, (source j).positions.length ≤ t.p.report.marked)
    (expanded : (∑ j, (source j).useCount) ≤ t.p.report.uses) :
    ReportAllocation t.before t.after (t.cube.cellWriter frame control axis) chart
      (sourceCells chart home source u.val who bank supply privateWidth digits) t.after.reportCursor := by
  let cs := sourceCells chart home source u.val who bank supply privateWidth digits
  let charts := fun _ : Fin t.cube.teams => chart
  let ordinal := sourceLocalOrder charts home source team who assigned bank supply privateWidth (fun _ => digits) u
  let rc := receivedSourceRows charts home source team who assigned bank supply privateWidth (fun _ => digits)
  have number (i : Fin cs.length) : cs[i].number=(ordinal i).val.val := rc.number u i
  have grouped (i : Fin cs.length) : cs[i].bundles=(sourceRows home (ordinal i).val.val).map source := by
    rw [←number i]
    have member : cs[i] ∈ cs := List.getElem_mem i.isLt
    obtain ⟨c,_,eq⟩ := List.mem_map.mp member
    exact (congrArg (fun row : ReportCell chart => row.bundles=(sourceRows home row.number).map source) eq).mp rfl
  have after : t.before.limit ≤ t.after.start := by
    change t.before.limit ≤ t.before.limit+3*t.cube.cells+7*t.cube.cells+
      t.p.scratchStride*t.cube.cells+t.p.burstStride*t.cube.cells
    omega
  have past : t.cube.stop ≤ t.before.start := by
    apply LE.le.trans _ t.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  apply ReportAllocation.of_sourceRows_le t.before t.after (t.cube.cellWriter frame control axis)
    frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop cs home team u ordinal source
    number grouped le_rfl cells rfl frameBefore past after _ supp bundlesFit marks expanded
  intro c hc
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
  exact ⟨rfl,receive ⟨j,List.mem_range.mp (List.mem_filter.mp hj).1⟩⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedReceivedBounds
section
/-! # The true fixed signed compiler at each physically received report row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter Boundary GridHosts
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n g d copies T w : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) =>
      copies*inputBlockWidth r n (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S G d order pos copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    {nc : ℕ} (ids : Fin (tileCount (Fintype.card (Cube D)) d) ↪ Fin nc)
    (number : e.Entry → ℕ)
    (real : Wiring R r t pins link inner n Edge)
    (count : (fan S)^T*copies = R+1)
    (hp : (fieldSewParams real (Fintype.card (Cube D)) d).Valid)
local notation "axes" => Fintype.card (Cube D)
local notation "adm" => Good (S := S) (start := d+1) (P := Fin (tileCount axes d))
  (bits := fun _ => copies*inputBlockWidth r n axes d) (shape := boundary S (d+1)) (w := w) budget
local notation "leaf" => (Subtype.mk (seedState S G d order pos copies table words) good : Admissible adm 0)
local notation "src" => wiredSeedStatePrograms S W pos tag sites edges ports copies table words
local notation "dir" => C.privateSiteRows ids seeds
local notation "lastPorts" => Flat.portRows T (privatePorts S ids T)

variable (placed : (seedState S G d order pos copies table words).pack.layout =
      (wiredGrid real (Fintype.card (Cube D)) d order pos).groupedRepeat
        (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r n (Fintype.card (Cube D)) d) order copies)

open InheritedBank

open BottomReports DiagonalTallyCellReports CellSparse BorderVNP.Cube.Physical.NativeAssignments

set_option maxHeartbeats 3200000 in
/-- On a genuine selected public history the complete private compiler supplies
all the local load, scalar, table, guard and range obligations of each physical
report. The inputs identify just its actual packet layout and original bundle
inventory. None depend on the report bits or on an acceptance assumption. -/
theorem signedSewn_receivedBounds (hm : 0 < m) (dB : ℕ)
    (q : (packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).Index)
    {cells teams : ℕ} (code : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
    (short : inputBlockWidth r n axes d ≤ link) {M ext width gadgets limit : ℕ}
    (gp : 0 < gadgets) (fits : ∀ z, number z ≤ gadgets-1) {J : Type} [Fintype J]
    {lay : Fin teams → ReportLayout} (Rcv : ReceivedRows lay cells)
    (bundle : J → Bundle) (origins : Fin cells → List J) :
    let degree := Fintype.card (Direction axes)
    let K₀ := seedBoxCapacity n r axes d degree
    let mass := baseMass degree K₀ (seedChannelWidth n r axes d) copies dB
    let length := S.publicProgramFactor^T*mass
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    let Z := signedMarkedLimit copies K₀ coeff length
    let st := ((packHistory leaf C.machine.epoch T).term q).val
    let cell := fun v => code (reduceMove (depth S (d+1) T) (st.route.origin v))
    let N := enrichedSewnLayout real axes d order pos count C.machine leaf placed q
    let pr := enrichedSewnPrograms real axes d order pos count C.machine leaf placed lastPorts hp q
      (C.machine.terminalPrivatePrograms dir number leaf src q)
    SignedReceivedScale M ext width gadgets length (max (tableLimit e) (max 8 K₀)) Z limit →
    ∀ {slots : ℕ} (site : N.Site ↪ Fin slots) (owner : Fin slots → ℕ) (host : J ↪ N.Site),
    (∀ v, owner (site v)=(cell v).val) →
    (∀ t, (lay t).gadgets=gadgets ∧ (lay t).countWidth=width) →
    RetainedBirths N (fun v => (cell v).val) (fun v => (pr v).program) site host bundle →
    (∀ c,(origins c).Nodup) → (∀ c j,j ∈ origins c → (cell (host j)).val=c.val) →
    (∀ c j, j ∈ origins c → 0<(bundle j).header.copies ∧ 0<(bundle j).header.stride) →
    (∀ u i,(((Rcv.cells u).get i).bundles.map ReportBundle.useCount).sum=
      (((origins (Rcv.order ⟨u,i⟩)).map bundle).map Bundle.useBits).sum) →
      ReceivedBounds Rcv N cell site owner pr host bundle origins M ext Z (gadgets-1) (tableLimit e) (16*(e.count+1)) limit := by
  intro degree K₀ mass length coeff Z st cell N pr scale slots site owner host owned layout retained unique belongs copiesPos uses
  have numeric := signedSewn_sourceNumbers W pos tag sites edges ports table C words good seeds ids number real count hp placed
    hm dB q code short
  have structural := signedSewn_wellFormed W pos tag sites edges ports table C words good seeds ids number real count hp placed q
  have compiler := signedSewn_compilerFields W pos tag sites edges ports table C words good seeds ids number real count hp placed
    (gadgets-1) fits q
  have charge (c : Fin cells) (ex : Bool) :
      localRecords N ex pr.fullFields.prior pr.fullFields.payload (fun v => (cell v).val=c.val) ≤ M := by
    simpa only [Fin.val_inj] using (numeric.1 c ex).trans scale.program
  refine ⟨owned,fun v => (pr v).size,fun v => (structural v).2.1,
    fun v => (pr v).retention.locality (structural v).1,fun v => (structural v).2.2.1,fun v => (structural v).2.2.2,
    fun c => charge c false,fun c => charge c true,fun t => (layout t).1 ▸ scale.gadgetsFit,
    fun t => (layout t).2 ▸ scale.wordFit.trans (Nat.le_succ _),fun t => (layout t).2 ▸ scale.digits,
    fun t => (layout t).2 ▸ scale.digitFit,?_,numeric.2,fun v => (compiler v).1.2.1,
    fun v => (compiler v).1.2.2,?_,?_,retained,unique,belongs,copiesPos,uses⟩
  · intro t; rw [(layout t).1,(layout t).2]; exact scale.space
  · intro v fs hf f h
    obtain ⟨low,high⟩ := (compiler v).2 fs hf f h
    exact ⟨low.mono scale.relative,high⟩
  · intro t i v _ fs hf f h
    rw [(layout t).1]
    exact ((compiler v).2 fs hf f h).2.range gp

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedSourceCall
section
/-! # Issue the actual sparse dispatch from its returned logical inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine RoutingISA.SparseExterior DiagonalTallyCellReports
open scoped Classical

variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (reports : NativeReports (R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw))

local notation3 "key" => (fun v => (cell v).val)
local notation3 "progs" => (fun v => (state v).program)
local notation3 "atRow" => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 "allRows" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 (prettyPrint := false) "num" => (fun (u : Fin T) (i : Fin (R.cells u).length) => R.order ⟨u,i⟩)
local notation3 (prettyPrint := false) "supply" => pathSupply N cell edgeID portID owners slot ports q
local notation3 (prettyPrint := false) "reportAt" => (fun (u : Fin T) (i : Fin (R.cells u).length) =>
  (reports u).val.get (Fin.cast (((assignedRows_length (reports u)).trans (List.length_ofFn (f := atRow u))).symm) i))

variable {dim box lanes selectors symbols w order : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    (S : Fin T → PositiveTeam id SparseExterior.driver order w) (p : ∀ u,(S u).Prefix)

/-- Package the complete native input before the core is guessed. The private
sidecar directory is the one emitted from the retained originals. -/
noncomputable def sourceCall (u : Fin T) (i : Fin (R.cells u).length) : CellInput :=
  let c := num u i
  let start := FinalCell.countBase N key progs c.val+(layout u).gadgets*(layout u).countWidth
  FinalCell.withWiring (FinalCell.cellInput N key siteID edgeID portID owner progs c.val (layout u).gadgets
    (layout u).countWidth (List.ofFn (supply c)++(reportAt u i).bits)) (supplements start (bottom c))

/-- A genuine sparse publication with the physical field restored and the actual
selected immutable bindings produces the exact logical cell of this report. -/
theorem sourceCall_of_seen {Origin : Type} (u : Fin T) (i : Fin (R.cells u).length) (placed : CellPacket.Placed Origin)
    (extra : List CellSparse.Record) (field : SparseExterior.Field)
    (restored : field.values=List.ofFn (supply (num u i))++(reportAt u i).bits) :
    let c := num u i
    SparseExterior.logicalCell placed extra field=
      FinalCell.withWiring (FinalCell.cellInput N key siteID edgeID portID owner progs c.val (layout u).gadgets
        (layout u).countWidth field.values) (supplements
          (FinalCell.countBase N key progs c.val+(layout u).gadgets*(layout u).countWidth) (bottom c)) →
    SparseExterior.logicalCell placed extra field=
      sourceCall R N cell siteID edgeID portID state owners slot ports owner bottom q raw reports u i := by
  intro c actual
  rw [restored] at actual
  exact actual

/-- The native schedule has issued every field on the returned report. The
single supported prefix and its observed dispatcher are used before any
successful bank or selected report is assumed. -/
noncomputable def NativeCallInputs.ofSourceCall
    (published : ∀ u (i : Fin (R.cells u).length), ((S u).generated (p u)).cell (num u i).val=
      sourceCall R N cell siteID edgeID portID state owners slot ports owner bottom q raw reports u i) :
    NativeCallInputs R N cell siteID edgeID portID state owners slot ports owner bottom q raw reports S p := by
  refine ⟨fun u => ((S u).generated (p u)).cell,fun _ => rfl,?_⟩
  intro u i
  rw [published u i]
  let c := num u i
  let a := atRow u i
  let ext := List.ofFn (supply c)++(reportAt u i).bits
  have initial : a.initial=(FinalCell.cellInput N key siteID edgeID portID owner progs c.val (layout u).gadgets
      (layout u).countWidth ext).directory := by
    rw [R.assignedAt_directory]
    simp only [ReceivedRows.countReports,c,Equiv.symm_apply_apply,FinalCell.cellInput]
  have cursor : a.privateWires+a.boundary.length=FinalCell.countBase N key progs c.val := by
    change FinalCell.privateBits N key progs c.val+(List.ofFn _).length=_
    rw [List.length_ofFn]
    rfl
  have extEq := R.assignedAt_boundary N cell siteID edgeID portID state owners slot ports owner bottom q raw u i
  change CellInput.mk (appendRows _ (supplements _ (bottom c))) _ ext=
    CellInput.mk (appendRows a.initial (supplements (a.privateWires+a.boundary.length+
      (layout u).gadgets*(layout u).countWidth) a.bundles)) _ (a.boundary++(reportAt u i).bits)
  rw [initial,cursor,extEq]
  rfl

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportSourceChart
section
/-! # The actual signed source words before the argument writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing PackedHistoryCircuit
open BorderVNP.Cube Cube.Physical Cube.Scatter Cube.TeamRows Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator Evaluator SignedPrep Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Packing.Directory CellAddressPhysical Cube.MeanChoice Cube.LabelIndex Cube.NativeIntervals Cube.HostScatter
open TeamContraction.JointHeader CubeHeaderInstall LocalRow Physical.NativeAssignments
open Diagonal.ExternalSew Diagonal.ExternalSew.Fragments Cube.HostAddress DiagonalTallyCellReports DiagonalTallyAllocation
open CellMacro.Generator CompactMachine
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

variable {R r t pins₀ link inner n w V wordSize entries desc D sz ne np d k b : ℕ}
    {Edge : Type} {G : Wiring R r t pins₀ link inner n Edge}
    {pin : Fin pins₀ → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}
    {owner : ℕ → Fin (R+1)} (task : SignedTaskArena.Layout)
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {σ : Type} [Fintype σ]
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (G.program.length+t) link V wordSize entries desc
local notation3 (prettyPrint := false) "pinRows" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
variable    (N : Network D (FreeBlock R V) (fun _ => wordSize)) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sz) (edgeID : N.Edge ↪ Fin ne) (portID : FreeBlock R V ↪ Fin np)
    (F : Fields sz ne np task.cube.cells d k b σ) (x : Fin (R+1) → σ → Bool)
    (original : Fin entries ↪ N.Site)
    (bounds : (freeDirectory R r (G.program.length+t) link V wordSize entries desc).DestinationBounds)
    (base geo gap : ℕ) (profile mid : Fin (R+1) → Memory w)
    {decl : LengthDeclaration task.cube.n task.cube.header.d} {group : Fin task.cube.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ} {count : ℕ}
    (alphabet : 0<task.cube.header.d)
    (owned : TeamRows.Returns (Fin (R+1)) task.cube w)
    (scan : ∀ u, ReportsThrough (owned.pub u) (owned.macros u) (owned.finalRegs u) (owned.output u))
local notation3 (prettyPrint := false) "live" => (Function.Embedding.refl (FreeBlock R V))
local notation3 (prettyPrint := false) "privateRows" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "liveRows" => NativeDemands.livePair N cell edgeID portID dir original live gap
variable {f : ReturnedDelivery G pin ext L (freeDirectory R r (G.program.length+t) link V wordSize entries desc)
  (NativeDemands.privatePair N cell edgeID portID (freeDirectory R r (G.program.length+t) link V wordSize entries desc)
    original (Function.Embedding.refl (FreeBlock R V)) gap)
  (NativeDemands.livePair N cell edgeID portID (freeDirectory R r (G.program.length+t) link V wordSize entries desc)
    original (Function.Embedding.refl (FreeBlock R V)) gap)
  owner task.cube.cellBank task.cube.cellStride H (fun u => G.pinLayout u (ib u) (hb u) (sb u))}
local notation3 (prettyPrint := false) "head(" u ")" => ((H u).pub 0).val
local notation3 (prettyPrint := false) "pr(" u ")" => privateLayout (head(u)) geo task.cube.cables task.cube.cells (dir).entries (dir).description gap
local notation3 (prettyPrint := false) "tabs" => bases geo task.cube.cables task.cube.cells (dir).entries
local notation3 (prettyPrint := false) "p₀(" u ")" => ISA.placement (readings (mid u)) (pr(u)).raw
local notation3 (prettyPrint := false) "l₀(" u ")" => ISA.placement (readings (mid u)) (tabs).livePairs
local notation3 (prettyPrint := false) "published(" u ")" => ISA.publish (mid u) (head(u)) base ((dir).directory (p₀(u)) (l₀(u)))
local notation3 (prettyPrint := false) "canonical(" u ")" => ISA.publish (mid u) (head(u)) base ((dir).directory privateRows liveRows)
local notation3 (prettyPrint := false) "dataRows" => NativeDemands.rows N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds
local notation3 (prettyPrint := false) "amount" => fun i : Fin (dataRows).length => dataRows[i.val].width
local notation3 (prettyPrint := false) "labels" => meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d alphabet
local notation3 (prettyPrint := false) "ownerMap" => greedyOwner (blocks:=task.cube.header.blocks) (K:=task.cube.K) (h:=task.cube.h) R task.cube.b task.cube.s labels recv amount

local notation3 (prettyPrint := false) "edgeOrder" => NativeDemands.cableOrder N cell edgeID

open private mean_host_capacity from OAI.Fused.W0148

include G owned task N cell aux siteID edgeID portID F x original bounds base geo gap profile mid alphabet in
/-- The original chart's chosen owner and slot recover physical host words
without requiring a local report from any team. -/
theorem SharedWriters.matching_host_in_chart
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count owned)
    (issuedOwner : (BorderVNP.Cube.Packet task.cube.n task.cube.header.d task.cube.header.blocks →
      BorderVNP.Cube.Selector task.cube.n task.cube.K task.cube.h) → Fin task.cube.header.d → Fin (R+1))
    (matchQ : Matching task.cube issuedOwner decl (f.receivedRows g group))
    (observed : ObservedOwned task.cube decl group owned issuedOwner (f.receivedRows g group) matchQ.val)
    (net : ∀ u, Represents N cell aux siteID edgeID portID F (x u)) (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (wordFit : b≤w) (positive : 0<task.cube.cells)
    (img : ∀ u, Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) (x u) geo (readings (profile u)))
    (place : ∀ u,(pr(u)).Image (readings (profile u)) (dir).entries (readings (mid u)))
    (fit : ∀ u,(pr(u)).Fits w (readings (profile u)))
    (hdr : ∀ u,Header (head(u)) geo task.cube.cables task.cube.cells (dir).entries (readings (profile u)))
    (reserve : base+7*(dir).candidates≤geo) (endGeo : geo+5*task.cube.cables≤task.cube.header.header)
    (geoFit : geo<2^w) (teams : (dir).teams≤2^w) (procs : (dir).processors≤2^w) (fields : (dir).fields≤2^w)
    (literal : (dir).literal<2^w) (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w)
    (capacity : ∀ c,suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then (dir).description else 0)≤task.cube.cellStride)
    {I : Type} [Fintype I] {sc : I → Fin task.cube.cells} {sid : I ↪ ℕ} {sw : I → ℕ}
    (B : Fin (R+1) → BroadcastFrame) (processor : ∀ u,Pins.ProcessorFields ((pinRows) u))
    {guess : Fin (R+1) → ℕ → Bool} (source : ∀ u,ProfileRouteInputs (processor u) (B u) (H u).pub (guess u) (canonical(u)))
    (team : ∀ u,(B u).team=u.val)
    (write : ∀ u,SlottedWriter task.cube dir privateRows liveRows ((pinRows) u) (H u).pub (mid u) base sc sid sw)
    {old : Fin (R+1) → Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {Gbits : Fin (R+1) → List Bool} {claims : Fin (R+1) → List (List Bool)} {pad : Fin (R+1) → ℕ}
    {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    (room : ∀ u,PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=privateRows) (lp:=liveRows) (pub:=(H u).pub)
      (slotted:=mid u) (base:=base) (B u) (old u) fresh gates outputs width off ell controls
      (Gbits u) (claims u) (pad u) raw R X)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1),
      fun row j => readCode (task.cube.header.cap+1) (raw.2 row j))=decl)
    (history : ∀ u, ∃ (regs lastReg : Bank w) (events : List (TeamRAM.Event w)) (last : Memory w)
      (W : WriterHistory task.cube.n (Cube.Tally.selectorWidth task.cube.n task.cube.K task.cube.h)
        (H u).pub (H u).macros regs (canonical(u)) events lastReg last),
      DemandInput task.cube dir privateRows liveRows owner (H u).pub W.dataInput ∧
      src u=readings W.sharedInput)
    {volume : ℝ} {mass : ℕ}
    (budget : PackedLabelBudget N cell recv amount volume mass (task.cube.header.d^(task.cube.n+1)))
    (lane : 0<task.cube.h*task.cube.b)
    (blocks : task.cube.header.blocks=blocksFor volume (task.cube.h*task.cube.b) (task.cube.header.d^(task.cube.n+1)))
    (hg : 0<wordSize) (roomFree : r*(2*(G.program.length+t)+R*link)≤V*wordSize)
    (input : Fin pins₀ → Bool) (subst : ∀ u,Pins.SubstitutionAt ((pinRows) u) (Pins.extendGuess input) (H u).initial)
    {reports : Fin (R+1) → ReportLayout} (roster : ReceivedRows reports task.cube.cells)
    (sections : Fin (R+1) → OpenSuffix.Inputs)
    {beforeTasks : Fin (R+1) → BeforeTasks}
    (served : (∀ u (i : Fin (roster.cells u).length),
      readings (owned.output u) (task.cube.hostDirectory+2*(roster.order ⟨u,i⟩).val)=u.val) ∨
      ∀ u (i : Fin (roster.cells u).length), issuedOwner matchQ.val.1
        (labels (roster.order ⟨u,i⟩) (chosen task.cube.b task.cube.s matchQ.val.1))=u)
    (opened : ∀ u, OpenSuffix.Placement (sections u) task.cube (beforeTasks u) (owned.pub u 0).val
      (readings (owned.output u)))
    (cableCount : ne=task.cube.cables)
    (issuedSlot : LiveBit N cell ↪ Slot task.cube.n task.cube.header.d task.cube.header.blocks (task.cube.h*task.cube.b))
    (ownerEq : issuedOwner=ownerMap)
    (slotEq : ∀ bound : ∀ j,load (cablePair edgeOrder (crossSrc N cell) (crossDst N cell) labels)
        (crossWidth N cell ∘ (edgeOrder).symm) j≤task.cube.header.blocks*(task.cube.h*task.cube.b),
      packedSlotEmbedding N cell edgeOrder labels task.cube.header.blocks (task.cube.h*task.cube.b) bound=issuedSlot) :
    SourceWords N cell edgeID portID hg roomFree liveRows task.cube.cellBank task.cube.cellStride (freeBits G input)
      (routedEnds N cell issuedOwner issuedSlot matchQ.val)
      (fun c => OpenSuffix.hostImage (owned.pub (roster.order.symm c).1 0).val
        (readings (owned.output (roster.order.symm c).1))) := by
  subst ne
  subst issuedOwner
  have result := writer.matching_source_at_hosts task N cell aux siteID edgeID portID F x original bounds base geo gap
    profile mid alphabet owned symbols handoff matchQ observed net ids fieldRoom hk wordFit positive img place fit
    hdr reserve endGeo geoFit teams procs fields literal cells stride capacity B processor source team write room decoded
    history budget lane blocks hg roomFree input subst roster sections served opened
  simpa only [slotEq] using result

include G owned scan task N cell aux siteID edgeID portID F x original bounds base geo gap profile mid alphabet in
/-- The actual owned output and its control and report successors suffice to read both
routed endpoints and the original free inputs, before any sparse argument is fitted. -/
theorem SharedWriters.matching_source_through_chart
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count owned)
    (issuedOwner : (BorderVNP.Cube.Packet task.cube.n task.cube.header.d task.cube.header.blocks →
      BorderVNP.Cube.Selector task.cube.n task.cube.K task.cube.h) → Fin task.cube.header.d → Fin (R+1))
    (matchQ : Matching task.cube issuedOwner decl (f.receivedRows g group))
    (observed : ObservedOwned task.cube decl group owned issuedOwner (f.receivedRows g group) matchQ.val)
    (net : ∀ u, Represents N cell aux siteID edgeID portID F (x u)) (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (wordFit : b≤w) (positive : 0<task.cube.cells)
    (img : ∀ u, Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) (x u) geo (readings (profile u)))
    (place : ∀ u,(pr(u)).Image (readings (profile u)) (dir).entries (readings (mid u)))
    (fit : ∀ u,(pr(u)).Fits w (readings (profile u)))
    (hdr : ∀ u,Header (head(u)) geo task.cube.cables task.cube.cells (dir).entries (readings (profile u)))
    (reserve : base+7*(dir).candidates≤geo) (endGeo : geo+5*task.cube.cables≤task.cube.header.header)
    (geoFit : geo<2^w) (teams : (dir).teams≤2^w) (procs : (dir).processors≤2^w) (fields : (dir).fields≤2^w)
    (literal : (dir).literal<2^w) (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w)
    (capacity : ∀ c,suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then (dir).description else 0)≤task.cube.cellStride)
    {I : Type} [Fintype I] {sc : I → Fin task.cube.cells} {sid : I ↪ ℕ} {sw : I → ℕ}
    (B : Fin (R+1) → BroadcastFrame) (processor : ∀ u,Pins.ProcessorFields ((pinRows) u))
    {guess : Fin (R+1) → ℕ → Bool} (source : ∀ u,ProfileRouteInputs (processor u) (B u) (H u).pub (guess u) (canonical(u)))
    (team : ∀ u,(B u).team=u.val)
    (write : ∀ u,SlottedWriter task.cube dir privateRows liveRows ((pinRows) u) (H u).pub (mid u) base sc sid sw)
    {old : Fin (R+1) → Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {Gbits : Fin (R+1) → List Bool} {claims : Fin (R+1) → List (List Bool)} {pad : Fin (R+1) → ℕ}
    {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    (room : ∀ u,PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=privateRows) (lp:=liveRows) (pub:=(H u).pub)
      (slotted:=mid u) (base:=base) (B u) (old u) fresh gates outputs width off ell controls
      (Gbits u) (claims u) (pad u) raw R X)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1),
      fun row j => readCode (task.cube.header.cap+1) (raw.2 row j))=decl)
    (history : ∀ u, ∃ (regs lastReg : Bank w) (events : List (TeamRAM.Event w)) (last : Memory w)
      (W : WriterHistory task.cube.n (Cube.Tally.selectorWidth task.cube.n task.cube.K task.cube.h)
        (H u).pub (H u).macros regs (canonical(u)) events lastReg last),
      DemandInput task.cube dir privateRows liveRows owner (H u).pub W.dataInput ∧
      src u=readings W.sharedInput)
    {volume : ℝ} {mass : ℕ}
    (budget : PackedLabelBudget N cell recv amount volume mass (task.cube.header.d^(task.cube.n+1)))
    (lane : 0<task.cube.h*task.cube.b)
    (blocks : task.cube.header.blocks=blocksFor volume (task.cube.h*task.cube.b) (task.cube.header.d^(task.cube.n+1)))
    (hg : 0<wordSize) (roomFree : r*(2*(G.program.length+t)+R*link)≤V*wordSize)
    (input : Fin pins₀ → Bool) (subst : ∀ u,Pins.SubstitutionAt ((pinRows) u) (Pins.extendGuess input) (H u).initial)
    {reports : Fin (R+1) → ReportLayout} (roster : ReceivedRows reports task.cube.cells)
    (sections : Fin (R+1) → OpenSuffix.Inputs)
    {post : Fin (R+1) → AfterTasks} {beforeTasks : Fin (R+1) → BeforeTasks}
    {banks : Fin (R+1) → CellBanks.Layout} {cursor : Fin (R+1) → ReportCursor} {description : Fin (R+1) → ℕ}
    (served : (∀ u (i : Fin (roster.cells u).length),
      readings (owned.output u) (task.cube.hostDirectory+2*(roster.order ⟨u,i⟩).val)=u.val) ∨
      ∀ u (i : Fin (roster.cells u).length), issuedOwner matchQ.val.1
        (labels (roster.order ⟨u,i⟩) (chosen task.cube.b task.cube.s matchQ.val.1))=u)
    (ready : ∀ u, OpenSuffix.Ready (sections u) (owned.pub u 0).val (readings (owned.output u)) w)
    (opened : ∀ u, OpenSuffix.Placement (sections u) task.cube (beforeTasks u) (owned.pub u 0).val
      (readings (owned.output u)))
    (alloc : ∀ u,ReportAllocation (beforeTasks u) (post u) (banks u) (reports u) (roster.cells u) (cursor u))
    (seed : ∀ u,PreparedReportInput (owned.pub u) (scan u).controls.val.2.2 (roster.cells u) (cursor u) (description u))
    (origins : ∀ u,(banks u).bankStart=task.cube.cellBank) (strides : ∀ u,(banks u).stride=task.cube.cellStride)
    (widths : ∀ u (i : Fin (roster.cells u).length),((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩))
    (cableCount : ne=task.cube.cables)
    (issuedSlot : LiveBit N cell ↪ Slot task.cube.n task.cube.header.d task.cube.header.blocks (task.cube.h*task.cube.b))
    (ownerEq : issuedOwner=ownerMap)
    (slotEq : packedSlotEmbedding N cell edgeOrder labels task.cube.header.blocks (task.cube.h*task.cube.b)
      (mean_host_capacity task.cube N cell edgeOrder recv amount alphabet budget lane blocks)=issuedSlot) :
    SourceWords N cell edgeID portID hg roomFree liveRows task.cube.cellBank task.cube.cellStride (freeBits G input)
      (routedEnds N cell issuedOwner issuedSlot matchQ.val)
      (fun c => readings (scan (roster.order.symm c).1).reports.val.2.2) := by
  subst ne
  subst issuedOwner
  subst issuedSlot
  exact writer.matching_source_through_reports task N cell aux siteID edgeID portID F x original bounds base geo gap
    profile mid alphabet owned scan symbols handoff matchQ observed net ids fieldRoom hk wordFit positive img place fit
    hdr reserve endGeo geoFit teams procs fields literal cells stride capacity B processor source team write room decoded
    history budget lane blocks hg roomFree input subst roster sections served ready opened alloc seed origins strides widths

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenOwnedReportData
section
/-! # Private reports on one genuine returned owned tuple -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open CubeHeaderInstall CubeArena TeamContraction TeamContraction.JointHeader LocalRow Transmission
open VPVNP.BurstRAM
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R : ℕ} {P A : Type} [Fintype A] {bits : P → ℕ} (N : Network D P bits)
    (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pub : Arg → Word w} {base : ℕ}
    {slotted : Memory w} (f : BroadcastFrame) (old : Fin 81 → Word w)
    (fresh gates outputs width off ell : ℕ) {origin : ℕ} (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
local notation3 (prettyPrint := false) "mem" => Packing.Directory.ISA.publish slotted (pub 0).val base (D₀.directory pp lp)
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation3 (prettyPrint := false) "dir" => LabelIndex.layout frame (readings mem)
local notation "table" => bases origin t.cube.cables t.cube.cells D₀.entries
local notation "ctl" => controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)
variable (room : PinnedRawInput (ar := t.cube) (D := D₀) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
    f old fresh gates outputs width off ell
      (controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)) G claims pad raw R X)
local notation3 (prettyPrint := false) "number" => finCongr room.cells.symm
local notation3 (prettyPrint := false) "labels" =>
  meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d
    ((Nat.succ_pos 1).trans_le room.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s labels recv size


variable {cb lb polyWord o ns np : ℕ} {σ : Type} [Fintype P] [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : σ → Bool}
    (original : Fin D₀.entries → N.Site) (live : Fin (D₀.teams*D₀.sites) → P)
    (team : Fin (R+1)) (host : Fin D₀.entries → Fin t.cube.cells)
    (header : Fin D₀.entries → BundleHeader) (body factors : Fin D₀.entries → List CellSparse.Factor)
    (src : Fin D₀.entries → ℕ → Bool) {bankBits gap : ℕ} {profile : Memory w}
local notation "aux" => (fun v => Site.size (state v))
local notation "key" => (fun v => Fin.val (cell v))
local notation "report" => reportLayout t.before t.after frame ctl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "bd" => t.bundleLayout frame ctl D₀.entries
local notation "rows" => t.controlRows team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
local notation3 (prettyPrint := false) "payload" b => fun j => physicalBundle (header j) (body j) (factors j) (b j)

local notation3 (prettyPrint := false) "reported" => fun j : Fin D₀.entries => physicalBundle (header j) (body j) (factors j) (src j)
local notation3 (prettyPrint := false) "bundlesAt" c => (Packing.BundleDirectory.sourceRows host c).map reported

set_option maxHeartbeats 1800000 in
/-- On the same owned memory that supplied the successful control scan, take
the actual frozen report directory and its physical sparse continuations.
The sampling program reads exactly the selected source rows in ordinal order. -/
theorem owned_local_report_source
    (edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount) (dataOrd : A ↪ Fin (dir).deliveryCount)
    (traffic : RowPlacement (networkRows N cell recv size) (fromTables dir (readings mem) room.labels.endpoints)
      number (edgeOrd.sumMap dataOrd))
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg mem)
    (q : NativeAssignments.Routed (b := t.cube.b) (s := t.cube.s) owns)
    (spells : ∀ h : t.cube.header.cap=declarationCap t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.s,
      h ▸ raw = broadcast t.cube.b t.cube.s q.1)
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
    (written : ℕ → ℕ) {ownedPub : Arg → Word w} {ownedMac : TeamOpcode.Macros w 8}
    {ownedReg : Bank w} {out : Memory w}
    (entry : NativeEntry t.cube frame ctl (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) R
      (powerHeaderImage t.cube f.dst (readings z.val.2.2)) (readings mem) written)
    (control : FrozenControlEntry t
      (t.openInputs team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
        D₀.entries bankBits host header) frame (ownedPub 0).val ctl (Bases.ends table) w
        (fun c => suppliedSize N cell c) written (readings out))
    (pointers : written (frame+44)=t.after.descriptors ∧ written (frame+81)=t.cube.stop ∧
      written (frame+95)=t.p.parameters)
    (space : t.OpenRoom frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites) D₀.entries (2^bankBits) w)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings profile))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c,(F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^polyWord)
    (privatePlace : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings profile) D₀.entries (readings slotted))
    (low : frame+112 ≤ base) (reserve : base+7*D₀.candidates ≤ origin)
    (rest : Frame σ (Outputs o polyWord)) (wf : polyWord ≤ w)
    (words : ∀ i : Fin ((t.cube.cells+(D₀.entries+t.cube.cells))+o),
      profile (origin+t.cube.cables*3+Packing.RoutingOutputs.count t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)+i.val)=
        word w (ParseBatchSort.value fun j => (withPrivateViews F (siteID ∘ original) rest).eval x (.inl (i,j))))
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    let ret := OpenSuffix.hostImage frame (readings out)
    let cs := directoryCells bd rows report host reported (grouped bd host reported ret) digits
    SameReportCells cs
      ((routedSourceReports t.cube N cell owns slot labels (fun _ => report) host (payload (fun _ _ => false))
        (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)).cells q team) ∧
    ((∀ c : Fin t.cube.cells, suppliedSize N cell c+gap≤t.cube.cellStride) →
    (∀ c : Fin t.cube.cells, t.p.report.gadgets*t.p.report.countWidth+weightedCopies (bundlesAt c.val)≤gap) →
    (∀ c : Fin t.cube.cells, supplementWords (bundlesAt c.val)≤t.p.report.supplementStride) →
    (∀ j : Fin D₀.entries,(reported j).positions.length≤t.p.report.marked) →
    (∑ j,(reported j).useCount)≤t.p.report.uses →
    (∀ j,(∃ c∈cs,(host j).val=c.number) → (reported j).delivered report D₀.description ret ∧
      (reported j).SiteRoom report w D₀.description) →
    SiteIntervals cs D₀.description t.cube.cellStride →
    (∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w) →
    t.p.siteWidth≤w → t.p.siteWidth+t.p.bodyCap<2^w →
    ∀ {a b c : ℕ}, t.endAddress w a b c<2^w →
    (∀ (advance : Returns SignedPrep.controls ownedPub ownedMac ownedReg out)
      (reportRun : Returns prepareCellReports ownedPub ownedMac advance.val.2.1 advance.val.2.2),
      PreparedReportInput ownedPub advance.val.2.2 cs t.after.reportCursor D₀.description →
      ReportAllocation t.before t.after (t.cube.cellWriter frame ctl (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)))
        report cs t.after.reportCursor →
      Nonempty (ArgumentInput ownedPub ownedMac reportRun.val.2.1 reportRun.val.2.2)) →
    ∃ candidate : LocalReportData ownedPub ownedMac ownedReg out,
      SameReportCells candidate.cells
        ((routedSourceReports t.cube N cell owns slot labels (fun _ => report) host (payload (fun _ _ => false))
          (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)).cells q team)) := by
  intro ret cs
  have keep : CubeAllocation.HostRetention t.cube frame (readings mem) written (readings out) :=
    ⟨control.retained.primary,fun i hi sep₁ sep₂ => (control.retained.lower i hi sep₁ sep₂).trans (entry.low i hi),
      control.retained.tables⟩
  have normalize {a b : ℕ} (eqn : b=a) : (List.finRange a).map (finCongr eqn).symm=List.finRange b := by
    subst b
    simp
  have sourceRows := pinned_signed_report_source (o:=o) (x:=x) (bankBits:=bankBits) (gap:=gap) (profile:=profile) N t cell recv size f old fresh gates outputs width off ell mac reg G
    claims pad X raw room state siteID edgeID portID F original live team host header body factors src edgeOrd dataOrd traffic z
  have roster : (List.finRange (dir).cells).map (number).symm=List.finRange t.cube.cells := normalize room.cells.symm
  rw [roster] at sourceRows
  have cells := sourceRows q spells slot written (readings out) entry keep control.placement space image net codes fit
    privatePlace low reserve rest wf words digits
  refine ⟨cells,?_⟩
  intro allocation charges supplement marked expanded delivered intervals privateFits siteWidth fieldsWidth a b c limit args
  have receive (j : Fin t.cube.cells) :
      readings out ((Bases.ends table)+2*t.cube.cables+j.val)+
        (t.p.report.gadgets*t.p.report.countWidth+weightedCopies (bundlesAt j.val))≤t.cube.cellStride := by
    rw [control.receive]
    exact (Nat.add_le_add_left (charges j) _).trans (allocation j)
  have preparation := t.signedReportPreparation (mac:=ownedMac) (s:=ownedReg) host reported digits
    (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) D₀.description control.ready control.placement space control.frame
    control.controlWord (control.report_inputs pointers) control.controls control.frameEnd receive supplement marked expanded
    delivered intervals privateFits siteWidth fieldsWidth limit
  let data := t.signedLocalReportData host reported digits
    (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) D₀.description control.ready control.placement space control.frame
    control.controlWord (control.report_inputs pointers) control.controls control.frameEnd receive supplement marked expanded
    delivered intervals privateFits siteWidth fieldsWidth limit
    (fun ret reportRun => args ret reportRun (preparation.2 ret) preparation.1)
  exact ⟨data,cells⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedCandidateOwnedReports
section
/-! # Physical report ownership on the candidate's actual publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open CubeHeaderInstall CubeArena TeamContraction TeamContraction.JointHeader LocalRow Transmission
open VPVNP.BurstRAM
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {initialBase receivingBase : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {I : Type*} [Fintype I] {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
local notation3 (prettyPrint := false) "dec" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
variable (site : CandidateSite (X:=X) t.cube D₀ pp lp raw representative
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receivingBase pins fields f guess pub mac reg mem resides keyID sizes N cell recv size)
    {origin : ℕ}
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation "table" => bases origin t.cube.cables t.cube.cells D₀.entries
local notation "ctl" => controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)
local notation3 (prettyPrint := false) "labels" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le site.input.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s labels recv size
variable {cb lb polyWord o ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : σ → Bool}
    (original : Fin D₀.entries → N.Site) (live : Fin (D₀.teams*D₀.sites) → P)
    (team : Fin (R+1)) (host : Fin D₀.entries → Fin t.cube.cells)
    (header : Fin D₀.entries → BundleHeader) (body factors : Fin D₀.entries → List CellSparse.Factor)
    (src : Fin D₀.entries → ℕ → Bool) {bankBits gap : ℕ}
local notation "aux" => (fun v => Site.size (state v))
local notation "key" => (fun v => Fin.val (cell v))
local notation "report" => reportLayout t.before t.after frame ctl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "bd" => t.bundleLayout frame ctl D₀.entries
local notation "rows" => t.controlRows team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
local notation3 (prettyPrint := false) "payload" b => fun j => physicalBundle (header j) (body j) (factors j) (b j)

local notation3 (prettyPrint := false) "reported" => fun j : Fin D₀.entries => physicalBundle (header j) (body j) (factors j) (src j)
local notation3 (prettyPrint := false) "bundlesAt" c => (Packing.BundleDirectory.sourceRows host c).map reported

set_option maxHeartbeats 2200000 in
/-- The original signed geometry, the actual directory scan and the report
registers all belong to this particular candidate site. Its own writer
provides the schedule, label rows and the three report pointers. -/
theorem CandidateSite.owned_local_reports
    (old : Fin 81 → Word w) (pinned subtotal : ℕ)
    (previous : site.old=PackedHistoryCircuit.routingExtension (t.extension pinned f.team subtotal old)
      D₀ origin t.cube.cables t.cube.cells) (address : site.control=ctl)
    (descriptorFit : t.after.descriptors<2^w) (paramFit : t.p.parameters<2^w)
    (q : NativeAssignments.Routed (b := t.cube.b) (s := t.cube.s) owns)
    (spells : ∀ h : t.cube.header.cap=declarationCap t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.s,
      h ▸ raw = broadcast t.cube.b t.cube.s q.1)
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
    {ownedPub : Arg → Word w} {ownedMac : TeamOpcode.Macros w 8} {ownedReg : Bank w} {out : Memory w}
    (control : FrozenControlEntry t
      (t.openInputs team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
        D₀.entries bankBits host header) frame (ownedPub 0).val ctl (Bases.ends table) w
        (fun c => suppliedSize N cell c) (readings site.receipt.history.dataInput) (readings out))
    (space : t.OpenRoom frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites) D₀.entries (2^bankBits) w)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings site.geometry))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c,(F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^polyWord)
    (privatePlace : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings site.geometry) D₀.entries (readings site.middle))
    (low : frame+112 ≤ receivingBase) (reserve : receivingBase+7*D₀.candidates ≤ origin)
    (rest : Frame σ (Outputs o polyWord)) (wf : polyWord ≤ w)
    (words : ∀ i : Fin ((t.cube.cells+(D₀.entries+t.cube.cells))+o),
      site.geometry (origin+t.cube.cables*3+Packing.RoutingOutputs.count t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)+i.val)=
        word w (ParseBatchSort.value fun j => (withPrivateViews F (siteID ∘ original) rest).eval x (.inl (i,j))))
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    let ret := OpenSuffix.hostImage frame (readings out)
    let cs := directoryCells bd rows report host reported (grouped bd host reported ret) digits
    SameReportCells cs
      ((routedSourceReports t.cube N cell owns slot labels (fun _ => report) host (payload (fun _ _ => false))
        (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)).cells q team) ∧
    ((∀ c : Fin t.cube.cells, suppliedSize N cell c+gap≤t.cube.cellStride) →
    (∀ c : Fin t.cube.cells, t.p.report.gadgets*t.p.report.countWidth+weightedCopies (bundlesAt c.val)≤gap) →
    (∀ c : Fin t.cube.cells, supplementWords (bundlesAt c.val)≤t.p.report.supplementStride) →
    (∀ j : Fin D₀.entries,(reported j).positions.length≤t.p.report.marked) →
    (∑ j,(reported j).useCount)≤t.p.report.uses →
    (∀ j,(∃ c∈cs,(host j).val=c.number) → (reported j).delivered report D₀.description ret ∧
      (reported j).SiteRoom report w D₀.description) →
    SiteIntervals cs D₀.description t.cube.cellStride →
    (∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w) →
    t.p.siteWidth≤w → t.p.siteWidth+t.p.bodyCap<2^w →
    ∀ {a b c : ℕ}, t.endAddress w a b c<2^w →
    (∀ (advance : Returns SignedPrep.controls ownedPub ownedMac ownedReg out)
      (reportRun : Returns prepareCellReports ownedPub ownedMac advance.val.2.1 advance.val.2.2),
      PreparedReportInput ownedPub advance.val.2.2 cs t.after.reportCursor D₀.description →
      ReportAllocation t.before t.after (t.cube.cellWriter frame ctl (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)))
        report cs t.after.reportCursor →
      Nonempty (ArgumentInput ownedPub ownedMac reportRun.val.2.1 reportRun.val.2.2)) →
    ∃ candidate : LocalReportData ownedPub ownedMac ownedReg out,
      SameReportCells candidate.cells
        ((routedSourceReports t.cube N cell owns slot labels (fun _ => report) host (payload (fun _ _ => false))
          (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)).cells q team)) := by
  let actual := Packing.Directory.ISA.publish site.middle (pub 0).val receivingBase (D₀.directory pp lp)
  have signed := site.input
  rw [previous] at signed
  have native := site.receipt.native_entry t site.placement f old origin t.cube.cables t.cube.cells pinned subtotal
    site.fresh site.gates site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad raw
    site.actual signed
  have operands := site.receipt.report_input_words t f old origin t.cube.cables t.cube.cells pinned subtotal site.fresh
    site.gates site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad raw site.actual signed
    descriptorFit paramFit
  have rawInput := site.input
  rw [address] at rawInput native
  have nativeAt : NativeEntry t.cube frame ctl dec.1 R
      (powerHeaderImage t.cube f.dst (readings site.receipt.labeling.val.2.2))
      (readings actual) (readings site.receipt.history.dataInput) :=
    Eq.mp (congrArg (fun m : Memory w => NativeEntry t.cube frame ctl dec.1 R
      (powerHeaderImage t.cube f.dst (readings site.receipt.labeling.val.2.2))
      (readings m) (readings site.receipt.history.dataInput)) site.actual) native
  let scan : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac site.published.val.2.1 actual :=
    ⟨site.receipt.labeling.val,Eq.mp (congrArg (fun m : Memory w =>
      Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) site.published.val.2.1 m
        site.receipt.labeling.val.1 site.receipt.labeling.val.2.1 site.receipt.labeling.val.2.2) site.actual)
          site.receipt.labeling.property⟩
  have actualRows := site.rows
  rw [site.actual] at actualRows
  obtain ⟨_,_,cables,delivery,placed⟩ := actualRows
  exact owned_local_report_source N t cell recv size f site.old site.fresh site.gates site.outputs site.width site.off site.ell
    mac site.published.val.2.1 site.profile site.claims site.pad X raw rawInput state siteID edgeID portID F original live team
    host header body factors src cables delivery.toEmbedding placed scan q spells slot _ nativeAt control operands space image net codes
    fit privatePlace low reserve rest wf words digits

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateReportFamily
section
/-! # The joint private reports of a returned candidate -/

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

/-- The public packet, its per-team starting states, and the resources for the
private continuation at one owned return. These fields identify actual input
words before any successful reports have been chosen. -/
structure ReturnedCandidateReports (q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns) where
  /-- The 81 words underlying the literal signed task extension at each site. -/
  old : Fin (R+1) → Fin 81 → Word w
  /-- The original raw pin register stored in the task extension. -/
  pin : ℕ
  /-- The width of each signed subtotal claim. -/
  subtotal : ℕ
  literal : ∀ u,(site u).old=routingExtension (t.extension pin (f u).team subtotal (old u)) d (origin u) t.cube.cables t.cube.cells
  address : ∀ u,(site u).control=ctl(u)
  descFit : t.after.descriptors<2^w
  paramFit : t.p.parameters<2^w
  range : declarationInRange raw
  declared : (Scatter.Assignment.Routed.encode owns q).declaration=
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
  opened : OpenSuffix.ControlFamily (fun u : Fin (R+1) => prog(u)) ep em er out ((source).pins q) ∧
      ∀ u, FrozenControlEntry t (prog(u)) (base(u)) (ep u 0).val (ctl(u)) (tables(u)).ends w
        (fun c => suppliedSize N cell c) (readings (site u).receipt.history.dataInput) (readings (out u))
  space : ∀ u,t.OpenRoom (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) d.entries (2^b) w
  image : ∀ u, Image F (siteID ∘ original) (portID ∘ live) (x u) (origin u) (readings (site u).geometry)
  net : ∀ u,Represents N cell aux siteID edgeID portID F (x u)
  codes : ∀ c,(F.cells c).val=c.val
  widths : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^polyWord
  place : ∀ u,(privateLayout (base(u)) (origin u) t.cube.cables t.cube.cells d.entries d.description gap).Image
      (readings (site u).geometry) d.entries (readings (site u).middle)
  low : ∀ u,base(u)+112≤receiving
  reserve : ∀ u,receiving+7*d.candidates≤origin u
  /-- The remaining geometry output after the private layout views. -/
  rest : Fin (R+1) → Frame σ (Outputs outputs polyWord)
  fit : polyWord≤w
  words : ∀ u (i : Fin ((t.cube.cells+(d.entries+t.cube.cells))+outputs)),
      (site u).geometry (origin u+t.cube.cables*3+Packing.RoutingOutputs.count t.cube.cables t.cube.cells d.entries
         (d.teams*d.sites)+i.val)=word w (ParseBatchSort.value fun j => (withPrivateViews F (siteID ∘ original) (rest u)).eval (x u) (.inl (i,j)))
  allocation : ∀ c : Fin t.cube.cells,suppliedSize N cell c+gap≤t.cube.cellStride
  charge : ∀ (u : Fin (R+1)) (c : Fin t.cube.cells),t.p.report.gadgets*t.p.report.countWidth+weightedCopies (roster(u,c))≤gap
  supp : ∀ (u : Fin (R+1)) (c : Fin t.cube.cells),supplementWords (roster(u,c))≤t.p.report.supplementStride
  marked : ∀ (u : Fin (R+1)) (j : Fin d.entries),(bodyAt(u) j).positions.length≤t.p.report.marked
  uses : ∀ u : Fin (R+1),(∑ j,(bodyAt(u) j).useCount)≤t.p.report.uses
  siteWidth : t.p.siteWidth≤w
  bodyFit : t.p.siteWidth+t.p.bodyCap<2^w
  /-- The number of input operands in the entry-reader allocation. -/
  a : ℕ
  /-- The number of gates in the entry-reader allocation. -/
  k : ℕ
  /-- The number of gates reserved for the private reader. -/
  l : ℕ
  endFit : t.endAddress w a k l<2^w
  sourceRoom : ∀ u : Fin (R+1), SiteIntervals ((source).cells q u) d.description t.cube.cellStride ∧
      ∀ c∈(source).cells q u,c.privateWires+c.supplied+c.tailWidth<2^w
  returned : (source).pins q → ∀ u : Fin (R+1), SameReportCells (cs(u)) ((source).cells q u) →
      (∀ j, (∃ c∈cs(u),(host j).val=c.number) → (bodyAt(u) j).delivered (report(u)) d.description (ret(u)) ∧
        (bodyAt(u) j).SiteRoom (report(u)) w d.description) ∧
      (∀ (advance : Returns SignedPrep.controls (ep u) (em u) (er u) (out u))
        (run : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2),
        PreparedReportInput (ep u) advance.val.2.2 (cs(u)) t.after.reportCursor d.description →
        ReportAllocation t.before t.after (t.cube.cellWriter (base(u)) (ctl(u)) (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)))
          (report(u)) (cs(u)) t.after.reportCursor →
        Nonempty (ArgumentInput (ep u) (em u) run.val.2.1 run.val.2.2))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- Realize all the report paths of a single matching owned assignment. The
directory agreement is available before choosing reports and identifies the
originals actually delivered to each receiving team. -/
theorem candidate_report_family
    (q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns)
    (old : Fin (R+1) → Fin 81 → Word w) (pin subtotal : ℕ)
    (literal : ∀ u,(site u).old=routingExtension (t.extension pin (f u).team subtotal (old u)) d (origin u) t.cube.cables t.cube.cells)
    (address : ∀ u,(site u).control=ctl(u))
    (descFit : t.after.descriptors<2^w) (paramFit : t.p.parameters<2^w)
    (range : declarationInRange raw)
    (declared : (Scatter.Assignment.Routed.encode owns q).declaration=
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j)))
    (opened : OpenSuffix.ControlFamily (fun u : Fin (R+1) => prog(u)) ep em er out ((source).pins q) ∧
      ∀ u, FrozenControlEntry t (prog(u)) (base(u)) (ep u 0).val (ctl(u)) (tables(u)).ends w
        (fun c => suppliedSize N cell c) (readings (site u).receipt.history.dataInput) (readings (out u)))
    (space : ∀ u,t.OpenRoom (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) d.entries (2^b) w)
    (image : ∀ u, Image F (siteID ∘ original) (portID ∘ live) (x u) (origin u) (readings (site u).geometry))
    (net : ∀ u,Represents N cell aux siteID edgeID portID F (x u)) (codes : ∀ c,(F.cells c).val=c.val)
    (widths : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^polyWord)
    (place : ∀ u,(privateLayout (base(u)) (origin u) t.cube.cables t.cube.cells d.entries d.description gap).Image
      (readings (site u).geometry) d.entries (readings (site u).middle))
    (low : ∀ u,base(u)+112≤receiving) (reserve : ∀ u,receiving+7*d.candidates≤origin u)
    (rest : Fin (R+1) → Frame σ (Outputs outputs polyWord)) (fit : polyWord≤w)
    (words : ∀ u (i : Fin ((t.cube.cells+(d.entries+t.cube.cells))+outputs)),
      (site u).geometry (origin u+t.cube.cables*3+Packing.RoutingOutputs.count t.cube.cables t.cube.cells d.entries
         (d.teams*d.sites)+i.val)=word w (ParseBatchSort.value fun j => (withPrivateViews F (siteID ∘ original) (rest u)).eval (x u) (.inl (i,j))))
    (allocation : ∀ c : Fin t.cube.cells,suppliedSize N cell c+gap≤t.cube.cellStride)
    (charge : ∀ (u : Fin (R+1)) (c : Fin t.cube.cells),t.p.report.gadgets*t.p.report.countWidth+weightedCopies (roster(u,c))≤gap)
    (supp : ∀ (u : Fin (R+1)) (c : Fin t.cube.cells),supplementWords (roster(u,c))≤t.p.report.supplementStride)
    (marked : ∀ (u : Fin (R+1)) (j : Fin d.entries),(bodyAt(u) j).positions.length≤t.p.report.marked)
    (uses : ∀ u : Fin (R+1),(∑ j,(bodyAt(u) j).useCount)≤t.p.report.uses)
    (siteWidth : t.p.siteWidth≤w) (bodyFit : t.p.siteWidth+t.p.bodyCap<2^w) {a k l : ℕ} (endFit : t.endAddress w a k l<2^w)
    (sourceRoom : ∀ u : Fin (R+1), SiteIntervals ((source).cells q u) d.description t.cube.cellStride ∧
      ∀ c∈(source).cells q u,c.privateWires+c.supplied+c.tailWidth<2^w)
    (returned : (source).pins q → ∀ u : Fin (R+1), SameReportCells (cs(u)) ((source).cells q u) →
      (∀ j, (∃ c∈cs(u),(host j).val=c.number) → (bodyAt(u) j).delivered (report(u)) d.description (ret(u)) ∧
        (bodyAt(u) j).SiteRoom (report(u)) w d.description) ∧
      (∀ (advance : Returns SignedPrep.controls (ep u) (em u) (er u) (out u))
        (run : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2),
        PreparedReportInput (ep u) advance.val.2.2 (cs(u)) t.after.reportCursor d.description →
        ReportAllocation t.before t.after (t.cube.cellWriter (base(u)) (ctl(u)) (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)))
          (report(u)) (cs(u)) t.after.reportCursor →
        Nonempty (ArgumentInput (ep u) (em u) run.val.2.1 run.val.2.2))) :
    ∃ program : Fin (R+1) → OpenSuffix.Inputs,
      OpenSuffix.ControlFamily program ep em er out ((source).pins q) ∧
      ((source).pins q → ∀ u, ∃ data : LocalReportData (ep u) (em u) (er u) (out u),
        SameReportCells data.cells ((source).cells q u)) := by
  refine ⟨_,opened.1,?_⟩
  intro valid u
  have same {cap : ℕ} (h : cap=declarationCap t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.s)
      (word : Broadcast t.cube.n t.cube.header.d cap) (validWord : declarationInRange word)
      (decoded : (Scatter.Assignment.Routed.encode owns q).declaration=
        (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) word.1),fun p j => readCode (cap+1) (word.2 p j))) :
      h ▸ word=broadcast t.cube.b t.cube.s q.1 := by
    subst cap
    exact congrArg Subtype.val ((declared_iff_routeBroadcast t.cube owns ⟨word,validWord⟩ q).mp decoded)
  have spells (h : t.cube.header.cap=declarationCap t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.s) :=
    same h raw range declared
  have fixed := (site u).owned_local_reports N t cell recv size raw (origin:=origin u) (ownedPub:=ep u) (ownedMac:=em u) (ownedReg:=er u) (out:=out u) state siteID edgeID portID F
    original live u host hdr body factors (bank u) (old u) pin subtotal (literal u) (address u) descFit paramFit q
    spells slot (opened.2 u) (space u) (image u) (net u) codes widths (place u) (low u) (reserve u) (rest u) fit (words u) (counts u)
  obtain ⟨delivered,args⟩ := returned valid u fixed.1
  obtain ⟨intervals,privateFit⟩ := fixed.1.physicalRoom (sourceRoom u).1 (sourceRoom u).2
  exact fixed.2 allocation (charge u) (supp u) (marked u) (uses u) delivered intervals privateFit siteWidth bodyFit endFit args

/-- Apply the accepted chronological report programs to the frozen words of
one returned family. An arbitrary subtotal claim may be read by the sparse
continuation of each successfully reported row. -/
theorem ReturnedCandidateReports.paths {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q) :
    ∃ program : Fin (R+1) → OpenSuffix.Inputs,
      OpenSuffix.ControlFamily program ep em er out ((source).pins q) ∧
      ((source).pins q → ∀ u, ∃ data : LocalReportData (ep u) (em u) (er u) (out u),
        SameReportCells data.cells ((source).cells q u)) :=
  candidate_report_family N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body
    factors bank slot counts q actual.old actual.pin actual.subtotal actual.literal actual.address actual.descFit
    actual.paramFit actual.range actual.declared actual.opened actual.space actual.image actual.net actual.codes actual.widths
    actual.place actual.low actual.reserve actual.rest actual.fit actual.words actual.allocation actual.charge actual.supp
    actual.marked actual.uses actual.siteWidth actual.bodyFit actual.endFit actual.sourceRoom actual.returned

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateAfterOwned
section
/-! # Private continuations of the selected header frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open _root_.OAI.Computability.BorderVNP.Cube Physical Tally MeanChoice GroupWeights LocalRow SignedPrep DiagonalTallyPacketEmit
open Crossing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory

variable {D w R X r teams pinsCount link inner n : ℕ} {Edge : Type} {G : Wiring R r teams pinsCount link inner n Edge}
    {L : WireLayout (R+1) r link} {header : List Bool} {pin : Fin pinsCount → Bool} (fixed : Block (R+1))
    (t : SignedTaskArena.Layout) {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout}
    {fields : HeaderExterior L header → (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {bf : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap) (positive : 0<t.cube.header.d)
    (site : ∀ z u, CandidateSite (X:=X) t.cube d pp lp raw representative
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      group initialBase receiving (pins u) (fields z u) (bf u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides key sizes N cell recv size)
    (F : PreparationFrame G L t.cube
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      header pin pub mac reg mem)
    (template : Frame) (count : ℕ) (origin : Fin (R+1) → ℕ)
    {cb lb widthO outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Packing.Inherited.Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (geom : Fields ns t.cube.cables np t.cube.cells cb lb widthO σ)
    (input : HeaderExterior L header → Fin (R+1) → σ → Bool)
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) {b gap : ℕ}
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))

local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d positive
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
local notation3 (prettyPrint := false) "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "report(" x "," u ")" => reportLayout t.before t.after x (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "source" => routedSourceReports t.cube N cell owns slot label
  (fun u => report(initialBase,u)) host frozen (fun c => suppliedSize N (fun v => (cell v).val) c)
  (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))
local notation3 (prettyPrint := false) "total" => count+t.cube.header.d.choose 2

/-- All original report data issued by every physical replay and its actual
ownership scan. This is the input to both the report-path builder and the
per-source finish on the selected frame. -/
abbrev PreparationFrame.CandidateReportsOnReplay : Prop :=
  ∀ operands : SharedWords t.cube decl, let z := F.replay fixed operands
      ∀ (H : Fin (R+1) → TeamHistory w)
        (delivery : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        delivery.table=F.tab → delivery.row=F.row → SharedWriters delivery F.rows (F.source z.1) →
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → delivery.receivedRows F.rows F.group=operands.val →
        ∀ (q : Matching t.cube owns decl (delivery.receivedRows F.rows F.group))
          (endRows : TeamRows.Returns (Fin (R+1)) t.cube w),
          OwnedHandoff delivery F.rows (F.source z.1) t.cube decl F.group template t.id total endRows →
          ObservedOwned t.cube decl F.group endRows owns (delivery.receivedRows F.rows F.group) q.val →
          ∃ bank : Fin (R+1) → Fin d.entries → ℕ → Bool,
          ∃ digits : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool,
            Nonempty (ReturnedCandidateReports N t cell recv size raw (site z.1) origin state siteID edgeID portID geom
              original live host hdr body factors bank (b:=b) (gap:=gap) slot (ep:=endRows.pub) (em:=endRows.macros)
              (er:=endRows.finalRegs) (out:=endRows.output) digits (outputs:=outputs) (x:=input z.1) q.val)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
/-- For the very frame recovered from every real exterior, consume the
geometry and checked candidate report inputs on the observed owned state.
This supplies the continuation required by the fixed-broadcast builder. -/
theorem PreparationFrame.afterOwnedFromSites
    (reached : F.CandidateReportsOnReplay (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site template count origin
      state siteID edgeID portID geom input original live host hdr body factors slot) :
    F.AfterOwned t fixed label recv size template count source := by
  intro operands z H delivery table row writers actual guesses data q endRows handoff seen
  obtain ⟨bank,digits,⟨available⟩⟩ := reached operands H delivery table row writers actual guesses data q endRows handoff seen
  let anchor := (F.replay fixed operands).1
  have run := available.paths N t cell recv size raw (site anchor) origin state siteID edgeID portID geom original live
    host hdr body factors bank slot digits
  have chart : (fun u : Fin (R+1) => report((pub anchor u 0).val,u))=fun u : Fin (R+1) => report(initialBase,u) := by
    funext u
    rw [(site anchor u).origin]
  rw [chart] at run
  exact run

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReplayReportStages
section
/-! # Assemble the report continuation from the issued site and its later owned return -/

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

/-- Facts about the installed candidate and its emitted geometry, before the
choice of an assigned routed packet or the return of the owned scanner. -/
structure CandidateReportPublication where
  /-- The 81 original extension words at each selected processor. -/
  old : Fin (R+1) → Fin 81 → Word w
  /-- The public operand address of the declared coordinate. -/
  pin : ℕ
  /-- The bit width of each signed subtotal claim. -/
  subtotal : ℕ
  literal : ∀ u,(site u).old=routingExtension (t.extension pin (f u).team subtotal (old u)) d (origin u) t.cube.cables t.cube.cells
  address : ∀ u,(site u).control=ctl(u)
  space : ∀ u,t.OpenRoom (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) d.entries (2^b) w
  image : ∀ u, Image F (siteID ∘ original) (portID ∘ live) (x u) (origin u) (readings (site u).geometry)
  place : ∀ u,(privateLayout (base(u)) (origin u) t.cube.cables t.cube.cells d.entries d.description gap).Image
      (readings (site u).geometry) d.entries (readings (site u).middle)
  low : ∀ u,base(u)+112≤receiving
  reserve : ∀ u,receiving+7*d.candidates≤origin u
  /-- The geometry output following the private fields. -/
  rest : Fin (R+1) → Frame σ (Outputs outputs polyWord)
  words : ∀ u (i : Fin ((t.cube.cells+(d.entries+t.cube.cells))+outputs)),
      (site u).geometry (origin u+t.cube.cables*3+Packing.RoutingOutputs.count t.cube.cables t.cube.cells d.entries
         (d.teams*d.sites)+i.val)=word w (ParseBatchSort.value fun j => (withPrivateViews F (siteID ∘ original) (rest u)).eval (x u) (.inl (i,j)))

/-- Common numerical and layout bounds. In particular the private word bounds
are uniform in the future matching routed assignment. -/
structure CandidateReportCapacity where
  descFit : t.after.descriptors<2^w
  paramFit : t.p.parameters<2^w
  range : declarationInRange raw
  net : ∀ u,Represents N cell aux siteID edgeID portID F (x u)
  codes : ∀ c,(F.cells c).val=c.val
  widths : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^polyWord
  fit : polyWord≤w
  allocation : ∀ c : Fin t.cube.cells,suppliedSize N cell c+gap≤t.cube.cellStride
  charge : ∀ (u : Fin (R+1)) (c : Fin t.cube.cells),t.p.report.gadgets*t.p.report.countWidth+weightedCopies (roster(u,c))≤gap
  supp : ∀ (u : Fin (R+1)) (c : Fin t.cube.cells),supplementWords (roster(u,c))≤t.p.report.supplementStride
  marked : ∀ (u : Fin (R+1)) (j : Fin d.entries),(bodyAt(u) j).positions.length≤t.p.report.marked
  uses : ∀ u : Fin (R+1),(∑ j,(bodyAt(u) j).useCount)≤t.p.report.uses
  siteWidth : t.p.siteWidth≤w
  bodyFit : t.p.siteWidth+t.p.bodyCap<2^w
  /-- The number of query words supplied to the entry reader. -/
  a : ℕ
  /-- The number of guessed words supplied to the entry reader. -/
  k : ℕ
  /-- The number of gates in the entry reader. -/
  l : ℕ
  endFit : t.endAddress w a k l<2^w
  sourceRoom : ∀ (q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h) (b:=t.cube.b) (s:=t.cube.s) owns) (u : Fin (R+1)), SiteIntervals ((source).cells q u) d.description t.cube.cellStride ∧
      ∀ c∈(source).cells q u,c.privateWires+c.supplied+c.tailWidth<2^w


/-- The native opener tests and its retained incoming words. -/
abbrev CandidateReportOpening (q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h) (b:=t.cube.b) (s:=t.cube.s) owns) : Prop :=
OpenSuffix.ControlFamily (fun u : Fin (R+1) => prog(u)) ep em er out ((source).pins q) ∧
      ∀ u, FrozenControlEntry t (prog(u)) (base(u)) (ep u 0).val (ctl(u)) (tables(u)).ends w
        (fun c => suppliedSize N cell c) (readings (site u).receipt.history.dataInput) (readings (out u))

/-- The original bundle traffic on this owned return, for the row layout
seen by the later report, before the program chooses its report assignment. -/
abbrev CandidateBundleDelivery (q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h) (b:=t.cube.b) (s:=t.cube.s) owns) : Prop :=
  (source).pins q → ∀ u : Fin (R+1), SameReportCells (cs(u)) ((source).cells q u) →
  ∀ j, (∃ c∈cs(u),(host j).val=c.number) → (bodyAt(u) j).delivered (report(u)) d.description (ret(u)) ∧
    (bodyAt(u) j).SiteRoom (report(u)) w d.description

/-- Actual private-argument initialization after arbitrary controls and a
returned report, with the sampled report's own preparation and allocation. -/
abbrev CandidateReportArguments (q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h) (b:=t.cube.b) (s:=t.cube.s) owns) : Prop :=
  (source).pins q → ∀ u : Fin (R+1), SameReportCells (cs(u)) ((source).cells q u) →
  ∀ (advance : Returns SignedPrep.controls (ep u) (em u) (er u) (out u))
    (run : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2),
    PreparedReportInput (ep u) advance.val.2.2 (cs(u)) t.after.reportCursor d.description →
    ReportAllocation t.before t.after (t.cube.cellWriter (base(u)) (ctl(u)) (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)))
      (report(u)) (cs(u)) t.after.reportCursor →
    Nonempty (ArgumentInput (ep u) (em u) run.val.2.1 run.val.2.2)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end
