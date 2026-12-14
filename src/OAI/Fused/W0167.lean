-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0154
import OAI.Fused.W0140
import OAI.Fused.W0153
import OAI.Fused.W0146
import OAI.Fused.W0103
import OAI.Fused.W0135
import OAI.Fused.W0149
import OAI.Fused.W0151
import OAI.Fused.W0152
import OAI.Fused.B0360
import OAI.Fused.W0126
import OAI.Fused.W0131
import OAI.Fused.W0114
import OAI.Fused.W0015
import OAI.Fused.W0117
import OAI.Fused.W0095

-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedEnumerations
section
/-! # The inventory enumerations retained by an issued native site or lookup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM TeamContraction JointHeader Packing BorderVNP.Cube Physical LocalRow
open PackedHistoryCircuit Crossing

variable {w R X : ℕ} {ar : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {frame base : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} {enumeration : Fintype I} {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin ar.cells}
    {recv : A → Fin ar.cells} {amount : A → ℕ}


/-- The enumeration used by the occupied sources of this native candidate. -/
abbrev CandidateSite.issuedEnumeration
    (_site : @CandidateSite w R X ar D pp lp word owner decl group frame base pins fields f guess pub mac reg mem
      I enumeration host key sizes d P A bits N cell recv amount) : Fintype I := enumeration

open Lean Elab Term Meta in
/-- Project a field using the structure's issued parameters, including its own finite enumerations. -/
elab "issuedField%" fld:ident source:term:max : term => do
  mkProjection (← elabTerm source none) fld.getId

end RoutingISA.Evaluator.SignedPrep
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
    {I : Type*} {sitesInventory : Fintype I} (host : I → Fin task.cube.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {dim : ℕ} {P A : Type*} {bits : P → ℕ} {linksInventory : Fintype A} (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d) (recv : A → Fin task.cube.cells) (amount : A → ℕ)

set_option quotPrecheck false
local notation "ar" => task.cube
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "grp" => declaredTeam ar decl label recv amount R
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


/-- The inventory and cable enumerations used when selecting this physical frame. -/
noncomputable abbrev PreparationFrame.SelectedLookupSites.issuedEnumerations
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : letI := sitesInventory; letI := linksInventory
      ∀ (x : X) (u : Fin (R+1)), atSite(x,u) → Prop}
    (_selected : letI := sitesInventory; letI := linksInventory
      F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
        pub mac reg mem host key sizes N cell label recv amount wire same evidence) : Fintype I × Fintype A :=
  ⟨sitesInventory,linksInventory⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCanonicalIndividualReturns
section
/-! # Individual native returns from the supported core's canonical report family -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

/-- A successful chronological batch checks every privately indexed cell at
the same ordinal of its processor's returned report list. -/
theorem BatchReturns.cell {w n : ℕ} {l : ReportLayout} {ss : List (AssignedCell l)}
    {rs : List (ReportCell l)} {ts : List (List Bool × Bool)} (ok : BatchReturns w n ss rs ts)
    (i : ℕ) (hi : i<ss.length) (hj : i<rs.length) :
    ∃ ret,(ss[i]).Returns w n rs[i] ret := by
  induction ss generalizing rs ts i with
  | nil => simp at hi
  | cons s ss ih =>
    cases rs with
    | nil => simp at hj
    | cons r rs =>
      cases ts with
      | nil => exact False.elim ok
      | cons t ts =>
        cases i with
        | zero => exact ⟨t,ok.1⟩
        | succ i => exact ih ok.2 i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)

end DiagonalTallyCellReports

namespace Cube.Physical.NativeAssignments.ReceivedRows

open Crossing CellSparse Packing.CellAddresses Packing.BottomReports Packing.Inherited
open RoutingISA RoutingISA.Evaluator DiagonalTallyCellReports DiagonalResidueRAM

variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P] {bits : P → ℕ}
    {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
local notation3 (prettyPrint := false) "ss" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 (prettyPrint := false) "row" => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 (prettyPrint := false) "eqv" => R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports
  owner bottom q raw R.cells (fun _ => rfl)

/-- Each owned cell inherits the passing guard of its processor's array. -/
theorem assignedAt_passing {w₀ input : ℕ} (pass : ∀ t c,c∈ss t → c.Passing w₀ input)
    (j : Σ t,Fin (R.cells t).length) : (row j.1 j.2).Passing w₀ input :=
  pass j.1 _ (List.mem_ofFn.mpr ⟨j.2,rfl⟩)

/-- On the actual positive report proposal obtained by inverting the core's
own report map, every assigned cell has its genuine native private return.
The report stream includes all teams and carries the actual physical data. -/
theorem canonical_individual_returns {w₀ input : ℕ} (pass : ∀ t c,c∈ss t → c.Passing w₀ input) :
    let rr := canonicalReports ss pass
    let proposal := (eqv).symm rr
    ∀ j : (t : Fin T) × Fin (R.cells t).length,∃ ret,(row j.1 j.2).Returns w₀ input
      (R.reportedWithTape (R.sourceReportStream proposal) (fun _ => 0) (R.order j)) ret := by
  intro rr proposal j
  have returned := (nativeReports_iff ss pass rr).2 rfl
  obtain ⟨ts,batch⟩ := returned j.1
  have fixedRows : (proposal j.1).val=(rr j.1).val :=
    R.physicalReportEquiv_symm_rows N cell siteID edgeID portID state owners slot ports owner bottom q raw
      R.cells (fun _ => rfl) rr j.1
  rw [←fixedRows] at batch
  have left : j.2.val<(ss j.1).length := by simpa only [ReceivedRows.assigned,List.length_ofFn] using j.2.isLt
  have right : j.2.val<(proposal j.1).val.length := by rw [(proposal j.1).length]; exact j.2.isLt
  have found := batch.cell j.2.val left right
  rw [R.reportedWithTape_source proposal j.1 j.2]
  simpa only [ReceivedRows.assigned,List.getElem_ofFn,List.get_eq_getElem,Fin.val_cast] using found

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedScalarReaders
section
/-! # Complete scalar readers on the decoded physical path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries CellSparse
open DiagonalTallyCellReports
open scoped Classical

variable {D ns ne np C T : ℕ} {P J Param Gadget Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (shape : ∀ j,(state (host j)).birth.work=mult j*(slabs j).stride)
    {n d blocks b h K s : ℕ} (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (owner : Fin ns → ℕ) (ho : ∀ v, owner (siteID v)=(cell v).val)
    (birthLocal : ∀ v, (state v).birth.Local) (schema : ∀ v, (state v).program.Schema)
    (relative : ∀ v, (state v).program.RelativeBoxes)
    (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)

    (param : Param ≃ Fin l.parameters) (scalar : Gadget ≃ Fin l.gadgets)
    (ok : ∀ z,TagModels N edgeID portID state (tags z) (scalar.toEmbedding.trans Fin.valEmbedding)
      (carryPred host (birthPredicate slabs mult z)))
    (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ)
local notation3 (prettyPrint := false) "src" j => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw (j).1 (j).2
local notation3 (prettyPrint := false) "steps" => (t : Fin T) × Fin (R.cells t).length
local notation3 (prettyPrint := false) "typed" => R.reportedWithTape tape start
local notation3 (prettyPrint := false) "z₀" => extractBottom N cell siteID (placedSize N state) owners slabs mult
  (fun _ j => retainedLocation N state host slabs mult shape j) q raw
local notation3 (prettyPrint := false) "path" => rawPath N cell edgeID state owners q raw

include ho birthLocal schema relative ok in
/-- At every public cell number use its actual per-team count cursor and the
scalar words checked on that same returned private path. -/
noncomputable def ReceivedRows.scalarReaders {w order : ℕ} (first : Fin T → ReportCursor)
    (pass : ∀ j : steps,(src j).Passing w order)
    (returns : ∀ j : steps,∃ ret,(src j).Returns w order (typed (R.order j)) ret)
    (size : ∀ j : steps, ((R.cells j.1).get j.2).privateWires+((R.cells j.1).get j.2).supplied =
      (src j).privateWires+(src j).boundary.length) :
    NativeLedger.ReportCellReaders slot (numberTables param scalar (tags z₀)) ports path typed := by
  classical
  let refs (c : Fin C) (g : Fin l.gadgets) :=
    let j := R.order.symm c
    let cs := tapeCells (tape j.1) (start j.1) (R.cells j.1)
    let prior := (cs.take j.2.val).foldl (fun q r => r.after q) (first j.1)
    prior.refs+g.val*l.countWidth
  have rests (c : Fin C) : ∃ read : NativeLedger.CellRead {v : N.Site // cell v=c} l.gadgets,
      read.directory.reportedCounts = countFields ((typed c).privateWires+(typed c).supplied) l.gadgets l.countWidth ∧
      (∀ g j,(typed c).counts g j=read.bank ((typed c).privateWires+(typed c).supplied+g.val*l.countWidth+j.val)) ∧
      ∀ v g,((read.observed v).filterMap Prod.snd).count g.val =
        (counters (numberTables param scalar (tags z₀) v.val (pathEdges slot path v.val) (fun i => ports i.val))).2 g := by
    obtain ⟨j,rfl⟩ := R.order.surjective c
    obtain ⟨ret,run⟩ := returns j
    let offset := start j.1+(((R.cells j.1).take j.2.val).map ReportCell.tailWidth).sum
    have eq : typed (R.order j)=((R.cells j.1).get j.2).withTape (tape j.1) offset :=
      R.reportedWithTape_at tape start j.1 j.2
    rw [eq] at run ⊢
    obtain ⟨read,_,_,fields,digits,observed⟩ := R.scalar_operands_of_return N cell siteID edgeID portID state host
      slabs mult shape owners slot ports tags owner ho birthLocal schema relative bottom q raw j.1 j.2
      param scalar ok (pass j) (tape j.1) offset ret run (refs (R.order j)) (size j)
    exact ⟨read,fields,digits,observed⟩
  exact ⟨fun c => (rests c).choose,fun c => (rests c).choose_spec.2.2,fun c => (rests c).choose_spec.1,
    fun c => (rests c).choose_spec.2.1⟩

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRecoveredTermReaders
section
/-! # The complete operand ledger on a decoded, supported physical core -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance recoveredReadTeams {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open Inherited BorderVNP.Cube.Physical DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open GridPlacement CellSparse GridBoxes BottomReports
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000


open NativeLedger NativeAssignments
variable (hist : (packHistory bottom M.epoch T).Index) {cn cd blocks cb ch ck symbols : ℕ}
    (B : CoreDirectory (network p fit position free count M bottom installed hist) cn cd blocks cb ch ck R)
    (label : Fin B.cells → Label (cn+1) cd)
    (route : B.Route symbols) (work : B.Bank)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))
    {l : ReportLayout} (rc : ReceivedRows (fun _ : Fin (R+1) => l) B.cells)
    (param : PairedParameters k s ≃ Fin l.parameters) (scalar : Gadget ≃ Fin l.gadgets)
    {nn : ℕ} (origin : Fin nn ≃ Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)))
    {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns)
    (edges : (W.routedFine position).Edge ↪ Fin ne) (ports : (Fin r × Fin (publicWidth (tapeTemplate p fit pins))) ↪ Fin np)
    (channels : ((Fin axes → Deck (gridDepth+2)) × Direction axes) ↪ Fin qe) (groups : Fin (tileCount axes gridDepth) ↪ Fin qa)
    (boxSlot offset : Fin nn → ℕ) (prior : Fin nn → ℕ → Bool)
local notation3 (prettyPrint := false) "net" => network p fit position free count M bottom installed hist
local notation3 (prettyPrint := false) "code" => param.toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "slab" => fun j : Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)) =>
  W.seedSlab position code sites edges ports j.2
local notation3 (prettyPrint := false) "copiesAt" => fun _ : Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)) => copies
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges slab (fun _ => rfl)
local notation3 (prettyPrint := false) "home" => originalReportCell (cell:=B.cell) p fit position free count M bottom installed hist origin
local notation3 (prettyPrint := false) "coreBundle" => fun j => W.seedCoreBundle position code sites edges ports (origin j).2
  (boxSlot j) (offset j) copies
local notation3 (prettyPrint := false) "sources" => fun c : Fin B.cells => (BundleDirectory.sourceRows home c.val).map coreBundle
local notation3 (prettyPrint := false) "wire" => rawPath net B.cell B.edgeID B.programs B.owners route.val work
local notation3 (prettyPrint := false) "team" => B.owners route.val.1
local notation3 (prettyPrint := false) "teamNumber" => SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count
local notation3 (prettyPrint := false) "entry" z => tags p fit W position free count M bottom installed y hy pos hg hist (hidden z)

variable (anchor : (Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2))) ↪
      (network p fit position free count M bottom installed hist).Site)
    (wide : ∀ j,(B.programs (anchor j)).birth.work = copies * (W.seedSlab position
      (param.toEmbedding.trans Fin.valEmbedding) sites edges ports j.2).stride)
    (birthLocal : ∀ v,(B.programs v).birth.Local) (schema : ∀ v,(B.programs v).program.Schema)
    (relative : ∀ v,(B.programs v).program.RelativeBoxes)
    (tape : Fin (R+1) → ℕ → Bool) (start : Fin (R+1) → ℕ) (cursor : Fin (R+1) → ReportCursor)
local notation3 (prettyPrint := false) "z₀" => extractBottom net B.cell B.siteID (placedSize net B.programs) B.owners slab copiesAt
  (fun _ j => retainedLocation net B.programs anchor slab copiesAt wide j) route.val work
local notation3 (prettyPrint := false) "tagtable" => numberTables param scalar (entry z₀).tags
local notation3 (prettyPrint := false) "useWords" => (entry z₀).words.number teamNumber param scalar
local notation3 (prettyPrint := false) "visits" => (t : Fin (R+1)) × Fin (rc.cells t).length
local notation3 (prettyPrint := false) "src" => fun j : visits => rc.assignedAt net B.cell B.siteID B.edgeID B.portID B.programs
  B.owners B.slot bank B.owner sources route.val work j.1 j.2
local notation3 (prettyPrint := false) "rawBank" => rc.reportSourceBank src home
local notation3 (prettyPrint := false) "rows" => rc.reportedWithTape tape start

include birthLocal schema relative in
/-- Every read of the actual assigned report is identified at once: the
ordered named unary source, each independently checked site ID count, and
the report writer's relative bit addresses on the same decoded full path. -/
noncomputable def recoveredTermReaders {w₀ order₀ : ℕ}
    (model : ∀ z,Site.Programs.TagModels net B.edgeID B.portID B.programs (entry z).tags
      (scalar.toEmbedding.trans Fin.valEmbedding) (Site.Programs.carryPred anchor (birthPredicate slab copiesAt z)))
    (passed : ∀ j : visits,(src j).Passing w₀ order₀)
    (ret : ∀ j : visits,∃ t,(src j).Returns w₀ order₀ (rows (rc.order j)) t)
    (extent : ∀ j : visits,((rc.cells j.1).get j.2).privateWires+((rc.cells j.1).get j.2).supplied =
      (src j).privateWires+(src j).boundary.length)
    (stored : ∀ j : visits, ((rc.cells j.1).get j.2).bundles = (BundleDirectory.sourceRows home (rc.order j).val).map
      (W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups boxSlot offset prior))
    (hosted : ∀ j : visits, pathCellOwner label team wire (rc.order j)=j.1)
    (readBank : Fin nn → ℕ → Bool)
    (sameReport : ∀ j : Fin nn, W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups
      boxSlot offset readBank j = W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups
      boxSlot offset rawBank j)
    (observed : SeedReportObserved p fit W position free count M bottom installed y hy pos hg hist (hidden z₀)
      B.slot wire bank origin param sites edges ports channels groups boxSlot offset readBank) (t : Fin (R+1)) :
    rc.pathReportReaders (N := net) (cell := B.cell) (B := Nat.clog 2 (r*(2*k+1)+1))
      B.slot tagtable bank useWords label team wire hosted tape start t := by
  have grouped := W.returned_seed_rows position origin code sites edges ports channels groups boxSlot offset rc tape start
    src (fun _ => rfl) passed ret home prior (fun _ => rfl) stored
  have aligned (c : Fin B.cells) := (grouped c).trans (List.map_congr_left fun j _ => (sameReport j).symm)
  have scalarInput := rc.scalarReaders net B.cell B.siteID B.edgeID B.portID B.programs anchor slab copiesAt wide
    B.owners B.slot bank (fun z => (entry z).tags) B.owner B.owner_site birthLocal schema relative sources route.val work
    param scalar model tape start cursor passed ret extent
  exact numberedReportReaders p fit W position free count M bottom installed y hy pos hg hist (hidden z₀)
    B.slot wire bank origin label team param scalar sites edges ports channels groups boxSlot offset readBank
    rc tape start cursor hosted aligned observed scalarInput t

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenIntervalBudget
section
/-! # Physical report interval bounds at the chosen frozen task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs TeamScales
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open ExternalSew EnrichedOuter RoutingISA RoutingISA.SignedTaskArena TeamContraction.ProcessorSlots
open scoped Classical BigOperators BorderVNP.Epoch.Cube

set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {e : PaidIdentity F D m}
    {S : SiteSchedule e} (cube : FixedCube K)
    {extra E dlog Q A B j : ℕ} {s : EpochScales S (cube.pred+1) extra}

/-- Quantities consumed by the original report-directory traversal. All
bounds apply to the same word width, exponent and physical cell stride. -/
structure FrozenIntervalBudget (S : SiteSchedule e) (n r d T copies header link w exponent : ℕ)
    (p : SignedTaskArena.Parameters) : Prop where
  batch : 1 ≤ r
  short : GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ link
  word : 60*logWidth r n ≤ w
  gap : p.privateGap = n^2
  gadgets : 0<p.report.gadgets
  scale :
    let axes := Fintype.card (Cube D)
    let cap := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
    let mass := S.publicProgramFactor^T*initialMass (D:=D) n r d copies header
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    SignedReceivedScale (TeamScales.width n (1/5)) (TeamScales.width n (1/4)) p.report.countWidth
      p.report.gadgets mass (max (tableLimit e) (max 8 cap)) (signedMarkedLimit copies cap coeff mass)
      ((logWidth r n+1)^exponent)
  storage :
    let axes := Fintype.card (Cube D)
    let count := (epochCopies S)^T*GridHosts.tileCount axes d
    let size := seedDescriptionWidth n r axes d (header*logWidth r n)
      (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
    ∀ {cells : ℕ} (home : Fin count → Fin cells) (c : Fin cells) (g x : ℕ), g≤n^2 →
      x≤TeamScales.width n (1/5) → x+g+(∑ i, if home i=c then size else 0) ≤ 3*(r*n)^2+1

/-- One sufficiently large length pays for the receives of every returned
team and every source selected later. The published task uses the actual
cube-scalar numbering, reserved gap, gadget count and native word.
The sewn-record bound is available on the same threshold and supplies
the scalar premise of `storage` on every attained cell. -/
theorem JointSchedule.eventually_frozen_interval_budget (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (header : ℕ) (large : E+2 ≤ dlog) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let T := epochs s.τ n
      let copies := TeamScales.width n s.α
      let w := b.physical.word n
      let link := b.physical.link n
      (∀ work (plan : SeedPlan S n r d T copies header work)
        (count : (fan S)^T*copies=b.physical.teamsPred n+1), plan.SewnCellLoads count link) ∧
        ∀ l size (initial : StartupArena) (dir : Packing.Directory.Layout)
          (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories),
          let task := b.frozenSignedTask cube n l size header initial dir profile ceiling outputs field dirs
          FrozenIntervalBudget S n r d T copies header link w (E+2) task.p ∧
            (∀ z : e.Entry, cube.scalarNumber e (.inl z) ≤ task.p.report.gadgets-1) ∧
            (∀ z : BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width,
              cube.cubeID e z ≤ task.p.report.gadgets-1) := by
  let g := Fintype.card (e.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
  filter_upwards [b.eventually_signed_received_scale header g large,b.eventually_frozen_supplied_directory header,
    b.eventually_signed_grid,b.eventually_signedSewnCellLoads header,b.eventually_directory_word,eventually_ge_atTop (2^60)]
    with n scale bank grid loads wide hn
  intro r d T copies w link
  constructor
  · intro work plan count
    exact (loads work plan).choose_spec
  intro l size initial dir profile ceiling outputs field dirs task
  have numbers := b.frozenSignedTask_scalarNumbers e cube n l size header initial dir profile ceiling outputs field dirs
  have hr : 1≤r := stretch_one ..
  have logLo : 60 ≤ logWidth r n := by
    rw [Shortening.PublicCapacity.public_logWidth,← Nat.clog_pow 2 60 (by decide)]
    exact Nat.clog_mono_right _ (hn.trans ((show n ≤ 2*n by omega).trans (Nat.le_mul_of_pos_right _ hr)))
  have word : 60*logWidth r n ≤ w := by
    apply le_trans _ wide.2
    rw [pow_two]
    exact Nat.mul_le_mul_right _ logLo
  refine ⟨⟨hr,grid.2.2,word,rfl,numbers.2.1,scale,?_⟩,numbers.2.2.1,numbers.2.2.2.1⟩
  intro axes count bytes cells home c gap x hg hx
  have rows : (∑ i : Fin count, if home i=c then bytes else 0) ≤ count*bytes := by
    calc
      _ ≤ ∑ _ : Fin count, bytes := Finset.sum_le_sum fun i _ => by split <;> simp
      _ = _ := by simp
  exact (Nat.add_le_add_left rows _).trans (bank gap x hg hx)

end Diagonal

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing PhysicalEpochs Packing.DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew GridHosts TeamContraction TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP BorderVNP.Epoch BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r k pins link a regs w ec width s copies T d header Q : ℕ} (plan : SeedPlan S (k+1) r d T copies header Q)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
local notation "budget" => boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)
local notation "word₀" => 60*logWidth r (k+1)
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies=R+1)
local notation "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S:=S) (start:=d+1) (P:=Fin tiles)
  (bits:=fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape:=boundaryShape S (d+1)) (w:=word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words)
  good : Admissible goodState 0)

variable {c : ℕ} (loads : plan.SewnCellLoads count link)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin c)
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins:=pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "state" => ((packHistory (Pack:=Admissible goodState) (K:=fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((state).route.origin v))

include W code siteID edgeID portID loads in
/-- Each numbered cell of the attained signed network reads at most the
supplied-word allowance. The bound holds for every accepted public word
spelling of the seed before the report scanner reads private choices. -/
theorem supplied_width_on_source_words (v : Fin c) :
    Packing.CellAddresses.suppliedSize net cell v ≤ TeamScales.width (k+1) (1/5) := by
  let tile (z : (net).Site) := reduceMove (depth S (d+1) T) ((state).route.origin z)
  have test : (fun z : (net).Site => cell z=v) = (fun z => tile z=number.symm v) :=
    funext fun _ => propext number.eq_symm_apply.symm
  have measured := (loads G₀ order position W code siteID edgeID portID table words good q (number.symm v)).2
  have supplied (prior payload : (net).Site → ℕ) :
      Packing.CellAddresses.suppliedSize net cell v ≤ localRecords net true prior payload (fun z => tile z=number.symm v) := by
    rw [←test]
    exact (Nat.le_add_left ..).trans (Packing.CellAddresses.wireCapacity_le net cell v prior payload)
  exact (supplied _ _).trans measured

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenPrivateFunding
section
/-! # Admissible private report funding before selection of an execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs TeamScales
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open ExternalSew EnrichedOuter RoutingISA RoutingISA.SignedTaskArena TeamContraction.ProcessorSlots
open scoped Classical BigOperators BorderVNP.Epoch.Cube

set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {e : PaidIdentity F D m}
    {S : SiteSchedule e} (cube : FixedCube K)
    {extra E dlog Q A B j : ℕ} {s : EpochScales S (cube.pred+1) extra}


/-- Simultaneous funding for each frozen task and each original sewn grid at length `n`. -/
def FrozenPrivateFundingAt (b : JointSchedule.{0} s (E+1) dlog Q A B j) (header n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let d := CoverScale.initialDepth (Cube D) r n-1
  let T := epochs s.τ n
  let copies := TeamScales.width n s.α
  let w := b.physical.word n
  let link := b.physical.link n
  (∀ work (plan : SeedPlan S n r d T copies header work)
    (count : (fan S)^T*copies=b.physical.teamsPred n+1), plan.SewnCellLoads count link) ∧
    ∀ l size (initial : StartupArena) (dir : Packing.Directory.Layout)
      (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories),
      let task := b.frozenSignedTask cube n l size header initial dir profile ceiling outputs field dirs
      FrozenIntervalBudget S n r d T copies header link w (E+2) task.p ∧
        (∀ z : e.Entry, cube.scalarNumber e (.inl z) ≤ task.p.report.gadgets-1) ∧
        (∀ z : BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width,
          cube.cubeID e z ≤ task.p.report.gadgets-1)

/-- The private report budget holds uniformly before choosing the original grid, reader or pin. -/
theorem JointSchedule.eventually_frozen_private_funding (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (header : ℕ) (large : E+2 ≤ dlog) : ∀ᶠ n : ℕ in atTop, FrozenPrivateFundingAt cube b header n :=
  b.eventually_frozen_interval_budget cube header large

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedReportLayoutCast
section
/-! # Rewriting the installed processor frame in a physical report ledger -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open Crossing Diagonal.CellEntries DiagonalTallyCellReports DiagonalTallyMaterialize DiagonalTallyAllocation
open RoutingISA RoutingISA.SignedTaskArena

variable {T C : ℕ} {l l' : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)

/-- Use the same physical roster after identifying its common report layout. -/
def atLayout (h : l=l') : ReceivedRows (fun _ : Fin T => l') C := h ▸ R

/-- Reindex the genuine finite report tapes together with their roster. -/
def tapesAtLayout (h : l=l') (tapes : ∀ t,ReportTape (R.cells t)) :
    ∀ t,ReportTape ((R.atLayout h).cells t) := by
  cases h
  exact tapes

/-- Transport the processor ownership of every physical roster ordinal. -/
theorem ownersAtLayout (h : l=l') (owner : Fin C → Fin T)
    (own : ∀ j : (t : Fin T) × Fin (R.cells t).length,owner (R.order j)=j.1)
    (j : (t : Fin T) × Fin ((R.atLayout h).cells t).length) : owner ((R.atLayout h).order j)=j.1 := by
  cases h
  exact own j

section Frame
open NativeLedger
variable {D B : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {cell : N.Site → Fin sa.cube.cells} (control fieldWidth bodyCap : ℕ)
    {before after : ℕ}
local notation3 (prettyPrint := false) "chart" j =>
  reportLayout sa.before sa.after j control sa.p.parameters fieldWidth bodyCap sa.cube.stop
variable (rc : ReceivedRows (fun _ : Fin sa.cube.teams =>
      reportLayout sa.before sa.after before control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells) (frame : before=after)
    (slot : LiveBit N cell ↪ Slot sa.cube.n sa.cube.header.d sa.cube.header.blocks (sa.cube.h*sa.cube.b))
    (tags : N.Tables (Entry (Fin sa.p.parameters) (Fin sa.p.report.gadgets))) (x : Ports bits)
    (words : PowerWords (Fin sa.cube.teams) (Fin sa.p.parameters) (Fin sa.p.report.gadgets) B N tags)
    (label : Fin sa.cube.cells → Label (sa.cube.n+1) sa.cube.header.d)
    (owner : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (hosts : ∀ j : (u : Fin sa.cube.teams) × Fin (rc.cells u).length, pathCellOwner label owner a (rc.order j)=j.1)
    (t : Fin sa.cube.teams) (src : ∀ u,ReportAssignments (rc.cells u))
local notation3 (prettyPrint := false) "eqL" => congrArg (fun j => chart j) frame
local notation3 (prettyPrint := false) "inputs" =>
  rc.tapesAtLayout (l' := chart after) eqL (fun u => (reportAssignmentEquiv (rc.cells u)).symm (src u))
local notation3 (prettyPrint := false) "roster" => rc.atLayout (l' := chart after) eqL
local notation3 (prettyPrint := false) "stream" => fun u j =>
  if h : j<(reportBits ((roster).cells u)).length then inputs u ⟨j,h⟩ else false
local notation3 (prettyPrint := false) "ord(" rr "," own ")" =>
  Orders.withNativeVertices tags words label owner a t ((rr).ledgerOrder tags words label owner a own t)

/-- The finite digits and both sets of counting identities persist when the
installed frame is rewritten to the public operand of a given prefix. -/
def readersAtFrame (reads : ReportReaders (l := chart before) slot tags x words label owner a t (ord(rc,hosts))
    (rc.reportedWithTape (rc.sourceReportStream src) (fun _ => 0))) :
    ReportReaders (l := chart after) slot tags x words label owner a t (ord(roster,rc.ownersAtLayout eqL _ hosts))
      ((roster).reportedWithTape stream (fun _ => 0)) :=
  match frame with
  | rfl => reads

end Frame
end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedFrameAllocation
section
/-! # The physical cell allocation after reading the installed frame register -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace Cube.Physical.NativeAssignments.ReceivedRows

open DiagonalTallyCellReports DiagonalTallyAllocation RoutingISA RoutingISA.SignedTaskArena

variable (sa : SignedTaskArena.Layout) (control fieldWidth bodyCap : ℕ) {before after : ℕ}
local notation3 (prettyPrint := false) "chart" j =>
  reportLayout sa.before sa.after j control sa.p.parameters fieldWidth bodyCap sa.cube.stop

/-- Changing the spelling of the frame in both the public cell writer and the
report chart preserves the selected allocation with its original cursor. -/
theorem allocationAtFrame (rc : ReceivedRows (fun _ : Fin sa.cube.teams => chart before) sa.cube.cells)
    (installed : before=after) (t : Fin sa.cube.teams)
    (bankControl : ℕ) (axis : Fin (sa.cube.n+1)) {cursor : ReportCursor}
    (allocation : ReportAllocation sa.before sa.after (sa.cube.cellWriter before bankControl axis)
      (chart before) (rc.cells t) cursor) :
    ReportAllocation sa.before sa.after (sa.cube.cellWriter after bankControl axis)
      (chart after) ((rc.atLayout (l' := chart after) (congrArg (fun j => chart j) installed)).cells t) cursor :=
  match installed with
  | rfl => allocation

/-- The reindexed physical roster contains the same marked parameters and
binary places as the installed source rows. -/
theorem marksAtFrame (rc : ReceivedRows (fun _ : Fin sa.cube.teams => chart before) sa.cube.cells)
    (installed : before=after) (t : Fin sa.cube.teams) {w : ℕ}
    (marks : ∀ c ∈ rc.cells t, ∀ b ∈ c.bundles, ∀ g ∈ b.positions, g.parameter < 2^w ∧ g.place < w) :
    ∀ c ∈ (rc.atLayout (l' := chart after) (congrArg (fun j => chart j) installed)).cells t,
      ∀ b ∈ c.bundles, ∀ g ∈ b.positions, g.parameter < 2^w ∧ g.place < w :=
  match installed with
  | rfl => marks

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidatePrefixFinish
section
/-! # All subtotal proposals on the same routed positive assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena RoutingISA.Evaluator FiniteEvaluator NativeAssignments
open CompactMachine CellMacro.Generator

set_option autoImplicit false
set_option quotPrecheck false

variable {D B w n : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {gen : Fragment IO} {reserve groups cap width : ℕ}
    (X : UncheckedCandidate sa.id gen n w sa.cube.teams sa.dim width)
    (p : PositiveFields reserve sa.cube.n groups cap sa.cube.teams sa.dim width)
    {cell : N.Site → Fin sa.cube.cells}
    (slot : LiveBit N cell ↪ Slot sa.cube.n sa.cube.header.d sa.cube.header.blocks (sa.cube.h*sa.cube.b))
    (tags : N.Tables (Entry (Fin sa.p.parameters) (Fin sa.p.report.gadgets))) (x : Ports bits)
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (words : PowerWords (Fin sa.cube.teams) (Fin sa.p.parameters) (Fin sa.p.report.gadgets) B N tags)
    (label : Fin sa.cube.cells → Label (sa.cube.n+1) sa.cube.header.d)
    (owner : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (control fieldWidth bodyCap : ℕ) (A : Fin sa.cube.teams → StartupArena)
local notation3 (prettyPrint := false) "guards" => ∀ t c,c∈X.assigned t → c.Passing w n
local notation3 (prettyPrint := false) "claim" => Fin (sa.cube.teams*sa.dim*width) → Bool
local notation3 (prettyPrint := false) "S(" ok "," raw "," t ")" => X.team (canonicalReports X.assigned ok) raw t
local notation3 (prettyPrint := false) "pr(" ok "," raw "," t ")" => (X.candidate (canonicalReports X.assigned ok) raw).1 t
local notation3 (prettyPrint := false) "layout(" ok "," raw "," t ")" =>
  reportLayout sa.before sa.after (Fin.val ((S(ok,raw,t)).pub 0)) control
    sa.p.parameters fieldWidth bodyCap sa.cube.stop
variable (rc : ∀ (ok : ∀ u c, c ∈ X.assigned u → c.Passing w n)
      (raw : Fin (sa.cube.teams * sa.dim * width) → Bool) (t : Fin sa.cube.teams),
    ReceivedRows (fun _ : Fin sa.cube.teams =>
      reportLayout sa.before sa.after ((X.team (canonicalReports X.assigned ok) raw t).pub 0).val
        control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (hosts : ∀ ok raw t (j : (u : Fin sa.cube.teams) × Fin ((rc ok raw t).cells u).length),
      pathCellOwner label owner a ((rc ok raw t).order j)=j.1)
    (tapes : ∀ ok raw t u, ReportTape ((rc ok raw t).cells u))
local notation3 (prettyPrint := false) "stream(" ok "," raw "," t ")" => fun (u : Fin sa.cube.teams) (j : ℕ) =>
  if h : j<(reportBits ((rc ok raw t).cells u)).length then tapes ok raw t u ⟨j,h⟩ else false
local notation3 (prettyPrint := false) "order(" ok "," raw "," t ")" =>
  (rc ok raw t).ledgerOrder tags words label owner a (hosts ok raw t) t

/-- On a fixed mathematical path, the canonical native report and every raw
subtotal proposal use the same row of exponents. Each run and each returned
reader refer to the genuine selected prefix and the same received directory. -/
theorem returnedFinish_of_prefixRuns
    (_runs : ∀ ok raw t, PrefixFinishRun sa (S(ok,raw,t)) (pr(ok,raw,t)) control fieldWidth bodyCap
      id owner a (rc ok raw t) t (tapes ok raw t) (A t) (p.withSubtotals raw))
    (_reads : ∀ ok raw t, ReportReaders slot tags x words label owner a t
      (Orders.withNativeVertices tags words label owner a t (order(ok,raw,t)))
      ((rc ok raw t).reportedWithTape (stream(ok,raw,t)) (fun _ => 0)))
    (counts : Fin sa.cube.teams → Fin sa.dim → ℕ)
    (_numbered : physicalRow slot tags x (fun (_ : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks) => id)
      words label owner a=counts)
    (_bounded : ∀ t c,counts t c<2^w) : X.ReturnedFinish p counts (fun _ => sa) A := by
  intro ok raw t
  obtain ⟨i,post,_,_,kept,_,frame,place⟩ := PrefixFinishRun.targetReceipt sa
    (X.team (canonicalReports X.assigned ok) raw t) ((X.candidate (canonicalReports X.assigned ok) raw).1 t)
    control fieldWidth bodyCap slot tags x id words label owner a (rc ok raw t) (hosts ok raw t) t
    (tapes ok raw t) (A t) (p.withSubtotals raw) (_runs ok raw t) (_reads ok raw t) counts _numbered (_bounded t)
  exact ⟨i,post,kept,frame,place⟩

section Canonical
variable (fr : ℕ)
local notation3 (prettyPrint := false) "chart" f =>
  reportLayout sa.before sa.after f control sa.p.parameters fieldWidth bodyCap sa.cube.stop
variable (R : ReceivedRows (fun _ : Fin sa.cube.teams =>
      reportLayout sa.before sa.after fr control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (proposal : NativeReports X.assigned → ∀ u,ReportAssignments (R.cells u))
    (host : ∀ j : (u : Fin sa.cube.teams) × Fin (R.cells u).length, pathCellOwner label owner a (R.order j)=j.1)
    (frame : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing w n) (raw : Fin (sa.cube.teams*sa.dim*width) → Bool)
      (t : Fin sa.cube.teams),fr=((X.team (canonicalReports X.assigned ok) raw t).pub 0).val)
local notation3 (prettyPrint := false) "E(" ok "," raw "," t ")" =>
  congrArg (fun f => chart f) (frame ok raw t)
local notation3 (prettyPrint := false) "actual(" ok "," raw "," t ")" => R.atLayout (E(ok,raw,t))
local notation3 (prettyPrint := false) "src(" ok ")" => proposal (canonicalReports X.assigned ok)
local notation3 (prettyPrint := false) "finiteTape(" ok "," u ")" =>
  (reportAssignmentEquiv (R.cells u)).symm (src(ok) u)
local notation3 (prettyPrint := false) "actualTape(" ok "," raw "," t ")" =>
  R.tapesAtLayout (E(ok,raw,t)) (fun u => finiteTape(ok,u))

/-- One canonical report reader per passing guard suffices for every subtotal
proposal, because the native prefix replays the same physical roster and its
finite report digits at its actual public frame. -/
theorem returnedFinish_of_canonicalReaders
    (runs : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing w n) raw t, PrefixFinishRun sa (S(ok,raw,t)) (pr(ok,raw,t)) control fieldWidth bodyCap
      id owner a (actual(ok,raw,t)) t (actualTape(ok,raw,t)) (A t) (p.withSubtotals raw))
    (reads : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing w n) t,
      R.pathReportReaders (N := N) (cell := cell) (B := B) slot tags x words label owner a host
        (R.sourceReportStream (src(ok))) (fun _ => 0) t)
    (counts : Fin sa.cube.teams → Fin sa.dim → ℕ)
    (numbered : physicalRow slot tags x (fun (_ : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks) => id)
      words label owner a=counts)
    (bounded : ∀ t c,counts t c<2^w) : X.ReturnedFinish p counts (fun _ => sa) A :=
  returnedFinish_of_prefixRuns sa X p slot tags x id words label owner a control fieldWidth bodyCap A
    (fun ok raw t => actual(ok,raw,t)) (fun ok raw t => R.ownersAtLayout (E(ok,raw,t)) _ host)
    (fun ok raw t => actualTape(ok,raw,t)) runs
    (fun ok raw t => R.readersAtFrame sa control fieldWidth bodyCap (frame ok raw t) slot tags x words label owner a
      host t (src(ok)) (reads ok t)) counts numbered bounded

end Canonical
end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalPrefixRuns
section
/-! # Native prefix runs on the original source, with its actual report tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger
open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyAllocation DiagonalTallyCellReports RoutingISA
open TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator RoutingISA.SignedTaskArena
open CompactMachine CellMacro.Generator NativeAssignments

set_option autoImplicit false
set_option quotPrecheck false

variable {D n w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {gen : Fragment IO} {reserve groups cap width : ℕ}
    (p : PositiveFields reserve sa.cube.n groups cap sa.cube.teams sa.dim width)
    {cell : N.Site → Fin sa.cube.cells}
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (owner : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (frame control fieldWidth bodyCap : ℕ) (A : Fin sa.cube.teams → StartupArena)
    (R : ReceivedRows (fun _ : Fin sa.cube.teams =>
      reportLayout sa.before sa.after frame control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
local notation3 (prettyPrint := false) "chart" f =>
  reportLayout sa.before sa.after f control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local notation3 (prettyPrint := false) "native(" t "," u "," pr "," src "," cc "," h ")" =>
  PrefixFinishRun sa u pr control fieldWidth bodyCap id owner a (R.atLayout (congrArg (fun f => chart f) h)) t
    (R.tapesAtLayout (congrArg (fun f => chart f) h) (fun k => (reportAssignmentEquiv (R.cells k)).symm (src k)))
    (A t) (p.withSubtotals cc)

/-- A single real team and raw prefix admit the native finish setup on
their received tape at the true public frame. This is independent of which
proof identifies the allocated frame in the final candidate. -/
def OriginalPrefixRun (t : Fin sa.cube.teams) (u : PositiveTeam sa.id gen n w) (pr : u.Prefix)
    (src : ∀ k,ReportAssignments (R.cells k)) (cc : Fin (sa.cube.teams*sa.dim*width) → Bool) : Prop :=
  ∃ h : frame=(u.pub 0).val,Nonempty (native(t,u,pr,src,cc,h))

/-- Select the genuine run at the assigned frame equality. -/
theorem originalPrefixRun_at (t : Fin sa.cube.teams) (u : PositiveTeam sa.id gen n w) (pr : u.Prefix)
    (src : ∀ k,ReportAssignments (R.cells k)) (cc : Fin (sa.cube.teams*sa.dim*width) → Bool)
    (ok : OriginalPrefixRun sa p id owner a frame control fieldWidth bodyCap A R t u pr src cc)
    (h : frame=(u.pub 0).val) : Nonempty (native(t,u,pr,src,cc,h)) := by
  obtain ⟨_,run⟩ := ok
  exact run

/-- Every canonical subtotal candidate obtains its execution certificate from
the source run on that same returned report and the same prepared prefix. -/
noncomputable def prefixRunsOfOriginalReturns
    (X : UncheckedCandidate sa.id gen n w sa.cube.teams sa.dim width)
    (proposal : NativeReports X.assigned → ∀ k,ReportAssignments (R.cells k))
    (original : ∀ (r : NativeReports X.assigned) cc t,
      OriginalPrefixRun sa p id owner a frame control fieldWidth bodyCap A R t (X.team r cc t)
        ((X.candidate r cc).1 t) (proposal r) cc)
    (fr : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing w n) cc t,
      frame=((X.team (canonicalReports X.assigned ok) cc t).pub 0).val)
    (ok : ∀ u c,c∈X.assigned u → c.Passing w n) (cc : Fin (sa.cube.teams*sa.dim*width) → Bool)
    (t : Fin sa.cube.teams) :
    let r := canonicalReports X.assigned ok
    native(t,X.team r cc t,(X.candidate r cc).1 t,proposal r,cc,fr ok cc t) := by
  let r := canonicalReports X.assigned ok
  exact Classical.choice (originalPrefixRun_at sa p id owner a frame control fieldWidth bodyCap A R
    t (X.team r cc t) ((X.candidate r cc).1 t) (proposal r) cc (original r cc t) (fr ok cc t))

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportCutLayoutCast
section
/-! # Restoring original report assignments at the actual processor frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM DiagonalTallyCellReports DiagonalTallyAllocation RoutingISA
open RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep

variable {T C : ℕ} {l l' : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)

/-- Carry the same finite assignment at every physical cell across the
equality identifying the common chart and the installed processor frame. -/
def assignmentsAtLayout (h : l=l') (src : ∀ u, ReportAssignments (R.cells u)) :
    ∀ u, ReportAssignments ((R.atLayout h).cells u) := by
  cases h
  exact src

/-- Encoding commutes with changing the chart by the actual frame equality. -/
theorem tapesAtLayout_assignments (h : l=l') (src : ∀ u, ReportAssignments (R.cells u)) :
    R.tapesAtLayout h (fun u => (reportAssignmentEquiv (R.cells u)).symm (src u)) =
      fun u => (reportAssignmentEquiv ((R.atLayout h).cells u)).symm (R.assignmentsAtLayout h src u) := by
  cases h
  rfl

/-- The same report scanner return has the same fitted sparse continuation
when reindexed to the actual physical frame. -/
def cutAtLayout (h : l=l') (src : ∀ u, ReportAssignments (R.cells u)) (t : Fin T)
    {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (actual : Returns prepareCellReports pub mac s m) {cur : ReportCursor} {desc : ℕ}
    (cut : ReportArgumentCut actual (src t) cur desc) :
    ReportArgumentCut actual (R.assignmentsAtLayout h src t) cur desc := by
  cases h
  exact cut

/-- All installed addresses and capacity bounds belong to the same received
list after identifying the two physically equal report layouts. -/
theorem allocationAtLayout (h : l=l') (t : Fin T) {pre : BeforeTasks} {post : AfterTasks}
    {banks : CellBanks.Layout} {cur : ReportCursor}
    (alloc : ReportAllocation pre post banks l (R.cells t) cur) :
    ReportAllocation pre post banks l' ((R.atLayout h).cells t) cur := by
  cases h
  exact alloc

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end
