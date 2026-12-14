-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0126
import OAI.Fused.W0111
import OAI.Fused.B0299x0
import OAI.Fused.W0127b
import OAI.Fused.W0115
import OAI.Fused.B0294x2
import OAI.Fused.W0117
import OAI.Fused.W0092

-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeCellScalarRead
section
/-! # Scalar identifiers counted on a returning assigned signed path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries CellSparse
open scoped Classical

variable {D ns ne np C : ℕ} {P J Param Gadget : Type} [Fintype P]
    {bits' : P → ℕ} (N : Network D P bits') (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    {n d blocks b h K s : ℕ} {Team : Type}
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits')
    {H U : ℕ} (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N edgeID portID state (tags z) (scalar.toEmbedding.trans Fin.valEmbedding) (carryPred host (birthPredicate slabs mult z)))
    (q : Routed (b:=b) (s:=s) owners) (c : Fin C)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 (prettyPrint := false) "number" => scalar.toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "supply" => pathSupply N cell edgeID portID owners slot ports
local notation3 (prettyPrint := false) "size" => placedSize N state
local notation3 (prettyPrint := false) "whereAt" => (fun (_ : Routed (b:=b) (s:=s) owners) j => retainedLocation N state host slabs mult birthWidth j)
local notation3 (prettyPrint := false) "z" => extractBottom N cell siteID size owners slabs mult whereAt q raw
local notation3 (prettyPrint := false) "g" => privateWires N cell size c (raw c)
local notation3 (prettyPrint := false) "a" => privateStaging N cell size c (raw c)
local notation3 (prettyPrint := false) "here" => tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z q c g
local notation3 (prettyPrint := false) "entry" => (fun v : {v : N.Site // cell v=c} =>
  tags z v.val (localWire N cell edgeID portID owners supply q c g v) (localPort N cell edgeID portID owners supply q c v))

variable (owner : Fin ns → ℕ) (ho : ∀ v,owner (siteID v)=(cell v).val)
    (birthLocal : ∀ v, (state v).birth.Local) (schema : ∀ v, (state v).program.Schema)
    (relative : ∀ v,(state v).program.RelativeBoxes)
local notation3 (prettyPrint := false) "chunks" => fun v : {v : N.Site // cell v=c} => (here v).observations
local notation3 (prettyPrint := false) "current" => rawPath N cell edgeID state owners q raw
local notation3 (prettyPrint := false) "ntags" => numberTables param scalar (tags z)

include ho birthLocal schema relative in
/-- A genuine guarded return supplies both the site order of the native scalar
reports and their exact frequency at each number in the mathematical tagged table.
The private wire and both supplied endpoint words are read from this same routed path. -/
theorem scalarRows_of_guarded (reports : List (List ℕ)) (out : List (Bool × Option ℕ))
    (guarded : (FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID
      (fun v => (state v).program) c.val reports).guardedObservations
      (lookup (bank N cell c size g a (supply q c))) = some out) :
    (List.ofFn (NativeLedger.cellSiteOrder cell siteID owner ho c)).flatMap chunks = out ∧
      ∀ (v : {v : N.Site // cell v=c}) (j : Fin U), ((chunks v).filterMap Prod.snd).count j.val =
        (counters (ntags v.val (pathEdges slot current v.val) (fun t => ports t.val))).2 j := by
  obtain ⟨flat,nz,_⟩ := (tagged_native_cell_guard N cell siteID edgeID portID state host slabs mult birthWidth
    owners supply number tags model q c raw owner reports ho birthLocal schema relative out).mp guarded
  refine ⟨(NativeLedger.cellSiteOrder_flatMap cell siteID owner ho c chunks).trans flat,?_⟩
  intro v j
  have freq := (here v).count (nz v) (scalar.symm j)
  have eq : number (scalar.symm j) = j.val := congrArg Fin.val (scalar.apply_symm_apply j)
  rw [eq] at freq
  have same := congrArg₂ (tags z v.val) (localWire_path N cell edgeID portID state owners slot ports q raw c v)
    (localPort_path N cell edgeID portID owners slot ports q c v)
  change _ = (counters (numberEntry param scalar (tags z v.val (pathEdges slot current v.val)
    (fun t => ports t.val)))).2 j
  rw [counters_numberEntry,Finsupp.mapDomain_equiv_apply]
  exact freq.trans (congrArg (fun u => (counters u).2 (scalar.symm j)) same)

open DiagonalTallyCellReports
variable (l : ReportLayout)

include ho birthLocal schema relative in
/-- A canonical cell return gives all three per-cell inputs to the signed
finish: the sorted scalar observations, the source count directory, and the
actual reported bits read back by the public writer. -/
theorem returned_scalar_read {w n₀ : ℕ} (src : AssignedCell l) (pass : src.Passing w n₀)
    (report : ReportCell l) (canonical : report.bits=src.spelling) (refs : Fin l.gadgets → ℕ)
    (param : Param ≃ Fin l.parameters) (gadget : Gadget ≃ Fin l.gadgets)
    (ok : ∀ witness, TagModels N edgeID portID state (tags witness) (gadget.toEmbedding.trans Fin.valEmbedding)
      (carryPred host (birthPredicate slabs mult witness)))
    (old : src.initial=FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID
      (fun v => (state v).program) c.val src.initial.reportedCounts)
    (initial : src.pre=bank N cell c size g a (supply q c))
    (prefixSize : report.privateWires+report.supplied=src.privateWires+src.boundary.length) :
    ∃ read : NativeLedger.CellRead {v : N.Site // cell v=c} l.gadgets,
      read.directory=src.initial ∧ read.bank=lookup (src.pre++report.bits) ∧
      read.directory.reportedCounts=countFields (report.privateWires+report.supplied) l.gadgets l.countWidth ∧
      (∀ gid j, report.counts gid j=read.bank (report.privateWires+report.supplied+gid.val*l.countWidth+j.val)) ∧
      ∀ v j, ((read.observed v).filterMap Prod.snd).count j.val=
        (counters ((numberTables param gadget (tags z)) v.val (pathEdges slot current v.val)
          (fun t => ports t.val))).2 j := by
  let obs := fun v : {v : N.Site // cell v=c} => (tagReadAt N cell edgeID portID state host slabs mult owners supply
    (gadget.toEmbedding.trans Fin.valEmbedding) tags ok z q c g v).observations
  have guard := pass.seen []
  simp only [List.append_nil] at guard
  rw [initial] at guard
  have native := congrArg (fun dir : Directory => dir.guardedObservations (lookup (bank N cell c size g a (supply q c)))) old
  have facts := scalarRows_of_guarded N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports
    param gadget tags ok q c raw owner ho birthLocal schema relative src.initial.reportedCounts src.observations
    (native.symm.trans guard)
  have parts := (NativeLedger.cellSiteOrder_flatMap cell siteID owner ho c obs).symm.trans facts.1
  let read := NativeLedger.returnedCellRead cell siteID owner ho c src pass report canonical obs parts refs
  have h := NativeLedger.returnedCellRead_fields cell siteID owner ho c src pass report canonical obs parts refs prefixSize
  exact ⟨read,rfl,rfl,h.1,h.2,facts.2⟩

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedCandidateSiteSelection
section
/-! # Choosing a real signed candidate site while retaining the deployed words and geometry -/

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
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin ar.cells}
    {recv : A → Fin ar.cells} {amount : A → ℕ}

local notation3 (prettyPrint := false) "Site₀" => CandidateSite (X:=X) ar D pp lp word owner decl group
  frame base pins fields f guess pub mac reg mem host key sizes N cell recv amount

/-- The selected site's public operands are the ones of the deployed machine.
The pre-epoch state and charged cost are those of the named frozen geometry
return; its complete packet data can be used on exactly these registers and RAM. -/
structure CandidateSite.OnReturn (chosen : CandidateSite (X:=X) ar D pp lp word owner decl group
    frame base pins fields f guess pub mac reg mem host key sizes N cell recv amount)
    (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ) (preRegs : Bank w) (preMem : Memory w) (used charged : ℕ) : Prop where
  oldWords : chosen.old=old
  first : chosen.fresh=fresh
  gateCount : chosen.gates=gates
  outputCount : chosen.outputs=outputs
  fieldWidth : chosen.width=width
  stripeOffset : chosen.off=off
  stripeLength : chosen.ell=ell
  controlBase : chosen.control=controls
  copiedProfile : chosen.profile=profile
  copiedClaims : chosen.claims=claims
  padding : chosen.pad=pad
  geometryRegs : chosen.geometryRegs=preRegs
  geometryMemory : chosen.geometry=preMem
  pinCost : chosen.used=used
  geometryCost : chosen.profileCost=charged

/-- Recover the signed raw guard on the original placement arrays read from
the middle RAM. Only occupied original and live keys enter the decoded table. -/
theorem CandidateSite.original_input (chosen : Site₀) {privatePairs livePairs : ℕ → ℕ × ℕ}
    (physical : SlottedWriter ar D privatePairs livePairs pins pub chosen.middle base host key sizes)
    (reference : Directory.BankPlacement D pp lp I host key sizes)
    (keys : ∀ k, physical.placement.key k=reference.key k) :
    PinnedRawInput (ar:=ar) (D:=D) (pp:=privatePairs) (lp:=livePairs) (pub:=pub) (slotted:=chosen.middle) (base:=base)
      f chosen.old chosen.fresh chosen.gates chosen.outputs chosen.width chosen.off chosen.ell chosen.control
      chosen.profile chosen.claims chosen.pad word R X :=
  chosen.input.commonPlacement (physical.placement.directory_eq reference keys physical.destinations).symm

set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

/-- Retain one specific bare pin and its originating frozen profile, selecting
the directory/epoch returns from the real standalone scan. The input is the
public return of the deployed raw writer before it tests the stated eligibility. -/
theorem CandidateSite.of_checked_scan (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (profile : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (preRegs : Bank w) (preMem : Memory w) (used charged : ℕ)
    (origin : (pub 0).val=frame) (space : f.Fits w (pub 0).val) {allowed : Prop}
    (valid : declarationInRange word) (eligible : allowed)
    (returned : ∃ (epoch : Returns epochPlacement pub mac reg mem)
      (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2) (mid : Memory w)
      (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac preRegs preMem),
      let l := LabelIndex.layout frame (readings scan.val.2.2)
      epoch.val.2.2=mid ∧ published.val.2.2=Directory.ISA.publish mid (pub 0).val base (D.directory pp lp) ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧
      used+traceCost epoch.val.1+traceCost published.val.1≤charged+deliveryScanTicks D.entries D.teams D.sites ∧
      scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks D.entries D.teams D.sites ∧
      ProfileRouteInputs fields f pub guess published.val.2.2 ∧ fields.header.length=(pub 0).val ∧
      (∀ count,TablePointers (ar.table frame count) (readings published.val.2.2)) ∧
      Nonempty (SlottedWriter ar D pp lp pins pub mid base host key sizes) ∧
      PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=mid) (base:=base)
        f old fresh gates outputs width off ell controls profile claims pad word R X ∧
      PublishedRowPlacement N cell recv amount (pub 0).val scan.val.2.2 ∧
      (declarationInRange word → allowed → Nonempty (HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac
        scan.val.2.1 scan.val.2.2)) ∧
      l.cells=ar.cells ∧ l.cableCount=ar.cables ∧ l.deliveryCount=(D.directory pp lp).length ∧ l.labels=ar.alphabet) :
    ∃ site : Site₀, site.OnReturn old fresh gates outputs width off ell controls profile claims pad preRegs preMem used charged := by
  obtain ⟨e,p,mid,scan,first,last,empty,paid,same,scanCost,source,len,points,⟨placement⟩,raw,rows,make,dims⟩ := returned
  obtain ⟨W⟩ := make valid eligible
  have image := congrArg Prod.snd same
  rw [image] at rows dims
  rw [same] at W
  exact ⟨{ epoch := e
           published := p
           middle := mid
           epochMemory := first
           actual := last
           empty := empty
           used := used
           profileCost := charged
           cost := paid
           origin := origin
           sources := source
           fieldLength := len
           pointers := points
           space := space
           placement := placement
           old := old
           fresh := fresh
           gates := gates
           outputs := outputs
           width := width
           off := off
           ell := ell
           control := controls
           profile := profile
           claims := claims
           pad := pad
           input := raw
           rows := rows
           geometryRegs := preRegs
           geometry := preMem
           scan := scan
           scanState := same
           scanCost := scanCost
           dimensions := dims
           receipt := W }, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedSelectedCandidates
section
/-! # The all-exterior frame from the frozen profile of an eligible signed candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open BorderVNP.Cube Physical Tally JointHeader PackedHistoryCircuit LocalRow Crossing

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (len : header.length=skeleton.header)
    (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (group : Fin ar.header.d → Fin (R+1))
    (word : Broadcast ar.n ar.header.d ar.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)

local notation3 (prettyPrint := false) "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1))
  (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

include len in
/-- Assemble the inverse on an admitted broadcast before choosing any joint preparation. The
per-pin predicates retain the complete source geometry and literal words of the original
return. A zero-payload physical exterior supplies the calibration reference. -/
theorem signed_selected_candidates {α ξ : ℝ} {scale : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    {I : Type*} [Fintype I] (host : I → Fin ar.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {D₀ : ℕ} {P A : Type*} {bits : P → ℕ} (N : Network D₀ P bits) (cell : N.Site → Fin ar.cells)
    (recv : A → Fin ar.cells) (amount : A → ℕ)
    (P₀ : (x : X) → (u : Fin (R+1)) → SignedPrep.CandidateSite («X»:=TeamScales.exterior ξ r scale) ar D pp lp word owner decl group
      frame receivingBase (PL u) (G.processorFields u pin x.val (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u) (reg x u) (mem x u)
      host key sizes N cell recv amount → Prop)
    (perPin : ∀ (x : X) u, ∃ s, P₀ x u s)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count≤ar.header.header)
    (copied : ∀ x : X,ReturnedHeaders G pin x.val skeleton w)
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (teams : D.teams=R+1)
    (literalRoom : D.literal ≤ TeamScales.literal α scale) (headRoom : (skeleton.header:ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (valid : declarationInRange word) :
    ∃ site : ∀ (x : X) (u : Fin (R+1)), SignedPrep.CandidateSite («X»:=TeamScales.exterior ξ r scale) ar D pp lp word owner decl group
      frame receivingBase (PL u) (G.processorFields u pin x.val (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u) (reg x u) (mem x u)
      host key sizes N cell recv amount,
      (∀ x u,P₀ x u (site x u)) ∧
      ∃ (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header),
      let back := (HeaderExterior.changeLayout skeleton wire same header).symm
      let W := fun (x : HeaderExterior wire header) u => (site (back x) u).receipt
      ∃ F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back),
        PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb
          (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) (fun x u => (site (back x) u).epoch)
          (fun x u => (site (back x) u).published) (fun x u => (W x u).endReg)
          (fun x u => (W x u).out) (fun x u => (W x u).events) (fun x u => (W x u).history) F := by
  choose site physical using perPin
  let x₀ : X := ⟨JointHeader.exterior skeleton header len (fun _ _ _ => false),
    fun block => JointHeader.observed_exterior skeleton header len _ block⟩
  exact ⟨site,physical,signed_candidate_frame G skeleton header len ar D pp lp pin guess dst ib hb sb frame
    receivingBase owner group word pub mac reg mem fit host key sizes N cell recv amount site subRoom copied x₀
    processors literal teams literalRoom headRoom valid⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateFieldReturn
section
/-! # Retaining a candidate's actual return at its physical processor fields -/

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
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin ar.cells}
    {recv : A → Fin ar.cells} {amount : A → ℕ}

local notation3 (prettyPrint := false) "Site₀" => CandidateSite (X:=X) ar D pp lp word owner decl group
  frame base pins fields f guess pub mac reg mem host key sizes N cell recv amount

/-- The pin return's equality of layouts and heterogeneous equality of
processor fields put the candidate on the physical wiring. The witness carries
the registers, memory and observation of the original return. -/
theorem CandidateSite.reindex_fields_return
    {actualPins : Pins.Layout} (actualFields : Pins.ProcessorFields actualPins)
    (shape : pins=actualPins) (same : HEq fields actualFields)
    {T : Type*} {old : Fin 81 → Word w} {fresh gates outputs width off ell controls : ℕ}
    {profile : List Bool} {claims : List (List Bool)} {pad used : ℕ}
    {preRegs : T → Bank w} {preMem : T → Memory w} {charged : T → ℕ} {physical : T → Prop}
    (received : ∃ (t : T) (s : Site₀), s.OnReturn old fresh gates outputs width off ell controls profile claims
      pad (preRegs t) (preMem t) used (charged t) ∧ physical t) :
    ∃ (t : T) (s : CandidateSite (X:=X) ar D pp lp word owner decl group frame base actualPins actualFields
      f guess pub mac reg mem host key sizes N cell recv amount), s.OnReturn old fresh gates outputs width off ell
        controls profile claims pad (preRegs t) (preMem t) used (charged t) ∧ physical t := by
  cases shape
  obtain rfl := eq_of_heq same
  exact received

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateLayoutReturn
section
/-! # Reading a returned native site at an equal calibrated cube layout -/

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
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin ar.cells}
    {recv : A → Fin ar.cells} {amount : A → ℕ}

local notation3 (prettyPrint := false) "Site₀" => CandidateSite (X:=X) ar D pp lp word owner decl group
  frame base pins fields f guess pub mac reg mem host key sizes N cell recv amount

/-- Transport the actual site and its measured return before the common frame is
selected. The observed RAM, chronological trace and accompanying statement remain
indexed by the original physical return. -/
theorem CandidateSite.reindex_return (br : CubeArena.Layout) (layout : ar=br)
    {T : Type*} {old : Fin 81 → Word w} {fresh gates outputs width off ell controls : ℕ}
    {profile : List Bool} {claims : List (List Bool)} {pad used : ℕ} {preRegs : T → Bank w} {preMem : T → Memory w}
    {charged : T → ℕ} {physical : T → Prop}
    (received : ∃ (t : T) (s : Site₀), s.OnReturn old fresh gates outputs width off ell controls profile claims
      pad (preRegs t) (preMem t) used (charged t) ∧ physical t) :
    ∃ (t : T) (s : CandidateSite (X:=X) br D pp lp
      (cast (congrArg (fun a : CubeArena.Layout => Broadcast a.n a.header.d a.header.cap) layout) word) owner
      (cast (congrArg (fun a : CubeArena.Layout => LengthDeclaration a.n a.header.d) layout) decl)
      (cast (congrArg (fun a : CubeArena.Layout => Fin a.header.d → Fin (R+1)) layout) group)
      frame base pins fields f guess pub mac reg mem
      (cast (congrArg (fun a : CubeArena.Layout => I → Fin a.cells) layout) host) key sizes N
      (cast (congrArg (fun a : CubeArena.Layout => N.Site → Fin a.cells) layout) cell)
      (cast (congrArg (fun a : CubeArena.Layout => A → Fin a.cells) layout) recv) amount),
      s.OnReturn old fresh gates outputs width off ell controls profile claims
        pad (preRegs t) (preMem t) used (charged t) ∧ physical t := by
  cases layout
  exact received

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateLibraryReturn
section
/-! # Retaining a candidate's actual return at the installed instruction library -/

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
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin ar.cells}
    {recv : A → Fin ar.cells} {amount : A → ℕ}

local notation3 (prettyPrint := false) "Site₀" => CandidateSite (X:=X) ar D pp lp word owner decl group
  frame base pins fields f guess pub mac reg mem host key sizes N cell recv amount

/-- Changing the name of the installed native library preserves both the writer's
RAM return and the physical observations of the same trace. -/
theorem CandidateSite.reindex_library_return {installed : TeamOpcode.Macros w 8}
    (same : mac=installed)
    {T : Type*} {old : Fin 81 → Word w} {fresh gates outputs width off ell controls : ℕ}
    {profile : List Bool} {claims : List (List Bool)} {pad used : ℕ}
    {preRegs : T → Bank w} {preMem : T → Memory w} {charged : T → ℕ} {physical : T → Prop}
    (received : ∃ (t : T) (s : Site₀), s.OnReturn old fresh gates outputs width off ell controls profile claims
      pad (preRegs t) (preMem t) used (charged t) ∧ physical t) :
    ∃ (t : T) (s : CandidateSite (X:=X) ar D pp lp word owner decl group frame base pins fields f guess
      pub installed reg mem host key sizes N cell recv amount), s.OnReturn old fresh gates outputs width off ell
        controls profile claims pad (preRegs t) (preMem t) used (charged t) ∧ physical t := by
  cases same
  exact received

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedCandidateFrameTerm
section
/-! # The original preparation frame on all returned candidate sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term TeamContraction TeamContraction.ProcessorSlots
open RoutingISA.Evaluator

private def frameHead (type : Expr) (head : Name) : MetaM Expr := do
  let some op ← whnfUntil type head | throwError "expected the observed {head}"
  return op

private def frameHeadPairs (model actual : Expr) : Array (FVarId × Expr) :=
  (model.getAppArgs.zip actual.getAppArgs).filterMap fun (x,v) =>
    if x.isFVar then some (x.fvarId!,v) else none

private def frameLevels (lhs rhs : Expr) : List (Name × Level) :=
  (lhs.getAppFn.constLevels!.zip rhs.getAppFn.constLevels!).filterMap fun (a,b) =>
    match a with
    | .param n => some (n,b)
    | _ => none

/-- Form the actual selected preparation frame from the candidate sites
already returned for each source exterior and team. -/
syntax "plannerCandidateFrame% " term:max term:max term:max term:max term:max term:max
    term:max term:max term:max term:max term:max term:max term:max term:max term:max term:max
    term:max term:max term:max term:max : term

elab_rules : term
  | `(plannerCandidateFrame% $wiring $layout $header $width $pin $guess $dst $ib $hb $sb $fit $per
       $room $copies $processors $literal $teams $literalRoom $headRoom $valid) => do
    let lctx ← getLCtx
    let instances ← getLocalInstances
    let arg (stx : Syntax) (type : Option Expr := none) : TermElabM Expr :=
      withLCtx lctx instances (Term.elabTerm stx type)
    let G ← arg wiring
    let limits ← arg fit
    let sites ← arg per
    let geo ← frameHead (← inferType G) ``Wiring
    let bound ← frameHead (← inferType limits) ``RouteTableInputs
    let theoremInfo ← getConstInfo ``signed_selected_candidates
    forallTelescope theoremInfo.type fun ps _ => do
      let mut fields := #[]
      let mut us := []
      let mut property := none
      for p in ps do
        let name ← p.fvarId!.getUserName
        if name == `G || name == `fit then
          let real := if name == `G then geo else bound
          let pattern ← frameHead (← inferType p) real.getAppFn.constName?.get!
          fields := fields ++ frameHeadPairs pattern real
          us := frameLevels pattern real ++ us
        if name == `perPin then
          -- Read the property and the four initial memory functions on the very
          -- same exterior and team as the supplied candidate.
          let (more,levels,pred) ← forallBoundedTelescope (← inferType p) (some 2) fun _ prop => do
            let ex ← frameHead prop ``Exists
            let formal ← frameHead ex.getAppArgs[0]! ``SignedPrep.CandidateSite
            forallBoundedTelescope (← inferType sites) (some 2) fun actual body => do
              let witness ← frameHead body ``Exists
              let physical ← frameHead witness.getAppArgs[0]! ``SignedPrep.CandidateSite
              let mut found := frameHeadPairs formal physical
              for (f,v) in formal.getAppArgs.zip physical.getAppArgs do
                let fvar := f.getAppFn
                if fvar.isFVar && f.getAppNumArgs == 2 then
                  found := found.push (fvar.fvarId!, ← mkLambdaFVars actual v)
              let keep ← mkLambdaFVars actual witness.getAppArgs[1]!
              return (found,frameLevels formal physical,keep)
          fields := fields ++ more
          us := levels ++ us
          property := some pred
      let levels ← theoremInfo.levelParams.mapM fun n => do
        let some (_,u) := us.find? (·.1 == n) | throwError "missing site universe {n}"
        return u
      let mut op := Lean.mkConst theoremInfo.name levels
      let mut type ← inferType op
      for p in ps do
        let name ← p.fvarId!.getUserName
        let value ← match name with
          | `G => pure G | `skeleton => arg layout | `header => arg header | `len => arg width
          | `pin => arg pin | `guess => arg guess | `dst => arg dst
          | `ib => arg ib | `hb => arg hb | `sb => arg sb
          | `fit => pure limits | `perPin => pure sites | `P₀ => pure property.get!
          | `subRoom => arg room | `copied => arg copies
          | `processors => arg processors (some type.bindingDomain!)
          | `literal => arg literal (some type.bindingDomain!)
          | `teams => arg teams (some type.bindingDomain!)
          | `literalRoom => arg literalRoom | `headRoom => arg headRoom | `valid => arg valid
          | _ => do
            let some (_,v) := fields.find? (·.1 == p.fvarId!) | throwError "missing physical frame input {name}"
            pure v
        op := mkApp op value
        type := type.bindingBody!.instantiate1 value
      return op

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidatePublicBank
section
/-! # The same signed candidate under its observed public registers -/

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
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin ar.cells}
    {recv : A → Fin ar.cells} {amount : A → ℕ}

/-- Express the returned candidate under the public words and macro table
recorded in the physical team's history. -/
noncomputable def CandidateSite.rebankPublic (s : CandidateSite (X:=X) ar D pp lp word owner decl group frame base pins fields f guess
      pub mac reg mem host key sizes N cell recv amount) {front : Arg → Word w} {routines : TeamOpcode.Macros w 8}
    (hpub : front=pub) (hmac : routines=mac) : CandidateSite (X:=X) ar D pp lp word owner decl group frame base pins fields f guess
      front routines reg mem host key sizes N cell recv amount := by
  cases hpub
  cases hmac
  exact s

variable (s : CandidateSite (X:=X) ar D pp lp word owner decl group frame base pins fields f guess
      pub mac reg mem host key sizes N cell recv amount) {front : Arg → Word w} {routines : TeamOpcode.Macros w 8}
    (hpub : front=pub) (hmac : routines=mac)

/-- Reindexing a processor leaves all original and shared memory observations
available at their attained addresses. -/
theorem CandidateSite.rebankPublic_fields :
    let a := s.rebankPublic hpub hmac
    a.geometry=s.geometry ∧ a.middle=s.middle ∧ a.old=s.old ∧ a.control=s.control ∧
    a.receipt.history.dataInput=s.receipt.history.dataInput ∧
    a.receipt.history.sharedInput=s.receipt.history.sharedInput := by
  cases hpub
  cases hmac
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The original cost, geometry return, and all copied header fields still
belong to this processor after identifying its public registers. -/
theorem CandidateSite.rebankPublic_onReturn {old : Fin 81 → Word w} {fresh gates outputs width off ell controls : ℕ}
    {profile : List Bool} {claims : List (List Bool)} {pad : ℕ} {preRegs : Bank w} {preMem : Memory w}
    {used charged : ℕ} (attained : s.OnReturn old fresh gates outputs width off ell controls profile claims pad
      preRegs preMem used charged) :
    (s.rebankPublic hpub hmac).OnReturn old fresh gates outputs width off ell controls profile claims pad
      preRegs preMem used charged := by
  cases hpub
  cases hmac
  exact attained

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateOriginalHostTables
section
/-! # Host-source arguments on a returned processor's own published directory -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM TeamContraction JointHeader Packing BorderVNP.Cube Physical LocalRow
open PackedHistoryCircuit Crossing

variable {w R X : ℕ} {ar : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {frame base : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin ar.cells}
    {recv : A → Fin ar.cells} {amount : A → ℕ}

private theorem receipt_at_published {m m' : Memory w} {s : Bank w}
    (receipt : HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac s m)
    (same : m=m') :
    ∃ issued : HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac s m',
      issued.history.sharedInput=receipt.history.sharedInput := by
  subst m'
  exact ⟨receipt,rfl⟩

/-- On an attained site, the processor's source, slotted writer, raw header
input and issued writer all use its own native publication. The receipt at
that memory retains the complete shared input of the original writer. -/
theorem CandidateSite.onReturnHostInputs
    (site : CandidateSite (X:=X) ar D pp lp word owner decl group frame base pins fields f guess
      pub mac reg mem host key sizes N cell recv amount)
    {old : Fin 81 → Word w} {fresh gates outputs width off ell controls : ℕ}
    {profile : List Bool} {claims : List (List Bool)} {padding : ℕ}
    {preRegs : Bank w} {preMem : Memory w} {used charged : ℕ}
    (attained : site.OnReturn old fresh gates outputs width off ell controls profile claims padding
      preRegs preMem used charged) :
    let published := Directory.ISA.publish site.middle (pub 0).val base (D.directory pp lp)
    ProfileRouteInputs fields f pub guess published ∧
      Nonempty (SlottedWriter ar D pp lp pins pub site.middle base host key sizes) ∧
      PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=site.middle) (base:=base)
        f old fresh gates outputs width off ell controls profile claims padding word R X ∧
      site.published.val.2.2=published ∧
      ∃ issued : HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac site.published.val.2.1 published,
        issued.history.sharedInput=site.receipt.history.sharedInput := by
  intro published
  have raw := site.input
  rw [attained.oldWords,attained.first,attained.gateCount,attained.outputCount,attained.fieldWidth,attained.stripeOffset,
    attained.stripeLength,attained.controlBase,attained.copiedProfile,attained.copiedClaims,attained.padding] at raw
  have source := site.sources
  rw [site.actual] at source
  exact ⟨source,⟨site.placement⟩,raw,site.actual,receipt_at_published site.receipt site.actual⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateFrameBuilders
section
/-! # The observed report builders for one admitted broadcast's actual writer frame -/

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


set_option maxHeartbeats 1800000 in
/-- The common-frame calibration and every required shared scanner word are
read from the selected candidate's own pinned history. The minimum follows
from its admitted broadcast. A single choice retains both the mathematical
row agreement and the actual scanner runs on every matching raw exterior. -/
theorem signedCandidateFrameBuilders
    (site : ∀ (x : X) u, CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin x.val (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount)
    (F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back))
    (proj : PreparationFrame.WriterProjection G wire ar D pp lp owner decl grp frame header pin guess dst ib hb sb
      (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) (fun x u => (site (back x) u).epoch)
      (fun x u => (site (back x) u).published) (fun x u => (site (back x) u).receipt.endReg) (fun x u => (site (back x) u).receipt.out)
      (fun x u => (site (back x) u).receipt.events) (fun x u => (site (back x) u).receipt.history) F)
    (fixed : Block (R+1)) (template : Frame) (S : SourceReports ar own)
    (signed : ∀ (x : X) u, ∃ (old : Fin 81 → Word w) (origin edges cells pinned subtotal : ℕ),
      (site x u).old=routingExtension (task.extension pinned u.val subtotal old) D origin edges cells)
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R volume task.cube.header.blocks task.cube.b task.cube.K task.cube.h label recv amount word)
    (axes : task.cube.header.a=task.cube.n+1) (space : task.after.packed≤2^w)
    (values : CubeConstants.valueBound task.id<2^w) (room : task.cube.ReplayRoom w frame)
    (copies : 1≤task.cube.K) (afterOwned : F.AfterOwned task fixed label recv amount template count S) :
    ∃ B : F.Builders fixed task.id own, F.SourceAgreement fixed S B ∧
      F.ObservedBuilders fixed task.id own template total B := by
  have shared (x : HeaderExterior wire header) (u : Fin (R+1)) :
      SharedCubeWords task decl F.group u.val (readings ((pub ∘ back) x u)) (F.source x u) count := by
    let z := site (back x) u
    obtain ⟨old,origin,edges,cells,pinned,subtotal,installed⟩ := signed (back x) u
    have boot := z.input
    rw [show z.old=routingExtension (task.extension pinned (BF u).team subtotal old) D origin edges cells from installed] at boot
    rw [proj.groupNumber]
    exact z.receipt.shared_cube_words task z.placement (BF u) old origin edges cells pinned subtotal z.fresh z.gates
      z.outputs z.width z.off z.ell z.control z.profile z.claims z.pad word z.actual boot valid axes space (proj.image x u)
  have least : (decl).1=firstMinimum (fun j => ∑ pair,(decl).2 pair j) := by
    apply Fin.ext
    simpa only [Fin.ofNat,Fin.val_mk,Nat.mod_eq_of_lt valid.1,declaredMinimum] using allowed.1
  exact F.signedReportBuilders task fixed label recv amount template frame count S proj.shared proj.table
    (fun x u => (site (back x) u).origin) space values room shared proj.groupNumber least copies afterOwned

variable {α ξ : ℝ} {scale : ℕ}
local notation3 (prettyPrint := false) "siteAt(" x "," u ")" =>
  CandidateSite («X»:=TeamScales.exterior ξ r scale) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin (Subtype.val x) (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount

set_option maxHeartbeats 2600000 in
/-- From independently attained pin sites, select the common layout and
construct its observed signed builders for the admitted raw header. The
physical reports on that frame can refer to every site's retained evidence. -/
theorem signedAdmittedCandidate (len : header.length=skeleton.header)
    (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    (P₀ : (x : X) → (u : Fin (R+1)) → siteAt(x,u) → Prop) (perPin : ∀ x u, ∃ z, P₀ x u z)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count≤task.cube.header.header)
    (copied : ∀ x : X, ReturnedHeaders G pin x.val skeleton w)
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (teams : D.teams=R+1)
    (literalRoom : D.literal≤TeamScales.literal α scale) (headRoom : (skeleton.header:ℝ)≤r*(scale:ℝ)^(24/25:ℝ))
    (fixed : Block (R+1)) (template : Frame) (S : SourceReports ar own)
    (signed : ∀ (x : X) (u : Fin (R+1)) (z : siteAt(x,u)), P₀ x u z →
      ∃ (old : Fin 81 → Word w) (origin edges cells pinned subtotal : ℕ),
        z.old=routingExtension (task.extension pinned u.val subtotal old) D origin edges cells)
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R (TeamScales.exterior ξ r scale) task.cube.header.blocks task.cube.b task.cube.K task.cube.h
      label recv amount word)
    (axes : task.cube.header.a=task.cube.n+1) (space : task.after.packed≤2^w)
    (values : CubeConstants.valueBound task.id<2^w) (room : task.cube.ReplayRoom w frame) (copies : 1≤task.cube.K)
    (after : ∀ z : (x : X) → (u : Fin (R+1)) → siteAt(x,u), (∀ x u, P₀ x u (z x u)) →
      ∀ (wire₀ : WireLayout (R+1) r link) (h : wire₀.header=skeleton.header),
      let previous := (HeaderExterior.changeLayout skeleton wire₀ h header).symm
      ∀ F : PreparationFrame G wire₀ ar decl header pin (pub ∘ previous) (mac ∘ previous) (reg ∘ previous) (mem ∘ previous),
        PreparationFrame.WriterProjection G wire₀ ar D pp lp owner decl grp frame header pin guess dst ib hb sb
          (pub ∘ previous) (mac ∘ previous) (reg ∘ previous) (mem ∘ previous) (fun x u => (z (previous x) u).epoch)
          (fun x u => (z (previous x) u).published) (fun x u => (z (previous x) u).receipt.endReg)
          (fun x u => (z (previous x) u).receipt.out) (fun x u => (z (previous x) u).receipt.events)
          (fun x u => (z (previous x) u).receipt.history) F → F.AfterOwned task fixed label recv amount template count S) :
    ∃ (wire₀ : WireLayout (R+1) r link) (h : wire₀.header=skeleton.header),
      let previous := (HeaderExterior.changeLayout skeleton wire₀ h header).symm
      ∃ (F : PreparationFrame G wire₀ ar decl header pin (pub ∘ previous) (mac ∘ previous) (reg ∘ previous) (mem ∘ previous))
        (B : F.Builders fixed task.id own), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed task.id own template total B ∧
          ∃ z : (x : X) → (u : Fin (R+1)) → siteAt(x,u), (∀ x u, P₀ x u (z x u)) ∧
            PreparationFrame.WriterProjection G wire₀ ar D pp lp owner decl grp frame header pin guess dst ib hb sb
              (pub ∘ previous) (mac ∘ previous) (reg ∘ previous) (mem ∘ previous) (fun x u => (z (previous x) u).epoch)
              (fun x u => (z (previous x) u).published) (fun x u => (z (previous x) u).receipt.endReg)
              (fun x u => (z (previous x) u).receipt.out) (fun x u => (z (previous x) u).receipt.events)
              (fun x u => (z (previous x) u).receipt.history) F := by
  obtain ⟨z,paid,wire₀,h,F,proj⟩ := signed_selected_candidates G skeleton header len ar D pp lp pin guess dst ib hb sb
    frame receivingBase owner grp word pub mac reg mem fit host key sizes N cell recv amount P₀ perPin subRoom copied
    processors literal teams literalRoom headRoom valid
  obtain ⟨B,source,observed⟩ := signedCandidateFrameBuilders G skeleton header task D pp lp pin guess dst ib hb sb frame
    receivingBase owner word pub mac reg mem host key sizes N cell label recv amount wire₀ h z F proj fixed template S
    (fun x u => signed x u (z x u) (paid x u)) valid allowed axes space values room copies (after z paid wire₀ h F proj)
  exact ⟨wire₀,h,F,B,source,observed,z,paid,proj⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidatePlannerReturnTerm
section
/-! # The same candidate return on the planner layout and library -/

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
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin ar.cells}
    {recv : A → Fin ar.cells} {amount : A → ℕ}

local notation3 (prettyPrint := false) "Site₀" => CandidateSite (X:=X) ar D pp lp word owner decl group
  frame base pins fields f guess pub mac reg mem host key sizes N cell recv amount

/-- The planner reads the same return at the installed library and at its
calibrated cube layout. The chronological observation retains the original
type of native executions. -/
theorem CandidateSite.at_planner_return {installed : TeamOpcode.Macros w 8}
    (library : mac=installed) (br : CubeArena.Layout) (layout : ar=br)
    {T : Type*} {old : Fin 81 → Word w} {fresh gates outputs width off ell controls : ℕ}
    {profile : List Bool} {claims : List (List Bool)} {pad used : ℕ} {preRegs : T → Bank w} {preMem : T → Memory w}
    {charged : T → ℕ} {physical : T → Prop}
    (received : ∃ (t : T) (s : Site₀), s.OnReturn old fresh gates outputs width off ell controls profile claims
      pad (preRegs t) (preMem t) used (charged t) ∧ physical t) :
    ∃ (t : T) (s : CandidateSite (X:=X) br D pp lp
      (cast (congrArg (fun a : CubeArena.Layout => Broadcast a.n a.header.d a.header.cap) layout) word) owner
      (cast (congrArg (fun a : CubeArena.Layout => LengthDeclaration a.n a.header.d) layout) decl)
      (cast (congrArg (fun a : CubeArena.Layout => Fin a.header.d → Fin (R+1)) layout) group)
      frame base pins fields f guess pub installed reg mem
      (cast (congrArg (fun a : CubeArena.Layout => I → Fin a.cells) layout) host) key sizes N
      (cast (congrArg (fun a : CubeArena.Layout => N.Site → Fin a.cells) layout) cell)
      (cast (congrArg (fun a : CubeArena.Layout => A → Fin a.cells) layout) recv) amount),
      s.OnReturn old fresh gates outputs width off ell controls profile claims
        pad (preRegs t) (preMem t) used (charged t) ∧ physical t := by
  exact CandidateSite.reindex_return br layout (CandidateSite.reindex_library_return library received)

open Lean Meta Elab Term

private def expectHead (type : Expr) (head : Name) : MetaM Expr := do
  let some app ← whnfUntil type head | throwError "expected {head} in the candidate return"
  return app

private def plannerArguments (app : Expr) : MetaM (NameMap Expr) := do
  let info ← getConstInfo app.getAppFn.constName!
  forallTelescope info.type fun binders _ => do
    let mut values : NameMap Expr := {}
    for param in binders, arg in app.getAppArgs do
      let decl ← param.fvarId!.getDecl
      values := values.insert decl.userName arg
      if decl.binderInfo.isInstImplicit then values := values.insert `inventoryInstance arg
    return values

private def plannerArgument (map : NameMap Expr) (name : Name) : MetaM Expr := do
  let some out := map.find? name | throwError "missing planner return parameter {name}"
  return out

/-- Apply the two proved changes of indices using the parameters of the real
site and its return evidence. The term retains the register, RAM and charge
functions of the quantified execution. -/
elab "returnedSiteAtPlanner%" received:term:max library:term:max layout:term:max : term => do
  let received ← elabTerm received none
  let library ← elabTerm library none
  let layout ← elabTerm layout none
  let macEq ← expectHead (← inferType library) ``Eq
  let arEq ← expectHead (← inferType layout) ``Eq
  let outer ← expectHead (← inferType received) ``Exists
  let T := outer.getAppArgs[0]!
  withLocalDeclD `execution T fun t => do
    let inner ← expectHead ((mkApp outer.getAppArgs[1]! t).headBeta) ``Exists
    let siteApp ← expectHead inner.getAppArgs[0]! ``CandidateSite
    withLocalDeclD `site siteApp fun site => do
      let both ← expectHead ((mkApp inner.getAppArgs[1]! site).headBeta) ``And
      let onReturn ← expectHead both.getAppArgs[0]! ``CandidateSite.OnReturn
      let mut values ← plannerArguments siteApp
      let on ← plannerArguments onReturn
      for name in [`old,`fresh,`gates,`outputs,`width,`off,`ell,`controls,`profile,`claims,`pad,`used] do
        values := values.insert name (← plannerArgument on name)
      for name in [`preRegs,`preMem,`charged] do
        values := values.insert name (← mkLambdaFVars #[t] (← plannerArgument on name))
      values := values.insert `physical (← mkLambdaFVars #[t] both.getAppArgs[1]!)
      values := values.insert `base (← plannerArgument values `receivingBase)
        |>.insert `d (← plannerArgument values `D₀)
        |>.insert `T T |>.insert `br arEq.getAppArgs[2]! |>.insert `installed macEq.getAppArgs[2]!
        |>.insert `layout layout |>.insert `library library |>.insert `received received
      let info ← getConstInfo ``CandidateSite.at_planner_return
      forallTelescope info.type fun params _ => do
        let mut levels : NameMap Level := {}
        let mut actuals := #[]
        for param in params do
          let decl ← param.fvarId!.getDecl
          let key := if decl.binderInfo.isInstImplicit then `inventoryInstance else decl.userName
          let value ← plannerArgument values key
          actuals := actuals.push value
          if let .sort (.succ (.param u)) := decl.type then
            levels := levels.insert u (← getDecLevel value)
        let uv ← info.levelParams.mapM fun u => do
          let some v := levels.find? u | throwError "missing universe {u} of the planner return"
          return v
        return mkAppN (Lean.mkConst info.name uv) actuals

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end
