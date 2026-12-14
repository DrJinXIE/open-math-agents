-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0073
import OAI.Fused.W0045
import OAI.Computability.BorderVNP.PackedFinalTieFrame
import OAI.Fused.W0058
import OAI.Fused.W0005a
import OAI.Fused.W0027a
import OAI.Computability.BorderVNP.PackedTerminalRoutingFields
import OAI.Fused.B0346
import OAI.Fused.W0009
import OAI.Fused.W0065
import OAI.Fused.W0063
import OAI.Fused.W0047
import OAI.Fused.W0037
import OAI.Fused.W0031
import OAI.Fused.W0014b
import OAI.Fused.W0015
import OAI.Fused.W0043

-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderChosen
section
/-! # The chosen lead team's typed chart entry on a genuine signed prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open RoutingISA.Evaluator CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyMaterialize
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)

local notation "par" => pairedTableParameters (k+1) s
local notation "J" => G.Entry ⊕ ι
local notation "query" => Board.Physical par pin w J
local notation "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local notation "bits" => (par+2)*pin

/-- Build the typed chart receipt on the lead team's actual chosen finish,
starting at its real boot, its real pin choice and its checked operand rows.
Only the column sums are identified with the mathematical path tally: a
routing assignment can change which team carries an individual power bit. -/
noncomputable def readerImageOfPacketFinish {dim b h C z n sites t link inner length B : ℕ}
    {id : TableEntry dim b h C z → ℕ} {gen : Fragment IO} {Edge : Type}
    (S : PositiveTeam id gen n w) (p : S.Prefix) (ok : S.tallyReturns p)
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (teams : l.cube.teams=T+1)
    (raw subt : ℕ) (extension : Fin 81 → Word w) (W : Wiring T sites t bits link inner length Edge)
    (star : ℕ) (ext : Exterior T sites link → Bool) (row col : Fin bits → Bool)
    (f : BroadcastFrame) (off copied : ℕ) (hdr : List Bool)
    (os : List Operand) (rows : Fin (T+1) → Fin (par+Fintype.card J) → ℕ)
    (bank : Bank w) (selected : Memory w) (es : List (TeamRAM.Event w))
    (tally : Tally (Fin (T+1)) (Fin par) J B) :
    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let pins := W.pinLayout 0 A.ibase A.hbase star
    let mac := install gen n S.routines
    let ar := l.after.arenaFor os.length raw (par+Fintype.card J) (T+1) 0 subt
    BootHeaderState (W.processorFields 0 col ext A.ibase A.hbase star) f ⟨off,copied,A.dense⟩
      packet S.pub hdr S.bank S.memory →
    (S.pins p.1).val.1.flatMap TeamRAM.Event.choices=List.ofFn row →
    S.pub 20=word w start → (S.pub 0).val=A.frame →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    A.next ≤ l.cube.header.header → bits ≤ A.count → packet.entry.length*w ≤ A.copied →
    l.endAddress w u v reader.gates < 2^w → os.length ≤ l.after.bound.operands →
    ReaderKept A packet.entry.length bits S.memory (S.pins p.1).val.2.2 p.2.val.2.2 →
    Runs S.pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      (cellBank S.pub mac p.2.val.2.1 p.2.val.2.2) p.2.val.2.2 es bank selected →
    (∀ a < l.after.start, a ≠ (S.pub 0).val+35 → selected a=p.2.val.2.2 a) →
    DiagonalTallyRAM.AlignedAllocationInput ar S.pub selected os (DiagonalTallyRAM.broadcast subt rows) l.after.descriptors →
    (∀ c, ar.localRow os c.val=rows 0 c) →
    (∀ i c,rows i c<2^subt) → (∀ c, ∑ i,rows i c<2^w) →
    (∀ c, (∑ i,rows i c)=∑ i, DiagonalTallyRAM.tallyRow (tally.numberScalars (Fintype.equivFin J)) i c) →
    ReaderImage reader S.pub (S.finish p ok).val.2.2 row col tally.exponents (fun x ↦ ∑ a : Fin (T+1),tally.counts a x) := by
  intro u v start packet pins mac ar loaded tape operand frame stride extent width loop separate
    geometry index advice endFit cap before prepared keep input counts small total columns
  have pk : packet.entry.length = 6+3*reader.gates+u := payload_length ..
  have room := l.reader_room A geometry index (pk ▸ advice) endFit
  have dimEq : l.dim=par+Fintype.card J := by rw [SignedTaskArena.Layout.dim,pdim,gdim]
  obtain ⟨retained,sums⟩ := S.reader_finish p ok l A packet.entry.length bits raw _ _ 0 subt os rows
    bank selected es dimEq teams prepared keep input counts small total frame advice index geometry cap before
  apply readerImageOfTypedPacketTally reader l A pdim gdim extension W star ext row col f off copied S.pub mac
    hdr S.bank S.memory (S.finish p ok).val.2.2 (S.pins p.1) tape tally loaded operand frame room.1
    stride extent width loop separate retained room.2.1 room.2.2.1 room.2.2.2 endFit
  intro c j hj
  rw [←columns]
  exact sums c j hj

/-- Specialization to the basic signed task extension. -/
noncomputable abbrev readerImageOfFinish {dim b h C z n sites t link inner length B : ℕ}
    {id : TableEntry dim b h C z → ℕ} {gen : Fragment IO} {Edge : Type}
    (S : PositiveTeam id gen n w) (p : S.Prefix) (ok : S.tallyReturns p)
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (teams : l.cube.teams=T+1)
    (raw subt : ℕ) (old : Fin 81 → Word w) :=
  readerImageOfPacketFinish (sites := sites) (t := t) (link := link) (inner := inner) (length := length)
    (B := B) (Edge := Edge) reader S p ok l A pdim gdim teams raw subt (l.extension raw 0 subt old)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalTiePhysical
section
/-! # Final binding operands on a real sparse terminal network

The represented terminal directory supplies both absolute starts of each
equality. Its actual staging lengths and the region-end markers give the
range of every address, including the end of an empty word. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddresses CellAddressCircuit CellAddressPhysical
open ParseBatchSort VPVNP.VerifierNetwork Subdivision.Gates
open private old_ptr from OAI.Fused.W0058
open scoped Classical

variable {D np C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {s : Shape} (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
    {σ : Type*} [Fintype σ] (F : Fields s.sites s.edges np C d k w σ)
    (work : Fin s.sites → Fin w → σ) (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool)
    {x : σ → Bool}

local notation3 "aux" => fun u => (state u).size

variable (rep : Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c < 2^w)
    (hin : ∀ v, (state v).incoming = incoming N v)
    (hw : ∀ v, value (x ∘ work (rows.site v)) = (state v).work)
    (v : N.Site) (r : Placement.Row N v)
local notation3 "here" => (⟨v,rfl⟩ : {t : N.Site // cell t = cell v})
local notation3 "name" => nameOld rows ports v r
local notation3 "a" => args F work occupied portUsed x (nameOld rows ports v r)

omit [Fintype P] [Fintype σ] in
include rep in
/-- The public slot names its true site, with source-first interpretation on loops. -/
theorem named_owner : value (x ∘ F.ptr (oldEnd name)) = (F.sites (rows.site v)).val :=
  old_ptr rows ports F (Views.EndpointData.of_rep N F rows.site rows.edge ports rep) v r

omit [Fintype σ] in
include rep hin in
private theorem incoming_fit (u : N.Site) : incoming N u < 2^w := by
  have h : (state u).size < 2^w := (rep.stage u).symm.trans_lt (value_lt _)
  change (state u).work + (state u).incoming < 2^w at h
  rw [← hin u]; omega

include rep fit in
private theorem physical_read :
    value (fun j => (CellAddressViews.frame F).eval x (.inl (oldEnd name),j)) =
      Placement.physicalStart N cell (cell v) rows.edge ports state here r := by
  cases r with
  | inl e =>
    obtain ⟨e,incident⟩ := e
    by_cases hs : N.src e = v
    · subst v
      change value (fun j => (CellAddressViews.frame F).eval x (.inl (Layer.edgeEnd (rows.edge e)
        (decide (N.src e = N.src e))),j)) = _
      rw [decide_eq_true (rfl : N.src e = N.src e)]
      exact CellAddressViews.source_value N cell aux rows.site rows.edge ports F rep fit e
    · have hd := incident.resolve_left hs
      subst v
      change value (fun j => (CellAddressViews.frame F).eval x (.inl (Layer.edgeEnd (rows.edge e)
        (decide (N.src e = N.dst e))),j)) = _
      rw [decide_eq_false hs]
      exact CellAddressViews.dest_value N cell aux rows.site rows.edge ports F rep fit e
  | inr p =>
    obtain ⟨p,rfl⟩ := p
    exact CellAddressViews.port_value N cell aux rows.site rows.edge ports F rep fit p

include rep fit hin hw in
/-- The six public scalar operands contain both genuine cell addresses and the entire width. -/
theorem operands :
    a .work = siteBase N cell (cell v) rows.site aux here ∧
    a .oldBase = (state v).work ∧
    a .clip = Placement.localStart N rows.edge ports v r ∧
    a .extent = 0 ∧
    a .newBase = Placement.physicalStart N cell (cell v) rows.edge ports state here r ∧
    a .width = Placement.width N v r := by
  have ptr := named_owner rows ports cell state F rep v r
  obtain ⟨workAt,virtual,zero,physical,width⟩ := other_reads F work occupied portUsed x name
  have data := Views.EndpointData.of_rep N F rows.site rows.edge ports rep
  have localFit := incoming_fit rows ports cell state F rep hin
  refine ⟨(stage_read F work occupied portUsed x name (rows.site v) ptr).trans
    (CellAddressViews.site_value N cell aux rows.site rows.edge ports F rep fit v),
    workAt.trans ((Layer.prefix_value F work x _ _ ptr).trans (hw v)),virtual.trans ?_,zero,
    physical.trans (physical_read rows ports cell state F rep fit v r),width.trans ?_⟩
  · cases r with
    | inl e => exact Views.incident_value N F rows.site rows.edge ports data localFit v e
    | inr p => exact Views.attached_value N F rows.site rows.edge ports data localFit v p
  · cases r with
    | inl e => exact rep.edge e.val
    | inr p => exact rep.port p.val

include rep fit hin hw in
/-- No address relocation remains when this serialized row is appended to its owning site. -/
theorem command_eq :
    Layer.command a = Placement.tie N cell (cell v) rows.site rows.edge ports state here r := by
  obtain ⟨base,workAt,localAt,zero,physical,width⟩ :=
    operands rows ports cell state F work occupied portUsed rep fit hin hw v r
  simp only [Layer.command,base,workAt,localAt,zero,physical,width,zero_add,← Nat.add_assoc,Placement.tie]

include rep fit hin hw in
/-- The end of each occupied word fits the corresponding field of the serialized command. -/
theorem address_room :
    a .work + (a .oldBase+a .clip) < 2^w ∧ a .extent+a .newBase < 2^w := by
  obtain ⟨base,workAt,localAt,zero,physical,_⟩ :=
    operands rows ports cell state F work occupied portUsed rep fit hin hw v r
  have staged := Placement.stagedStart_end_le N cell (cell v) rows.site rows.edge ports state here (hin v) r
  have real := Placement.physicalStart_end_le N cell (cell v) rows.edge ports state here r
  have endFit := fit (cell v)
  dsimp only at staged real
  rw [base,workAt,localAt,zero,physical,zero_add]; omega

/-- One uniform compiled frame before the actual terminal network, placement and work widths
are known. It emits the actual nine absolute words on every represented branch. -/
theorem emit (one : 1 < 2^w) :
    ∃ f : Frame σ (Row s.edges np × (Unit ⊕ (Fin d ⊕ Fin 9 × Fin w))),
      f.size ≤ (inputs F work occupied portUsed).size + 1 + (2*s.edges+np)*(4500*(w+1)^2) ∧
      (∀ x r, f.eval x (r,.inl ()) = (inputs F work occupied portUsed).eval x (r,.inl ())) ∧
      (∀ x r j, f.eval x (r,.inr (.inl j)) = (inputs F work occupied portUsed).eval x (r,.inr (.inl j))) ∧
      ∀ (x : σ → Bool) {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
        (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site),
      Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x →
      (∀ c, guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c < 2^w) →
      (∀ v, (state v).incoming = incoming N v) →
      (∀ v, value (x ∘ work (rows.site v)) = (state v).work) →
      ∀ v (r : Placement.Row N v),
        List.ofFn (fun i => (Layer.kind i,value (fun j => f.eval x (nameOld rows ports v r,.inr (.inr (i,j)))))) =
          marked (Placement.tie N cell (cell v) rows.site rows.edge ports state ⟨v,rfl⟩ r) := by
  obtain ⟨f,cost,active,owner,fields⟩ := Layer.emit d w (inputs F work occupied portUsed)
  refine ⟨f,?_,active,owner,?_⟩
  · simpa only [Row,Subdivision.Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,Nat.mul_comm s.edges 2] using cost
  · intro x D P inst bits N rows ports cell state rep fit hin hw v r
    have room := address_room rows ports cell state F work occupied portUsed rep fit hin hw v r
    have cmd := command_eq rows ports cell state F work occupied portUsed rep fit hin hw v r
    exact (fields x (nameOld rows ports v r) one room.1 room.2).trans (congrArg marked cmd)

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalTieWork
section
/-! # Reading final work prefixes from the returned geometry itself

The terminal geometry publishes each full staging extent. Subtracting its
site's true incoming width recovers the work prefix for final ties directly
on those output pins, including sites with an empty private or incoming part.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressPhysical CellAddresses Word Subdivision.Gates
open scoped Classical

variable {s m np C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m np C d k w σ)

private noncomputable def workSource : Frame σ (Fin s × Bool × Fin w) :=
  (Views.frame F).withInput.select fun z =>
    if z.2.1 then .inr (.inr (.inr (2,z.1)),z.2.2) else .inl (F.auxWidth z.1 z.2.2)

/-- Recover all work widths from the full extents and virtual incidence markers on the same geometry. -/
theorem recover :
    ∃ f : Frame σ (Fin s × Fin w), f.size ≤ (Views.frame F).size+1+s*3*(100*(w+1)^2) ∧
      ∀ x i, value (fun j => f.eval x (i,j)) =
        value (x ∘ F.auxWidth i) - value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j)) := by
  let expr : WidthExpr Bool := .binary .sub (.field false) (.field true)
  obtain ⟨f,hs,he⟩ := WorkWords.exists_words (workSource F) id (fun _ => expr)
  refine ⟨f,?_,?_⟩
  · simpa [workSource,expr,WidthExpr.nodes] using hs
  · intro x i
    let a := fun t => value (fun j => (workSource F).eval x (i,t,j))
    have ha : a false = value (x ∘ F.auxWidth i) := by simp [a,workSource,Function.comp_def]
    have hb : a true = value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j)) := by simp [a,workSource]
    have fit : expr.Fits w a := ⟨value_lt _,value_lt _,(Nat.sub_le _ _).trans_lt (value_lt _)⟩
    have eval : expr.eval a = a false-a true := rfl
    exact (he x i fit).trans (eval.trans (congrArg₂ Nat.sub ha hb))

/-- Raw geometry pins retained beside the recovered site work words. -/
def retained : Fields s m np C d k w (σ ⊕ (Fin s × Fin w)) where
  sites := F.sites
  cells := F.cells
  owner u j := .inl (F.owner u j)
  ptr u j := .inl (F.ptr u j)
  edgeWidth u j := .inl (F.edgeWidth u j)
  auxWidth u j := .inl (F.auxWidth u j)
  portWidth u j := .inl (F.portWidth u j)

/-- The work-pin prefix leaves all geometry representations available in the same frame. -/
theorem retained_rep {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (sites : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin m)
    (ports : P ↪ Fin np) (f : Frame σ (Fin s × Fin w)) (x : σ → Bool)
    (rep : Represents N cell aux sites edges ports F x) :
    Represents N cell aux sites edges ports (retained F) (f.withInput.eval x) := by
  constructor
  all_goals first
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.owner
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.src
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.dst
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.attach
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.edge
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.stage
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.port
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.edgeHole
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.stageHole
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.portHole

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (state : N.Site → Site)
    (sites : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin np)
    {x : σ → Bool}

/-- On every represented final network the recovered prefix is the current program's exact work size. -/
theorem recover_value (rep : Represents N cell (fun u => (state u).size) sites edges ports F x)
    (hin : ∀ v, (state v).incoming = incoming N v)
    (f : Frame σ (Fin s × Fin w)) (hf : ∀ i, value (fun j => f.eval x (i,j)) =
      value (x ∘ F.auxWidth i)-value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))) :
    WorkWords.Covers sites (fun u => (state u).work) f x := by
  have h := Views.EndpointData.of_rep N F sites edges ports rep
  have fit (v : N.Site) : incoming N v < 2^w := by
    rw [← hin v]
    exact (Nat.le_add_left (state v).incoming (state v).work).trans_lt
      ((rep.stage v).symm.trans_lt (value_lt _))
  constructor
  · intro v
    rw [hf,rep.stage,Views.input_size N F sites edges ports h fit,← hin v,Site.size,Nat.add_sub_cancel]
  · intro i hi
    rw [hf,rep.stageHole i hi,Nat.zero_sub]

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalTieSewn
section
/-! # Live final binding slots on the actual sewn endpoint directory

Internal occupation comes from the returned route, independently of its
cable widths. The extra four-slot rectangle uses the same exterior probe as
the exported endpoint and width fields. Grouped exterior ports fill their
entire static rectangle. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening Shortening.PublicCapacity Cover Cover.AddressCircuit PackedHistoryCircuit
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
open private routed from OAI.Computability.BorderVNP.PackedTerminalRoutingFields

/-- Occupied exterior probes are precisely the stable ordinals of true cables. -/
theorem exterior_present (p : Params) (hp : p.Valid) (i : Fin p.slots) :
    (p.record i).live = true ↔ i ∈ Set.range (p.ordinal hp) := by
  have row := FourSlot.row_live_iff hp.block hp.small (by omega : p.literal+p.R*p.link ≤ 2*p.literal+p.R*p.link)
    hp.room (p.key i)
  constructor
  · intro active
    obtain ⟨c,he⟩ := row.mp active
    refine ⟨c,(FourSlot.slotOrdinal _ _).symm.injective ?_⟩
    exact ((FourSlot.slotOrdinal _ _).symm_apply_apply _).trans he
  · rintro ⟨c,rfl⟩
    exact row.mpr ⟨c,((FourSlot.slotOrdinal _ _).symm_apply_apply _).symm⟩

/-- Fixed pin of each occupied endpoint of the combined terminal cable table. -/
def sewnPresent {old : ℕ} {σ : Type*} (p : Params) (occupied : Fin old → σ) (i : Fin (old+p.slots)) : σ ⊕ Bool :=
  (finSumFinEquiv.symm i).elim (fun j => .inl (occupied j)) (fun j => .inr (p.record j).live)

/-- The complete live incidence flag on the actual combined sparse fields. -/
theorem sewn_present {old : ℕ} {σ γ E : Type*} [Fintype σ] [Fintype γ] (p : Params) (hp : p.Valid)
    (edgeID : E ↪ Fin old) (occupied : Fin old → σ) (source : Frame γ σ) (x : γ → Bool)
    (h : ∀ i, source.eval x (occupied i) = true ↔ i ∈ Set.range edgeID) (i : Fin (old+p.slots)) :
    (withSewnFields source).eval x (sewnPresent p occupied i) = true ↔
      i ∈ Set.range (mergedEdges p hp edgeID) := by
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  cases a with
  | inl j =>
    simp only [withSewnFields,Frame.subst_eval,constants_eval,sewnPresent,Equiv.symm_apply_apply,Sum.elim_inl,h]
    constructor
    · rintro ⟨e,rfl⟩; exact ⟨.inl e,rfl⟩
    · rintro ⟨e,he⟩
      cases e with
      | inl e => exact ⟨e,Sum.inl.inj (finSumFinEquiv.injective he)⟩
      | inr c =>
        have falseEq : (Sum.inr (p.ordinal hp c) : Fin old ⊕ Fin p.slots) = .inl j := finSumFinEquiv.injective he
        cases falseEq
  | inr j =>
    simp only [withSewnFields,Frame.subst_eval,constants_eval,sewnPresent,Equiv.symm_apply_apply,Sum.elim_inr,
      id_eq,exterior_present p hp]
    constructor
    · rintro ⟨c,rfl⟩; exact ⟨.inr c,rfl⟩
    · rintro ⟨e,he⟩
      cases e with
      | inr c => exact ⟨c,Sum.inr.inj (finSumFinEquiv.injective he)⟩
      | inl e =>
        have falseEq : (Sum.inl (edgeID e) : Fin old ⊕ Fin p.slots) = .inr j := finSumFinEquiv.injective he
        cases falseEq

/-- Every grouped exterior port has a live row, including its zero-use fiber. -/
theorem grouped_port_present (p : Params) (j : Fin ((p.R+1)*p.sites)) :
    (true = true) ↔ j ∈ Set.range (finProdFinEquiv.toEmbedding : FreeBlock p.R p.sites ↪ _) :=
  ⟨fun _ => ⟨finProdFinEquiv.symm j,finProdFinEquiv.apply_symm_apply j⟩,fun _ => rfl⟩

/-- Pin of the cable occupancy returned by the actual retained route computation. -/
def routePresent {q d V E w b : ℕ} {Move : Type*} (i : Fin E) : TerminalCells.Wires Move q d V E w b :=
  routed (.inl (i,.inl ()))

/-- The original occupancy bits remain available through the true terminal allocation frame. -/
theorem route_present {D q d w C b : ℕ} {P K σ : Type*} {I : Type} {bits : P → ℕ} [Fintype σ] [Fintype I]
    (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
    (N : Pack D P bits K) {L : ℝ} (r : SiteRoutes N I d L) {s : Shape}
    (rows : Rows s N.layout) (dummy : Fin s.edges → N.layout.Site)
    (route : Frame σ (RouteRows.Pins (allowedMoves I L) q (d+1) s.sites s.edges w))
    (aux : Frame σ (Fin s.sites × Fin w)) (x : σ → Bool)
    (ready : RouteRows.Ready enum N r rows dummy (route.eval x)) (i : Fin s.edges) :
    (TerminalCells.boundFrame enum number cf route aux).eval x (routePresent i) = true ↔ i ∈ Set.range rows.edge := by
  simpa only [TerminalCells.boundFrame,routePresent,routed,Frame.subst_eval,constants_eval,Sum.elim_inl,
    Frame.withInput_eval_inl,parallelFrame_eval_inl] using ready.present i

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnWireRoute
section
/-! # Retained cable fragments on a real routed terminal assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing Shortening Shortening.PublicCapacity Cover PackedHistoryCircuit Inherited Inherited.WorkWords
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open scoped Classical

variable {D q d w C b n : ℕ} {A P K : Type} [Fintype A] {I : Type} [Fintype I] {bits : A → ℕ}
    (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
    (L : Pack D A bits K) {dist : ℝ} (r : SiteRoutes L I d dist) {s : Shape} (rows : Rows s L.layout)
    (dummy : Fin s.edges → L.layout.Site) (ports : A ↪ Fin n) (vf : s.sites ≤ 2^w)
    (hosts widths : Fin n → ℕ) {σ : Type} [Fintype σ]
    (route : Frame σ (RouteRows.Pins (allowedMoves I dist) q (d+1) s.sites s.edges w))
    (aux : Frame σ (Fin s.sites × Fin w)) (x : σ → Bool)
    (p : Params) (hp : p.Valid) (lane : P ↪ Σ a, Fin (bits a))
    {physical : PublicPort p.R p.processors p.literal p.link ≃ P}
    (h : BlockHosts (FineView.layout L.layout lane) physical p.g) (name : ℕ → ℕ → ℕ)
local notation3 (prettyPrint := false) "F" => TerminalCells.fields (Move:=allowedMoves I dist) (q:=q) (d:=d) (E:=s.edges) vf cf hosts widths
local notation3 (prettyPrint := false) "source" => TerminalCells.boundFrame enum number cf route aux
local notation3 (prettyPrint := false) "after" => withSewnFields source
local notation3 (prettyPrint := false) "wire" => sewnFrame F p name FinalTies.routePresent
local notation3 (prettyPrint := false) "cell" => fun v => number (reduceMove d (r.origin v))
local notation3 (prettyPrint := false) "part" => wireInterval L.layout lane h.bundle (fun _ : FreeBlock p.R p.sites => p.g)
  h.groupOwner rows.edge ports (mergedEdges p hp rows.edge) finProdFinEquiv.toEmbedding

/-- A true physical route directory supplies both endpoint scans, the cable
presence flags and the numerical site names needed by every retained-wire fragment. -/
theorem routed_siteRuns (ready : RouteRows.Ready enum L r rows dummy (route.eval x))
    (portAddr : ∀ z, hosts (ports z) = (rows.site (L.layout.attach z)).val)
    (portWidth : ∀ z, widths (ports z) = bits z) (portRoom : ∀ i, widths i < 2^w)
    (portHole : ∀ i ∉ Set.range ports, widths i=0) (amount : L.layout.Site → ℕ)
    (covered : WorkWords.Covers rows.site amount aux x)
    (host : ∀ (u : Fin (p.R+1)) i, i < p.sites → name u.val i = (rows.site (h.host (u,i))).val)
    (groupRoom : p.g < 2^w) (oldFit : ∀ v, incoming L.layout v < 2^w)
    (newFit : ∀ v, incoming (finalLayout p h) v < 2^w) (v : L.layout.Site) :
    (Fragment.siteRuns (rows.site v).val (Fragment.list ((wire).eval ((after).eval x)))).Perm
      (((Finset.univ.toList : List (Incident L.layout v)).map (part v)).filter (fun a => decide (0<a.width))) := by
  have checked := TerminalCells.route_represents enum number L r rows dummy ports vf cf hosts widths
    portAddr portWidth portRoom portHole route aux x ready amount covered.live covered.hole
  have post := frame_represents p hp L.layout lane h cell amount rows.site rows.edge ports F source x checked name host groupRoom
  have previous : (after).eval x ∘ Sum.inl = (source).eval x := by
    funext z; simp only [withSewnFields,Frame.subst_eval,constants_eval,Function.comp_apply,Sum.elim_inl]
  have data : Views.EndpointData L.layout F rows.site rows.edge ports ((after).eval x ∘ Sum.inl) := by
    rw [previous]
    exact Views.EndpointData.of_rep L.layout F rows.site rows.edge ports checked
  have used (i : Fin s.edges) : (after).eval x (.inl (FinalTies.routePresent i)) = true ↔ i ∈ Set.range rows.edge := by
    have read := congrFun previous (FinalTies.routePresent i)
    change (after).eval x (.inl (FinalTies.routePresent i)) = (source).eval x (FinalTies.routePresent i) at read
    rw [read]
    exact FinalTies.route_present enum number cf L r rows dummy route aux x ready i
  rw [List.filter_map]
  exact sewn_siteRuns L.layout rows.site rows.edge ports F p name FinalTies.routePresent hp lane h ((after).eval x)
    data (Views.EndpointData.of_rep _ _ _ _ _ post) oldFit newFit used v Finset.univ.toList
    Finset.univ.nodup_toList (fun z => by simp)

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentFields
section
/-! # Physical input shared by the two terminal interval directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open Crossing Inherited CellAddressCircuit Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport

/-- Cable and port pointers on both sides of exterior sewing, evaluated on one actual
Boolean assignment. The incidence counts bound every singleton prefix sum. -/
structure FieldReads {D s m n C d k w : ℕ} {A P σ : Type} [Fintype A] {bits : A → ℕ}
    (L : Network D A bits) (p : Params) (hp : p.Valid) (lane : P ↪ Σ a, Fin (bits a))
    {physical : PublicPort p.R p.processors p.literal p.link ≃ P} (hosts : BlockHosts (FineView.layout L lane) physical p.g)
    (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin m) (portID : A ↪ Fin n)
    (F : Fields s m n C d k w σ) (name : ℕ → ℕ → ℕ) (present : Fin m → σ) (word : σ ⊕ Bool → Bool)
    (extent : L.Site → ℕ) : Prop where
  /-- The constant false input of the combined source. -/
  zero : word (.inr false) = false
  /-- Genuine physical pointers and widths before sewing. -/
  before : Views.EndpointData L F siteID edgeID portID (word ∘ Sum.inl)
  /-- Genuine physical pointers and widths after sewing. -/
  after : Views.EndpointData (finalLayout p hosts) (FieldExport.fields F p name) siteID (mergedEdges p hp edgeID)
    finProdFinEquiv.toEmbedding word
  /-- All original incidence ranges fit in the selected word width. -/
  oldRoom : ∀ v, incoming L v < 2^w
  /-- All final incidence ranges fit in the selected word width. -/
  newRoom : ∀ v, incoming (finalLayout p hosts) v < 2^w
  /-- The whole old private site extent occupies the retained prefix of its new staging bank. -/
  retained : ∀ v, ParseBatchSort.value ((word ∘ Sum.inl) ∘ F.auxWidth (siteID v)) = extent v
  /-- The full post-sewing extent fits the same word width. -/
  stagedRoom : ∀ v, extent v + incoming (finalLayout p hosts) v < 2^w
  /-- A retained physical cable occupies exactly its original stable row. -/
  occupied : ∀ i, word (.inl (present i)) = true ↔ i ∈ Set.range edgeID

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteValue
section
/-! # Exact field contraction after the distributed routing return

The genuine installer and owned-group paths exhaust the private words over
the received common broadcast. Their local continuation clocks begin at the
actual returned memory. An unused slot with a nonzero end kills its whole
team product. On the remaining paths, the local validators and the scalar
calls compute the corresponding public word's field value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout.SignedRouteReceipt

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open Padding.Banks NativeIntervals FiniteEvaluator RoutingISA VPVNP.BurstRAM
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable {V : FieldRawLayout L S} {R : ℕ} {raw : V.Raw R} {codec : Cells.Codec} (a : SignedRouteReceipt V R raw codec)

local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "group" => V.owners R (Sigma.fst (Prod.fst raw))
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis group
local notation "Choice" => CubeTriple.Fiber (Sigma.snd (Prod.fst raw))
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock (SignedRouteReceipt.length a)

/-- One genuine return of the installed field deck and owned-group traversal per team. -/
abbrev Returns := (u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups a.table)
  (a.pub u) a.macros (a.regs u) (a.original u)

/-- The returned physical history for a particular private assignment, including
the actual choice bits, charged local clock, signed input addresses and native bank words. -/
structure Reached (f : Choice) (paths : a.Returns) : Prop where
  trace : ∀ u, DiagonalResidueRAM.TraceOK (paths u).val.1 (((enc f.val).2 u).val) (paths u).val.1.length
  cost : ∀ u, traceCost (paths u).val.1 ≤ (CubeDeck.install a.table).slots+
    V.ownedTicks R raw a.header a.profile a.cells a.cables a.maxRows a.stride a.pub u
  prepared : ∀ u, CubePacket.Prepared (a.inputs f u) (a.pub u) (paths u).val.2.2
  sources : ∀ u, CubePacket.Sources (a.inputs f u) (a.signedArena.tasks u.val (readings (a.pub u) 0) (a.offsets u) (a.control u))
  views : ∀ u x, group (x.row axis).1=u →
    (V.bankData R (V.withPrivate R raw f) a.arena.header.packetBase a.arena.singleBank).Holds (paths u).val.2.2 x

variable (interval : NativeIntervals.Layout) (dir : ℕ → ℕ)
variable (paths : a.Returns)
local notation "ram" => fun u : Fin (R+1) => Prod.snd (Prod.snd (Subtype.val (paths u)))
local notation "pad" => fun u : Fin (R+1) => Padding.Layout.fromFrame (Fin.val (SignedRouteReceipt.pub a u 0)) (readings (ram u))

/-- Input words checked by the padding guards even on rejecting paths. They
are independent of the existence of a passing report or cell-call continuation. -/
structure PaddingReads where
  /-- Actual inputs of the four opening instructions at each team. -/
  stage : Fin (R+1) → OpenSuffix.Inputs
  ready : ∀ u, OpenSuffix.Ready (stage u) (a.pub u 0).val (readings (ram u)) a.w
  packets : ∀ u, (pad u).packets=a.arena.header.packetBase
  singles : ∀ u, (pad u).singles=a.arena.singleBank
  header : ∀ u, Padding.TailHeader axis group Fin.valEmbedding u (pad u) (readings (ram u))
    (fun j => dir (interval.widths+j)) L.blocks L.bitWidth L.copies L.alternatives L.supply

variable {row : Fin L.count ↪o Fin interval.count} {cells : L.Cell ↪ ℕ} {hz : L.alphabet^(L.dimension+1)=interval.alphabet}
variable {before : ℕ → ℕ}
variable (physical : PhysicalRows N L.cell interval before L.order row cells L.label (productCode L.dimension L.alphabet interval.alphabet hz))
variable (widths : interval.Image before interval.count dir)
variable (bank : Ports bits) (prep : Code)

local notation "assembled" => Code.seq (openCells (SignedRouteReceipt.table a)) (Code.seq prep privateReturns)

/-- Native per-team source records required only once every unused bit of the
recovered public assignment passes. The record carries the report-path
bijection, operand reads, call budgets and finite field labels. -/
noncomputable abbrev TeamPreparation (f : Choice) (u : Fin (R+1)) :=
  OwnedContinuation.PreparedTeam V R (V.withPrivate R raw f) bank (V.publicFiberEquiv R raw f).val u
    a.header a.profile a.cells a.cables a.maxRows a.stride a.table a.params codec prep (a.pub u)
    (paths u).val.2.1 (paths u).val.2.2 a.length (a.ticks u-traceCost (paths u).val.1) a.burst a.clock

include physical widths in
/-- The product at this reached native family is the public word's value,
including vanishing when a nonzero padded end fails at its responsible team. -/
theorem private_product (f : Choice) (reach : a.Reached f paths) (head : a.PaddingReads interval dir paths) (hw : 0<a.w)
    (passing : FieldSiteDirectory.pinsPass L (V.owners R) (V.withPrivate R raw f).1 →
      ∀ u, Nonempty (a.TeamPreparation paths bank prep f u)) :
    (∏ u, boundedWeight (a.pub u) lib ret fuel (OwnedContinuation.codeFor prep) (paths u).val.2.1 (paths u).val.2.2
      (a.ticks u-traceCost (paths u).val.1) a.burst a.clock)=V.publicValue R bank (V.publicFiberEquiv R raw f).val := by
  let next := V.withPrivate R raw f
  let z := (V.publicFiberEquiv R raw f).val
  have decode : V.readPublic R z=next.1 := V.readPublic_fiber R raw f
  have seen (u : Fin (R+1)) (v : View L.dimension L.alphabet L.blocks (L.copies*L.bitWidth))
      (owns : group (v.row axis).1=u) : (V.bankData R next (pad u).packets (pad u).singles).Holds (ram u) v := by
    rw [head.packets u,head.singles u]
    exact reach.views u v owns
  have guards := V.padding_valid_iff R next physical widths a.pub ram hw seen head.header
  rw [V.public_eq_owned R a.table a.fixed bank z,decode]
  by_cases ok : FieldSiteDirectory.pinsPass L (V.owners R) next.1
  · rw [ite_eq_left ok]
    apply Finset.prod_congr rfl
    intro u _
    obtain ⟨team⟩ := passing ok u
    exact team.passing_public a.fixed decode (reach.prepared u) ((guards.mpr ok) u)
  · rw [ite_eq_right ok]
    obtain ⟨u,fail⟩ := not_forall.mp (mt guards.mp ok)
    exact Finset.prod_eq_zero (Finset.mem_univ u) (OwnedContinuation.rejected_stage (F:=F) (a.pub u) a.length
      (paths u).val.2.1 (paths u).val.2.2 codec prep (head.stage u) (head.ready u) (a.ticks u-traceCost (paths u).val.1)
      a.burst a.clock fail)

/-- Reindex the complete reached history family by the accepted word fiber.
The attained prefix certifies the exact memory and residual clock at each team. -/
theorem sum_reached
    (localValue : ∀ f (h : a.Returns), a.Reached f h →
      (∏ u, boundedWeight (a.pub u) lib ret fuel (OwnedContinuation.codeFor prep) (h u).val.2.1 (h u).val.2.2
        (a.ticks u-traceCost (h u).val.1) a.burst a.clock)=V.publicValue R bank (V.publicFiberEquiv R raw f).val) :
    letI := Fintype.ofEquiv _ (V.publicFiberEquiv R raw)
    (∏ u, boundedWeight (a.pub u) lib ret fuel assembled (a.regs u) (a.original u) (a.ticks u) a.burst a.clock)=
      ∑ z : V.PublicFiber R raw, V.publicValue R bank z.val := by
  let := Fintype.ofEquiv _ (V.publicFiberEquiv R raw)
  obtain ⟨E,actual,value⟩ := a.product_stage prep
  rw [value]
  refine (Finset.sum_congr rfl fun f _ => ?_).trans ((V.publicFiberEquiv R raw).sum_comp (fun z => V.publicValue R bank z.val))
  have cut := (actual f).1
  exact localValue f (E f) ⟨fun u => (cut u).1,fun u => (cut u).2.1,fun u => (cut u).2.2.1,
    fun u => (cut u).2.2.2.1,fun u => (cut u).2.2.2.2⟩

include physical widths in
/-- The all-team field weight of the remaining actual native program is the
sum over exactly the checked public words with this declaration and these
transmitted common lists. The theorem applies to the executed preparation
code and its selected slot-zero decoder. -/
theorem value_stage (hw : 0<a.w)
    (padding : ∀ f (h : a.Returns), a.Reached f h → Nonempty (a.PaddingReads interval dir h))
    (passing : ∀ f (h : a.Returns), a.Reached f h → FieldSiteDirectory.pinsPass L (V.owners R) (V.withPrivate R raw f).1 →
      ∀ u, Nonempty (a.TeamPreparation h bank prep f u)) :
    letI := Fintype.ofEquiv _ (V.publicFiberEquiv R raw)
    (∏ u, boundedWeight (a.pub u) lib ret fuel assembled (a.regs u) (a.original u) (a.ticks u) a.burst a.clock)=
      ∑ z : V.PublicFiber R raw, V.publicValue R bank z.val := by
  apply a.sum_reached bank prep
  intro f h reached
  obtain ⟨head⟩ := padding f h reached
  exact a.private_product interval dir h physical widths bank prep f reached head hw (passing f h reached)

include physical widths in
/-- On the program's actual entry point the chosen cell decoder fixes its
preparation instructions. In particular, the sparse driver uses its native
fragment collection, bucketing and physical exterior encoder. -/
theorem value_for (hw : 0<a.w)
    (padding : ∀ f (h : a.Returns), a.Reached f h → Nonempty (a.PaddingReads interval dir h))
    (passing : ∀ f (h : a.Returns), a.Reached f h → FieldSiteDirectory.pinsPass L (V.owners R) (V.withPrivate R raw f).1 →
      ∀ u, Nonempty (a.TeamPreparation h bank (prepareTasksFor codec) f u)) :
    letI := Fintype.ofEquiv _ (V.publicFiberEquiv R raw)
    (∏ u, boundedWeight (a.pub u) lib ret fuel (.seq (openCells a.table) (.seq (prepareTasksFor codec) privateReturns))
      (a.regs u) (a.original u) (a.ticks u) a.burst a.clock)=∑ z : V.PublicFiber R raw, V.publicValue R bank z.val :=
  a.value_stage interval dir physical widths bank (prepareTasksFor codec) hw padding passing

end FiniteDiagonal.FieldRawLayout.SignedRouteReceipt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteSplit
section
/-! # The owned-group traversal inside a returned field route

Splitting a returning installer and traversal at the instruction boundary
recovers the actual intermediate registers and memory. The installer makes
no private choices, so the traversal carries the entire private tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Tally RoutingISA VPVNP.BurstRAM

variable {Team F : Type*} [Fintype F] (ar : CubeArena.Layout)
variable (table : TableEntry ar.n ar.b ar.h ar.K ar.s → F)
variable {w : ℕ} {pub : Team → Arg → Word w} {mac : Team → TeamOpcode.Macros w 8}
variable {regs : Team → Bank w} {original : Team → Memory w}
variable (paths : ∀ u, Evaluator.Returns (installGroups table) (pub u) (mac u) (regs u) (original u))

private structure SplitAt (u : Team) where
  middleRegs : Bank w
  mem : Memory w
  first : List (TeamRAM.Event w)
  last : List (TeamRAM.Event w)
  events : (paths u).val.1=first++last
  installed : Runs (pub u) (mac u) (CubeDeck.install table) (regs u) (original u) first middleRegs mem
  traversed : Runs (pub u) (mac u) (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s) middleRegs mem last
    (paths u).val.2.1 (paths u).val.2.2

private noncomputable def splitAt (u : Team) : SplitAt ar table paths u := Classical.choice (by
  obtain ⟨s,m,es,fs,eq,first,last⟩ := Runs.seq_iff.mp (paths u).property
  exact ⟨⟨s,m,es,fs,eq,first,last⟩⟩)

/-- The returning owned traversals reached after the actual field installers.
The final registers and output RAM are the endpoints of the original programs. -/
noncomputable def splitTeams : TeamRows.Returns Team ar w where
  pub := pub
  macros := mac
  initialRegs u := (splitAt ar table paths u).middleRegs
  input u := (splitAt ar table paths u).mem
  events u := (splitAt ar table paths u).last
  finalRegs u := (paths u).val.2.1
  output u := (paths u).val.2.2
  path u := (splitAt ar table paths u).traversed

/-- The intermediate bank and RAM are reached by a real installer run. -/
theorem split_install (u : Team) : ∃ es, Runs (pub u) (mac u) (CubeDeck.install table) (regs u) (original u)
    es ((splitTeams ar table paths).initialRegs u) ((splitTeams ar table paths).input u) :=
  ⟨(splitAt ar table paths u).first,(splitAt ar table paths u).installed⟩

/-- Every private choice of the combined run belongs to the owned traversal. -/
theorem split_tape (u : Team) :
    (splitTeams ar table paths).tape ar u=(paths u).val.1.flatMap TeamRAM.Event.choices := by
  let cut := splitAt ar table paths u
  have empty : cut.first.flatMap TeamRAM.Event.choices=[] := List.flatMap_eq_nil_iff.mpr fun e he =>
    (cut.installed.unsigned_events (CubeConstants.install_unsigned (CubeDeck.entry table)).1 e he).1
  change cut.last.flatMap _=_
  rw [cut.events,List.flatMap_append,empty,List.nil_append]

end FiniteEvaluator.CubeTriple

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter DiagonalTallyPacketEmit FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin stride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {F : Type*} [Fintype F]

/-- A returned writer and the source's scanner and installer words supply the physical
handoff at any declaration, including declarations with invalid common bit strings. -/
theorem SharedWriters.splitHandoff (writer : SharedWriters delivery g src) (ar : CubeArena.Layout)
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (table : TableEntry ar.n ar.b ar.h ar.K ar.s → F) (template : Frame) (count : ℕ)
    {mc : Fin (R+1) → TeamOpcode.Macros w 8}
    (paths : ∀ u, Evaluator.Returns (CubeTriple.installGroups table) (H u).pub (mc u)
      (H u).history.val.2.1 (H u).history.val.2.2) (model : ∀ u, (H u).macros=mc u)
    (banks : g.banks=ar.pairBase) (spacing : g.stride=ar.pairStride)
    (room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)) (tab : ∀ u, delivery.table=ar.table (readings (H u).pub 0) count)
    (frame : ∀ u, g.frame=readings (H u).pub 0)
    (scanner : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
      (readings (H u).pub) (src u) decl.2)
    (wide : CubeDeck.minimumWidth F ar.n ar.b ar.h ar.K ar.s ≤ w)
    (deck : CubeConstants.arenaEnd ar.stop (CubeDeck.entry table)<2^w)
    (fields : ∀ u, CubeConstants.Fields (CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s)
      (readings (H u).pub 0) (CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s) (src u)) :
    OwnedHandoff delivery g src ar decl group template (CubeDeck.entry table) count (CubeTriple.splitTeams ar table paths) := by
  refine ⟨fun _ => rfl,fun u => (model u).symm,banks,spacing,room,tab,frame,scanner,?_,?_,?_⟩
  · intro u
    have header := LocalRow.header_le_publicBase ar
    have separate := ar.separated
    have primary := (room u).primary
    exact CubeDeck.fits table template ar.stop (readings (H u).pub 0) (by omega) deck wide
  · intro u
    exact writer.returned_constant_fields ar (readings (H u).pub 0) count (tab u) (room u).primary
      (frame u) _ _ u (fields u)
  · intro u
    obtain ⟨es,run⟩ := CubeTriple.split_install ar table paths u
    exact ⟨es,(congrArg (fun macros => Runs (H u).pub macros (CubeDeck.install table)
      (H u).history.val.2.1 (H u).history.val.2.2 es ((CubeTriple.splitTeams ar table paths).initialRegs u)
      ((CubeTriple.splitTeams ar table paths).input u)) (model u)).mpr run⟩

end TeamContraction

namespace FiniteDiagonal.FieldRawLayout.SignedRouteReceipt

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open FiniteEvaluator RoutingISA TeamContraction VPVNP.BurstRAM

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable {V : FieldRawLayout L S} {R : ℕ} {raw : V.Raw R} {codec : Cells.Codec} (a : SignedRouteReceipt V R raw codec)
variable (paths : a.Returns)

local notation "decl" => Assignment.Routed.trueDeclaration L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "group" => V.owners R (Sigma.fst (Prod.fst raw))

/-- Owned-group returns on the signed route's actual register and memory histories. -/
noncomputable abbrev split : TeamRows.Returns (Fin (R+1)) a.arena a.w :=
  CubeTriple.splitTeams a.arena a.table paths

/-- Splitting this signed route preserves each team's exact private choices. -/
theorem split_tape (u : Fin (R+1)) :
    (a.split paths).tape a.arena u=(paths u).val.1.flatMap TeamRAM.Event.choices :=
  CubeTriple.split_tape a.arena a.table paths u

set_option maxHeartbeats 1200000 in
/-- The physical delivery, four surviving installer pointers, and actual installer
returns provide the scanner handoff for the complete family of split team paths. -/
theorem split_handoff : OwnedHandoff a.delivery a.g a.src a.arena decl group
    (a.signedArena.lookupFrame 0) (CubeDeck.entry a.table) a.count (a.split paths) := by
  apply a.writer.splitHandoff a.arena decl group a.table (a.signedArena.lookupFrame 0) a.count paths
    a.model a.banks a.spacing a.room a.tab a.frame a.scanner a.wide _ (a.fields ·)
  let A := V.bankData R raw a.arena.header.packetBase a.arena.singleBank
  obtain ⟨_,ds,_,_,rf,ids,top⟩ := a.signedArena.lookup_rooms (count:=0) A rfl (Nat.zero_le _) (Nat.zero_le _)
    a.digits (a.room 0).primary a.word
  exact ds.trans_lt (by omega)

end FiniteDiagonal.FieldRawLayout.SignedRouteReceipt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteInvalid
section
/-! # Rejection of a malformed received row family by the finite field evaluator

The header parser, minimum check and shared writer all refer to the advertised
declaration, before any assignment has been recovered. If the constant installers
and owned traversals subsequently return on every team, their chronological tapes
and physical row banks recover one assignment with those exact received words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open BorderVNP.Cube BorderVNP.Cube.Physical RoutingISA VPVNP.BurstRAM

/-- The actual parser and subsequent first-minimum return, together with the
locations, fitted arithmetic and decoded lengths of the advertised declaration. -/
structure DeclarationReturn {n d w : ℕ} (decl : LengthDeclaration n d) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) where
  /-- Physical locations and widths read by the declaration parser. -/
  layout : HeaderDecode.Layout
  /-- Registers immediately before decoding the copied public declaration. -/
  regs : Bank w
  /-- Shared memory after the static header was installed. -/
  input : Memory w
  /-- The decoder trace and its returned registers and shared RAM. -/
  decoded : Evaluator.Returns HeaderDecode.program pub mac regs input
  /-- The minimum check starts at the endpoint of this same decoder trace. -/
  minimum : Evaluator.Returns CubeLengths.minimum pub mac decoded.val.2.1 decoded.val.2.2
  fits : HeaderDecode.Fits layout w
  atFrame : HeaderDecode.AtFrame layout (readings pub) (readings input)
  primary : readings pub 0+63 < 2^w
  header : layout.header+12 < 2^w
  totalsRoom : layout.totals+layout.a ≤ 2^w
  separate : layout.dense+layout.entries ≤ layout.totals ∨ layout.totals+layout.a ≤ layout.dense
  sumRoom : layout.d*layout.d*layout.cap < 2^w
  radix : layout.d=d
  axes : layout.a=n+1
  bounds : CubeLengths.Fits w (readings pub) (readings decoded.val.2.2)
  claimed : (CubeLengths.layout (readings pub) (readings decoded.val.2.2)).claimed=layout.dense
  totals : (CubeLengths.layout (readings pub) (readings decoded.val.2.2)).totals=layout.totals
  coordinates : (CubeLengths.layout (readings pub) (readings decoded.val.2.2)).coordinates=layout.a
  chosen : (CubeLengths.layout (readings pub) (readings decoded.val.2.2)).chosen=decl.1.val
  stored : CubeLengths.StoredRows (readings decoded.val.2.2) layout.dense decl.2

end FiniteEvaluator

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter DiagonalTallyPacketEmit FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin sendStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}

/-- Source operands of the shared writer and field installer. Their addresses
and word bounds are independent of a subsequent all-team owned return. -/
structure SharedCubeSource (delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin sendStride H pins)
    (g : SharedRows.Layout) (src : Fin (R+1) → ℕ → ℕ) (ar : CubeArena.Layout)
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    {F : Type*} [Fintype F] (table : TableEntry ar.n ar.b ar.h ar.K ar.s → F) where
  /-- Reference team whose common row metadata the writer uses. -/
  anchor : Fin (R+1)
  /-- Placement of the field table, recipes, literals and result operands. -/
  template : Frame
  /-- Number of records in the public transmission table. -/
  count : ℕ
  symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group
  banks : g.banks=ar.pairBase
  spacing : g.stride=ar.pairStride
  room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)
  tab : ∀ u, delivery.table=ar.table (readings (H u).pub 0) count
  frame : ∀ u, g.frame=readings (H u).pub 0
  scanner : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
    (readings (H u).pub) (src u) decl.2
  wide : CubeDeck.minimumWidth F ar.n ar.b ar.h ar.K ar.s ≤ w
  deck : CubeConstants.arenaEnd ar.stop (CubeDeck.entry table)<2^w
  fields : ∀ u, CubeConstants.Fields (CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s)
    (readings (H u).pub 0) (CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s) (src u)

end TeamContraction

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open FiniteEvaluator RoutingISA RoutingISA.Transmission TeamContraction Routing
open VPVNP VPVNP.BurstRAM Diagonal.Layout
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R header profile cells cables maxRows stride : ℕ)
variable (decl : LengthDeclaration L.dimension L.alphabet) (group : Fin L.alphabet → Fin (R+1))
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable {r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin sendStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin sendStride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
local notation "ar" => planArena L R header profile cells cables maxRows stride
local notation "pub" => fun u : Fin (R+1) => TeamHistory.pub (H u)
local notation "regs" => fun u : Fin (R+1) => Prod.fst (Prod.snd (Subtype.val (TeamHistory.history (H u))))
local notation "ram" => fun u : Fin (R+1) => Prod.snd (Prod.snd (Subtype.val (TeamHistory.history (H u))))
local notation "seen" => ReturnedDelivery.receivedRows delivery g group

variable (writer : SharedWriters delivery g src) (source : SharedCubeSource delivery g src (planArena L R header profile cells cables maxRows stride) decl group table)
variable (check : DeclarationReturn decl (H source.anchor).pub (H source.anchor).macros)
variable (scheduled : group = declaredTeam (planArena L R header profile cells cables maxRows stride) decl L.label V.recv V.dataWidth R) (alternatives : 1 ≤ L.alternatives)

include writer source check scheduled alternatives in
/-- Every jointly returning field-deck installer and owned traversal recovers a
unique routed assignment on its actual split memory and chronological events. -/
theorem observed_of_route_returns {mc : Fin (R+1) → TeamOpcode.Macros w 8} (model : ∀ u, (H u).macros=mc u)
    (paths : ∀ u, Evaluator.Returns (CubeTriple.installGroups table) ((pub) u) (mc u) ((regs) u) ((ram) u)) :
    ∃! q, ObservedOwned ar decl group (CubeTriple.splitTeams ar table paths) (V.owners R) seen q := by
  have handoff := writer.splitHandoff ar decl group table source.template source.count paths model
    source.banks source.spacing source.room source.tab source.frame source.scanner source.wide source.deck source.fields
  have room := source.room source.anchor
  have blocks := Nat.pos_of_mul_pos_right room.payload
  have before := room.primary
  have space := LocalRow.space_of_arena ar w (readings (H source.anchor).pub 0) room.axes room.alphabet blocks
    (by omega) room.stopFit room.fixedFit room.positive
  exact (writer.recover_owned_family ar decl L.label V.recv V.dataWidth group (CubeTriple.splitTeams ar table paths)
    scheduled source.symbols handoff alternatives space.2.1.le space.2.2 check.layout check.decoded.property check.minimum.property
    check.fits check.atFrame check.primary check.header check.totalsRoom check.separate check.sumRoom check.radix check.axes
    check.bounds check.claimed check.totals check.coordinates check.chosen (check.claimed.symm ▸ check.stored)).1

include writer source check scheduled alternatives in
/-- Joint returns force membership of the literal delivered declaration and common
word lists in the range of the field network's received-word map. -/
theorem received_of_route_returns {mc : Fin (R+1) → TeamOpcode.Macros w 8} (model : ∀ u, (H u).macros=mc u)
    (paths : ∀ u, Evaluator.Returns (CubeTriple.installGroups table) ((pub) u) (mc u) ((regs) u) ((ram) u)) :
    (decl,seen) ∈ Set.range (V.receivedWords R) := by
  obtain ⟨q,obs,_⟩ := V.observed_of_route_returns R header profile cells cables maxRows stride decl group table
    writer source check scheduled alternatives model paths
  exact V.observed_received R header profile cells cables maxRows stride decl group seen _ obs

variable (length : ℕ) (codec : Cells.Codec) (prep : RoutingISA.Code)
variable (ticks : Fin (R+1) → ℕ) (burst clock : ℕ)
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock length
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "assembled" => Code.seq (openCells table) (Code.seq prep privateReturns)

include writer source check scheduled alternatives in
/-- A physical route whose received pair is absent contributes zero to the
all-team product for every residual clock and private preparation program. -/
theorem malformed_route_zero (model : ∀ u, (H u).macros=mac) (invalid : (decl,seen) ∉ Set.range (V.receivedWords R)) :
    (∏ u, boundedWeight ((pub) u) lib ret fuel assembled ((regs) u) ((ram) u) (ticks u) burst clock)=0 := by
  apply V.invalid_received_zero R header profile cells cables maxRows stride decl group seen table length codec prep
    pub regs ram ticks burst clock _ invalid
  intro paths
  obtain ⟨q,obs,_⟩ := V.observed_of_route_returns R header profile cells cables maxRows stride decl group table
    writer source check scheduled alternatives model paths
  exact ⟨_,q,obs⟩

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorDeclarationReturn
section
/-! # Reading the declaration used by the finite field evaluator's route inverse

An actual return of the powers, static initializer, declaration parser and
first-minimum guard supplies the intermediate registers, row words and pointer
bounds for recovering the later all-team owned assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.DeclarationReturn

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open RoutingISA RoutingISA.CubeHeaderInstall RoutingISA.LocalRow TeamContraction.JointHeader

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
variable (r : Bank w) (m : Memory w) (a : CubeArena.Layout) (saved : ℕ)
variable (geometry : List Bool) (claims : List (List Bool)) (pad : ℕ)
variable (word : Broadcast a.n a.header.d a.header.cap)

local notation "width" => selectorWidth (CubeArena.Layout.n a) (CubeArena.Layout.K a) (CubeArena.Layout.h a)
local notation "raw" => padded (TeamContraction.JointHeader.spelling (geometry++DeclarationBits.spelling word) claims) pad
local notation "dyn" => Inputs.decoder (CubeArena.Layout.header a) saved

/-- Construct the declaration recovery inputs from the physical compact stream,
the addressed pre-boot frame, and the actual powered decoder and minimum returns.
The coordinate and dense rows in the conclusion are the words from that stream. -/
theorem ofPublicBoot
    (loaded : a.header.Loaded (readings pub) (readings m)) (profile : a.header.profile=geometry.length)
    (bc : frameField (readings pub) (readings m) 61=a.h*a.b) (powers : frameField (readings pub) (readings m) 62=a.powerBase)
    (start : frameField (readings pub) (readings m) 25=saved) (copied : FlatAt m saved raw)
    (extent : saved+(raw).length ≤ a.header.header) (room : a.ReplayRoom w (readings pub 0))
    (run : Evaluator.Returns (.seq (publicBoot a.n width) CubeLengths.minimum) pub mac r m) :
    ∃ valid : declarationInRange word, Nonempty (DeclarationReturn
      (⟨⟨readCode (a.n+1) word.1,valid.1⟩,fun pair j => readCode (a.header.cap+1) (word.2 pair j)⟩ :
        LengthDeclaration a.n a.header.d) pub mac) := by
  obtain ⟨out,after,es,fs,_,boot,minimum⟩ := Runs.seq_iff.mp run.property
  obtain ⟨t,mt,gs,hs,_,pow,prepared⟩ := Runs.seq_iff.mp boot
  obtain ⟨u,mu,ds,js,_,installed,decoded⟩ := Runs.seq_iff.mp prepared
  let frame := readings pub 0
  have fit := staticFits_of_arena a w frame room.primary room.alphabet room.positive room.stopFit
  have decoderFit := decoderFits_of_copy a.header w a.n width frame saved geometry claims pad word
    room.axes profile extent fit
  have ⟨_,labelFit⟩ := bootScalars_of_arena a w room.alphabet (Nat.pos_of_mul_pos_right room.payload) room.stopFit
  have sumRoom := columnSum_room a w room.stopFit
  have ⟨valid,image⟩ := (publicBoot_run pub mac r m a saved geometry claims pad word loaded room.axes profile bc powers
    start copied room.primary extent room.alphabet room.stopFit labelFit fit decoderFit sumRoom).sound boot
  have rows : DecodedRows a (readings pub) saved word (readings m) (.ofWords out after) := image
  have fields := rows.minimumLayout a (readings pub) saved word (readings m) _ room.axes
  change CubeLengths.layout (readings pub) (readings after) = _ at fields
  obtain ⟨bank,sep,top⟩ := arenaExtents a
  have headLow : a.header.header+13 ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have low := room.primary
  have high := room.stopFit
  change a.packetEnd+8+a.h ≤ a.powerBase at sep
  have powImage : readings mt=CubePowers.image a.header.d a.powerBase (a.n+1) (readings m) :=
    (((CubePowers.install_run pub mac r m a.header.d (a.n+1) a.powerBase loaded.d (loaded.a.trans room.axes)
      powers room.alphabet (by omega) (by omega) labelFit).asTest (by decide)).sound pow).2
  have same (j : ℕ) (hj : j<112) : frameField (readings pub) (readings mt) j = frameField (readings pub) (readings m) j := by
    rw [powImage]
    simp [frameField,CubePowers.image,show ¬ a.powerBase ≤ readings pub 0+j by omega]
  have source : a.header.Loaded (readings pub) (readings mt) :=
    ⟨(same 63 (by decide)).trans loaded.header,(same 59 (by decide)).trans loaded.d,
     (same 60 (by decide)).trans loaded.a,(same 109 (by decide)).trans loaded.blocks,
     (same 110 (by decide)).trans loaded.profile,(same 111 (by decide)).trans loaded.cap⟩
  have static : readings mu=a.header.image a.n width (readings mt) :=
    (((install_run pub mac t mt a.header source fit).asTest (install_deterministic ..)).sound installed).2
  have atFrame : HeaderDecode.AtFrame dyn (readings pub) (readings mu) :=
    static ▸ a.header.decoder_at a.n width saved (readings pub) (readings mt) source ((same 25 (by decide)).trans start) low
  have packet : a.header.header+13+2*a.header.entries+a.header.a < 2^w := fit.bank
  have sizes : CubeLengths.Fits w (readings pub) (readings after) := by
    refine ⟨by omega,?_,?_,?_,?_⟩
    · rw [show frameField (readings pub) (readings after) 63=a.header.header from rows.2.1.header]
      omega
    · rw [fields]; dsimp only; omega
    · rw [fields]; dsimp only; omega
    · rw [fields]; dsimp only; have := room.axes; omega
  refine ⟨valid,⟨⟨dyn,u,mu,⟨⟨js,out,after⟩,decoded⟩,⟨⟨fs,run.val.2⟩,minimum⟩,decoderFit,atFrame,by omega,?_,?_,?_,
    sumRoom,rfl,room.axes,sizes,congrArg CubeLengths.Layout.claimed fields,congrArg CubeLengths.Layout.totals fields,
    (congrArg CubeLengths.Layout.coordinates fields).trans room.axes.symm,congrArg CubeLengths.Layout.chosen fields,
    rows.2.2.2.2.2.1⟩⟩⟩
  · change a.header.header+12 < _; omega
  · exact packet.le
  · left
    change a.header.header+13+a.header.entries+a.header.entries ≤ a.header.header+13+2*a.header.entries
    omega


/-- At the genuine public writer entry, the physical joint pins and common
header copy supply the declaration checks for any returning schedule. The
label and interval passes retain the copy and primary operands before the
three powered decoder passes and first-minimum guard execute. -/
theorem ofWriterHistory
    (f : RoutingISA.BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh geometry.length gates outputs bitWidth off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw m)
    (shape : a.header=geometryInputs fresh geometry.length gates outputs bitWidth w a.header.d a.n a.header.blocks a.b a.h a.s)
    (extent : f.dst+(raw).length ≤ a.header.header) (room : a.ReplayRoom w (readings pub 0))
    (labelsFit : LabelPrefixFits (pub 0).val w (readings m))
    {es : List (TeamRAM.Event w)} {out : Bank w} {after : Memory w}
    (history : Evaluator.WriterHistory a.n width pub mac r m es out after) :
    ∃ valid : declarationInRange word, Nonempty (DeclarationReturn
      (⟨⟨readCode (a.n+1) word.1,valid.1⟩,fun pair j => readCode (a.header.cap+1) (word.2 pair j)⟩ :
        LengthDeclaration a.n a.header.d) pub mac) := by
  obtain ⟨s₁,m₁,_,_,_,labels,rest⟩ := Runs.seq_iff.mp history.prefixRun
  obtain ⟨s₂,m₂,_,_,_,intervals,rest⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,_,_,_,_,powers,rest⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,_,_,_,_,installed,rest⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,_,_,_,_,decoded,rest⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,_,_,_,_,minimum,_⟩ := Runs.seq_iff.mp rest
  have kept := (labelPrefix_preserved pub mac labelsFit (labels.seq intervals)).1
  have stop := room.stopFit
  have bounds := a.separated
  have base : readings m ((pub 0).val+48)=a.publicBase :=
    pins.arenaOperand a old fresh geometry.length gates outputs bitWidth off ell rfl (by omega)
  have before := header_le_publicBase a
  have middle := pins.below (room.primary.trans before) (extent.trans before)
    (fun addr inside => kept addr (base.symm ▸ inside))
  have fit := staticFits_of_arena a w (pub 0).val room.primary room.alphabet room.positive stop
  have bank : a.header.header+13+2*a.header.entries+a.header.a < 2^w := fit.bank
  have ⟨block,_⟩ := bootScalars_of_arena a w room.alphabet (Nat.pos_of_mul_pos_right room.payload) stop
  have len : geometry.length ≤ (raw).length := by simp only [TeamContraction.JointHeader.padded,TeamContraction.JointHeader.spelling,List.length_append,List.length_cons,List.length_replicate]; omega
  have power := (arenaExtents a).2.2
  obtain ⟨loaded,bc⟩ := resident_inputs pub m₂ (a.extension old) fresh geometry.length gates outputs bitWidth off ell
    a.header.d a.n a.header.blocks a.b a.h a.s middle.extension (shape ▸ fit) (by omega) block
  exact ofPublicBoot pub mac s₂ m₂ a f.dst geometry claims pad word (shape ▸ loaded) (congrArg Inputs.profile shape)
    bc (middle.arenaOperand a old fresh geometry.length gates outputs bitWidth off ell rfl (by omega))
    middle.saved middle.copy extent room ⟨⟨_,_,_⟩,(powers.seq (installed.seq decoded)).seq minimum⟩

end FiniteEvaluator.DeclarationReturn

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSharedCubeSource
section
/-! # Finite-field cube operands at the real public writer and transmission

The checked group schedule and its two directory images locate every live
scanner word. The data writer preserves those words and publishes its own
count. The same history retains the field lookup pointers from the signed
reference packet, even when its common rows have yet to be validated.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Physical DiagonalTallyPacketEmit

/-- Public declaration, scanner and signed field operands at the input of
one team's common row writer, indexed by its true data record count. -/
structure SharedCubeWords (task : SignedTaskArena.Layout) {R : ℕ}
    (decl : LengthDeclaration task.cube.n task.cube.header.d) (group : Fin task.cube.header.d → Fin (R+1))
    (team : ℕ) (pub : Arg → ℕ) (src : ℕ → ℕ) (dataCount : ℕ) : Prop where
  symbols : SymbolFrame (task.cube.sharedRows (pub 0) decl.1.val dataCount) src task.cube.header.blocks
    task.cube.K task.cube.h decl group
  scanner : task.cube.ScannerWords (pub 0) team decl.1.val (fun x => (group x).val) pub src decl.2
  lookup : ∀ visits, LookupPointers (task.lookupFrame visits) task.after.ids (pub 0) src
  fields : ∀ f, CubeConstants.Fields
    (CubeConstants.inArena f task.cube.stop task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s)
    (pub 0) (CubeConstants.idBase task.cube.stop task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s) src

end TeamContraction

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally TeamContraction DiagonalTallyPacketEmit
open LocalRow PackedHistoryCircuit Transmission
open private public_image_word from OAI.Fused.B0382x0

variable {w R : ℕ} (task : SignedTaskArena.Layout) (old : Fin 81 → Word w) (D : Packing.Directory.Layout)
variable (origin edges cells raw team subtotal fresh profile gates outputs bits off ell : ℕ)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w} {m mt : Memory w}
variable {es : List (TeamRAM.Event w)} {frame : BroadcastFrame} {copy : List Bool} {pins : Pins.Layout}
variable {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
variable (decl : LengthDeclaration task.cube.n task.cube.header.d) (group : Fin task.cube.header.d → Fin (R+1))
local notation "width" => selectorWidth task.cube.n task.cube.K task.cube.h
local notation "ext" => signedProfileExtension task old D origin edges cells raw team subtotal fresh profile gates outputs bits off ell

/-- The true writer history on the signed packet supplies the scanner words,
the reference symbol frame, and all four field installer pointers on the
same intermediate memory just after the data records were emitted. -/
theorem WriterHistory.shared_cube_words (history : WriterHistory task.cube.n width pub mac r m es t mt)
    (emitted : ReturnedWriters task.cube D pp lp owner decl group pins history)
    (boot : BootPins pub frame ext copy m) (space : task.after.packed ≤ 2^w)
    (primary : (pub 0).val+112 ≤ task.cube.header.header) (axes : task.cube.header.a=task.cube.n+1)
    (controls who : ℕ) (input : ℕ → ℕ) {ticks : ℕ} {pass : Prop}
    (certificate : TestRun pub mac (.block (beforeWriters task.cube.n width)) r m ticks pass
      (fun z => WriterSources task.cube (pub 0).val controls who R decl group (readings pub) input (readings m) z.mem w)) :
    SharedCubeWords task decl group who (readings pub) (readings history.sharedInput) (D.directory pp lp).length := by
  have ready := emitted.emission.demand.ready
  have records := emitted.emission.demand.records
  have pointers f visits := history.signed_lookup_fields task old D origin edges cells raw team subtotal fresh profile gates
    outputs bits off ell f visits boot space primary controls R decl.1 input _ certificate ready records
  refine ⟨?_,?_,fun visits => (pointers (task.lookupFrame visits) visits).1,fun f => (pointers f 0).2⟩
  · rw [history.dataImage ready]
    exact emitted.emission.symbols
  · obtain ⟨scheduled,cellImage,scanner,cell,pair⟩ := ((certificate.sound history.prefixRun).2).2
    rw [history.dataImage ready]
    apply scanner.transfer axes primary
    intro addr low other
    exact public_image_word task.cube (readings scheduled) pub (task.cube.cellWriter (pub 0).val controls decl.1)
      (task.cube.pairWriter (pub 0).val) _ cellImage history.dataInput cell pair rfl rfl records addr low other

end RoutingISA.Evaluator

namespace TeamContraction.SharedCubeSource

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing BorderVNP.Cube BorderVNP.Cube.Physical
open FiniteEvaluator DiagonalTallyPacketEmit
open private deck_room from OAI.Fused.W0042

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {delivery : ReturnedDelivery G pin ext wire D pp lp owner origin stride H pins} {F : Type*} [Fintype F]

/-- Assemble the source of the route inverse from the individual writer images,
the calibrated public transmission table and the single signed allocation. -/
noncomputable def ofWriterWords (task : SignedTaskArena.Layout) (decl : LengthDeclaration task.cube.n task.cube.header.d)
    (group : Fin task.cube.header.d → Fin (R+1)) (table : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → F)
    (ids : task.id=CubeDeck.entry table) (src : Fin (R+1) → ℕ → ℕ) (anchor : Fin (R+1)) (frame dataCount : ℕ)
    (common : ∀ u, readings (H u).pub 0=frame)
    (tab : delivery.table=task.cube.table frame (dataCount+task.cube.header.d.choose 2))
    (room : ∀ u, task.cube.ReplayRoom w (readings (H u).pub 0))
    (wide : CubeDeck.minimumWidth F task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s ≤ w)
    (space : task.after.packed ≤ 2^w)
    (words : ∀ u, SharedCubeWords task decl group u.val (readings (H u).pub) (src u) dataCount) :
    SharedCubeSource delivery (task.cube.sharedRows frame decl.1.val dataCount) src task.cube decl group table := by
  have deck : CubeConstants.arenaEnd task.cube.stop task.id < 2^w := by
    simpa only [CubeConstants.arenaEnd,CubeConstants.ids,List.length_ofFn] using deck_room task space
  exact ⟨anchor,task.lookupFrame 0,dataCount+task.cube.header.d.choose 2,common anchor ▸ (words anchor).symbols,rfl,rfl,
    room,fun u => (common u).symm ▸ tab,fun u => (common u).symm,fun u => (words u).scanner,wide,
    ids ▸ deck,fun u => (words u).fields _⟩

end TeamContraction.SharedCubeSource

end BorderVNP
end Computability
end OAI
end
