-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0135
import OAI.Fused.W0101
import OAI.Fused.W0137
import OAI.Fused.W0060
import OAI.Fused.W0134
import OAI.Fused.W0077
import OAI.Fused.W0116
import OAI.Fused.W0141
import OAI.Fused.W0139
import OAI.Fused.W0140

-- SOURCE OAI.Computability.BorderVNP.DiagonalAssignedEmissionFields
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Original sparse cell values and their report ordinals -/

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM DiagonalTallyCellReports Cube.Physical.NativeAssignments Evaluator TypedTaskBuilder

variable {w T : ℕ} {a : SignedTaskArena.Layout} {f : Layout} {m : Memory w}
    {fit : f.Fits w (readings m)} {cc : a.fragments.cells=f.cells} (e : SparseEmission a f m fit cc)
    {charts : Fin T → ReportLayout} (R : ReceivedRows charts a.cube.cells) (u : Fin T)
    (payload : ReportAssignments (R.cells u)) (frame offsets ctl live ports : ℕ)
    (data : ℕ → ℕ → Bool) (width : ℕ → ℕ) (inputs : Fin a.cube.cells → List Bool)
local notation3 (prettyPrint := false) "scan" => a.controlRows u.val frame offsets ctl live ports
local notation3 (prettyPrint := false) "out" => readings e.output
local notation3 (prettyPrint := false) "number" => (scan).before out (scan).cells
local notation3 (prettyPrint := false) "globals" r => e.globalCells (a:=a) (team:=u.val) (frame:=frame)
  (offsets:=offsets) (ctl:=ctl) («live»:=live) (ports:=ports) r

/-- Every physical compact cell refers to the right original row, beginning with its true
incoming bits and continuing with its chronological count and use choices. -/
def SparseEmission.AssignedFields : Prop :=
  ∃ size : number=(R.cells u).length, ∃ rows : (i : Fin number) → SparseCell a f m data i.val,
    (∀ j, (rows j).number.val=globalCell (scan).toLayout out j.val) ∧
    (∀ j, (rows j).number=R.order ⟨u,Fin.cast size j⟩ ∧
      (rows j).tail=(payload.val.get (Fin.cast payload.length.symm (Fin.cast size j))).bits) ∧
    (∀ j, (readings m) (f.supplied+(rows j).number.val)=width (rows j).number.val) ∧
    ∀ i : Fin (R.cells u).length, let c := R.order ⟨u,i⟩
      (((globals rows) c.val).field).values=inputs c++(payload.val.get (Fin.cast payload.length.symm i)).bits

variable {e R u payload frame offsets ctl live ports data width inputs}

/-- Expose the data of the emitted report and its original row number from the same witnesses. -/
theorem SparseEmission.AssignedFields.withOrdinals
    (h : e.AssignedFields R u payload frame offsets ctl live ports data width inputs) :
    ∃ size : number=(R.cells u).length, ∃ bytes : ℕ → ℕ → Bool,
      ∃ rows : (i : Fin number) → SparseCell a f m bytes i.val,
      (∀ j, (rows j).number.val=globalCell (scan).toLayout out j.val) ∧
      (∀ j, (rows j).number=R.order ⟨u,Fin.cast size j⟩ ∧
        (rows j).tail=(payload.val.get (Fin.cast payload.length.symm (Fin.cast size j))).bits) ∧
      (∀ j, (readings m) (f.supplied+(rows j).number.val)=width (rows j).number.val) ∧
      (∀ i : Fin (R.cells u).length, let c := R.order ⟨u,i⟩
        (((globals rows) c.val).field).values=inputs c++(payload.val.get (Fin.cast payload.length.symm i)).bits) ∧
      ∀ i : Fin (R.cells u).length, (R.cells u)[i].number=globalCell (scan).toLayout out i.val := by
  obtain ⟨size,rows,ord,ids,wires,field⟩ := h
  exact ⟨size,data,rows,ord,ids,wires,field,R.emittedNumber u size (fun j => (rows j).number)
    (globalCell (scan).toLayout out) ord (fun j => (ids j).1)⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedBroadcastReadback
section
/-! # Recover the exact accepted signed broadcast from its returned writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction.JointHeader Transmission DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {widths : I → ℕ}
    (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (raw : Broadcast ar.n ar.header.d ar.header.cap)
    (R X : ℕ)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
      f old fresh gates outputs width off ell controls G claims pad raw R X)
local notation3 (prettyPrint := false) "published" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)

open private broadcast_of_decoded from OAI.Fused.W0137

include P room in
set_option maxHeartbeats 1200000 in

/-- The returning public checker first proves the Boolean spelling is in
range. Agreement of its decoded numbers with the routed assignment then
determines all bits of the original broadcast. -/
theorem WriterHistory.broadcast_of_pinned_decode {reg doneReg : Bank w} {es : List (TeamRAM.Event w)} {doneMem : Memory w}
    (W : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg published es doneReg doneMem)
    (own : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) own)
    (same : (Fin.ofNat (ar.n+1) (readCode (ar.n+1) raw.1),fun pair j => readCode (ar.header.cap+1) (raw.2 pair j)) =
      Scatter.Assignment.Routed.trueDeclaration ar.b ar.s q.1) :
    (show ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s by rw [room.geometry]; rfl) ▸
      raw=broadcast ar.b ar.s q.1 := by
  obtain ⟨_,_,_,_,_,_,beforeWriter,_⟩ :=
    P.raw_schedule f old fresh gates outputs width off ell controls mac reg G claims pad raw R X room.boot room.geometry
      room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena room.labels room.cells room.teamCount
      room.teamArena room.budget room.million room.scaled room.controlLow room.pointers room.processors room.payload room.fields
      room.rawSpace room.records
  exact broadcast_of_decoded ar own q raw _ (beforeWriter.sound W.prefixRun).1.1 same

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedCompletedPacket
section
/-! # The lead reader of the actual jointly supported teams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 3000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {common : CommonField G aux q k s ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r mult w pin : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)
local notation "bits" => (pairedTableParameters (k+1) s+2)*pin
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pin w (G.Entry ⊕ ι))
local notation "dim" => pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)

variable (l : SignedTaskArena.Layout) (A : StartupArena)
    {sites time link inner n : ℕ} {Edge : Type} {gen : Fragment IO}
    (wire : Wiring R sites time ((pairedTableParameters (k+1) s+2)*pin) link inner n Edge)
    {pub : Fin (R+1) → Arg → Word w} {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    (col : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (boot : (x : {ext // PositiveExterior wire args col w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen wire pub regs args col x.val u)
    (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
    (next : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)

local notation3 (prettyPrint := false) "teams" => BootedPinStart.supportedTeam l.id boot limit burst cap next

/-- Each jointly reached prefix already carries its actual pinned digits on
the lead team. Applying the boot reader and its native protected-memory return
gives the complete pre-finish packet on precisely those digits. -/
noncomputable def ChosenReader.supportedLeadPacket
    (source : ∀ x, reader.ProtectedReader l A wire (boot x 0) limit burst cap)
    (kept : ∀ z : JointBeforeCells teams, let b := boot ⟨z.1.val,z.1.property.1⟩ 0
      ReaderKept A (6+3*reader.gates+query) bits b.memory (b.pins (z.2 0).1).val.2.2 (z.2 0).2.val.2.2)
    (z : JointBeforeCells teams) : (row : Fin bits → Bool) × reader.LeadPacketAt l A wire (teams z.1 0) (z.2 0) row col :=
  ⟨(z.2 0).1,source ⟨z.1.val,z.1.property.1⟩ (next z.1 0) (z.2 0) (kept z)⟩

/-- The row supplied by a reached lead packet is the actual raw pin vector
of the positive prefix. -/
theorem ChosenReader.supportedLeadPacket_digits
    (source : ∀ x, reader.ProtectedReader l A wire (boot x 0) limit burst cap)
    (kept : ∀ z : JointBeforeCells teams, let b := boot ⟨z.1.val,z.1.property.1⟩ 0
      ReaderKept A (6+3*reader.gates+query) bits b.memory (b.pins (z.2 0).1).val.2.2 (z.2 0).2.val.2.2)
    (z : JointBeforeCells teams) :
    List.ofFn (reader.supportedLeadPacket l A wire col boot limit burst cap next source kept z).1 = List.ofFn (z.2 0).1 := rfl

local notation3 (prettyPrint := false) "runTeams" N:arg => BootedPinStart.supportedTeam l.id boot limit burst cap N

/-- The lead packet on each supported continuation and original checked
completion of this fixed boot. -/
def ChosenReader.SupportedColumnPackets : Type 1 :=
  ∀ (nextRun : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)
    {Hist : Type} {Route : Hist → Type} {Private : Hist → Type}
    {Report : (i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (q : Hist) → Route q → Type}
    {digits reserve groups capacity : ℕ}
    (joined : ∀ (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) (p : (u : Fin (R+1)) → ((runTeams nextRun) x u).Prefix),
      JoinedCells (fun u => ((runTeams nextRun) x u).pub) (fun u => ((runTeams nextRun) x u).postMemory) (fun u => ((runTeams nextRun) x u).generated) p)
    (prep : JointBeforeCells (runTeams nextRun) ≃ PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report)
    (banks : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report,
      (joined (prep.symm f).1 (prep.symm f).2).Private ≃ Private f.2.1)
    {i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool} {hist : Hist} {v : Route hist × Private hist}
    (rows : PreparedCellRows (runTeams nextRun) joined prep banks i hist v)
    (fields : PositiveFields reserve l.cube.n groups capacity (R+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits)
    (H : rows.candidate.Completion fields)
    (ib hb sb : Fin (R+1) → ℕ)
    (_protectedWords : ∀ t,H.Protected rows.candidate (PositiveFields.canonicalSubtotals digits H.rows) t l A)
    (_kept : ∀ z : JointBeforeCells (runTeams nextRun), let b := boot ⟨z.1.val,z.1.property.1⟩ 0
      ReaderKept A (6+3*reader.gates+query) bits b.memory (b.pins (z.2 0).1).val.2.2 (z.2 0).2.val.2.2)
    (_decoded : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report, let z : JointBeforeCells (runTeams nextRun) := prep.symm f
      List.ofFn (z.2 0).1=List.ofFn ((wire.jointGuess ib hb sb).symm f.1 0)),
    reader.CompletedPacket wire rows.candidate H i col

/-- The same native return that completes the report core supplies its
post-call Fourier packet. Only the actual pin-digit readback is used to
interpret its original row. -/
noncomputable def ChosenReader.completedPacketAtSupported
    (source : ∀ x, reader.ProtectedReader l A wire (boot x 0) limit burst cap)
    (pdim : l.p.parameters = pairedTableParameters (k+1) s)
    (gdim : Fintype.card (G.Entry ⊕ ι)=l.p.report.gadgets) (nt : l.cube.teams=R+1)
    : reader.SupportedColumnPackets l A wire col boot limit burst cap := by
  intro nextRun Hist Route Private Report digits reserve groups capacity joined prep banks i hist v rows fields H ib hb sb
    protectedWords kept decoded
  exact reader.completedPacketAtPrepared l A wire (runTeams nextRun) joined prep banks rows fields H col ib hb sb pdim gdim nt protectedWords
    (reader.supportedLeadPacket l A wire col boot limit burst cap nextRun source kept)
    (reader.supportedLeadPacket_digits l A wire col boot limit burst cap nextRun source kept) decoded
/-- The protected completion of a real guarded bank and its exact original
column can be chosen together with the routed packet of that same completion. -/
theorem ChosenReader.guardedPacketsAtSupported
    (source : ∀ x, reader.ProtectedReader l A wire (boot x 0) limit burst cap)
    (pdim : l.p.parameters = pairedTableParameters (k+1) s)
    (gdim : Fintype.card (G.Entry ⊕ ι)=l.p.report.gadgets) (nt : l.cube.teams=R+1)
    (nextRun : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)
    {Hist : Type} {Route : Hist → Type} {Private : Hist → Type}
    {Report : (i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (q : Hist) → Route q → Type}
    {digits reserve groups capacity : ℕ}
    (joined : ∀ (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) (p : (u : Fin (R+1)) → ((runTeams nextRun) x u).Prefix),
      JoinedCells (fun u => ((runTeams nextRun) x u).pub) (fun u => ((runTeams nextRun) x u).postMemory) (fun u => ((runTeams nextRun) x u).generated) p)
    (prep : JointBeforeCells (runTeams nextRun) ≃ PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report)
    (banks : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report,
      (joined (prep.symm f).1 (prep.symm f).2).Private ≃ Private f.2.1)
    {i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool} {hist : Hist} {v : Route hist × Private hist}
    (rows : PreparedCellRows (runTeams nextRun) joined prep banks i hist v)
    (fields : PositiveFields reserve l.cube.n groups capacity (R+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits)
    (actualRows : Fin (R+1) → Fin (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) → ℕ)
    (trueColumn : Fin (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) → ℕ)
    (completed : ∃ H : rows.candidate.Completion fields, H.rows=actualRows ∧
      (∀ proposal t,H.Protected rows.candidate proposal t l A) ∧ ∀ c, (∑ t,H.rows t c)=trueColumn c)
    (ib hb sb : Fin (R+1) → ℕ)
    (kept : ∀ z : JointBeforeCells (runTeams nextRun), let b := boot ⟨z.1.val,z.1.property.1⟩ 0
      ReaderKept A (6+3*reader.gates+query) bits b.memory (b.pins (z.2 0).1).val.2.2 (z.2 0).2.val.2.2)
    (decoded : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report, let z : JointBeforeCells (runTeams nextRun) := prep.symm f
      List.ofFn (z.2 0).1=List.ofFn ((wire.jointGuess ib hb sb).symm f.1 0)) :
    ∃ H : rows.candidate.Completion fields, Nonempty (reader.CompletedPacket wire rows.candidate H i col) ∧
      ∀ c,(∑ t,H.rows t c)=trueColumn c := by
  obtain ⟨H,_,safe,ok⟩ := completed
  refine ⟨H,⟨?_⟩,ok⟩
  exact reader.completedPacketAtSupported l A wire col boot limit burst cap source pdim gdim nt nextRun joined prep banks
    rows fields H ib hb sb (safe (PositiveFields.canonicalSubtotals digits H.rows)) kept decoded

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDecodedGuardedPackets
section
/-! # The completed guarded packet on the original history decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 3000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {common : CommonField G aux q k s ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r mult w pin : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)
local notation "bits" => (pairedTableParameters (k+1) s+2)*pin
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pin w (G.Entry ⊕ ι))
local notation "dim" => pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)

variable (l : SignedTaskArena.Layout) (A : StartupArena)
    {sites time link inner n : ℕ} {Edge : Type}
    (wire : Wiring R sites time ((pairedTableParameters (k+1) s+2)*pin) link inner n Edge)
    {pub : Fin (R+1) → Arg → Word w} {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    (col : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (boot : (x : {ext // PositiveExterior wire args col w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver wire pub regs args col x.val u)
    (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
open Routing BootedPinStart

/-- The prepared packet property on one fixed boot and live column,
with every accepted core indexed by the actual supported source decoder. -/
def ChosenReader.GuardedDecodedColumn : Prop :=
  ∀ (run : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id SparseExterior.driver n (pub u)
          (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)
    {Hist : Type} {Route : Hist → Type} {Report : (Fin bits → Bool) → (h : Hist) → Route h → Type}
    {reserve groups capacity digits : ℕ}
    (L : WireLayout (R+1) sites link) (headerWidth : L.header=PositiveFields.width reserve l.cube.n groups capacity (R+1) dim digits)
    (enc : Hist ↪ (Fin reserve → Bool)) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u,(wire.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (decoder : PreparedHistoryDecoder SparseExterior.driver l.id wire pub regs col L headerWidth enc args fixed hw size base fit boot)
    (routed : ∀ (i : Fin bits → Bool) (h : Hist) (claim : Fin ((R+1)*dim*digits) → Bool),
      (Σ c : Physical.Broadcast l.cube.n groups capacity,
        ParsedPreCall wire args col L fixed hw size base fit headerWidth (fun x u => (boot x u).start)
          (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
          (fun _ _ => rfl) l.id i ⟨enc h,c,claim⟩) ≃ Σ v : Route h,Report i h v),
    let teams := BootedPinStart.supportedTeam l.id boot limit burst cap run
    let prep := (decoder.supported limit burst cap run Route Report routed).val
    ∀ {Private : Hist → Type}
      (joined : ∀ x (p : (u : Fin (R+1)) → (teams x u).Prefix),
        JoinedCells (fun u => (teams x u).pub) (fun u => (teams x u).postMemory) (fun u => (teams x u).generated) p)
      (banks : ∀ f : PreparedFields (Fin bits → Bool) Hist (Fin ((R+1)*dim*digits) → Bool) Route Report,
        (joined (prep.symm f).1 (prep.symm f).2).Private ≃ Private f.2.1)
      {i : Fin bits → Bool} {hist : Hist} {v : Route hist × Private hist}
      (rows : PreparedCellRows teams joined prep banks i hist v)
      (fields : PositiveFields reserve l.cube.n groups capacity (R+1) dim digits)
      (actualRows : Fin (R+1) → Fin dim → ℕ) (trueColumn : Fin dim → ℕ),
      (∃ H : rows.candidate.Completion fields,H.rows=actualRows ∧ (∀ proposed t,H.Protected rows.candidate proposed t l A) ∧
        ∀ c,(∑ t,H.rows t c)=trueColumn c) →
      (∀ z : JointBeforeCells teams, let b := boot ⟨z.1.val,z.1.property.1⟩ 0
        ReaderKept A (6+3*reader.gates+query) bits b.memory (b.pins (z.2 0).1).val.2.2 (z.2 0).2.val.2.2) →
      ∃ H : rows.candidate.Completion fields, Nonempty (reader.CompletedPacket wire rows.candidate H i col) ∧
        ∀ c,(∑ t,H.rows t c)=trueColumn c

/-- A source history decoder supplies the pinned lead row on the very
preparation equivalence used to construct the original routed candidate.
The proof selects the completed report bank once on that same prefix. -/
theorem ChosenReader.guardedPacketsAtDecoded
    (source : ∀ x, reader.ProtectedReader l A wire (boot x 0) limit burst cap)
    (pdim : l.p.parameters=pairedTableParameters (k+1) s)
    (gdim : Fintype.card (G.Entry ⊕ ι)=l.p.report.gadgets) (nt : l.cube.teams=R+1)
    : reader.GuardedDecodedColumn l A wire col boot limit burst cap := by
  intro run Hist Route Report reserve groups capacity digits L headerWidth enc fixed hw size base fit decoder routed
    teams prep Private joined banks i hist v rows fields actualRows trueColumn completed kept
  exact reader.guardedPacketsAtSupported l A wire col boot limit burst cap source pdim gdim nt run
    joined prep banks rows fields actualRows trueColumn completed (fun u => (args u).ibase) (fun u => (args u).hbase)
    (fun u => (args u).starbase) kept (decoder.supportedLeadDigits routed limit burst cap run)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedDecoderPackets
section
/-! # Completed packets on an already installed history decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 3000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {common : CommonField G aux q k s ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r mult w pin : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)
local notation "bits" => (pairedTableParameters (k+1) s+2)*pin
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pin w (G.Entry ⊕ ι))
local notation "dim" => pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)

variable (l : SignedTaskArena.Layout) (A : StartupArena)
    {sites time link inner n : ℕ} {Edge : Type}
    (wire : Wiring R sites time ((pairedTableParameters (k+1) s+2)*pin) link inner n Edge)
    {pub : Fin (R+1) → Arg → Word w} {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    (col : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (boot : (x : {ext // PositiveExterior wire args col w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver wire pub regs args col x.val u)
    (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
open Routing BootedPinStart

/-- The guarded packet property with the source history decoder already
fixed, before the routed source, supported continuation and private report
bits are selected. -/
def ChosenReader.GuardedIssuedDecoder
    {Hist : Type}
    {reserve groups capacity digits : ℕ}
    {L : WireLayout (R+1) sites link} {headerWidth : L.header=PositiveFields.width reserve l.cube.n groups capacity (R+1) dim digits}
    {enc : Hist ↪ (Fin reserve → Bool)} {fixed : Block (R+1)} {hw : 0<w}
    {size : ∀ u, (args u).header=L.header} {base : Fin (R+1) → ℕ}
    {fit : ∀ u,(wire.transferFrame u (args u).header (args u).dst).Fits w (base u)}
    (decoder : PreparedHistoryDecoder SparseExterior.driver l.id wire pub regs col L headerWidth enc args fixed hw size base fit boot)
    : Prop :=
  ∀ (run : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id SparseExterior.driver n (pub u)
          (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)
    {Route : Hist → Type} {Report : (Fin bits → Bool) → (h : Hist) → Route h → Type}
    (routed : ∀ (i : Fin bits → Bool) (h : Hist) (claim : Fin ((R+1)*dim*digits) → Bool),
      (Σ c : Physical.Broadcast l.cube.n groups capacity,
        ParsedPreCall wire args col L fixed hw size base fit headerWidth (fun x u => (boot x u).start)
          (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
          (fun _ _ => rfl) l.id i ⟨enc h,c,claim⟩) ≃ Σ v : Route h,Report i h v),
    let teams := BootedPinStart.supportedTeam l.id boot limit burst cap run
    let prep := (decoder.supported limit burst cap run Route Report routed).val
    ∀ {Private : Hist → Type}
      (joined : ∀ x (p : (u : Fin (R+1)) → (teams x u).Prefix),
        JoinedCells (fun u => (teams x u).pub) (fun u => (teams x u).postMemory) (fun u => (teams x u).generated) p)
      (banks : ∀ f : PreparedFields (Fin bits → Bool) Hist (Fin ((R+1)*dim*digits) → Bool) Route Report,
        (joined (prep.symm f).1 (prep.symm f).2).Private ≃ Private f.2.1)
      {i : Fin bits → Bool} {hist : Hist} {v : Route hist × Private hist}
      (rows : PreparedCellRows teams joined prep banks i hist v)
      (fields : PositiveFields reserve l.cube.n groups capacity (R+1) dim digits)
      (actualRows : Fin (R+1) → Fin dim → ℕ) (trueColumn : Fin dim → ℕ),
      (∃ H : rows.candidate.Completion fields,H.rows=actualRows ∧ (∀ proposed t,H.Protected rows.candidate proposed t l A) ∧
        ∀ c,(∑ t,H.rows t c)=trueColumn c) →
      (∀ z : JointBeforeCells teams, let b := boot ⟨z.1.val,z.1.property.1⟩ 0
        ReaderKept A (6+3*reader.gates+query) bits b.memory (b.pins (z.2 0).1).val.2.2 (z.2 0).2.val.2.2) →
      ∃ H : rows.candidate.Completion fields, Nonempty (reader.CompletedPacket wire rows.candidate H i col) ∧
        ∀ c,(∑ t,H.rows t c)=trueColumn c

/-- Specialize a checked guarded column to the particular decoder already
installed by the calendar on these original boots. -/
theorem ChosenReader.guardedPacketsOnIssuedDecoder
    (attached : reader.GuardedDecodedColumn l A wire col boot limit burst cap)
    {Hist : Type}
    {reserve groups capacity digits : ℕ}
    {L : WireLayout (R+1) sites link} {headerWidth : L.header=PositiveFields.width reserve l.cube.n groups capacity (R+1) dim digits}
    {enc : Hist ↪ (Fin reserve → Bool)} {fixed : Block (R+1)} {hw : 0<w}
    {size : ∀ u, (args u).header=L.header} {base : Fin (R+1) → ℕ}
    {fit : ∀ u,(wire.transferFrame u (args u).header (args u).dst).Fits w (base u)}
    (decoder : PreparedHistoryDecoder SparseExterior.driver l.id wire pub regs col L headerWidth enc args fixed hw size base fit boot)
    : reader.GuardedIssuedDecoder l A wire col boot limit burst cap decoder := by
  intro run Route Report routed
  exact attached run L headerWidth enc fixed hw size base fit decoder routed

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalGuardedPreparedColumn
section
/-! # The checked packet after fixing the actual prepared equivalence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 3000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {common : CommonField G aux q k s ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r mult w pin : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)
local notation "bits" => (pairedTableParameters (k+1) s+2)*pin
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pin w (G.Entry ⊕ ι))
local notation "dim" => pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)

variable (l : SignedTaskArena.Layout) (A : StartupArena)
    {sites time link inner n : ℕ} {Edge : Type}
    (wire : Wiring R sites time ((pairedTableParameters (k+1) s+2)*pin) link inner n Edge)
    {pub : Fin (R+1) → Arg → Word w} {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    (col : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (boot : (x : {ext // PositiveExterior wire args col w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver wire pub regs args col x.val u)
    (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
open Routing BootedPinStart

/-- The last packet after the continuation and the original prepared reader
equivalence have already been fixed. It retains the same physical prefix for
every possible report proposal. -/
def ChosenReader.GuardedPreparedColumn
    (run : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id SparseExterior.driver n (pub u)
          (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)
    (reserve groups capacity digits : ℕ) {Hist : Type} {Route : Hist → Type}
    {Report : (Fin bits → Bool) → (h : Hist) → Route h → Type}
    (prep : JointBeforeCells (BootedPinStart.supportedTeam l.id boot limit burst cap run) ≃
      PreparedFields (Fin bits → Bool) Hist (Fin ((R+1)*dim*digits) → Bool) Route Report) : Prop :=
    let teams := BootedPinStart.supportedTeam l.id boot limit burst cap run
    ∀ {Private : Hist → Type}
      (joined : ∀ x (p : (u : Fin (R+1)) → (teams x u).Prefix),
        JoinedCells (fun u => (teams x u).pub) (fun u => (teams x u).postMemory) (fun u => (teams x u).generated) p)
      (banks : ∀ f : PreparedFields (Fin bits → Bool) Hist (Fin ((R+1)*dim*digits) → Bool) Route Report,
        (joined (prep.symm f).1 (prep.symm f).2).Private ≃ Private f.2.1)
      {i : Fin bits → Bool} {hist : Hist} {v : Route hist × Private hist}
      (rows : PreparedCellRows teams joined prep banks i hist v)
      (fields : PositiveFields reserve l.cube.n groups capacity (R+1) dim digits)
      (actualRows : Fin (R+1) → Fin dim → ℕ) (trueColumn : Fin dim → ℕ),
      (∃ H : rows.candidate.Completion fields,H.rows=actualRows ∧ (∀ proposed t,H.Protected rows.candidate proposed t l A) ∧
        ∀ c,(∑ t,H.rows t c)=trueColumn c) →
      (∀ z : JointBeforeCells teams, let b := boot ⟨z.1.val,z.1.property.1⟩ 0
        ReaderKept A (6+3*reader.gates+query) bits b.memory (b.pins (z.2 0).1).val.2.2 (z.2 0).2.val.2.2) →
      ∃ H : rows.candidate.Completion fields, Nonempty (reader.CompletedPacket wire rows.candidate H i col) ∧
        ∀ c,(∑ t,H.rows t c)=trueColumn c

/-- The packet on a checked decoder is a packet on exactly its returned
preparation, including every independent native subtotal and report. -/
theorem ChosenReader.preparedPacketsOnIssued
    {Hist : Type}
    {reserve groups capacity digits : ℕ}
    {L : WireLayout (R+1) sites link} {headerWidth : L.header=PositiveFields.width reserve l.cube.n groups capacity (R+1) dim digits}
    {enc : Hist ↪ (Fin reserve → Bool)} {fixed : Block (R+1)} {hw : 0<w}
    {size : ∀ u, (args u).header=L.header} {base : Fin (R+1) → ℕ}
    {fit : ∀ u,(wire.transferFrame u (args u).header (args u).dst).Fits w (base u)}
    (decoder : PreparedHistoryDecoder SparseExterior.driver l.id wire pub regs col L headerWidth enc args fixed hw size base fit boot)
    (issued : reader.GuardedIssuedDecoder l A wire col boot limit burst cap decoder)
    (run : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id SparseExterior.driver n (pub u)
          (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)
    {Route : Hist → Type} {Report : (Fin bits → Bool) → (h : Hist) → Route h → Type}
    (routed : ∀ (i : Fin bits → Bool) (h : Hist) (claim : Fin ((R+1)*dim*digits) → Bool),
      (Σ c : Physical.Broadcast l.cube.n groups capacity,
        ParsedPreCall wire args col L fixed hw size base fit headerWidth (fun x u => (boot x u).start)
          (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
          (fun _ _ => rfl) l.id i ⟨enc h,c,claim⟩) ≃ Σ v : Route h,Report i h v) :
    reader.GuardedPreparedColumn l A wire col boot limit burst cap run reserve groups capacity digits
      (decoder.supported limit burst cap run Route Report routed).val :=
  issued run routed

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalGuardedPreparationTransport
section
/-! # Guarded packets along the original preparation equality -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 3000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {common : CommonField G aux q k s ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r mult w pin : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)
local notation "bits" => (pairedTableParameters (k+1) s+2)*pin
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pin w (G.Entry ⊕ ι))
local notation "dim" => pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)

variable (l : SignedTaskArena.Layout) (A : StartupArena)
    {sites time link inner n : ℕ} {Edge : Type}
    (wire : Wiring R sites time ((pairedTableParameters (k+1) s+2)*pin) link inner n Edge)
    {pub : Fin (R+1) → Arg → Word w} {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    (col : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (boot : (x : {ext // PositiveExterior wire args col w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver wire pub regs args col x.val u)
    (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
open Routing BootedPinStart

/-- Transport the protected packet using the identified physical preparation.
The equality determines the original routed inverse and all report witnesses. -/
theorem ChosenReader.preparedPacketsAlong
    {Hist : Type}
    {reserve groups capacity digits : ℕ}
    {L : WireLayout (R+1) sites link} {headerWidth : L.header=PositiveFields.width reserve l.cube.n groups capacity (R+1) dim digits}
    {enc : Hist ↪ (Fin reserve → Bool)} {fixed : Block (R+1)} {hw : 0<w}
    {size : ∀ u, (args u).header=L.header} {base : Fin (R+1) → ℕ}
    {fit : ∀ u,(wire.transferFrame u (args u).header (args u).dst).Fits w (base u)}
    (decoder : PreparedHistoryDecoder SparseExterior.driver l.id wire pub regs col L headerWidth enc args fixed hw size base fit boot)
    (issued : reader.GuardedIssuedDecoder l A wire col boot limit burst cap decoder)
    (run : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id SparseExterior.driver n (pub u)
          (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)
    {Route : Hist → Type} {Report : (Fin bits → Bool) → (h : Hist) → Route h → Type}
    {routed : ∀ (i : Fin bits → Bool) (h : Hist) (claim : Fin ((R+1)*dim*digits) → Bool),
      (Σ c : Physical.Broadcast l.cube.n groups capacity,
        ParsedPreCall wire args col L fixed hw size base fit headerWidth (fun x u => (boot x u).start)
          (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
          (fun _ _ => rfl) l.id i ⟨enc h,c,claim⟩) ≃ Σ v : Route h,Report i h v}
    {prep : JointBeforeCells (BootedPinStart.supportedTeam l.id boot limit burst cap run) ≃
      PreparedFields (Fin bits → Bool) Hist (Fin ((R+1)*dim*digits) → Bool) Route Report}
    (same : prep = (decoder.supported limit burst cap run Route Report routed).val) :
    reader.GuardedPreparedColumn l A wire col boot limit burst cap run reserve groups capacity digits prep := by
  rw [same]
  refine fun {Private} => ?_
  exact reader.preparedPacketsOnIssued l A wire col boot limit burst cap decoder issued run routed (Private:=Private)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedLeadPacket
section
/-! # The Fourier reader on the physically installed frozen signed tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins RoutingISA.Evaluator CompactMachine CellMacro.Generator JointHeader
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 3500000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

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

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)


local notation3 (prettyPrint := false) "held" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "off" => StartupArena.literal A₀/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve t.size o field*rw) r
local notation3 (prettyPrint := false) "wordExt" u => Allocation.fields (pinned u) fresh reserve t.size o field off ell
local notation3 (prettyPrint := false) "payloads" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve t.size o field rw) t
    (fun i => StartupArena.broadcastBase A₀+1+Fin.val i))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))

/-- The actual frozen site and its real bootstrap certify the lead reader
on each returning supported prefix. The gate table, extension, guess and
input lengths are those of this very signed deployment. -/
noncomputable def ChosenReader.deployedLeadPacket
    (col : Fin indexWidth → Bool) (ext : Exterior R r link → Bool) (header : List Bool)
    (positive : 0 < L.header) (copiesFit : reader.packetBitCount ≤ r)
    (cap : TeamScales.width (k+1) (1/2) ≤ (held).burst.val) :
  let A := A₀
  let z := held
  let G := wiringWith physical P z indexWidth link (k+1) ec fit
  let pack := fun v : Fin (R+1) => reader.nativePacket (task.valuation rw) (task.entry rw query guesses reader.gates)
    A.ibase A.hbase task.tallyBits (wordExt v)
  let args := fun v : Fin (R+1) => A.unitAddresses (adviceOffsetWith physical r 32 64 rw (k+1)) (pack v)
  let f := G.transferFrame 0 L.header A.broadcastBase
  ∀ (B : BootedPinStart SparseExterior.driver G z.publicWords z.registers args col ext 0)
    (_ : BootHeaderState (G.processorFields 0 col ext A.ibase A.hbase (args 0).starbase) f (args 0).advice
      (pack 0) (z.publicWords 0) header B.out B.memory)
    (_ : A.next<2^rw) (_ : task.endAddress rw query guesses reader.gates<2^rw),
      reader.ProtectedReader task A G B z.limit.val z.burst.val cap := by
  intro A z G pack args f B boot ceiling endRoom
  exact reader.leadPacketAfterBoot physical P S fit L (fun _ => task) (fun _ => origin) (fun _ => 0)
          (fun u => wordExt u) dir (signedBootStripe first) (Allocation.stripe fresh reserve t.size o field off ell)
          (fun _ => []) payloads strings task.id SparseExterior.driver col ext header positive copiesFit
          z.limit.val z.burst.val cap B boot ceiling endRoom

/-- On the positive branch the reference data are recovered from the actual
common header. Supply the fitted meter for the deployed block and the
returned protected bank on the supported prefix. -/
noncomputable def ChosenReader.deployedLeadPacketAt
    (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) (Allocation.stripe fresh reserve t.size o field off ell))
    (three : 2<R+1) (positive : 0 < L.header) (headerCap : L.header≤r*link) (copiesFit : reader.packetBitCount ≤ r)
    (ceiling : (A₀).next < 2^rw) (hw : 0<rw) (teams : task.cube.teams=R+1) (teamFit : R+1<2^rw)
    (secondary : (A₀).next ≤ task.cube.header.header) (endRoom : task.endAddress rw query guesses reader.gates < 2^rw)
    (cap : TeamScales.width (k+1) (1/2) ≤ (held).burst.val) :
    let A := A₀
    let z := held
    let G := wiringWith physical P z indexWidth link (k+1) ec fit
    let pack := fun v : Fin (R+1) => reader.nativePacket (task.valuation rw) (task.entry rw query guesses reader.gates)
      A.ibase A.hbase task.tallyBits (wordExt v)
    let addr := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := fun v : Fin (R+1) => A.unitAddresses addr (pack v)
    let frame := fun u => G.transferFrame u (args u).header (args u).dst
    let loc := fun u => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, packetUnitBudget (args u).advice.count rw (frame u) (loc u) ≤ z.limit.val) →
    ∀ (col : Fin indexWidth → Bool) (x : {e // PositiveExterior G args col rw e})
      (B : BootedPinStart SparseExterior.driver G z.publicWords z.registers args col x.val 0),
      reader.ProtectedReader task A G B z.limit.val z.burst.val cap := by
  intro A z G pack addr args frame loc clock col x B

  have ready (u : Fin (R+1)) : (args u).Fitted G u (pack u) (z.publicWords u) addr ∧
    packetUnitBudget (args u).advice.count rw (frame u) (loc u) ≤ z.limit.val :=
    ⟨by
      rw [show z.publicWords u=_ from reader.deployed_publicOperands physical P S fit W pos sites edges ports
        copies bundles headerFactor L t task exteriorBudget u]
      exact fitted_programArena physical P z fit L.header reader.packetBitCount u (pack u) ((ordinary).publicWords u)
        three positive headerCap (reader.packetAt_length (ReaderPlacement.inArena A (task.valuation rw)
          (task.entry rw query guesses reader.gates) task.tallyBits (wordExt u))).le copiesFit ceiling,clock u⟩
  have get := reader.deployed_boot_reader physical P S fit W pos sites edges ports copies bundles headerFactor L t task
      exteriorBudget fixed regions copiesFit ceiling hw teams teamFit secondary endRoom ready col x 0 B
  exact reader.deployedLeadPacket physical P S fit W pos sites edges ports copies bundles headerFactor L t task
        exteriorBudget col x.val (JointHeader.observed L x.val fixed) positive copiesFit cap B get.2.1 ceiling endRoom

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateLookupPublication
section
/-! # Signed lookup publication from the admitted physical site histories -/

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

/-- The signed publication carried by this selected family of candidate sites.
Its two native returns and its full writer history use these sites directly. -/
noncomputable abbrev PreparationFrame.WriterProjection.candidatePublication
    (site : ∀ (x : X) u, CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin x.val (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount)
    (F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back))
    (proj : PreparationFrame.WriterProjection G wire ar D pp lp owner decl grp frame header pin guess dst ib hb sb
      (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) (fun x u => (site (back x) u).epoch)
      (fun x u => (site (back x) u).published) (fun x u => (site (back x) u).receipt.endReg) (fun x u => (site (back x) u).receipt.out)
      (fun x u => (site (back x) u).receipt.events) (fun x u => (site (back x) u).receipt.history) F) : F.LookupPublication task :=
  ⟨D,pp,lp,owner,grp,frame,guess,dst,ib,hb,sb,
    fun x u => (site (back x) u).epoch,fun x u => (site (back x) u).published,
    fun x u => (site (back x) u).receipt.endReg,fun x u => (site (back x) u).receipt.out,
    fun x u => (site (back x) u).receipt.events,fun x u => (site (back x) u).receipt.history,proj⟩

/-- The same signed writer which supplies the epoch and directory returns
also supplies the actual scanner, fixed constants and decoded pointer words
on every admitted exterior and reached team. -/
theorem PreparationFrame.WriterProjection.candidateSharedCubeWords
    (site : ∀ (x : X) u, CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin x.val (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount)
    (F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back))
    (proj : PreparationFrame.WriterProjection G wire ar D pp lp owner decl grp frame header pin guess dst ib hb sb
      (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) (fun x u => (site (back x) u).epoch)
      (fun x u => (site (back x) u).published) (fun x u => (site (back x) u).receipt.endReg) (fun x u => (site (back x) u).receipt.out)
      (fun x u => (site (back x) u).receipt.events) (fun x u => (site (back x) u).receipt.history) F)
    (signed : ∀ (x : X) u, ∃ (old : Fin 81 → Word w) (origin edges cells pinned subtotal : ℕ),
      (site x u).old=routingExtension (task.extension pinned u.val subtotal old) D origin edges cells)
    (valid : declarationInRange word)
    (axes : task.cube.header.a=task.cube.n+1) (space : task.after.packed≤2^w) :
    ∀ (x : HeaderExterior wire header) (u : Fin (R+1)), SharedCubeWords task decl F.group u.val
      (readings ((pub ∘ back) x u)) (F.source x u) count := by
  intro x u
  let z := site (back x) u
  obtain ⟨old,origin,edges,cells,pinned,subtotal,installed⟩ := signed (back x) u
  have boot := z.input
  rw [show z.old=routingExtension (task.extension pinned (BF u).team subtotal old) D origin edges cells from installed] at boot
  rw [proj.groupNumber]
  exact z.receipt.shared_cube_words task z.placement (BF u) old origin edges cells pinned subtotal z.fresh z.gates
    z.outputs z.width z.off z.ell z.control z.profile z.claims z.pad word z.actual boot valid axes space (proj.image x u)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedLookupSites
section
/-! # Keeping each attained signed site when forming an admissible lookup frame -/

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
/-- The calibrated publication and its actual per-site observations,
retained together when selecting an admissible frame. -/
structure PreparationFrame.SelectedLookupSites
    (F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back))
    (evidence : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Prop) where
  /-- One physically returned signed processor at each exterior and team. -/
  site : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u)
  attained : ∀ x u, evidence x u (site x u)
  projection : PreparationFrame.WriterProjection G wire ar D pp lp owner decl grp frame header pin guess dst ib hb sb
      (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) (fun x u => (site (back x) u).epoch)
      (fun x u => (site (back x) u).published) (fun x u => (site (back x) u).receipt.endReg) (fun x u => (site (back x) u).receipt.out)
      (fun x u => (site (back x) u).receipt.events) (fun x u => (site (back x) u).receipt.history) F

variable {G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
  pub mac reg mem host key sizes N cell label recv amount wire same}

/-- Read the publication of the selected family at its true epoch, directory
return, and complete shared-writer run. -/
noncomputable abbrev PreparationFrame.SelectedLookupSites.publication
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence) : F.LookupPublication task :=
  chosen.projection.candidatePublication G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase
    owner word pub mac reg mem host key sizes N cell label recv amount wire same chosen.site F

/-- The original signed candidate whose returns run at this exterior on the
chosen wire. The input remains the one before the layout was widened. -/
noncomputable abbrev PreparationFrame.SelectedLookupSites.returnedSite
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence) (x : HeaderExterior wire header) (u : Fin (R+1)) :=
  chosen.site (back x) u

/-- In the chosen frame, the original per-pin evidence and all shared-writer
stages refer to exactly the same return, including the memory from which
the frame reads its source words. -/
theorem PreparationFrame.SelectedLookupSites.returnedSiteStages
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence) (x : HeaderExterior wire header) (u : Fin (R+1)) :
    evidence (back x) u (chosen.returnedSite x u) ∧
    chosen.publication.epoch x u=(chosen.returnedSite x u).epoch ∧
    chosen.publication.published x u=(chosen.returnedSite x u).published ∧
    chosen.publication.history x u=(chosen.returnedSite x u).receipt.history ∧
    F.source x u=readings (chosen.returnedSite x u).receipt.history.sharedInput :=
  ⟨chosen.attained _ _,rfl,rfl,rfl,chosen.projection.image x u⟩

/-- The common frame address remains the physical address used by every
returned site, also after the relayout of the exterior wires. -/
theorem PreparationFrame.SelectedLookupSites.commonFrame
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence) (x : HeaderExterior wire header) (u : Fin (R+1)) :
    readings ((pub ∘ back) x u) 0=chosen.publication.frame :=
  (chosen.site (back x) u).origin

/-- Read a signed source packet on this family's actual published state.
The raw words, directory and header all come from the retained candidate. -/
theorem PreparationFrame.SelectedLookupSites.sharedCubeWords
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    (signed : ∀ (x : X) u, ∃ (old : Fin 81 → Word w) (origin edges cells pinned subtotal : ℕ),
      (chosen.site x u).old=routingExtension (task.extension pinned u.val subtotal old) D origin edges cells)
    (valid : declarationInRange word) (axes : task.cube.header.a=task.cube.n+1) (space : task.after.packed≤2^w)
    (x : HeaderExterior wire header) (u : Fin (R+1)) :
    SharedCubeWords task decl F.group u.val (readings ((pub ∘ back) x u)) (F.source x u)
      (chosen.publication.directory.directory chosen.publication.privatePlacement chosen.publication.livePlacement).length :=
  chosen.projection.candidateSharedCubeWords G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase
    owner word pub mac reg mem host key sizes N cell label recv amount wire same chosen.site F signed valid axes space x u

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedCandidateWriterLookup
section
/-! # Reading the lookup selected by a candidate writer -/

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
local notation "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)


set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

local notation3 (prettyPrint := false) "atSite(" x "," u ")" => CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin (Subtype.val x) (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount

variable {G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
  pub mac reg mem host key sizes N cell label recv amount}

/-- Keep the site, its evidence and its calibrated writer from the same
candidate selection, on the wire chosen by that selection. -/
noncomputable def selectedLookupOfCandidateWriters
    (evidence : (x : X) → (u : Fin (R+1)) → atSite(x,u) → Prop)
    (result : ∃ site : (x : X) → (u : Fin (R+1)) → atSite(x,u),
      (∀ x u, evidence x u (site x u)) ∧
        ∃ (wire : WireLayout (R+1) r link) (same : wire.header = skeleton.header),
          let back := (HeaderExterior.changeLayout skeleton wire same header).symm
          ∃ F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back),
            PreparationFrame.WriterProjection G wire ar D pp lp owner decl grp frame header pin guess dst ib hb sb
              (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) (fun x u => (site (back x) u).epoch)
              (fun x u => (site (back x) u).published) (fun x u => (site (back x) u).receipt.endReg)
              (fun x u => (site (back x) u).receipt.out) (fun x u => (site (back x) u).receipt.events)
              (fun x u => (site (back x) u).receipt.history) F) :=
  let site := result.choose
  let attained := result.choose_spec
  let allocated := attained.2
  let wire := allocated.choose
  let same := allocated.choose_spec.choose
  let writer := allocated.choose_spec.choose_spec
  let F := writer.choose
  PreparationFrame.SelectedLookupSites.mk (task:=task) (skeleton:=skeleton) (header:=header)
    (wire:=wire) (same:=same) (F:=F) (evidence:=evidence) (word:=word) (label:=label) site attained.1 writer.choose_spec

end TeamContraction

end BorderVNP
end Computability
end OAI
end
