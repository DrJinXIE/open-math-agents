-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0126
import OAI.Fused.W0110
import OAI.Fused.W0031
import OAI.Fused.W0054
import OAI.Fused.W0093
import OAI.Fused.W0088
import OAI.Fused.W0130
import OAI.Computability.BorderVNP.PackedFinalCellFields
import OAI.Fused.B0194x2
import OAI.Fused.W0131
import OAI.Fused.W0120
import OAI.Fused.B0339
import OAI.Fused.W0119
import OAI.Fused.W0080
import OAI.Fused.W0077
import OAI.Fused.W0127b
import OAI.Fused.W0092
import OAI.Fused.W0096
import OAI.Fused.W0115
import OAI.Fused.W0018a
import OAI.Fused.W0082
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Fused.W0103
import OAI.Fused.W0086

-- SOURCE OAI.Computability.BorderVNP.DiagonalRegisteredHostScan
section
/-! # The original host reader on its registered routed assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Cube.Physical Cube.Physical.NativeAssignments

/-- Apply a registered reader to the matching physical transmission and its same native
observation. The requested output keeps both endpoint payloads of the original route. -/
theorem registeredHostScan {R w : Nat} {ar : CubeArena.Layout}
    {registered resident : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) →
      Fin ar.header.d → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {raw : Symbols ar.header.d → List Bool}
    {group : Fin ar.header.d → Fin (R+1)} {owned : TeamRows.Returns (Fin (R+1)) ar w}
    (names : registered=resident) (matched : Matching ar resident decl raw)
    (seen : ObservedOwned ar decl group owned resident raw matched.val)
    {claim : Routed (b:=ar.b) (s:=ar.s) registered → Prop}
    (read : ∀ mat : Matching ar registered decl raw, ObservedOwned ar decl group owned registered raw mat.val →
      claim mat.val) :
    claim (matched.val.atRegisteredOwner names) := by
  cases names
  exact read matched seen

end TeamContraction

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.Inherited

/-- Padding outside the live slots reads the same complete payload after recovering the registered owner. -/
theorem Routed.pins_atRegisteredOwner {D C n d blocks K h b s : Nat} {P Team : Type}
    {bits : P → Nat} (N : Network D P bits) (cell : N.Site → Fin C)
    {registered resident : (Packet n d blocks → Selector n K h) → Fin d → Team}
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (physical : Routed (b:=b) (s:=s) resident) (names : registered=resident) :
    RoutedPins N cell registered slot (physical.atRegisteredOwner names) ↔ RoutedPins N cell resident slot physical := by
  cases names
  rfl

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootedPublishedWidths
section
/-! # Native private widths at the published marker ranges of the genuine geometry return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins
open RoutingISA.CompactMachine PackedHistoryCircuit DiagonalResidueRAM CellMacro.Generator BorderVNP.Cube.Tally

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {regs : Fin (R+1) → RoutingISA.Bank w} {args : Fin (R+1) → UnitAddresses}
    {live : Fin d → Bool} {wire : Exterior R r link → Bool} {u : Fin (R+1)}
    (B : BootedPinStart gen G pub regs args live wire u)
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local notation3 (prettyPrint := false) "installed" => install gen n mac
local notation3 (prettyPrint := false) "L" => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "f" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "F" => G.processorFields u live wire (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "initial" => processorMemory F w

open Crossing Packing Packing.Inherited Packing.CellAddresses CellPacketGeometry CellPacketGeometry.History.Native
open CellSparse CellSparse.Packet CellSparse.Packet.Source RoutingISA.CellPacket

variable {D C a p chunk at₀ hdr : ℕ} {O E P : Type} {bits : P → ℕ}
    (dir : SiteWords.Directory (Fin a) O (C+1)) (ptr : O → E) (arg : E → ℕ)
    (slot : O → ℕ) (fs : O → List Factor)
    (ext scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool)
    (N : Network D P bits) (cell : N.Site → ℕ) (state : N.Site → Site)

/-- Apply the chosen packet theorem's returned-cell fields to the memory
of this exact reconstruct path. The physical arrays retain their marker
ranges, descriptor contents, and starting wire of each external field. -/
theorem BootedPinStart.publishedPrivateWidths {o time dest : ℕ} {ok : Prop} {words : Fin o → ℕ}
    {resident : (Fin (L).guessWidth → Bool) → Memory w → Prop}
    (paths : ProfilePaths (withStartup pinGeometry) (L).guessWidth (pub u) installed (regs u) initial ok
      time dest words resident)
    (address : ∀ j, arg (ptr j)=slot j)
    (all : ∀ ret : Returns (withStartup pinGeometry) (pub u) installed (regs u) initial,
      Published dir p chunk at₀ hdr ptr arg (readings ret.val.2.2) ∧
        ∀ c : Fin C, dir.privateWires c.castSucc=FinalCell.privateBits N cell state c.val)
    (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    let ram := readings geo.val.2.2
    resident g geo.val.2.2 ∧ B.used+traceCost (B.pins g).val.1+traceCost geo.val.1≤time ∧
    Published dir p chunk at₀ hdr ptr arg ram ∧
    ∃ fit : C+1+dir.words.length+(C+1)≤2^p,
    ∃ space : C+1+(Schema.coords (dir.referenceRows ptr).length).length+(C+1)≤2^chunk,
      let cells := atRanges (dest:=at₀) (H:=hdr) dir ptr fit space ram slot fs ext scratch burst external
      TypedBatch.SourceShape cells dir ∧
      (∀ c, CellMemory (cells c) ((cells c).publicBase+((Supplement.prefixParts (cells c)).flatMap Part.publicBuffer).length)
        (descriptorBank at₀ p+ram (descriptorBank at₀ p+(2^chunk+(Markers.stop space c).val))) ram) ∧
      ∀ c : Fin C, (Terminal.placeAt cells c.val).privateWires=externalBase N cell c.val (fun v => (state v).size) := by
  intro ram
  obtain ⟨⟨published,width⟩,kept,clock,_⟩ := B.allReturns_on_pin paths
    (fun _ m => Published dir p chunk at₀ hdr ptr arg (readings m) ∧
      ∀ c : Fin C, dir.privateWires c.castSucc=FinalCell.privateBits N cell state c.val) all g geo
  obtain ⟨fit,space,shape,read⟩ := published.places dir ptr ram slot fs ext scratch burst external address
  refine ⟨kept,clock,published,fit,space,shape,read,?_⟩
  intro c
  let places := atRanges (dest:=at₀) (H:=hdr) dir ptr fit space ram slot fs ext scratch burst external
  have ordinal : Terminal.placeAt places c.val=places c.castSucc :=
    congrArg places (Fin.ext (Nat.min_eq_left c.isLt.le))
  exact (congrArg Placed.privateWires ordinal).trans ((shape.privateWires c.castSucc).trans (width c))

/-- The true packet at each real cell ordinal has the private width, output
addresses and native instruction directory of the corresponding final cell. -/
theorem BootedPinStart.publishedCellFields {o time dest : ℕ} {ok : Prop} {words : Fin o → ℕ}
    {resident : (Fin (L).guessWidth → Bool) → Memory w → Prop}
    (paths : ProfilePaths (withStartup pinGeometry) (L).guessWidth (pub u) installed (regs u) initial ok
      time dest words resident)
    (address : ∀ j, arg (ptr j)=slot j)
    (reports : Fin C → List (List ℕ)) (directories : Fin C → CellSparse.Directory)
    (all : ∀ ret : Returns (withStartup pinGeometry) (pub u) installed (regs u) initial,
      Published dir p chunk at₀ hdr ptr arg (readings ret.val.2.2) ∧
        ∀ c : Fin C,
          (dir.privateWires c.castSucc=FinalCell.privateBits N cell state c.val ∧ dir.reports c.castSucc=reports c) ∧
            ∀ s pb db eb sc bu bytes,
              (dir.placed c.castSucc hdr s fs pb db eb sc bu bytes).directory=directories c)
    (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    let ram := readings geo.val.2.2
    resident g geo.val.2.2 ∧ B.used+traceCost (B.pins g).val.1+traceCost geo.val.1≤time ∧
    Published dir p chunk at₀ hdr ptr arg ram ∧
    ∃ fit : C+1+dir.words.length+(C+1)≤2^p,
    ∃ space : C+1+(Schema.coords (dir.referenceRows ptr).length).length+(C+1)≤2^chunk,
      let cells := atRanges (dest:=at₀) (H:=hdr) dir ptr fit space ram slot fs ext scratch burst external
      TypedBatch.SourceShape cells dir ∧
      (∀ c, CellMemory (cells c) ((cells c).publicBase+((Supplement.prefixParts (cells c)).flatMap Part.publicBuffer).length)
        (descriptorBank at₀ p+ram (descriptorBank at₀ p+(2^chunk+(Markers.stop space c).val))) ram) ∧
      ∀ c : Fin C,
        (Terminal.placeAt cells c.val).privateWires=externalBase N cell c.val (fun v => (state v).size) ∧
        (Terminal.placeAt cells c.val).reports=reports c ∧ (Terminal.placeAt cells c.val).directory=directories c := by
  intro ram
  obtain ⟨kept,clock,published,fit,space,shape,read,width⟩ :=
    B.publishedPrivateWidths dir ptr arg slot fs ext scratch burst external N cell state paths address
      (fun ret => ⟨(all ret).1,fun c => ((all ret).2 c).1.1⟩) g geo
  obtain ⟨ret,_⟩ := B.fullGeometryReturn g geo
  refine ⟨kept,clock,published,fit,space,shape,read,?_⟩
  intro c
  let places := atRanges (dest:=at₀) (H:=hdr) dir ptr fit space ram slot fs ext scratch burst external
  have ordinal : Terminal.placeAt places c.val=places c.castSucc :=
    congrArg places (Fin.ext (Nat.min_eq_left c.isLt.le))
  obtain ⟨⟨_,report⟩,source⟩ := (all ret).2 c
  refine ⟨width c,(congrArg Placed.reports ordinal).trans ((shape.reports c.castSucc).trans report),?_⟩
  exact (congrArg Placed.directory ordinal).trans (source slot _ _ _ _ _ _)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedFrozenFront
section
/-! # The actual deployed site as the chosen positive geometry reader -/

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


local notation "off" => StartupArena.literal A₀/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation3 (prettyPrint := false) "sitePlace" => fun u : Fin (R+1) => ReaderPlacement.inArena A₀
  (places u).valuation (places u).entry (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
local notation3 (prettyPrint := false) "geo" => fun _ : Fin (R+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw)
  fresh (Allocation.packed fresh reserve (Table.size t) o field rw) t (fun i => (A₀).broadcastBase+1+i.val))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))
local notation3 (prettyPrint := false) "deployed" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget

/-- Use the installed table directly in the chosen profile geometry, including
its actual allocated reader placement, signed descriptions and exterior budget. -/
theorem ChosenReader.deployedFrozenSites_eq_startup :
    deployed = reader.startupSitesWith physical P ordinary sitePlace fit dir (signedBootStripe first)
      (Allocation.stripe fresh reserve (Table.size t) o field off ell) (fun _ => []) geo strings L.header := rfl

/-- The true deployed pin operands have exactly the sizes and broadcast pointer
in the charged startup. The returned packet and native route loop use the same
physical word width and literal count. -/
theorem ChosenReader.deployedFrozenSites_frontOperands (u : Fin (R+1)) :
    let G := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let packet := reader.packetAt (sitePlace u)
    let slot := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := (A₀).unitAddresses slot packet
    let op := reader.siteOperandsWith physical P ordinary sitePlace fit L.header u
    let f := G.transferFrame u args.header args.dst
    packet.bits.length=reader.packetBitCount ∧ rw≤packet.bits.length ∧ args.header=L.header ∧
      args.dst=(A₀).broadcastBase ∧ f.literal=(A₀).literal ∧ op.layout.count=f.processors*f.literal :=
  reader.frozenSignedData_frontOperands physical P ordinary fit W pos sites edges ports copies bundles headerFactor
    (fun v => (places v).valuation) (fun v => (places v).entry) (fun v => (places v).totals) (fun v => pinned v)
    L t (signedBootStripe first) (fun _ => []) gap u

open RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator

/-- The witness for the particular profile returned by the actual deployed
site can be reused in its entire pin-indexed equivalence. This keeps the
subsequent placement and its public schedule at precisely that returned state. -/
theorem ChosenReader.deployedFrozenSites_profile_charge (u : Fin (R+1)) (pin : Fin indexWidth → Bool)
    (exterior : Exterior R r link → Bool) :
    let G := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let packet := reader.packetAt (sitePlace u)
    let slot := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := fun v => (A₀).unitAddresses slot (reader.packetAt (sitePlace v))
    let op := reader.siteOperandsWith physical P ordinary sitePlace fit L.header u
    let f := G.transferFrame u L.header (A₀).broadcastBase
    let F := G.processorFields u pin exterior (args u).ibase (args u).hbase (args u).starbase
    let init := processorMemory F rw
    let pub := (deployed).publicWords u
    let bank := (deployed).registers u
    let cost := jointBudget packet.bits.length rw+f.readTicks+2+
      ((pinSetup.slots+17*op.layout.count+1)+GeometryAdviceRate.ticks (Table.size t) reserve o field rw)
    ∀ (B : BootedPinStart SparseExterior.driver G (deployed).publicWords (deployed).registers args pin exterior u),
      let mac := install SparseExterior.driver (k+1) B.start.routines
      ∀ {dest : ℕ} {words : Fin o → ℕ} {resident : (Fin B.start.guessWidth → Bool) → Memory rw → Prop},
        ProfilePaths (withStartup pinGeometry) B.start.guessWidth pub mac bank init True cost dest words resident →
        ∀ (v : Fin B.start.guessWidth → Bool) (run : Returns (withStartup pinGeometry) pub mac bank init),
          run.val.1.flatMap TeamRAM.Event.choices=List.ofFn v →
          ∃ profile : (Fin B.start.guessWidth → Bool) ≃ Returns (withStartup pinGeometry) pub mac bank init,
            (∀ bits, (profile bits).val.1.flatMap TeamRAM.Event.choices=List.ofFn bits) ∧ profile v=run ∧
            traceCost run.val.1 ≤ jointBudget packet.bits.length rw+f.readTicks+2+
              (pinSetup.slots+17*(f.processors*f.literal)+1)+GeometryAdviceRate.ticks (Table.size t) reserve o field rw := by
  intro G packet slot args op f F init pub bank cost B mac dest words resident paths v run read
  obtain ⟨profile,actual⟩ := paths.outputs True.intro
  have given := (actual (profile.symm run)).1
  rw [Equiv.apply_symm_apply,read] at given
  have digit : profile.symm run=v := (List.ofFn_inj.mp given).symm
  have same : profile v=run := by rw [←digit,Equiv.apply_symm_apply]
  refine ⟨profile,fun g => (actual g).1,same,?_⟩
  have paid := (actual v).2.1
  rw [same] at paid
  have count : op.layout.count=f.processors*f.literal :=
    (reader.deployedFrozenSites_frontOperands physical P S fit W pos sites edges ports copies bundles headerFactor
      L t task exteriorBudget u).2.2.2.2.2
  dsimp only [cost] at paid
  rw [count] at paid
  simpa only [Nat.add_assoc] using paid


end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedFrameClock
section
/-! # The admitted profile clock on the deployed signed verifier -/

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


local notation "off" => StartupArena.literal A₀/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation3 (prettyPrint := false) "sitePlace" => fun u : Fin (R+1) => ReaderPlacement.inArena A₀
  (places u).valuation (places u).entry (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
local notation3 (prettyPrint := false) "deployed" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget

open RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator ScheduleClock

/-- Discharge the geometry part of the returned frame's clock with the very
profile return and directory scan on the installed signed verifier. -/
theorem ChosenReader.deployedFrozenSites_early (u : Fin (R+1)) (pin : Fin indexWidth → Bool)
    (ext : Exterior R r link → Bool) (copiesFit : reader.packetBitCount≤r) :
    let G := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let pack := fun j : Fin (R+1) => reader.packetAt (sitePlace j)
    let slot := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := fun j => (A₀).unitAddresses slot (pack j)
    let op := reader.siteOperandsWith physical P ordinary sitePlace fit L.header u
    let f := G.transferFrame u L.header (A₀).broadcastBase
    let F := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
    let init := processorMemory F rw
    let pub := (deployed).publicWords u
    let bank := (deployed).registers u
    let count := (pack u).bits.length
    let geometry := GeometryAdviceRate.ticks t.size reserve o field rw
    let cost := jointBudget count rw+f.readTicks+2+((pinSetup.slots+17*op.layout.count+1)+geometry)
    ∀ (B : ∀ j, BootedPinStart SparseExterior.driver G (deployed).publicWords (deployed).registers args pin ext j)
      (joint : PinStart.JointPrefix task.id (fun j => (B j).start)),
      let mac := install SparseExterior.driver (k+1) (B u).start.routines
      let visit := PinStart.visits task.id (fun j => (B j).start) (joint u)
      ∀ {dest scanTicks : ℕ} {values : Fin o → ℕ} {resident : (Fin (B u).start.guessWidth → Bool) → Memory rw → Prop}
        {scheduled : Bank rw × Memory rw} {budget : PhaseCharges},
        BootedPinStart.ProfileClock (ar:=task.cube) task.id B joint u L.header count geometry scanTicks scheduled budget →
        ProfilePaths (withStartup pinGeometry) (B u).start.guessWidth pub mac bank init True cost dest values resident →
        ∀ (ret : Returns (withStartup pinGeometry) pub mac bank init)
          (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac ret.val.2.1 ret.val.2.2),
          ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn (joint u).1 →
          scan.val.2=scheduled → traceCost scan.val.1 ≤ scanTicks →
          (B u).used+traceCost ((B u).pins (joint u).1).val.1+traceCost visit.profile.val.1+
            traceCost visit.routing.val.1≤budget.core+budget.before := by
  intro G pack slot args op f F init pub bank count geometry cost B joint mac visit dest scanTicks values resident
    scheduled budget front paths ret scan spelled finished time
  obtain ⟨profile,spelling,same,charge⟩ := reader.deployedFrozenSites_profile_charge physical P S fit W pos sites edges
    ports copies bundles headerFactor L t task exteriorBudget u pin ext (B u) paths (joint u).1 ret spelled
  subst ret
  have operands := reader.deployedFrozenSites_frontOperands physical P S fit W pos sites edges ports copies bundles
    headerFactor L t task exteriorBudget u
  exact front profile scan operands.2.2.1 operands.2.1 (operands.1.trans_le copiesFit) spelling charge finished time

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointCalibratedFront
section
/-! # Calibrating the signed route on the joint prefix's own exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.CompactMachine
open Routing BorderVNP.Cube Physical Tally LocalRow PackedHistoryCircuit
open private schedule_native from OAI.Fused.W0018a

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun u => (B u).start))

local notation3 (prettyPrint := false) "vst(" i ")" => PinStart.visits id (fun k => (B k).start) (a i)
local notation3 (prettyPrint := false) "lib(" i ")" => install SparseExterior.driver n (B i).start.routines
local notation3 (prettyPrint := false) "sub(" i ")" => (B i).pins (a i).1
local notation3 (prettyPrint := false) "digits" => fun i => Pins.extendGuess (a i).1
local notation3 (prettyPrint := false) "loc(" i ")" => G.pinLayout i (args i).ibase (args i).hbase (args i).starbase
local notation3 (prettyPrint := false) "cpu(" i ")" => G.processorFields i pin ext (args i).ibase (args i).hbase (args i).starbase
local notation3 (prettyPrint := false) "bf(" i ")" => G.transferFrame i (args i).header (args i).dst

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {group : Fin ar.header.d → Fin (R+1)} (word : Broadcast ar.n ar.header.d ar.header.cap)
    {frame hdr : ℕ}
local notation3 (prettyPrint := false) "declared" => Prod.mk (Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1))
  (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "tab" => ar.table frame ((D.directory pp lp).length+ar.header.d.choose 2)
local notation3 (prettyPrint := false) "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h declared group

set_option maxRecDepth 5500
set_option maxHeartbeats 1500000

/-- Calibrate the wire layout from the lead team's actual publication. The other
teams use their own returned row writers at their substituted pins. The shared
route is ready on the literal visit RAM and its entire profile trace is retained. -/
theorem joint_calibrated_front
    (epoch : ∀ u, Returns epochPlacement (pub u) (lib(u)) (sub(u)).val.2.1 (sub(u)).val.2.2)
    (published : ∀ u, Returns Packing.Directory.ISA.program (pub u) (lib(u))
      (epoch u).val.2.1 (epoch u).val.2.2)
    (empty : ∀ u, (epoch u).val.1.flatMap TeamRAM.Event.choices=[])
    {atWriter : Fin (R+1) → Bank w × Memory w}
    (scanState : ∀ u, atWriter u=(published u).val.2)
    (W : ∀ u, SignedPrep.HeaderWriterReceipt ar D pp lp owner declared group (loc(u)) (bf(u))
      (pub u) (lib(u)) (atWriter u).1 (atWriter u).2)
    {α ξ : ℝ} (fit : Diagonal.RouteTableInputs ar D α ξ n w frame link)
    (base : ∀ u, (pub u 0).val=frame) (headers : ∀ u, (args u).header=hdr)
    (pointers : ∀ u, TablePointers tab (readings (published u).val.2.2))
    (sources : ∀ u, ProfileRouteInputs (cpu(u)) (bf(u)) (pub u) (Pins.extendGuess (a u).1) (published u).val.2.2)
    (inputSize : ∀ u, (cpu(u)).header.length=(pub u 0).val)
    (subRoom : ∀ u, frame+13<(args u).ibase ∧ (args u).ibase+(loc(u)).count≤ar.header.header)
    (frameFit : ∀ u, (bf(u)).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {key : I ↪ ℕ} {widths : I → ℕ}
    {mid : Memory w} {raw : ℕ} (writer : SlottedWriter ar D pp lp (loc(0)) (pub 0) mid raw cell key widths)
    (atRaw : (published 0).val.2.2=Packing.Directory.ISA.publish mid (pub 0 0).val raw (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (teams : D.teams=R+1)
    (literalRoom : D.literal≤TeamScales.literal α n) (headerRoom : (hdr:ℝ)≤r*(n:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub 0) (slotted:=mid) (base:=raw)
      (bf(0)) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r n))
    (valid : declarationInRange word) :
    ∃ wire : WireLayout (R+1) r link, wire.header=hdr ∧
      SharedRoutePrepared G pin ext wire D pp lp owner ar.cellBank ar.cellStride tab row pub
        (fun u => (vst(u)).profile.val.2.2)
        (fun u => (args u).dst) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) digits ∧
      ∀ u, (vst(u)).profile.val.2=((W u).endReg,(W u).out) ∧
        (vst(u)).profile.val.1=(epoch u).val.1++((published u).val.1++(W u).events) := by
  have scan := funext scanState
  subst atWriter
  let label := (W 0).labeling
  obtain ⟨wire,head,prepared⟩ := signed_reference_writer_layout (G:=G) (pin:=pin) (ext:=ext) (header:=hdr)
    (ib:=fun u => (args u).ibase) (hb:=fun u => (args u).hbase) (sb:=fun u => (args u).starbase)
    (dst:=fun u => (args u).dst) (guess:=digits) fit (fun u => (W u).history) base pointers
    (fun u => headers u ▸ sources u) (fun u => ((inputSize u).trans (base u)).le) subRoom
    (fun u => headers u ▸ frameFit u) cell key widths mid raw writer atRaw processors literal teams literalRoom
    headerRoom old fresh gates outputs bitWidth off ell controls profile claims pad word (headers 0 ▸ room) owner group
    valid label.val.2.2 label.property (fun c => by rw [←base 0]; exact (W 0).owners c)
    (by funext j; rw [←base 0]; exact (W 0).groups j) (fun u => (W u).done)
  have same (u : Fin (R+1)) := SignedPrep.return_eq_of_empty (pub u) (lib(u)) (schedule_native ..)
    (SignedPrep.returnedSchedule (epoch u) (published u) (W u).history) (vst(u)).profile
    (SignedPrep.returnedSchedule_empty (epoch u) (published u) (W u).history (empty u))
  have states (u : Fin (R+1)) : (vst(u)).profile.val.2=((W u).endReg,(W u).out) :=
    congrArg (fun p => p.val.2) (same u).symm
  have ram := funext fun u => congrArg Prod.snd (states u)
  refine ⟨wire,head,ram ▸ prepared,fun u => ⟨states u,?_⟩⟩
  exact congrArg (fun p => p.val.1) (same u).symm

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointCalibratedClocks
section
/-! # The two front clock windows of a joint return on its calibrated wire -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.CompactMachine
open Routing BorderVNP.Cube Physical Tally LocalRow PackedHistoryCircuit
open ScheduleClock

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun u => (B u).start))

local notation3 (prettyPrint := false) "lib(" i ")" => install SparseExterior.driver n (B i).start.routines
local notation3 (prettyPrint := false) "sub(" i ")" => (B i).pins (a i).1
local notation3 (prettyPrint := false) "loc(" i ")" => G.pinLayout i (args i).ibase (args i).hbase (args i).starbase
local notation3 (prettyPrint := false) "cpu(" i ")" => G.processorFields i pin ext (args i).ibase (args i).hbase (args i).starbase
local notation3 (prettyPrint := false) "bf(" i ")" => G.transferFrame i (args i).header (args i).dst

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    (word : Broadcast ar.n ar.header.d ar.header.cap)
    {frame hdr : ℕ}
local notation3 (prettyPrint := false) "declared" => Prod.mk (Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1))
  (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "tab" => ar.table frame ((D.directory pp lp).length+ar.header.d.choose 2)
variable (label : Fin ar.cells → Label (ar.n+1) ar.header.d) (recv : Fin (D.directory pp lp).length → Fin ar.cells)
local notation3 (prettyPrint := false) "amount" => fun i : Fin (D.directory pp lp).length => (D.directory pp lp)[i.val].width
local notation3 (prettyPrint := false) "groups" => fun j : Fin ar.header.d => TeamNative.owner R
  (declarationWeight ar.header.blocks ar.b ar.K ar.h declared label recv amount) j.val
local notation3 (prettyPrint := false) "owners" => fun c : ℕ => if h:c<ar.cells then (groups) (label ⟨c,h⟩ (declared).1) else 0

set_option maxRecDepth 5500
set_option maxHeartbeats 1500000

/-- The admitted geometric labels of this prefix determine its route, and
each team's actual writer at its scanned directory pays the same two front
windows. A single calibrated wire serves the entire tuple. -/
theorem joint_calibrated_clocks
    (epoch : ∀ u, Returns epochPlacement (pub u) (lib(u)) (sub(u)).val.2.1 (sub(u)).val.2.2)
    (published : ∀ u, Returns Packing.Directory.ISA.program (pub u) (lib(u))
      (epoch u).val.2.1 (epoch u).val.2.2)
    (empty : ∀ u, (epoch u).val.1.flatMap TeamRAM.Event.choices=[])
    {atWriter : Fin (R+1) → Bank w × Memory w}
    (scanState : ∀ u, atWriter u=(published u).val.2)
    (W : ∀ u, SignedPrep.HeaderWriterReceipt ar D pp lp owners declared groups (loc(u)) (bf(u))
      (pub u) (lib(u)) (atWriter u).1 (atWriter u).2)
    {α ξ : ℝ} (fit : Diagonal.RouteTableInputs ar D α ξ n w frame link)
    (base : ∀ u, (pub u 0).val=frame) (headers : ∀ u, (args u).header=hdr)
    (pointers : ∀ u, TablePointers tab (readings (published u).val.2.2))
    (sources : ∀ u, ProfileRouteInputs (cpu(u)) (bf(u)) (pub u) (Pins.extendGuess (a u).1) (published u).val.2.2)
    (inputSize : ∀ u, (cpu(u)).header.length=(pub u 0).val)
    (subRoom : ∀ u, frame+13<(args u).ibase ∧ (args u).ibase+(loc(u)).count≤ar.header.header)
    (frameFit : ∀ u, (bf(u)).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {key : I ↪ ℕ} {widths : I → ℕ}
    {mid : Memory w} {raw : ℕ} (writer : SlottedWriter ar D pp lp (loc(0)) (pub 0) mid raw cell key widths)
    (atRaw : (published 0).val.2.2=Packing.Directory.ISA.publish mid (pub 0 0).val raw (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (teams : D.teams=R+1)
    (literalRoom : D.literal≤TeamScales.literal α n) (headerRoom : (hdr:ℝ)≤r*(n:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub 0) (slotted:=mid) (base:=raw)
      (bf(0)) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r n))
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R (TeamScales.exterior ξ r n) ar.header.blocks ar.b ar.K ar.h label recv amount word)
    (hosts : ∀ i,(recv i).val=(D.directory pp lp)[i.val].cell)
    (pos : 0<D.processors) (two : D.fields≤2) (block : 0<D.block)
    (budget : PhaseCharges) (count geometry : ℕ) (bound : CoreAt α ξ n)
    (coreRoom : 2048*(TeamScales.exterior ξ r n+(R+1+1)^3+(tab).count+r+1)≤budget.core)
    (beforeRoom : ∀ u, geometry+beforeDirectory (R+1) D.sites D.entries+
      rawScheduleTicks ar frame (args u).dst (declared).1.val R (D.directory pp lp).length
        (readings (atWriter u).2)≤budget.before) :
    ∀ u, ProfileClock (ar:=ar) id B a u hdr count geometry (deliveryScanTicks D.entries (R+1) D.sites)
      (atWriter u) budget := by
  obtain ⟨wire,head,ready,_⟩ := joint_calibrated_front id B a word epoch published empty scanState W fit
    base headers pointers sources inputSize subRoom frameFit writer atRaw processors literal teams literalRoom
    headerRoom old fresh gates outputs bitWidth off ell controls profile claims pad room valid
  intro u
  exact profileClock_of_writer (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (frame:=frame) (label:=label) (recv:=recv)
    (decl:=declared) (α:=α) (ξ:=ξ) (published:=atWriter u) id B a u ready head (fit.physicalLink.trans (by rw [room.teamArena]))
    allowed.2 hosts processors literal literalRoom pos writer.fields two block (headers u ▸ W u)
    rfl budget count geometry bound coreRoom (beforeRoom u)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateOriginalPublication
section
/-! # The native placement recovered for any selected signed candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)

variable {R X baseFrame : ℕ} {pp lp : ℕ → ℕ × ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {guesses : ℕ → Bool}
    {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {ids : I ↪ ℕ} {size : I → ℕ}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) task.cube dir pp lp word owner decl group baseFrame a.next
      (a.operands u slot packet).layout fields f guesses pub mac postPin pinMem host ids size N cell recv amount)

local notation3 (prettyPrint := false) "pr" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin task.cube.cables task.cube.cells dir.entries

/-- Recover the native (possibly noncanonical on unused table entries)
writer on the candidate's own chronological first two returns. -/
theorem PublishedPin.candidate_geometry
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost) :
    (pr).Image (readings site.geometry) dir.entries (readings site.middle) ∧
    (pr).Fits w (readings site.geometry) ∧
    Nonempty (SlottedWriter task.cube dir (Directory.ISA.placement (readings site.middle) (pr).raw)
      (Directory.ISA.placement (readings site.middle) (tabs).livePairs) (a.operands u slot packet).layout pub site.middle a.next
      (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
        (cell ∘ original)) (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
      (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) := by
  have raw := PublishedPin.actual_slotted task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
    pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost sources site.epoch site.published
  obtain ⟨_,fit,placed,writer⟩ := raw
  exact ⟨by simpa only [site.epochMemory] using placed,fit,by simpa only [site.epochMemory] using writer⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateSlottedEntry
section
/-! # The entered publication and native writer at a registered candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)

variable {R X baseFrame : ℕ} {pp lp : ℕ → ℕ × ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {guesses : ℕ → Bool}
    {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {ids : I ↪ ℕ} {size : I → ℕ}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) task.cube dir pp lp word owner decl group baseFrame a.next
      (a.operands u slot packet).layout fields f guesses pub mac postPin pinMem host ids size N cell recv amount)

local notation3 (prettyPrint := false) "pr" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin task.cube.cables task.cube.cells dir.entries

variable {task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields pub mac v postPin pinMem}

/-- On a registered site's actual middle RAM the published state uses both
physical placement tables, and the native writer has those very same inputs. -/
theorem PublishedPin.candidate_writer_entry
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost) :
    let pp := Directory.ISA.placement (readings site.middle) (pr).raw
    let lp := Directory.ISA.placement (readings site.middle) (tabs).livePairs
    site.published.val.2.2 = Directory.ISA.publish site.middle a.frame a.next (dir.directory pp lp) ∧
    (pr).Fits w (readings site.geometry) ∧ (pr).Image (readings site.geometry) dir.entries (readings site.middle) ∧
    Nonempty (SlottedWriter task.cube dir pp lp (a.operands u slot packet).layout pub site.middle a.next
      (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
        (cell ∘ original)) (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
      (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) := by
  have raw := PublishedPin.actual_slotted task dir N cell edgeID portID original live a u slot packet origin gap f hdr
    fields pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost sources site.epoch site.published
  simpa only [site.epochMemory] using raw

end PackedHistoryCircuit

namespace Packing.RoutingOutputs

/-- The edge endpoints and cable words precede the geometry controls. -/
theorem cableEnd_of_controls {origin cables cells entries ports bound : ℕ}
    (fits : controlsBase origin cables cells entries ports + 37 ≤ bound) :
    origin + 5 * cables ≤ bound := by
  dsimp only [controlsBase, bases] at fits
  omega

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateArgumentPublication
section
/-! # The actual directory publication underlying a candidate's argument window -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)


variable {R X : ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {guess : ℕ → Bool}
local notation3 (prettyPrint := false) "regPP" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "regLP" => NativeDemands.livePair N cell edgeID portID dir original live gap
variable {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {keys : I ↪ ℕ} {sizes : I → ℕ}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) task.cube dir
      (NativeDemands.privatePair N cell edgeID portID dir original live gap)
      (NativeDemands.livePair N cell edgeID portID dir original live gap) word owner decl group a.frame a.next
      (a.operands u slot packet).layout fields f guess pub mac postPin pinMem host keys sizes N cell recv amount)
local notation3 (prettyPrint := false) "pr" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
local notation3 (prettyPrint := false) "actualPP" => ISA.placement (readings site.middle) (pr).raw
local notation3 (prettyPrint := false) "actualLP" => ISA.placement (readings site.middle) (tabs).livePairs
local notation3 (prettyPrint := false) "nativeHost" => Sum.elim
  (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)) (cell ∘ original)
local notation3 (prettyPrint := false) "nativeKey" => numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID))
local notation3 (prettyPrint := false) "nativeSizes" => Sum.elim
  (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description)

private theorem publication_congr {w : ℕ} (middle output : Memory w) (frame base : ℕ)
    {first second : List Directory.Row} (actual : output=ISA.publish middle frame base first)
    (same : first=second) : output=ISA.publish middle frame base second :=
  actual.trans (congrArg (ISA.publish middle frame base) same)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

/-- On the candidate's actual epoch return, the canonical raw-row guard can be
read on the two physical placement tables. The writer that is about to run
starts at exactly the resulting native directory, with its real input and
output pointer. -/
theorem PublishedPin.candidate_argument_publication {s cuts ownerWidth fieldWidth : ℕ}
    {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (geometry : Fields s task.cube.cables p task.cube.cells cuts ownerWidth fieldWidth σ)
    (x : σ → Bool) (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID geometry x)
    (numbers : ∀ c, (geometry.cells c).val=c.val)
    (room : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^fieldWidth)
    (bounds : dir.DestinationBounds) (width : ∀ i,bits (live i)=dir.block)
    (image : Image geometry (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings site.geometry))
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost) :
    let mid := site.middle
    let pp := actualPP
    let lp := actualLP
    (pr).Image (readings site.geometry) dir.entries (readings mid) ∧ (pr).Fits w (readings site.geometry) ∧
      Nonempty (SlottedWriter task.cube dir pp lp (a.operands u slot packet).layout pub mid a.next nativeHost nativeKey nativeSizes) ∧
      SignedPrep.PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=mid) (base:=a.next)
        f site.old site.fresh site.gates site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad word R X ∧
      site.published.val.2.2=ISA.publish mid (pub 0).val a.next (dir.directory pp lp) ∧
      DataReady pub site.receipt.history.dataInput ∧
        (RoutingISA.Transmission.DataWriter.layout (readings pub) (readings site.receipt.history.dataInput)).output=task.cube.records := by
  intro mid pp lp
  obtain ⟨placed,fit,writer⟩ := PublishedPin.candidate_geometry task dir N cell edgeID portID original live
    a u slot packet origin gap f hdr fields pub mac v postPin pinMem site sources
  have stored := NativeDemands.rows_eq_native N cell edgeID portID dir original live gap aux siteID geometry x a.frame
    origin (readings site.geometry) (readings mid) net numbers room bounds width image placed fit
  have equalRows : dir.directory regPP regLP=dir.directory pp lp := stored
  exact ⟨placed,fit,writer,site.input.commonPlacement (pp':=pp) (lp':=lp) equalRows,
    publication_congr mid site.published.val.2.2 (pub 0).val a.next site.actual equalRows,
    site.receipt.done.emission.demand.ready,site.receipt.done.emission.demand.records⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateSlottedFrame
section
/-! # The actual public frame of a registered placement and writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)

variable {R X baseFrame : ℕ} {pp lp : ℕ → ℕ × ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {guesses : ℕ → Bool}
    {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {ids : I ↪ ℕ} {size : I → ℕ}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) task.cube dir pp lp word owner decl group baseFrame a.next
      (a.operands u slot packet).layout fields f guesses pub mac postPin pinMem host ids size N cell recv amount)


variable {task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields pub mac v postPin pinMem}

/-- At the registered public operand the original middle memory carries both
placement tables and the published writer. The startup frame read is retained
as an equality, so the physical layout is indexed by the exact public word. -/
theorem PublishedPin.candidate_writer_at_operand
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost)
    (frameAt : (pub 0).val = a.frame) :
    let layout := privateLayout (pub 0).val origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let pp := Directory.ISA.placement (readings site.middle) layout.raw
    let lp := Directory.ISA.placement (readings site.middle) (bases origin task.cube.cables task.cube.cells dir.entries).livePairs
    site.published.val.2.2 = Directory.ISA.publish site.middle (pub 0).val a.next (dir.directory pp lp) ∧
    layout.Fits w (readings site.geometry) ∧ layout.Image (readings site.geometry) dir.entries (readings site.middle) ∧
    Nonempty (SlottedWriter task.cube dir pp lp (a.operands u slot packet).layout pub site.middle a.next
      (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
        (cell ∘ original)) (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
      (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) := by
  simpa only [frameAt] using (PublishedPin.candidate_writer_entry site sources)

end PackedHistoryCircuit

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA CellMacro.Generator Packing.RoutingOutputs
open BorderVNP.TeamContraction

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO} {G : Wiring R r t d link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {u : Fin (R+1)}
    (boot : BootedPinStart gen G pub reg args pin ext u)

/-- The original returned prefix reads the physical team's public operand function. -/
theorem start_public_words : boot.start.pub = pub u := rfl

/-- Transfer the actual startup address to word zero of this returned prefix. -/
theorem start_frame_of_public {frame : ℕ} (h : (pub u 0).val = frame) :
    (boot.start.pub 0).val = frame := h

/-- Read the routing header at word zero of this very returned prefix. -/
theorem start_routing_header {origin edges cells entries : ℕ} {mem : ℕ → ℕ}
    (h : Header (pub u 0).val origin edges cells entries mem) :
    Header (boot.start.pub 0).val origin edges cells entries mem := h

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedOwnerWidth
section
/-! # Read the physical owner's private-wire width before choosing its bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CellMacro.Generator BorderVNP.Cube TeamContraction CompactMachine CellDispatch
open CellPacket CellPacketGeometry.History.Native.Terminal CellPacketGeometry CellSparse
open Crossing Packing Packing.Inherited Packing.CellAddresses
open scoped Classical

variable {T n w axes box lanes sel symbols C : ℕ} {id : TableEntry axes box lanes sel symbols → ℕ}
    (S : Fin T → PositiveTeam id SparseExterior.driver n w) (p : ∀ u, (S u).Prefix)
    (owner : Fin C → Fin T) (base : Fin T → ℕ)
    (table : ∀ u, OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,base u,C⟩ (ownerWord owner))

include table in
/-- The physical native three-word table at the sole owner of a numbered
cell contains that owner's tag and covers the cell ordinal. -/
theorem dispatchOwner (c : Fin C) :
    let u := owner c
    let f := Frame.ofMemory (S u).pub ((S u).postMemory (p u))
    c.val<f.count ∧ readings ((S u).postMemory (p u)) (f.address c.val)=f.team := by
  intro u f
  rw [show f = ⟨u.val,base u,C⟩ from (table u).frame]
  refine ⟨c.isLt,?_⟩
  exact ((table u).atRow c.val c.isLt).trans (by simp [ownerWord,u])

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (state : Site.Programs N)

private theorem place_private {Key Slot : Type} (field : SiteWords.Directory Key Slot (C+1))
    (places : Fin (C+1) → Placed Slot) (shape : TypedBatch.SourceShape places field) (c : Fin C) :
    (placeAt places c.val).privateWires=field.privateWires c.castSucc := by
  have number : (⟨min c.val C,Nat.lt_succ_of_le (min_le_right ..)⟩ : Fin (C+1))=c.castSucc :=
    Fin.ext (Nat.min_eq_left c.isLt.le)
  exact (congrArg (fun i => (places i).privateWires) number).trans (shape.privateWires c.castSucc)

include table in
/-- At every owned ordinal of every attained tuple, the published private
word is exactly the number of private bank digits of its decoded network.
The geometry emitter supplies its physical row header. The supplement, report
digits and restored exterior can vary arbitrarily at that row. -/
theorem published_owner_width {Key Slot : Type}
    (directory : Fin T → SiteWords.Directory Key Slot (C+1))
    (places : Fin T → Fin (C+1) → Placed Slot)
    (shape : ∀ u, TypedBatch.SourceShape (places u) (directory u))
    (emitted : ∀ (u : Fin T) (c : Fin C), (directory u).privateWires c.castSucc =
      FinalCell.privateBits N (fun v => (cell v).val) (fun v => (state v).program) c.val)
    (published : ∀ u, let f := Frame.ofMemory (S u).pub ((S u).postMemory (p u))
      ∀ i < f.count, readings ((S u).postMemory (p u)) (f.address i)=f.team →
        (((S u).generated (p u)).cell i).privateWires=(placeAt (places u) i).privateWires)
    (c : Fin C) : (((S (owner c)).generated (p (owner c))).cell c.val).privateWires =
      externalBase N cell c (fun v => (state v).program.size) := by
  obtain ⟨inside,owns⟩ := dispatchOwner S p owner base table c
  have real := published (owner c) c.val inside owns
  obtain ⟨guesses,localSize,_⟩ := FinalReports.bank_sizes N cell (fun v => (state v).program) c
  refine real.trans ((place_private (directory (owner c)) (places (owner c)) (shape (owner c)) c).trans
    ((emitted (owner c) c).trans ?_))
  exact congrArg₂ Nat.add guesses localSize

section Returning
variable {R : ℕ} (S₁ : Fin (R+1) → PositiveTeam id SparseExterior.driver n w) (p₁ : ∀ u, (S₁ u).Prefix)
    (owner₁ : Fin C → Fin (R+1)) (base₁ : Fin (R+1) → ℕ)
    (table₁ : ∀ u, OwnerTable (S₁ u).pub ((S₁ u).postMemory (p₁ u)) ⟨u.val,base₁ u,C⟩ (ownerWord owner₁))

include table₁ in
/-- Read the width on an attained native prefix directly from the two
physical receipts. The sparse task launcher returns its typed row image.
The supported continuation identifies its owner₁ call with that same
logical source, still before independent private bank bits are chosen. -/
theorem submitted_owner_width {Key Slot : Type}
    (directory : Fin (R+1) → SiteWords.Directory Key Slot (C+1))
    (places : Fin (R+1) → Fin (C+1) → Placed Slot)
    (shape : ∀ u, TypedBatch.SourceShape (places u) (directory u))
    (emitted : ∀ (u : Fin (R+1)) (c : Fin C), (directory u).privateWires c.castSucc =
      FinalCell.privateBits N (fun v => (cell v).val) (fun v => (state v).program) c.val)
    (records : Fin (R+1) → ℕ → List Record) (ext : Fin (R+1) → ℕ → SparseExterior.Field)
    (source : (u : Fin (R+1)) → PinStart.SparseSource id (fun v => (S₁ v).start) (u := u) (p₁ u))
    (submitted : ∀ u, (source u).arguments.rows.cells =
      fun i => SparseExterior.logicalCell (placeAt (places u) i) (records u i) (ext u i))
    (seen : ∀ u, let f := Frame.ofMemory (S₁ u).pub ((S₁ u).postMemory (p₁ u))
      ∀ i < f.count, readings ((S₁ u).postMemory (p₁ u)) (f.address i)=f.team →
        ((S₁ u).generated (p₁ u)).cell i=(source u).logicalAt i)
    (c : Fin C) : (((S₁ (owner₁ c)).generated (p₁ (owner₁ c))).cell c.val).privateWires =
      externalBase N cell c (fun v => (state v).program.size) := by
  apply published_owner_width S₁ p₁ owner₁ base₁ table₁ N cell state directory places shape emitted _ c
  intro u f i hi mine
  have hit := congrArg CellInput.privateWires (seen u i hi mine)
  have printed := congrArg CellInput.privateWires (congrFun (submitted u) i)
  exact hit.trans printed

end Returning

end RoutingISA.Evaluator.PositiveTeam

end BorderVNP
end Computability
end OAI
end
