-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0093
import OAI.Fused.W0101
import OAI.Fused.W0106
import OAI.Fused.B0345
import OAI.Fused.W0094
import OAI.Fused.W0097
import OAI.Fused.W0043
import OAI.Fused.B0346
import OAI.Fused.W0081
import OAI.Fused.W0080
import OAI.Fused.W0063
import OAI.Fused.W0107
import OAI.Fused.W0095
import OAI.Fused.W0047
import OAI.Computability.BorderVNP.DiagonalSignedReportEntry

-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenPublicationTransport
section
/-! # Reusing one returned packet at the deployed operand addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots Packing
open Crossing RoutingOutputs CellAddressCircuit CellAddressPhysical

/-- Reindex the actual scan and the emitted routing image along the allocator's
address and clock identities. The witness is the same full profile return. -/
theorem published_pin_at_operands {w d p dim k o : ℕ} {Port σ : Type} [Fintype Port] [Fintype σ]
    {bits : Port → ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network dim Port bits)
    (tile : N.Site → Fin task.cube.cells) (edge : N.Edge ↪ Fin task.cube.cables) (port : Port ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : Fin dir.teams × Fin dir.sites ↪ Port)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (pk : ReferencePacket w d)
    (dataGap : ℕ) (f : BroadcastFrame) (header : List Bool) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (initial : Memory w) (bank : Bank w) (sub : Fin k → Bool) (pinBank : Bank w) (pinRAM : Memory w) (used : ℕ)
    {fs pf : Pins.ProcessorFields (a.operands u slot pk).layout} (physical : HEq pf fs)
    {dest target time charge : ℕ} (atTarget : dest=target) (atCharge : time=charge)
    {ad installed : AdviceLayout} (advice : ad=installed) (values : Fin o → ℕ)
    (paths : ProfilePaths (withStartup pinGeometry) k pub mac bank initial True time dest values
      (BootResidence (F:=pf) a u slot pk f ad pub mac header initial bank))
    (ret : Returns (withStartup pinGeometry) pub mac bank initial)
    (spelling : ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn sub)
    (published : PublishedPin task dir N tile edge port original live a u slot pk dest dataGap f header pf pub mac sub
      pinBank pinRAM ret.val.2.1 ret.val.2.2 used (traceCost ret.val.1))
    {n depth nSites w0 : ℕ} (site : N.Site ↪ Fin nSites)
    (F : Fields nSites task.cube.cables p task.cube.cells depth n w0 σ) (z : σ → Bool)
    (image : Image F (site ∘ original) (port ∘ live ∘ finProdFinEquiv.symm) z dest (readings ret.val.2.2))
    (controls : ∀ j : Fin 37, readings ret.val.2.2
      (controlsBase dest task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)+j.val)=task.controls j.val) :
    ∃ r : Returns (withStartup pinGeometry) pub mac bank initial,
      ProfilePaths (withStartup pinGeometry) k pub mac bank initial True charge target values
        (BootResidence (F:=fs) a u slot pk f installed pub mac header initial bank) ∧
      r.val.1.flatMap TeamRAM.Event.choices=List.ofFn sub ∧
      PublishedPin task dir N tile edge port original live a u slot pk target dataGap f header fs pub mac sub
        pinBank pinRAM r.val.2.1 r.val.2.2 used (traceCost r.val.1) ∧
      Image F (site ∘ original) (port ∘ live ∘ finProdFinEquiv.symm) z target (readings r.val.2.2) ∧
      ∀ j : Fin 37, readings r.val.2.2
        (controlsBase target task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)+j.val)=task.controls j.val := by
  cases eq_of_heq physical
  subst target charge installed
  exact ⟨ret,paths,spelling,published,image,controls⟩

/-- Reindex the emitted packet on its equal physical machine inputs. The chosen return
retains its event trace, final registers, memory, complete image and all controls. -/
theorem published_pin_at_native_inputs {w d p dim k o : ℕ} {Port σ : Type} [Fintype Port] [Fintype σ]
    {bits : Port → ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network dim Port bits)
    (tile : N.Site → Fin task.cube.cells) (edge : N.Edge ↪ Fin task.cube.cables) (port : Port ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : Fin dir.teams × Fin dir.sites ↪ Port)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (pk : ReferencePacket w d)
    (dataGap : ℕ) (f : BroadcastFrame) (header : List Bool) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (initial : Memory w) (bank : Bank w) (sub : Fin k → Bool) (pinBank : Bank w) (pinRAM : Memory w) (used : ℕ)
    {fs pf : Pins.ProcessorFields (a.operands u slot pk).layout} (physical : HEq pf fs)
    {dest target time charge : ℕ} (atTarget : dest=target) (atCharge : time=charge)
    {ad installed : AdviceLayout} (advice : ad=installed) (values : Fin o → ℕ)
    {rawPub : Arg → Word w} {rawMac : TeamOpcode.Macros w 8} {rawBank : Bank w} {rawInitial : Memory w}
    (atPub : rawPub=pub) (atMac : rawMac=mac) (atRegs : rawBank=bank) (atMem : rawInitial=initial)
    (paths : ProfilePaths (withStartup pinGeometry) k rawPub rawMac rawBank rawInitial True time dest values
      (BootResidence (F:=pf) a u slot pk f ad rawPub rawMac header rawInitial rawBank))
    (ret : Returns (withStartup pinGeometry) rawPub rawMac rawBank rawInitial)
    (spelling : ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn sub)
    (published : PublishedPin task dir N tile edge port original live a u slot pk dest dataGap f header pf rawPub rawMac sub
      pinBank pinRAM ret.val.2.1 ret.val.2.2 used (traceCost ret.val.1))
    {n depth nSites w0 : ℕ} (site : N.Site ↪ Fin nSites)
    (F : Fields nSites task.cube.cables p task.cube.cells depth n w0 σ) (z : σ → Bool)
    (image : Image F (site ∘ original) (port ∘ live ∘ finProdFinEquiv.symm) z dest (readings ret.val.2.2))
    (controls : ∀ j : Fin 37, readings ret.val.2.2
      (controlsBase dest task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)+j.val)=task.controls j.val) :
    ∃ r : Returns (withStartup pinGeometry) pub mac bank initial,
      ProfilePaths (withStartup pinGeometry) k pub mac bank initial True charge target values
        (BootResidence (F:=fs) a u slot pk f installed pub mac header initial bank) ∧
      r.val.1.flatMap TeamRAM.Event.choices=List.ofFn sub ∧
      PublishedPin task dir N tile edge port original live a u slot pk target dataGap f header fs pub mac sub
        pinBank pinRAM r.val.2.1 r.val.2.2 used (traceCost r.val.1) ∧
      Image F (site ∘ original) (port ∘ live ∘ finProdFinEquiv.symm) z target (readings r.val.2.2) ∧
      ∀ j : Fin 37, readings r.val.2.2
        (controlsBase target task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)+j.val)=task.controls j.val := by
  subst rawPub rawMac rawBank rawInitial
  exact published_pin_at_operands task dir N tile edge port original live a u slot pk dataGap f header pub mac
    initial bank sub pinBank pinRAM used physical atTarget atCharge advice values paths ret spelling published site F z image controls

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNumberedSeedReports
section
/-! # Numbered native operand reports on the exterior-sewn public history -/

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
noncomputable local instance numberedSeedReportTeams {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open Inherited BorderVNP.Cube.Physical DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open GridPlacement CellSparse GridBoxes BottomReports
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

variable (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position)
    {cn cd blocks cb ch ck cs : ℕ} {C : ℕ}
    {cell : (network p fit position free count M bottom installed q).Site → Fin C}
    (slot : LiveBit (network p fit position free count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (path : Physical.Path (network p fit position free count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))


variable {N : ℕ} (origin : Fin N ≃ Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)))
    (label : Fin C → Label (cn+1) cd) (owners : Fin cd → Fin (R+1))
    {l : ReportLayout} (param : PairedParameters k s ≃ Fin l.parameters) (scalar : Gadget ≃ Fin l.gadgets)

local notation "fan₀" => EnrichedOuter.fan S
local notation "tag₀" => tags p fit W position free count M bottom installed y hy pos hg q z
local notation "batch₀" => SewnTape.teamNumber fan₀ T copies R count

open NativeLedger

set_option quotPrecheck false
attribute [local instance] WiredWitness.reportDeckEq

local notation "ntags" => numberTables param scalar (tag₀).tags
local notation "nwords" => (tag₀).words.number batch₀ param scalar
local notation "powner" => pathCellOwner label owners path
local notation "host" => originalReportCell (cell := cell) p fit position free count M bottom installed q origin
local notation "weightOwner" => fun u => powner (host (W.weightRow position origin u))
local notation "readOwner" => routedPowerOwner ntags nwords label owners path
local notation "code" => param.toEmbedding.trans Fin.valEmbedding
local notation "Weight" => WeightSites (k+1) _ r (Fin.last k)

variable {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth (tapeTemplate p fit pins))) ↪ Fin np)
    (channels : ((Fin axes → Deck (gridDepth+2)) × Direction axes) ↪ Fin qe)
    (groups : Fin (tileCount axes gridDepth) ↪ Fin qa)
    (boxSlot offset : Fin N → ℕ) (physical : Fin N → ℕ → Bool)
local notation "start₀" => W.retainedReportStart position origin
local notation "bundle₀" => W.retainedBundle (copies := copies) position origin code sites edges ports channels groups boxSlot offset physical
variable (current : Fin (R+1)) (o : Orders
      (numberTables param scalar (tags p fit W position free count M bottom installed y hy pos hg q z).tags)
      ((tags p fit W position free count M bottom installed y hy pos hg q z).words.number
        (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) param scalar) label owners path current) (reports : Fin C → ReportCell l)
    (grouped : ∀ c,(reports c).bundles=(BundleDirectory.sourceRows
      (originalReportCell (cell := cell) p fit position free count M bottom installed q origin) c.val).map
      (W.retainedBundle (copies := copies) position origin (param.toEmbedding.trans Fin.valEmbedding)
        sites edges ports channels groups boxSlot offset physical))
local notation "cs₀" => teamReports ntags nwords label owners path current o reports

/-- The native cell writer uses natural processor identifiers. Every owned cell
has the same ordinal as in the finite ordering of the physical path. -/
private noncomputable def enumeratedCells {T n : ℕ} {Cell : Type} (owner : Cell → Fin T) (t : Fin T)
    (order : Fin n ≃ {c // owner c=t}) (row : Cell → ReportCell l) :
    Fin (List.ofFn fun j => row (order j).val).length ≃ {c // (owner c).val=t.val} :=
  ((finCongr List.length_ofFn).trans order).trans (Equiv.subtypeEquivRight fun _ => Fin.ext_iff)

local notation "enum₀" => enumeratedCells powner current o.cells reports

include grouped in
private theorem groupedRows (i : Fin (cs₀).length) :
    cs₀[i].bundles=(BundleDirectory.sourceRows host (enum₀ i).val.val).map bundle₀ := by
  change (List.ofFn fun j => reports (o.cells j).val)[i.val].bundles=_
  rw [List.getElem_ofFn]
  exact grouped _

local notation "groups₀" => groupedRows p fit W position free count M bottom installed y hy pos hg q z
  (cell := cell) path origin label owners param scalar sites edges ports channels groups boxSlot offset physical current o reports grouped
local notation "source₀" => W.reportUseEquiv position origin code sites edges ports start₀ bundle₀ (fun _ => rfl)
  host (fun c => (powner c).val) current.val cs₀ enum₀ groups₀ (fun _ => rfl)
local notation "owned₀" => (source₀).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun _ => Fin.val_inj))
local notation "same₀" => numbered_report_owner p fit W position free count M bottom installed y hy pos hg q z
  (cell := cell) path origin label owners param scalar

/-- Every use in this team's actual ordered report cells corresponds to exactly
one numbered parameter-place slot processed by this team on this path. -/
noncomputable def numberedSeedReportSource :
    UseOccurrence cs₀ ≃ {i // readOwner i=current} :=
  numberedReportSource count param cs₀ weightOwner current readOwner owned₀ same₀

local notation "reportSource" => numberedSeedReportSource p fit W position free count M bottom installed y hy pos hg q z
  (cell := cell) path origin label owners param scalar sites edges ports channels groups boxSlot offset physical current o reports grouped

/-- The assignment in a passing original birth interval recovers the exact
ordered input lanes for this occurrence. -/
abbrev SeedReportObserved : Prop :=
  ∀ (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies),
    ∃ source : W.PassingSeedSource position code sites edges ports channels groups (origin j).2
      (physical j) (boxSlot j) (offset j) (z (origin j).1) l,
      SourceBirthSuffix p fit W position free count M bottom installed y hy pos hg q z slot path bank
        origin code sites edges ports channels groups boxSlot offset physical j h i source
local notation "observed₀" => SeedReportObserved p fit W position free count M bottom installed y hy pos hg q z slot path bank
  origin param sites edges ports channels groups boxSlot offset physical
local notation "selected" => fun i => (nwords).localUse (pathEdges slot path) (fun _ f => bank f.val) i.1 i.2.1 i.2.2

/-- The actual emitted parameter and increment in numbered coordinates, on the
same exterior-sewn path and bank as the mathematical exponent. -/
theorem numberedSeedReport_pair (observed : observed₀) (u : UseOccurrence cs₀) :
    let i := (reportSource u).val
    occurrencePair cs₀ u=(i.2.1.val,if selected i then 2^i.2.2.val else 0) := by
  refine numberedReportSource_pair count param scalar (tag₀).words (pathEdges slot path) (fun _ f => bank f.val)
    cs₀ weightOwner current readOwner owned₀ same₀ ?_ u
  intro v
  exact occurrencePair_pathUse p fit W position free count M bottom installed y hy pos hg q z slot path bank origin
    code sites edges ports channels groups boxSlot offset physical host (fun c => (powner c).val) current.val cs₀ enum₀
    groups₀ observed v

variable (orders : ∀ t : Fin (R+1), Orders
    (numberTables param scalar (tags p fit W position free count M bottom installed y hy pos hg q z).tags)
    ((tags p fit W position free count M bottom installed y hy pos hg q z).words.number
      (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) param scalar) label owners path t)
    (cursor : Fin (R+1) → ReportCursor)

local notation3 (prettyPrint := false) "allReports" => fun t => teamReports ntags nwords label owners path t (orders t) reports
local notation3 (prettyPrint := false) "allSources" => fun t => numberedSeedReportSource p fit W position free count M bottom
  installed y hy pos hg q z (cell := cell) path origin label owners param scalar sites edges ports channels groups
  boxSlot offset physical t (orders t) reports grouped

/-- The four source addresses of every numbered power slot, taken from its
actual occurrence in the current owner's chronological report. -/
noncomputable def numberedPathUseRead := ownedOccurrenceRead readOwner allReports cursor allSources

local notation3 (prettyPrint := false) "allReads" => numberedPathUseRead p fit W position free count M bottom installed
  y hy pos hg q z (cell := cell) path origin label owners param scalar sites edges ports channels groups boxSlot offset
  physical reports grouped orders cursor

/-- Reading from these native operand addresses gives each individual selected
use bit, including zero bits, on this numbered path. -/
theorem numberedPathUseRead_bit (observed : observed₀) (i : PowerSlot (Fin (R+1)) (Fin l.parameters) (Nat.clog 2 (r*(2*k+1)+1))) :
    (allReads i).bit = selected i := by
  apply ownedOccurrenceRead_bit readOwner allReports cursor allSources (fun j => j.2.1.val) (fun j => j.2.2.val)
    (fun j => selected j) _ i
  intro t u
  exact numberedSeedReport_pair p fit W position free count M bottom installed y hy pos hg q z slot path bank
    origin label owners param scalar sites edges ports channels groups boxSlot offset physical t (orders t) reports grouped observed u

/-- Every operand produced by the current team uses the very bit obtained by
decoding its row in the owner's actual report cursor. -/
theorem numberedPathUseRead_pair (observed : observed₀) (t : Fin (R+1)) (u : UseOccurrence (allReports t)) :
    let i := (allSources t u).val
    occurrencePair (allReports t) u = (i.2.1.val, if (allReads i).bit then 2^i.2.2.val else 0) := by
  intro i
  rw [numberedPathUseRead_bit p fit W position free count M bottom installed y hy pos hg q z slot path bank
    origin label owners param scalar sites edges ports channels groups boxSlot offset physical reports grouped orders cursor observed i]
  exact numberedSeedReport_pair p fit W position free count M bottom installed y hy pos hg q z slot path bank
    origin label owners param scalar sites edges ports channels groups boxSlot offset physical t (orders t) reports grouped observed u

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedFragmentPublication
section
/-! # Retained fragment tables on the signed report return

The assigned cell reports can change primary word 35. The host pointers and
all the fields used by the fragment emitter survive every report choice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube FiniteEvaluator Evaluator Evaluator.ScheduleClock
open DiagonalTallyAllocation DiagonalTallyCellReports

variable {w team offsets ctl live ports bundles b description : ℕ} (a : Layout)
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {entry : Memory w}
    {initial written : ℕ → ℕ}
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation3 (prettyPrint := false) "H" => a.openInputs team (pub 0).val offsets ctl live ports bundles b owner header

/-- The signed reporter preserves the four read tables and physical host-bank
pointers of the fragment program even when every sampled report bit is arbitrary. -/
theorem Layout.signed_report_words {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {banks : CellBanks.Layout} (opened : Returns Evaluator.SignedPrep.controls pub mac bank entry)
    (reported : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (seed : PreparedReportInput pub opened.val.2.2 cs q description)
    (keep : CubeAllocation.HostRetention a.cube frame initial written (readings entry))
    (ready : OpenSuffix.Ready H frame (readings entry) w)
    (position : OpenSuffix.Placement H a.cube a.before frame (readings entry))
    (allocation : ReportAllocation a.before a.after banks l cs q) (start : banks.bankStart=a.cube.cellBank) :
    ReportWords a frame initial written (readings reported.val.2.2) true := by
  have openedImage := ((OpenSuffix.run H ready).sound opened.property).2
  have low (x : ℕ) (before : x<a.cube.cellBank) (n35 : x≠frame+35) (n90 : x≠frame+90) :
      readings reported.val.2.2 x=readings entry x := by
    have stayed := report_return_before_cells seed allocation reported (x:=x) (start ▸ before)
      (seed.framePointer ▸ n35)
    exact (congrArg Fin.val stayed).trans ((congrFun openedImage x).trans (a.open_image_low owner header position x before n90))
  refine ⟨keep.primary,?_,?_⟩
  · intro x hx n13 n46 n90 n35
    exact (low x (hx.trans_le a.open_table_order.1) (n35 rfl) n90).trans (keep.lower x hx n13 n46)
  · intro c hc
    obtain ⟨first,pubEnd,link,ownerEnd,pairEnd,hostEnd,_,_⟩ := a.cube.writer_order
    have below := a.open_table_order
    have primary := keep.primary
    have whole : a.cube.publicBase ≤ a.cube.hostDirectory+c*2+1 ∧ a.cube.hostDirectory+c*2+1 < a.cube.records := by omega
    exact (low _ (by omega) (by omega) (by omega)).trans (keep.tables _ whole.1 whole.2)

/-- The emitter's raw row count is the length of the compacted public
directory, including on a signed report that overwrites primary word 35. -/
theorem ReportWords.compacted_count {a : Layout} {wordBase raw : ℕ} {placed : Memory w}
    {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {result written : ℕ → ℕ} {signed : Bool}
    (h : ReportWords a wordBase (readings (Packing.Directory.ISA.publish placed wordBase raw (dir.directory pp lp))) written result signed)
    (fit : (dir.directory pp lp).length < 2^w) :
    (FragmentRows.Layout.fromFrame wordBase result).count=(dir.directory pp lp).length := by
  change result (wordBase+9)=_
  rw [h.frame_word 9 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)]
  change (Packing.Directory.ISA.publish placed wordBase raw (dir.directory pp lp) (wordBase+9)).val=_
  rw [Packing.Directory.ISA.publish,Function.update_self]
  exact Nat.mod_eq_of_lt fit

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedBareFragmentRoom
section
/-! # The fragment input before a signed argument return exists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock Routing
open BorderVNP.Cube FiniteEvaluator CellMacro.Generator DiagonalTallyAllocation DiagonalTallyCellReports
open Packing Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs GeometryAdvice
open DiagonalTallyPacketEmit

variable {R w n s np bits lenBits cellBits dim : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {sizes : P → ℕ}
    (a : SignedTaskArena.Layout)
    (pub : Arg → Word w) {mac : TeamOpcode.Macros w 8} {bank : Bank w} {before : Memory w} (u : Fin (R+1))
    (opened : Returns Evaluator.SignedPrep.controls pub mac bank before)
    (reported : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (N : Network dim P sizes) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin np)
    (F : Fields s a.cube.cables np a.cube.cells cellBits lenBits bits σ) {x : σ → Bool}
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (start prof gates words width tail : ℕ)
local notation3 (prettyPrint := false) "head" => readings pub 0
local notation3 (prettyPrint := false) "rows" => dir.directory pp lp
local notation3 (prettyPrint := false) "first" => start+7*dir.candidates
local notation3 (prettyPrint := false) "origin" => Allocation.dest (start+7*dir.candidates) prof gates words width
local notation3 (prettyPrint := false) "tables" => bases origin a.cube.cables a.cube.cells dir.entries
local notation3 (prettyPrint := false) "ctl" => controlsBase origin a.cube.cables a.cube.cells dir.entries (dir.teams*dir.sites)
local notation3 (prettyPrint := false) "out" => readings reported.val.2.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Starting with the published geometry and the actual opened control
directory, every returned signed report fits the fragment RAM. The number
of raw deliveries is exactly the length of the compacted public directory. -/
theorem Layout.signed_fragment_room {geom placed : Memory w} {written input : ℕ → ℕ} {gap : ℕ}
    {original : Fin dir.entries → N.Site} {live : Fin (dir.teams*dir.sites) → P}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout}
    {description bankBits : ℕ} (owner : Fin dir.entries → Fin a.cube.cells)
    (hdr : Fin dir.entries → BottomReports.BundleHeader)
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fieldFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (stride : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings geom))
    (place : (privateLayout head origin a.cube.cables a.cube.cells dir.entries dir.description gap).Image
      (readings geom) dir.entries (readings placed))
    {readerIn readerGuess readerGates : ℕ} (high : a.endAddress w readerIn readerGuess readerGates < 2^w)
    (reserve : a.cube.header.header=Allocation.stop first prof gates words width w)
    (complete : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells dir.entries (dir.teams*dir.sites)+
      ((a.cube.cells+(dir.entries+a.cube.cells))+(37+tail))) ≤ words)
    (base : head+112 ≤ start) (rawAt : readings placed (head+8)=start)
    (capacity : (rows).length+a.cube.header.d.choose 2 ≤ a.cube.maxRows)
    (wordsAt : ∀ i : Fin 37, written (ctl+i.val)=a.controls i.val)
    (axis : Fin (a.cube.n+1)) :
    let initial := readings (Directory.ISA.publish placed head start rows)
    let opens := a.openInputs u.val head (tables).ends ctl (tables).livePairs (dir.teams*dir.sites) dir.entries bankBits owner hdr
    Header head origin a.cube.cables a.cube.cells dir.entries initial →
    initial (head+92)=ctl → initial (head+72)=a.cube.hostDirectory →
    LabelIndex.Endpoints (LabelIndex.layout head initial) initial →
    NativeEntry a.cube head ctl axis R input initial written →
    CubeAllocation.HostRetention a.cube head initial written (readings before) →
    OpenSuffix.Ready opens head (readings before) w →
    OpenSuffix.Placement opens a.cube a.before head (readings before) →
    PreparedReportInput pub opened.val.2.2 cs q description →
    ReportAllocation a.before a.after banks l cs q → banks.bankStart=a.cube.cellBank →
    ∃ fr : FragmentDirectoryInput pub reported.val.2.2,
      (FragmentRows.Layout.fromFrame head out).Fits w out ∧ fr.layout.count=(rows).length ∧
      fr.bucket=a.fragments.bucket (fr.layout.stream out).length ∧ a.fragments.cells=fr.layout.cells ∧
      fr.layout.host.count=a.cube.cables ∧ fr.control=ctl ∧ (∀ i : Fin 37, out (ctl+i.val)=a.controls i.val) ∧
      FragmentRows.SparseGeometry a fr.layout (tables).ends ctl := by
  intro initial opens header control host endpoints entry keep ready position seed alloc bank
  have retained := a.signed_report_words owner hdr opened reported seed keep ready position alloc bank
  obtain ⟨fr,bucket,cells,cables,_,pointer,controls,geometry⟩ := retained.fragment_input
    pub reported.val.2.2 a N cell aux siteID edgeID portID F dir pp lp start prof gates words width tail
    rep codes fieldFit stride image place high reserve complete base rawAt capacity wordsAt axis header control host endpoints entry
  have limit := (FragmentRows.fragment_limit_le a w readerIn readerGuess readerGates).trans_lt high
  have last := (FragmentRows.arena_order a).2.2.2
  exact ⟨fr,fr.loaded ▸ fr.fit,(show fr.layout.count=(rows).length by rw [fr.loaded]; exact retained.compacted_count (by omega)),bucket,cells,cables,pointer,controls,geometry⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedFragmentRawRows
section
/-! # The compacted delivery list in the returned signed fragment memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing

variable {w frame raw : ℕ} {a : Layout} {placed : Memory w} {written out : ℕ → ℕ} {signed : Bool}
    (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
local notation3 (prettyPrint := false) "rs" => D.directory pp lp
local notation3 (prettyPrint := false) "initial" => readings (Directory.ISA.publish placed frame raw (D.directory pp lp))
local notation3 (prettyPrint := false) "layout" => FragmentRows.Layout.fromFrame frame out

/-- The fragment scanner on the actual report memory reads the published list
in its entirety and decodes each seven-word row at its original compacted index. -/
theorem ReportWords.returnedRows (h : ReportWords a frame initial written out signed)
    (address : readings placed (frame+8)=raw) (first : frame+112≤raw)
    (stop : raw+7*(rs).length ≤ a.cube.header.header) (count : (rs).length<2^w)
    (fit : ∀ i : Fin (rs).length, ∀ x ∈ (rs)[i.val].words, x<2^w) :
    (List.range (layout).count).map ((layout).row out)=rs ∧
      ∀ i : Fin (rs).length, (layout).row out i.val=(rs)[i.val] := by
  have all := FragmentRows.rows_from_published placed frame raw D pp lp out address (by omega) count fit
    (h.frame_word 8 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide))
    (h.frame_word 9 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide))
    (fun x lx hx => h.geometry x (by omega) (hx.trans_le stop))
  refine ⟨all,fun i => ?_⟩
  have counted : (layout).count=(rs).length := h.compacted_count count
  have inRange : i.val<(List.range (layout).count).length := by simpa only [List.length_range,counted] using i.isLt
  have eq := congrArg (fun ys => ys[i.val]?) all
  simpa only [List.getElem?_map,List.getElem?_eq_getElem inRange,List.getElem_range,Option.map_some,
    List.getElem?_eq_getElem i.isLt,Option.some.injEq] using eq

/-- The actual slotted writer certifies the raw pointer, all seven columns
and the full directory allocation consumed by the reached fragment scan. -/
theorem ReportWords.returnedSlottedRows (h : ReportWords a frame initial written out signed)
    {I : Type*} [Fintype I] {cell : I → Fin a.cube.cells} {id : I ↪ ℕ} {width : I → ℕ}
    {pub : Arg → Word w} {pins : Pins.Layout}
    (P : Evaluator.SlottedWriter a.cube D pp lp pins pub placed raw cell id width)
    (frameAt : (pub 0).val=frame) (arenaFit : a.cube.stop<2^w) :
    (List.range (layout).count).map ((layout).row out)=rs ∧
      ∀ i : Fin (rs).length, (layout).row out i.val=(rs)[i.val] := by
  subst frame
  have stop : raw+7*(rs).length ≤ a.cube.header.header := by simpa only [Nat.mul_comm 7] using P.rawEnd
  obtain ⟨hh,lab,grp,own,pair,host,rec,limit⟩ := a.cube.writer_order
  exact h.returnedRows D pp lp P.pointers.1 P.rawStart stop (by omega) (P.source_words arenaFit)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportSlottedPublication
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Raw retained directory words used by a proposed report before its typed argument call -/

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing

variable {w frame raw : ℕ} {a : Layout} {placed : Memory w} {written out : ℕ → ℕ} {signed : Bool}
    (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
local notation3 (prettyPrint := false) "rs" => D.directory pp lp
local notation3 (prettyPrint := false) "initial" => readings (Directory.ISA.publish placed frame raw (D.directory pp lp))
local notation3 (prettyPrint := false) "layout" => FragmentRows.Layout.fromFrame frame out

/-- The native slotted writer and the report's actual frame preserve the
directory pointer, count and every occupied word of the original raw table. -/
theorem ReportWords.slottedPublication (h : ReportWords a frame initial written out signed)
    {I : Type*} [Fintype I] {cell : I → Fin a.cube.cells} {id : I ↪ ℕ} {width : I → ℕ}
    {pub : Arg → Word w} {pins : Pins.Layout}
    (P : Evaluator.SlottedWriter a.cube D pp lp pins pub placed raw cell id width)
    (frameAt : (pub 0).val=frame) (arenaFit : a.cube.stop<2^w) :
    readings placed (frame+8)=raw ∧ frame+9<raw ∧ (rs).length<2^w ∧
      (∀ i : Fin (rs).length, ∀ x∈(rs)[i.val].words, x<2^w) ∧
      out (frame+8)=initial (frame+8) ∧ out (frame+9)=initial (frame+9) ∧
      ∀ x, raw≤x → x<raw+7*(rs).length → out x=initial x := by
  subst frame
  have lo := P.rawStart
  have hi : raw+7*(rs).length ≤ a.cube.header.header := by simpa only [Nat.mul_comm 7] using P.rawEnd
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,limit⟩ := a.cube.writer_order
  refine ⟨P.pointers.1,by omega,by omega,P.source_words arenaFit,?_,?_,?_⟩
  · exact h.frame_word 8 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
  · exact h.frame_word 9 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
  · intro x xl xh
    exact h.geometry x (by omega) (xh.trans_le hi)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedFragmentGeometry
section
/-! # Cable, supply and bank addresses in the returned signed report memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open FiniteEvaluator Diagonal.ExternalSew.Fragments

variable {dim sites np cb lb b w frame origin raw gap : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (a : Layout) (N : Network dim P bits) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin np)
    (F : Fields sites a.cube.cables np a.cube.cells cb lb b σ) {x : σ → Bool}
    (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) {geom placed : Memory w} {out written : ℕ → ℕ}
    {old : Fin D.entries → Fin sites} {ports : Fin (D.teams*D.sites) → Fin np} {signed : Bool}
local notation3 (prettyPrint := false) "initial" => readings (Directory.ISA.publish placed frame raw (D.directory pp lp))
local notation3 (prettyPrint := false) "tables" => bases origin a.cube.cables a.cube.cells D.entries
local notation3 (prettyPrint := false) "fields" => FragmentRows.Layout.fromFrame frame out

/-- The compacted publication survives the native signed report: both
cable passes use the original edge offsets, each cell's supply count
is the true network size, and every host pointer is the assigned bank. -/
theorem ReportWords.returnedGeometry (h : ReportWords a frame initial written out signed)
    (rep : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (image : Image F old ports x origin (readings geom))
    (placedAt : (privateLayout frame origin a.cube.cables a.cube.cells D.entries D.description gap).Image
      (readings geom) D.entries (readings placed))
    (first : frame+112 ≤ raw) (space : raw+7*D.candidates ≤ origin)
    (stop : origin+5*a.cube.cables+a.cube.cells ≤ a.cube.header.header)
    (header : Header frame origin a.cube.cables a.cube.cells D.entries initial)
    (host : initial (frame+72)=a.cube.hostDirectory)
    {ctl teams : ℕ} {chosen : Fin (a.cube.n+1)} {input scheduled : ℕ → ℕ}
    (assigned : CubeArena.DirectoryImage a.cube frame ctl chosen teams input scheduled written) :
    CableRows N cell edgeID portID (fields).host out ∧
    (∀ c : Fin a.cube.cells, out ((fields).supplied+c.val)=suppliedSize N cell c) ∧
    ∀ c : Fin a.cube.cells, out ((fields).host.cells+2*c.val+1)=a.cube.cellBank+c.val*a.cube.cellStride := by
  have kept (z : ℕ) (lo : origin≤z) (hi : z<origin+5*a.cube.cables+a.cube.cells) :
      out z=readings geom z := (h.geometry z (by omega) (by omega)).trans
        (published_geometry pp lp placedAt first space z lo (by dsimp only [bases]; omega))
  have edges : out (frame+7)=a.cube.cables :=
    (h.frame_word 7 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)).trans header.edges
  have ends : out (frame+87)=(tables).ends :=
    (h.frame_word 87 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)).trans header.ends
  have start : out (frame+6)=origin :=
    (h.frame_word 6 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)).trans header.cables
  refine ⟨CableRows.ofImage N cell edgeID portID _ _ aux siteID F rep ids fit image start ends edges
    (fun z lo hi => kept z lo (by omega)),?_,?_⟩
  · intro c
    change out (out (frame+87)+2*out (frame+7)+c.val)=_
    rw [ends,edges]
    have addr : (tables).ends+2*a.cube.cables+c.val=(tables).supplied+c.val := by dsimp only [bases]; omega
    rw [addr,kept _ (by dsimp only [bases]; omega) (by have := c.isLt; dsimp only [bases]; omega)]
    exact (image.suppliedAt c).trans (SuppliedOffsets.cell_size N cell aux siteID edgeID portID F rep fit c)
  · intro c
    change out (out (frame+72)+2*c.val+1)=_
    rw [(h.frame_word 72 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)).trans host,
      Nat.mul_comm 2 c.val,h.banks c.val c.isLt]
    exact (assigned.hostRows c.val c.isLt).2

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedRawDelivery
section
/-! # The same crossing cables and compact directory on the original team's arbitrary report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP BurstRAM TeamContraction ProcessorSlots FiniteEvaluator BorderVNP.Cube Physical
open PackedHistoryCircuit Packing Packing.RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Diagonal.ExternalSew.Fragments DiagonalTallyCellReports CompactMachine SignedTaskArena Tally

variable {R w n : ℕ} (a : SignedTaskArena.Layout) (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (u : Fin (R+1)) (p : (U u).Prefix a.id)
local notation3 (prettyPrint := false) "V" => visits a.id U p
local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "head" => ((U u).pub 0).val
local notation3 (prettyPrint := false) "out" => readings (V).reports.val.2.2
local notation3 (prettyPrint := false) "fr" => FragmentRows.Layout.fromFrame head out

variable {D sites ports axes k digits : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (net : Network D P bits) (cell : net.Site → Fin a.cube.cells) (aux : net.Site → ℕ)
    (siteID : net.Site ↪ Fin sites) (edgeID : net.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin ports)
    (fields : Fields sites a.cube.cables ports a.cube.cells axes k digits σ) (x : σ → Bool)
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (origin base gap : ℕ) (profile placed : Memory w)
local notation3 (prettyPrint := false) "published" => readings (Directory.ISA.publish placed head base (dir.directory pp lp))
local notation3 (prettyPrint := false) "tables" => bases origin a.cube.cables a.cube.cells dir.entries
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

/-- The actual returned report keeps the source's three cable words, both
endpoint coordinates and all seven words at every occupied directory index.
This applies whether or not the proposed report will pass a private call. -/
theorem returned_raw_delivery
    {I : Type*} [Fintype I] {atSite : I → Fin a.cube.cells} {key : I ↪ ℕ} {widths : I → ℕ} {pins}
    (writer : SlottedWriter a.cube dir pp lp pins pub placed base atSite key widths)
    (wordTeams : dir.teams ≤ 2^w) (wordProcs : dir.processors ≤ 2^w) (wordFields : dir.fields ≤ 2^w)
    (wordLiteral : dir.literal < 2^w) (wordCells : a.cube.cells ≤ 2^w) (wordStride : a.cube.cellStride ≤ 2^w)
    {original : Fin dir.entries → Fin sites} {incoming : Fin (dir.teams*dir.sites) → Fin ports}
    (rep : Represents net cell aux siteID edgeID portID fields x) (ids : ∀ c, (fields.cells c).val=c.val)
    (fieldFit : ∀ c, guessedSize net cell c+siteSize net cell c aux+suppliedSize net cell c<2^digits)
    (image : Image fields original incoming x origin (readings profile))
    (slots : (privateLayout head origin a.cube.cables a.cube.cells dir.entries dir.description gap).Image
      (readings profile) dir.entries (readings placed))
    (header : Header head origin a.cube.cables a.cube.cells dir.entries (readings profile))
    (reserved : base+7*dir.candidates ≤ origin) (low : origin+5*a.cube.cables ≤ a.cube.header.header)
    (originFit : origin<2^w)
    {before : ℕ → ℕ} (keep : CubeAllocation.HostRetention a.cube head published before (readings (V).owned.val.2.2))
    {offsets ctl live portsCount bundles b : ℕ} (home : Fin bundles → Fin a.cube.cells)
    (payload : Fin bundles → BottomReports.BundleHeader)
    (ready : OpenSuffix.Ready (a.openInputs u.val head offsets ctl live portsCount bundles b home payload) head
      (readings (V).owned.val.2.2) w)
    (openPlace : OpenSuffix.Placement (a.openInputs u.val head offsets ctl live portsCount bundles b home payload)
      a.cube a.before head (readings (V).owned.val.2.2))
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ} (axis : Fin (a.cube.n+1))
    (seed : PreparedReportInput pub (V).controls.val.2.2 cs q description)
    (allocation : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q) :
    CableRows net cell edgeID portID (fr).host out ∧
      (List.range (fr).count).map ((fr).row out)=dir.directory pp lp := by
  have retained := a.signed_report_words home payload (V).controls (V).reports seed keep ready openPlace allocation rfl
  have first := writer.rawStart
  have headerAfter := published_routing_header pp lp slots header first reserved
  have ends := (retained.frame_word 87 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)).trans headerAfter.ends
  have cables := (retained.frame_word 6 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)).trans headerAfter.cables
  have number := (retained.frame_word 7 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)).trans headerAfter.edges
  have count : (dir.directory pp lp).length < 2^w := by
    have le := dir.directory_length_le pp lp
    omega
  have stop : base+7*(dir.directory pp lp).length ≤ a.cube.header.header := by
    simpa only [Nat.mul_comm] using writer.rawEnd
  refine ⟨?_,(retained.returnedRows dir pp lp writer.pointers.1 first stop count
    (FiniteDiagonal.slotted_row_words writer wordTeams wordProcs wordFields wordLiteral wordCells wordStride)).1⟩
  apply CableRows.ofImage net cell edgeID portID _ _ aux siteID fields rep ids fieldFit image cables ends number
  intro z lower upper
  have early := writer.rawStart
  exact (retained.geometry z (by omega) (upper.trans_le low)).trans
    (published_cable_words pp lp slots first reserved z lower upper)

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedDeliveryGeometry
section
/-! # The four original reported delivery fields on arbitrarily submitted signed prefixes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP BurstRAM TeamContraction ProcessorSlots FiniteEvaluator BorderVNP.Cube Physical
open PackedHistoryCircuit Packing Packing.RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Diagonal.ExternalSew.Fragments DiagonalTallyCellReports CompactMachine SignedTaskArena Tally

variable {R w n : ℕ} (a : SignedTaskArena.Layout) (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (u : Fin (R+1)) (p : (U u).Prefix a.id)
local notation3 (prettyPrint := false) "V" => visits a.id U p
local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "head" => ((U u).pub 0).val
local notation3 (prettyPrint := false) "out" => readings (V).reports.val.2.2
local notation3 (prettyPrint := false) "fr" => FragmentRows.Layout.fromFrame head out

variable {D sites ports axes k digits : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (net : Network D P bits) (cell : net.Site → Fin a.cube.cells) (aux : net.Site → ℕ)
    (siteID : net.Site ↪ Fin sites) (edgeID : net.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin ports)
    (fields : Fields sites a.cube.cables ports a.cube.cells axes k digits σ) (x : σ → Bool)
    (dir : Directory.Layout) (origin base gap : ℕ) (profile placed : Memory w)
local notation3 (prettyPrint := false) "sourcePairs" => Directory.ISA.placement (readings placed)
    (bases origin a.cube.cables a.cube.cells dir.entries).privatePairs
local notation3 (prettyPrint := false) "livePairs" => Directory.ISA.placement (readings placed)
    (bases origin a.cube.cables a.cube.cells dir.entries).livePairs
local notation3 (prettyPrint := false) "published" => readings (Directory.ISA.publish placed head base (dir.directory sourcePairs livePairs))
local notation3 (prettyPrint := false) "tables" => bases origin a.cube.cables a.cube.cells dir.entries
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

/-- Read the actual sparse submission’s cable model, literal directory list,
original arrival coordinates and the destination of each supplied bundle. The private and live pointers are always those
published on this very team's own placement result. -/
theorem returned_issued_delivery
    {I : Type*} [Fintype I] {atSite : I → Fin a.cube.cells} {key : I ↪ ℕ} {widths : I → ℕ} {pins}
    (writer : SlottedWriter a.cube dir sourcePairs livePairs pins pub placed base atSite key widths)
    (wordTeams : dir.teams ≤ 2^w) (wordProcs : dir.processors ≤ 2^w) (wordFields : dir.fields ≤ 2^w)
    (wordLiteral : dir.literal < 2^w) (wordCells : a.cube.cells ≤ 2^w) (wordStride : a.cube.cellStride ≤ 2^w)
    (original : Fin dir.entries ↪ net.Site) (livePorts : (Fin dir.teams × Fin dir.sites) ↪ P)
    (bounds : dir.DestinationBounds) (portWidth : ∀ i, bits (livePorts i)=dir.block)
    (rep : Represents net cell aux siteID edgeID portID fields x) (ids : ∀ c, (fields.cells c).val=c.val)
    (fieldFit : ∀ c, guessedSize net cell c+siteSize net cell c aux+suppliedSize net cell c<2^digits)
    (image : Image fields (siteID ∘ original) (portID ∘ livePorts ∘ finProdFinEquiv.symm) x origin (readings profile))
    (slots : (privateLayout head origin a.cube.cables a.cube.cells dir.entries dir.description gap).Image
      (readings profile) dir.entries (readings placed))
    (room : (privateLayout head origin a.cube.cables a.cube.cells dir.entries dir.description gap).Fits w (readings profile))
    (header : Header head origin a.cube.cables a.cube.cells dir.entries (readings profile))
    (reserved : base+7*dir.candidates ≤ origin) (low : origin+5*a.cube.cables ≤ a.cube.header.header)
    (originFit : origin<2^w)
    {before : ℕ → ℕ} (keep : CubeAllocation.HostRetention a.cube head published before (readings (V).owned.val.2.2))
    {offsets ctl live portsCount bundles b : ℕ} (home : Fin bundles → Fin a.cube.cells)
    (payload : Fin bundles → BottomReports.BundleHeader)
    (ready : OpenSuffix.Ready (a.openInputs u.val head offsets ctl live portsCount bundles b home payload) head
      (readings (V).owned.val.2.2) w)
    (openPlace : OpenSuffix.Placement (a.openInputs u.val head offsets ctl live portsCount bundles b home payload)
      a.cube a.before head (readings (V).owned.val.2.2))
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ} (axis : Fin (a.cube.n+1))
    (seed : PreparedReportInput pub (V).controls.val.2.2 cs q description)
    (allocation : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {bundles₀ : ℕ} (entry : Fin bundles₀ ↪ Fin dir.entries) (arrives : Fin bundles₀ → Fin a.cube.cells)
    (atDestination : ∀ j, cell (original (entry j))=arrives j) :
    let rows := NativeDemands.rows net cell edgeID portID dir original livePorts gap
    let receiver := NativeDemands.receiver net cell edgeID portID dir original livePorts gap bounds
    CableRows net cell edgeID portID (fr).host out ∧
      (List.range (fr).count).map ((fr).row out)=dir.directory sourcePairs livePairs ∧
      ∃ _ : Directory.RowLocations (dir.directory sourcePairs livePairs) Fin.val receiver (fun i : Fin rows.length => rows[i.val].width),
      ∀ j, (sourcePairs (entry j).val).1=(arrives j).val := by
  intro rows receiver
  obtain ⟨cables,rawRows⟩ := returned_raw_delivery a U u p net cell aux siteID edgeID portID fields x dir
    sourcePairs livePairs origin base gap profile placed writer wordTeams wordProcs wordFields wordLiteral wordCells
    wordStride rep ids fieldFit image slots header reserved low originFit keep home payload ready openPlace axis seed allocation
  have locations := NativeDemands.publishedRowLocations net cell edgeID portID dir original livePorts gap aux siteID
    fields x head origin (readings profile) (readings placed) rep ids fieldFit portWidth image slots room bounds
  refine ⟨cables,rawRows,locations,fun j => ?_⟩
  have pos := NativeDemands.publishedPrivatePlacement net cell edgeID portID dir original livePorts gap aux siteID
    fields x head origin (readings profile) (readings placed) rep ids fieldFit portWidth image slots room (entry j)
  exact (congrArg Prod.fst pos).trans (congrArg Fin.val (atDestination j))

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedReportFragmentHeader
section
/-! # The occupied fragment frame on the signed report return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM _root_.OAI.Computability.BorderVNP.Cube FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports ScheduleClock
open SignedTaskArena

variable {w team offsets ctl live ports bundles b description : ℕ} (sa : SignedTaskArena.Layout)
    (owner : Fin bundles → Fin sa.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {entry : Memory w}
    {initial written : ℕ → ℕ}
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation3 (prettyPrint := false) "H" => sa.openInputs team (pub 0).val offsets ctl live ports bundles b owner header

/-- The signed report changes its descriptor counter and cell banks. The
fragment launcher reads its five header fields and all thirty-seven controls
from the original fitted public profile. -/
theorem ReportArgumentCut.header_from_profile {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {banks : CellBanks.Layout} {src : ReportAssignments cs}
    (opened : Returns controls pub mac bank entry)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (cut : ReportArgumentCut report src q description)
    (keep : CubeAllocation.HostRetention sa.cube frame initial written (readings entry))
    (ready : OpenSuffix.Ready H frame (readings entry) w)
    (position : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (allocation : ReportAllocation sa.before sa.after banks l cs q) (start : banks.bankStart=sa.cube.cellBank)
    (before : frame+112 ≤ ctl) (last : ctl+37 ≤ sa.cube.header.header)
    (fields : sa.OpenFields team frame offsets ctl live ports bundles initial)
    (words : ∀ i : Fin 37, initial (ctl+i.val)=sa.controls i.val)
    (entries : initial (frame+9) ≤ sa.cube.maxRows) (cells : initial (frame+11)=sa.cube.cells) :
    let raw := readings report.val.2.2
    (FragmentRows.Layout.fromFrame frame raw).Fits w raw ∧ raw (frame+92)=ctl ∧
      (∀ i : Fin 37, raw (ctl+i.val)=sa.controls i.val) ∧
      (FragmentRows.Layout.fromFrame frame raw).host.count=sa.cube.cables ∧
      raw (frame+9) ≤ sa.cube.maxRows ∧ raw (frame+11)=sa.cube.cells := by
  intro raw
  have openImage := ((OpenSuffix.run H ready).sound opened.property).2
  have frameID : l.frame=frame := cut.seed.framePointer.symm
  have read (x : ℕ) (low : x<sa.cube.header.header) (n13 : x≠frame+13) (n35 : x≠frame+35)
      (n46 : x≠frame+46) (n90 : x≠frame+90) : raw x=initial x := by
    have small := low.trans_le sa.open_table_order.1
    have stayed := report_return_before_cells cut.seed allocation report (x:=x) (start ▸ small) (frameID ▸ n35)
    exact (congrArg Fin.val stayed).trans ((congrFun openImage x).trans
      ((sa.open_image_low owner header position x small n90).trans (keep.lower x low n13 n46)))
  have primary := keep.primary
  refine ⟨cut.fragment_fit, (read (frame+92) (by omega) (by omega) (by omega) (by omega) (by omega)).trans fields.controlWord,
    fun i => ?_,(read (frame+7) (by omega) (by omega) (by omega) (by omega) (by omega)).trans fields.cables,
    (read (frame+9) (by omega) (by omega) (by omega) (by omega) (by omega)).trans_le entries,
    (read (frame+11) (by omega) (by omega) (by omega) (by omega) (by omega)).trans cells⟩
  have := i.isLt
  exact (read (ctl+i.val) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (words i)

/-- The two remaining fragment-row header fields come from the literal
published sparse-directory length and the geometry header on this boot. -/
theorem published_fragment_counts {axis : Fin (sa.cube.n+1)} {R origin raw : ℕ}
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (placed : Memory w)
    (base : ℕ) {input output : ℕ → ℕ}
    (entry : NativeEntry sa.cube base ctl axis R input
      (readings (Packing.Directory.ISA.publish placed base raw (dir.directory pp lp))) output)
    (primary : base+112 ≤ sa.cube.header.header)
    (hdr : Packing.RoutingOutputs.Header base origin sa.cube.cables sa.cube.cells dir.entries
      (readings (Packing.Directory.ISA.publish placed base raw (dir.directory pp lp))))
    (capacity : (dir.directory pp lp).length ≤ sa.cube.maxRows) :
    output (base+9) ≤ sa.cube.maxRows ∧ output (base+11)=sa.cube.cells := by
  have count := entry.low (base+9) (by omega)
  have cells := entry.low (base+11) (by omega)
  refine ⟨count.trans_le ?_,cells.trans hdr.cells⟩
  change (Packing.Directory.ISA.publish placed base raw (dir.directory pp lp) (base+9)).val ≤ _
  rw [Packing.Directory.ISA.publish,Function.update_self]
  exact (Nat.mod_le ..).trans capacity

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourcePhysicalReportCursor
section
/-! # The physical starting cursor of a recovered signed report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports DiagonalTallyAllocation SignedTaskArena
open FiniteEvaluator TeamContraction.JointHeader

variable {w team offsets ctl live ports bundles b reserve axes groups cap width raw : ℕ}
    (sa : SignedTaskArena.Layout) (owner : Fin bundles → Fin sa.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {entry : Memory w}
    {l : ReportLayout} {cs : List (ReportCell l)} {cur : ReportCursor} {description : ℕ}
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation3 (prettyPrint := false) "H" => sa.openInputs team (pub 0).val offsets ctl live ports bundles b owner header

/-- A local builder that prepares a source report on the attained memory
necessarily uses the physical descriptor, packed-operand and reference bases.
The report layout may be related to the selected one by equality of its
frame and control addresses alone. -/
theorem physical_report_cursor (opened : Returns controls pub mac bank entry)
    (seed : PreparedReportInput pub opened.val.2.2 cs cur description)
    {p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width}
    (copied : HeaderSeed sa p pub raw team entry)
    (ready : OpenSuffix.Ready H frame (readings entry) w)
    (placement : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (start : frame+112 ≤ ctl) (finish : ctl+37 ≤ sa.cube.header.header)
    (controlAt : l.control=ctl) (words : ∀ i : Fin 37, readings entry (ctl+i.val)=sa.controls i.val) :
    cur=sa.after.reportCursor := by
  have image := ((OpenSuffix.run H ready).sound opened.property).2
  have high := sa.open_table_order.1
  have held (x : ℕ) (bound : x<sa.cube.cellBank) (unchanged : x≠frame+90) :
      readings opened.val.2.2 x=readings entry x :=
    (congrFun image x).trans (sa.open_image_low owner header placement x bound unchanged)
  obtain ⟨_,_,_,_,ds,_,_,_,_,_,pk,refs,_⟩ := seed.seeded
  have atFrame : l.frame=frame := seed.framePointer.symm
  rw [atFrame] at ds
  rw [controlAt] at pk refs
  have descriptor : cur.descriptors=sa.after.descriptors :=
    ds.symm.trans ((held _ (by omega) (by omega)).trans copied.seed.words.1)
  have packed : cur.packed=sa.after.packed :=
    pk.symm.trans ((held _ (by omega) (by omega)).trans (words 25))
  have references : cur.refs=sa.after.refs :=
    refs.symm.trans ((held _ (by omega) (by omega)).trans (words 26))
  have zero := seed.first
  cases cur
  simp_all only [AfterTasks.reportCursor]

/-- On the recovered execution the report tape is the exact chosen source
tape, with the startup cursor used by the final operand ledger. -/
theorem ReportArgumentCut.physical_tape (opened : Returns controls pub mac bank entry)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    {src : ReportAssignments cs} (cut : ReportArgumentCut report src cur description)
    {p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width}
    (copied : HeaderSeed sa p pub raw team entry)
    (ready : OpenSuffix.Ready H frame (readings entry) w)
    (placement : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (start : frame+112 ≤ ctl) (finish : ctl+37 ≤ sa.cube.header.header)
    (controlAt : l.control=ctl) (words : ∀ i : Fin 37, readings entry (ctl+i.val)=sa.controls i.val) :
    ∃ seed : PreparedReportInput pub opened.val.2.2 cs sa.after.reportCursor description,
      (reportAssignmentEquiv cs).symm src=(reportReturnEquiv seed mac opened.val.2.1).symm report := by
  obtain rfl := physical_report_cursor sa owner header opened cut.seed copied ready placement start finish controlAt words
  exact ⟨cut.seed,cut.chosen⟩

/-- Both programs on the attained cut use the cursor of the selected post arena. -/
theorem ReportArgumentCut.atPhysicalCursor (opened : Returns controls pub mac bank entry)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    {src : ReportAssignments cs} (cut : ReportArgumentCut report src cur description)
    {p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width}
    (copied : HeaderSeed sa p pub raw team entry)
    (ready : OpenSuffix.Ready H frame (readings entry) w)
    (placement : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (start : frame+112 ≤ ctl) (finish : ctl+37 ≤ sa.cube.header.header)
    (controlAt : l.control=ctl) (words : ∀ i : Fin 37, readings entry (ctl+i.val)=sa.controls i.val) :
    Nonempty (ReportArgumentCut report src sa.after.reportCursor description) := by
  obtain ⟨seed,chosen⟩ := cut.physical_tape sa owner header opened report copied ready placement start finish controlAt words
  exact ⟨⟨seed,chosen,cut.argument⟩⟩

/-- Recover both the selected allocator's cursor and its fragment header
from the boot words of the original physical writer. The physical scanner
identifies even the control pointer of the source layout on this execution. -/
theorem ReportArgumentCut.allocator_and_fragment (opened : Returns controls pub mac bank entry)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    {src : ReportAssignments cs} (cut : ReportArgumentCut report src cur description)
    {p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width} (copied : HeaderSeed sa p pub raw team entry)
    {initial written : ℕ → ℕ} (keep : CubeAllocation.HostRetention sa.cube frame initial written (readings entry))
    (ready : OpenSuffix.Ready H frame (readings entry) w) (placement : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (start : frame+112 ≤ ctl) (finish : ctl+37 ≤ sa.cube.header.header)
    (fields : sa.OpenFields team frame offsets ctl live ports bundles initial) (words : ∀ i : Fin 37, initial (ctl+i.val)=sa.controls i.val)
    (entries : initial (frame+9) ≤ sa.cube.maxRows) (cells : initial (frame+11)=sa.cube.cells)
    {bl : CellBanks.Layout} (alloc : ReportAllocation sa.before sa.after bl l cs sa.after.reportCursor)
    (bankStart : bl.bankStart=sa.cube.cellBank) :
    ∃ realCut : ReportArgumentCut report src sa.after.reportCursor description, realCut.argument=cut.argument ∧
      let data := readings report.val.2.2
      (FragmentRows.Layout.fromFrame frame data).Fits w data ∧ data (frame+92)=ctl ∧
        (∀ j : Fin 37, data (ctl+j.val)=sa.controls j.val) ∧ (FragmentRows.Layout.fromFrame frame data).host.count=sa.cube.cables ∧
          data (frame+9) ≤ sa.cube.maxRows ∧ data (frame+11)=sa.cube.cells := by
  have bound := keep.primary
  have access := ((OpenSuffix.run H ready).sound opened.property).2
  have low := sa.open_table_order.1
  have before : frame+92 < sa.cube.header.header := by omega
  have control : l.control=ctl := by
    have atFrame := cut.seed.framePointer
    have rd := cut.seed.seeded.1
    rw [←atFrame] at rd
    exact rd.symm.trans ((congrFun access _).trans ((sa.open_image_low owner header placement _ (before.trans_le low)
      (by omega)).trans ((keep.lower _ before (by omega) (by omega)).trans fields.controlWord)))
  have loaded (i : Fin 37) : readings entry (ctl+i.val)=sa.controls i.val := by
    have := i.isLt
    exact (keep.geometry start (ctl+i.val) (by omega) (by omega)).trans (words i)
  obtain rfl := physical_report_cursor sa owner header opened cut.seed copied ready placement start finish control loaded
  exact ⟨cut,rfl,cut.header_from_profile sa owner header opened report keep ready placement alloc bankStart start finish fields words entries cells⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end
