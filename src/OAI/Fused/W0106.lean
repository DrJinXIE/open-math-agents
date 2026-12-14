-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0084
import OAI.Fused.B0382x1
import OAI.Fused.W0062
import OAI.Fused.W0080
import OAI.Fused.W0046
import OAI.Fused.W0079
import OAI.Fused.W0038
import OAI.Fused.W0083
import OAI.Fused.W0085
import OAI.Fused.W0067a
import OAI.Fused.W0055
import OAI.Fused.W0077

-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedBroadcastRouting
section
/-! # Native routed preparations on the actual substituted pin and parsed header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout)
local notation "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable (width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (S : SourceReports ar owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local notation "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local notation3 (prettyPrint := false) "head" => fun c : RawBroadcast ar => (p(c)).bits
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable (wire : RawBroadcast ar → WireLayout (R+1) r link) (extent : ∀ c, (wire c).header=L.header)
local notation3 (prettyPrint := false) "extentEquiv(" c ")" =>
  HeaderExterior.changeLayout L (wire c) (extent c) (p(c)).bits
local notation3 (prettyPrint := false) "team(" c "," ext "," u ")" => U ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u
local notation3 (prettyPrint := false) "afterPin(" c "," ext "," u ")" => (team(c,ext,u)).pins
  ((Equiv.arrowCongr (finCongr (pinWidth ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u).symm) (Equiv.refl Bool))
    ((G.jointGuess ib hb sb).symm rawPin u))
local notation3 (prettyPrint := false) "pubAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (team(c,ext,u)).pub
local notation3 (prettyPrint := false) "macAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => CompactMachine.install gen n (team(c,ext,u)).routines
local notation3 (prettyPrint := false) "regAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.1
local notation3 (prettyPrint := false) "memAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.2
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)

/-- At one true profile and an arbitrary claimed subtotal word, extract the
routed assignment and the actual report tapes from every simultaneously
returning pre-call prefix. The inverse starts all processors with precisely
the local guesses of the same substituted raw pin. -/
noncomputable def routedPinnedPreparations (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (wire c.val) ar (decodedBroadcast ar c.val)
      (p(c.val)).bits live (pubAt c.val) (macAt c.val) (regAt c.val) (memAt c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a)) :
    (Σ c : RawBroadcast ar, runs(c)) ≃
      Σ q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v}, S.actual q.val := by
  let retitle (c : RawBroadcast ar) : runs(c) ≃ BroadcastPreparations ar id wire head pubAt macAt regAt memAt c :=
    Equiv.sigmaCongr (extentEquiv(c)) (fun _ => Equiv.refl _)
  let route := allBroadcastPreparedEquiv G ar owners id S wire fixed head live pubAt macAt regAt memAt
    allowed (fun c z => checked c ((retitle c).symm z)) honest frames builders source
  exact (Equiv.sigmaCongrRight retitle).trans route

set_option maxHeartbeats 180000 in
/-- Replaying a source assignment determines both the parsed cube bits and
the complete raw physical exterior, even though the checked relay widths
vary with the public declaration. -/
theorem routedPinnedPreparations_inverse
    (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (wire c.val) ar (decodedBroadcast ar c.val)
      (p(c.val)).bits live (pubAt c.val) (macAt c.val) (regAt c.val) (memAt c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))
    (q : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v}) (reports : S.actual q.val) :
    let E := routedPinnedPreparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners
      S rawPin profile claim wire extent allowed checked honest frames builders source
    let c := routeBroadcast ar owners q.val
    let f := frames c (honest q.val)
    (E.symm ⟨q,reports⟩).1 = c.val ∧
      (E.symm ⟨q,reports⟩).2.1.val = cubeExterior G (wire c.val) f.tab f.row f.dataDir f.privatePlacement
        f.livePlacement f.guess f.rows (Scatter.Assignment.Routed.encode owners q.val).shared (p(c.val)).bits f.length := by
  intro E c f
  let retitle (k : RawBroadcast ar) : runs(k) ≃ BroadcastPreparations ar id wire head pubAt macAt regAt memAt k :=
    Equiv.sigmaCongr (extentEquiv(k)) (fun _ => Equiv.refl _)
  let accepted := fun k z => checked k ((retitle k).symm z)
  constructor
  · rfl
  · exact allBroadcastPreparedEquiv_exterior G ar owners id S wire fixed head live pubAt macAt regAt memAt
      allowed accepted honest frames builders source q reports

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSewnSeedPowerRead
section
/-! # One original wired grammar power occurrence on the returned cube path

The sewn endpoint reader is pulled back through the full enriched history,
to its original row-major bundle and its selected copy. At a passing tile the
bit is the named fine grammar power evaluated on its own site-local assignment.
-/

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
noncomputable local instance nativePowerTeams {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open Inherited BorderVNP.Cube.Physical
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

variable (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position)
    {cn cd blocks cb ch ck cs : ℕ} {Cell : Type} [DecidableEq Cell]
    {cell : (network p fit position free count M bottom installed q).Site → Cell}
    (slot : LiveBit (network p fit position free count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (path : Physical.Path (network p fit position free count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))
    (w0 : PowerSlot (Port (EnrichedOuter.fan S) (Fin copies × Unit) T) (PairedParameters k s) (Nat.clog 2 (r*(2*k+1)+1)))

/-- Reconstructed input to the original grouped public grid for this chosen
occurrence, including the actual saved cable order and exterior endpoint. -/
noncomputable def pathBundleInput : PowerInput ((wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
    (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies) :=
  let src := base (Gadget := Gadget) p fit W position bottom installed
  let terminal := EnrichedOuterReplay.terminal M y hy pos bottom src q z
  let old := enrichedPathPowerInput (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed
    hg q slot path bank (terminal.words.site w0)
  Eq.mpr (congrArg PowerInput installed.symm)
    (EnrichedOuterReplay.historyPowerInput y hy pos M bottom src T le_rfl z q w0 old)

/-- The individual fine verifier's recovered cable and exterior words for each
copy of the original bundle at the chosen path host. -/
noncomputable def pathSeedInput (i : Fin copies) : PowerInput (W.seedGrid position) :=
  W.seedCopyInput position (pathBundleInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0) i

variable (alive :
    let idx := portEquiv (EnrichedOuter.fan S) (Fin copies × Unit) T w0.1
    let seed := pathSeedInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0
    ∀ i : Fin copies, (W.seedGrid position).read (W.seedTags (Gadget := Gadget) position (z idx.1 i))
      (seed i).edges (seed i).ports ((W.seedWords (Gadget := Gadget) position (z idx.1 idx.2.1)).site (idx.2.2,w0.2)) ≠ 0)

include alive in
/-- Every true or false bit read on the sewn path is its specific fine grammar
slot's value on the original hidden assignment and recovered input of the selected
copy, provided the constituent copy tags at this site pass. -/
theorem path_localUse_seed :
    let idx := portEquiv (EnrichedOuter.fan S) (Fin copies × Unit) T w0.1
    let seed := pathSeedInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0
    (tags p fit W position free count M bottom installed y hy pos hg q z).words.localUse (pathEdges slot path)
      (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2 =
      let w := W.seedWords (Gadget := Gadget) position (z idx.1 idx.2.1)
      (W.seedGrid position).read w.selected (seed idx.2.1).edges (seed idx.2.1).ports
        (w.site (idx.2.2,w0.2)) (idx.2.2,w0.2) := by
  intro idx seed
  let src := base (Gadget := Gadget) p fit W position bottom installed
  let terminal := EnrichedOuterReplay.terminal M y hy pos bottom src q z
  let old := enrichedPathPowerInput (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed
    hg q slot path bank (terminal.words.site w0)
  let before := EnrichedOuterReplay.historyPowerInput y hy pos M bottom src T le_rfl z q w0 old
  let start := W.bundle (Gadget := Gadget) position copies (z idx.1)
  have sewn := enrichedSewn_localUse (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed
    y hy pos src hg q z slot path bank w0
  have history := EnrichedOuterReplay.terminal_power_read y hy pos M bottom src q z w0 old
  have original := Tracked.castLayout_power_read installed.symm start (idx.2,w0.2) before
  exact sewn.trans (history.trans (original.trans
    (W.bundle_power_read position (z idx.1) (idx.2,w0.2)
      (pathBundleInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0) alive)))

include alive in
/-- The same selected power is the chronological report's site-dependent
`retainedPowerAt`. Only incident lanes of this one original occurrence are
compared, so unrelated physical endpoint extensions may differ. -/
theorem path_localUse_retainedPowerAt
    (inputs : Fin ((EnrichedOuter.fan S)^T) → (W.seedGrid position).Site → Fin copies → PowerInput (W.seedGrid position))
    (edgeAt :
    let idx := portEquiv (EnrichedOuter.fan S) (Fin copies × Unit) T w0.1
    let seed := pathSeedInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0
    let c := (W.seedWords (Gadget := Gadget) position (z idx.1 idx.2.1)).site ((),w0.2)
      ∀ e : Incident (W.seedGrid position) c, (seed idx.2.1).edges e.val = (inputs idx.1 c idx.2.1).edges e.val)
    (portAt :
    let idx := portEquiv (EnrichedOuter.fan S) (Fin copies × Unit) T w0.1
    let seed := pathSeedInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0
    let c := (W.seedWords (Gadget := Gadget) position (z idx.1 idx.2.1)).site ((),w0.2)
      ∀ f : Attached (W.seedGrid position) c, (seed idx.2.1).ports f.val = (inputs idx.1 c idx.2.1).ports f.val) :
    let idx := portEquiv (EnrichedOuter.fan S) (Fin copies × Unit) T w0.1
    (tags p fit W position free count M bottom installed y hy pos hg q z).words.localUse (pathEdges slot path)
      (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2 =
      W.retainedPowerAt (Gadget := Gadget) position z (fun l c i => (inputs l c i).edges)
        (fun l c i => (inputs l c i).ports) idx.2.1 (idx.1,w0.2) := by
  intro idx
  let seed := pathSeedInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0
  let words := W.seedWords (Gadget := Gadget) position (z idx.1 idx.2.1)
  let c := words.site ((),w0.2)
  have he : (fun e : Incident (W.seedGrid position) c => (seed idx.2.1).edges e.val) =
      (fun e : Incident (W.seedGrid position) c => (inputs idx.1 c idx.2.1).edges e.val) := funext edgeAt
  have hf : (fun f : Attached (W.seedGrid position) c => (seed idx.2.1).ports f.val) =
      (fun f : Attached (W.seedGrid position) c => (inputs idx.1 c idx.2.1).ports f.val) := funext portAt
  exact (path_localUse_seed p fit W position free count M bottom installed y hy pos hg q z slot path bank w0 alive).trans
    (congrFun (congrArg₂ (words.selected c) he hf) ((),w0.2))

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSeedPathUse
section
/-! # The power slot read by a chronological operand of the native cube evaluator

The stable owner-cell directory identifies each occurrence with a particular
leaf, copy, grammar parameter and bit. Its physical site can therefore use
the incident words reconstructed specifically for that slot.
-/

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
noncomputable local instance reportPowerTeams {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open Inherited BorderVNP.Cube.Physical DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open GridPlacement CellSparse GridBoxes BottomReports
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

variable (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position)
    {cn cd blocks cb ch ck cs : ℕ} {Cell : Type} [DecidableEq Cell]
    {cell : (network p fit position free count M bottom installed q).Site → Cell}
    (slot : LiveBit (network p fit position free count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (path : Physical.Path (network p fit position free count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))

variable {N : ℕ} (origin : Fin N ≃ Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)))
    (code : PairedParameters k s ↪ ℕ)
    {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth (tapeTemplate p fit pins))) ↪ Fin np)
    (channels : ((Fin axes → Deck (gridDepth+2)) × Direction axes) ↪ Fin qe)
    (groups : Fin (tileCount axes gridDepth) ↪ Fin qa)
    (boxSlot offset : Fin N → ℕ) (physical : Fin N → ℕ → Bool)

attribute [local instance] WiredWitness.reportDeckEq

local notation "fan₀" => EnrichedOuter.fan S
local notation "Weight" => WeightSites (k+1) _ r (Fin.last k)
local notation "start₀" => W.retainedReportStart position origin
local notation "bundle₀" => W.retainedBundle (copies := copies) position origin code sites edges ports channels groups boxSlot offset physical
local notation "mark₀" => W.reportMark position origin code sites edges ports start₀ bundle₀ (fun _ => rfl)
local notation "tag₀" => tags p fit W position free count M bottom installed y hy pos hg q z
local notation "seed₀" => pathSeedInput p fit W position free count M bottom installed y hy pos hg q z slot path bank

/-- The nested team coordinate for a reported copy uses its original row-major
leaf and batch. The current processing team can own a different group of sites. -/
def reportPathSlot (fan depth : ℕ) {copies exp : ℕ} {Param : Type} (leaf : Fin (fan^depth))
    (i : Fin copies) (j : Param × Fin exp) : PowerSlot (Port fan (Fin copies × Unit) depth) Param exp :=
  ((portEquiv fan (Fin copies × Unit) depth).symm (leaf,i,()),j)

private theorem source_pathUse (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies) :
    let u := W.sidecarEquiv position code sites edges ports (origin j).2 (start₀ j) h
    let w0 := reportPathSlot fan₀ T (origin j).1 i u.val
    let seed := seed₀ w0
    (∀ t : Fin copies, (W.seedGrid position).read (W.seedTags (Gadget := Gadget) position (z (origin j).1 t))
      (seed t).edges (seed t).ports (origin j).2 ≠ 0) →
    (∀ lane, physical j (offset j+i.val*(W.seedUseHeader position (origin j).2 (boxSlot j) (offset j) copies).stride+lane.val) =
      physicalBits (GridPlacement.cell position W.route) position (z (origin j).1 i)
        (routedPacking position W.route (fun _ => le_rfl)) edges ports (origin j).2
        (fun e => (seed i).edges e.val) (fun f => (seed i).ports f.val) lane) →
    (bundle₀ j).uses (finProdFinEquiv (h,i)) =
      (tag₀).words.localUse (pathEdges slot path) (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2 := by
  intro u w0 seed alive physicalBitsAt
  let ix := portEquiv fan₀ (Fin copies × Unit) T
  have idx : ix w0.1 = ((origin j).1,i,()) := ix.apply_symm_apply _
  have ownerAt : (W.seedWords (Gadget := Gadget) position (z (origin j).1 i)).site ((),u.val) = (origin j).2 := u.property
  have aliveAt : ∀ t : Fin copies, (W.seedGrid position).read (W.seedTags (Gadget := Gadget) position (z (ix w0.1).1 t))
      (seed t).edges (seed t).ports ((W.seedWords (Gadget := Gadget) position (z (ix w0.1).1 (ix w0.1).2.1)).site
        ((ix w0.1).2.2,w0.2)) ≠ 0 := by
    rw [idx]
    exact fun t => (congrArg (fun c => (W.seedGrid position).read
      (W.seedTags (Gadget := Gadget) position (z (origin j).1 t)) (seed t).edges (seed t).ports c) ownerAt).trans_ne (alive t)
  have selected := W.seedUseBundle_selected position code sites edges ports channels groups (origin j).2 (boxSlot j) (offset j)
    copies (z (origin j).1 i) (fun e => (seed i).edges e.val) (fun f => (seed i).ports f.val) (physical j) i h physicalBitsAt (alive i)
  have seen := path_localUse_seed p fit W position free count M bottom installed y hy pos hg q z slot path bank w0 aliveAt
  change _ = (W.seedGrid position).read (W.seedWords (Gadget := Gadget) position (z (ix w0.1).1 (ix w0.1).2.1)).selected
    (seed (ix w0.1).2.1).edges (seed (ix w0.1).2.1).ports ((W.seedWords (Gadget := Gadget) position
      (z (ix w0.1).1 (ix w0.1).2.1)).site ((ix w0.1).2.2,w0.2)) ((ix w0.1).2.2,w0.2) at seen
  rw [idx] at seen
  change _ = (W.seedGrid position).read (W.seedWords (Gadget := Gadget) position (z (origin j).1 i)).selected
    (seed i).edges (seed i).ports ((W.seedWords (Gadget := Gadget) position (z (origin j).1 i)).site ((),u.val)) ((),u.val) at seen
  rw [ownerAt] at seen
  exact selected.trans seen.symm

variable {C : ℕ} (owner : Fin N → Fin C) (team : Fin C → ℕ) (current : ℕ)
    {l : ReportLayout} (reports : List (ReportCell l)) (cells : Fin reports.length ≃ {c : Fin C // team c = current})
    (grouped : ∀ i : Fin reports.length, reports[i].bundles =
      (BundleDirectory.sourceRows owner (cells i).val.val).map
        (W.retainedBundle (copies := copies) position origin code sites edges ports channels groups boxSlot offset physical))
local notation "wide₀" => BottomRepeat.wide (W.seedGrouped position) copies
local notation "bundleInput₀" => pathBundleInput p fit W position free count M bottom installed y hy pos hg q z slot path bank
local notation "source₀" => W.reportUseEquiv position origin code sites edges ports start₀ bundle₀ (fun _ => rfl)
  owner team current reports cells grouped (fun _ => rfl)

/-- A native source's incidence suffix agrees on every lane with the input
recovered for this occurrence at its retained physical site. -/
def SourceBirthSuffix (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies)
    (source : W.PassingSeedSource position code sites edges ports channels groups (origin j).2
      (physical j) (boxSlot j) (offset j) (z (origin j).1) l) : Prop :=
  let c := (origin j).2
  let u := W.sidecarEquiv position code sites edges ports c (start₀ j) h
  let a := bundleInput₀ (reportPathSlot fan₀ T (origin j).1 i u.val)
  let slab := W.seedSlab position code sites edges ports c
  ∀ f : Fin (incoming wide₀ c), source.birthBank (copies*slab.stride+f.val) =
    inputWords wide₀ channels groups c (fun e => a.edges e.val) (fun t => a.ports t.val) f

include grouped in
set_option maxHeartbeats 2200000 in
/-- The chronological ledger operand at a passing routed site records precisely
the parameter and binary weight read by the sewn cube path at its original slot.
The incidence suffix may be reconstructed separately for every occurrence. -/
theorem occurrencePair_pathUse (observed : ∀ (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies),
    ∃ source : W.PassingSeedSource position code sites edges ports channels groups (origin j).2
      (physical j) (boxSlot j) (offset j) (z (origin j).1) l,
      SourceBirthSuffix p fit W position free count M bottom installed y hy pos hg q z slot path bank
        origin code sites edges ports channels groups boxSlot offset physical j h i source)
    (u : UseOccurrence reports) :
    let a := source₀ u
    let w0 := reportPathSlot fan₀ T a.2.val.1 a.1 a.2.val.2
    occurrencePair reports u = (code a.2.val.2.1, if (tag₀).words.localUse (pathEdges slot path)
      (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2 then 2^a.2.val.2.2.val else 0) := by
  let value (i : Fin copies) (v : Fin (fan₀^T) × (PairedParameters k s × Fin (Nat.clog 2 (r*(2*k+1)+1)))) :=
    let w0 := reportPathSlot fan₀ T v.1 i v.2
    (tag₀).words.localUse (pathEdges slot path) (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2
  have each (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies) :
      (bundle₀ j).uses (finProdFinEquiv (h,i)) = value i (mark₀ j h).val := by
    let c := (origin j).2
    let source := W.sidecarEquiv position code sites edges ports c (start₀ j) h
    let w0 := reportPathSlot fan₀ T (origin j).1 i source.val
    let a := bundleInput₀ w0
    obtain ⟨checked,hs⟩ := observed j h i
    have passed := W.seedPassingCopy (Gadget := Gadget) position code sites edges ports channels groups c a
      (physical j) (boxSlot j) (offset j) (z (origin j).1) checked hs
    exact source_pathUse p fit W position free count M bottom installed y hy pos hg q z slot path bank origin code sites
      edges ports channels groups boxSlot offset physical j h i (fun t => (passed t).2) (passed i).1
  have chosen := ownedUse_bit reports owner team current cells bundle₀ grouped (W.weightRow position origin) (fun _ => rfl)
    mark₀ value each u
  have fields := W.reportUse_fields position origin code sites edges ports start₀ bundle₀ (fun _ => rfl) owner team current
    reports cells grouped (fun _ => rfl) u
  intro a w0
  change occurrencePair reports u = (code a.2.val.2.1, if value a.1 a.2.val then 2^a.2.val.2.2.val else 0)
  exact congrArg₂ Prod.mk fields.1
    (congrArg₂ (fun (b : Bool) (j : ℕ) => if b then 2^j else 0) chosen fields.2)

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalChosenFinishReceipt
section
/-! # Reading the actual signed finish on supported paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots JointHeader.PositiveFields

variable {axes b h K s n w : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    (S : PositiveTeam id gen n w) (prep : S.Prefix) (ok : S.tallyReturns prep)
    (l : SignedTaskArena.Layout) (A : StartupArena)
    {T dim width : ℕ} {team : Fin T} {rows : Fin T → Fin dim → ℕ} {xs : List (List Bool)}
local notation "mac" => install gen n S.routines
local notation3 (prettyPrint := false) "before" => prep.2.val.2.2
local notation3 (prettyPrint := false) "regs" => cellBank S.pub mac prep.2.val.2.1 before

/-- On any locally successful suffix, the selected operands and aligned
allocation suffice to preserve the physical reader bank. The transmitted
subtotal bits may be arbitrary at every other team. -/
theorem readerKeptOfReceipt (receipt : FinishInput team rows width S.pub mac regs before xs)
    (post : receipt.post=l.after)
    (selected : ∀ k<l.after.start, k≠(S.pub 0).val+35 → receipt.selected k=before k)
    {entries pins : ℕ} (frame : (S.pub 0).val=A.frame) (packet : entries*w ≤ A.copied)
    (index : pins ≤ A.count) (placement : A.next ≤ l.cube.header.header)
    (kept : ReaderKept A entries pins S.memory (S.pins prep.1).val.2.2 before) :
    ReaderKept A entries pins S.memory (S.pins prep.1).val.2.2 (S.finish prep ok).val.2.2 := by
  have alloc := receipt.allocation
  have room := receipt.capacity
  rw [post] at alloc room
  exact ReaderKept.after_finish A entries pins l receipt.raw dim T team.val width S.pub mac regs receipt.bank
    S.memory (S.pins prep.1).val.2.2 before receipt.selected receipt.earlier receipt.operands xs
    receipt.prepare selected alloc (S.finish prep ok).property frame packet index placement room kept

/-- The final branch instruction consults the same team number as the
checked private-call directory. Other teams require no pin or reader
certificate for this test. -/
theorem teamOfFinishReceipt (receipt : FinishInput team rows width S.pub mac regs before xs)
    (post : receipt.post=l.after)
    (selected : ∀ k<l.after.start, k≠(S.pub 0).val+35 → receipt.selected k=before k)
    (frame : (S.pub 0).val=A.frame) (placement : A.next ≤ l.cube.header.header)
    (teamAt : (CellDispatch.Frame.ofMemory S.pub before).team=team.val) :
    ((S.finish prep ok).val.2.2 (S.pub 0).val).val=team.val := by
  have alloc := receipt.allocation
  have room := receipt.capacity
  rw [post] at alloc room
  have reflKeep : ReaderKept A 0 0 before before before := ⟨fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl⟩
  have keep := ReaderKept.after_finish A 0 0 l receipt.raw dim T team.val width S.pub mac regs receipt.bank
    before before before receipt.selected receipt.earlier receipt.operands xs receipt.prepare selected alloc
    (S.finish prep ok).property frame (by simp) (Nat.zero_le _) placement room reflKeep
  have same := keep.control 0 (by decide)
  rw [Nat.add_zero,←frame] at same
  exact (congrArg Fin.val same).trans teamAt

end RoutingISA.Evaluator.PositiveTeam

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

/-- The lead reader receives the signed mathematical path's operands and
counts from the actual completed physical ledger and the copied chart packet.
The decoders address the bank written by this very suffix. -/
noncomputable def readerImageOfReceipt {dim b h C z n sites t link inner length B : ℕ}
    {id : TableEntry dim b h C z → ℕ} {gen : Fragment IO} {Edge : Type}
    (S : PositiveTeam id gen n w) (p : S.Prefix) (ok : S.tallyReturns p)
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (teams : l.cube.teams=T+1)
    {reserve axes groups cap subt : ℕ} (fields : PositiveFields reserve axes groups cap (T+1) (par+Fintype.card J) subt)
    (rows : Fin (T+1) → Fin (par+Fintype.card J) → ℕ)
    (receipt : PositiveFields.FinishInput (0 : Fin (T+1)) rows subt S.pub (install gen n S.routines)
      (cellBank S.pub (install gen n S.routines) p.2.val.2.1 p.2.val.2.2) p.2.val.2.2 fields.tallyWords)
    (post : receipt.post=l.after)
    (saved : ∀ k<l.after.start, k≠(S.pub 0).val+35 → receipt.selected k=p.2.val.2.2 k)
    (extension : Fin 81 → Word w) (W : Wiring T sites t bits link inner length Edge)
    (star : ℕ) (ext : Exterior T sites link → Bool) (row col : Fin bits → Bool)
    (f : BroadcastFrame) (off copied : ℕ) (hdr : List Bool)
    (tally : Tally (Fin (T+1)) (Fin par) J B) :
    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let pins := W.pinLayout 0 A.ibase A.hbase star
    BootHeaderState (W.processorFields 0 col ext A.ibase A.hbase star) f ⟨off,copied,A.dense⟩
      packet S.pub hdr S.bank S.memory →
    (S.pins p.1).val.1.flatMap TeamRAM.Event.choices=List.ofFn row →
    S.pub 20=word w start → (S.pub 0).val=A.frame →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    A.next ≤ l.cube.header.header → bits ≤ A.count → packet.entry.length*w ≤ A.copied →
    l.endAddress w u v reader.gates < 2^w →
    ReaderKept A packet.entry.length bits S.memory (S.pins p.1).val.2.2 p.2.val.2.2 →
    fields.subtotals=PositiveFields.canonicalSubtotals subt rows →
    (∀ i c, rows i c<2^subt) → (∀ c, ∑ i,rows i c<2^w) →
    (∀ c, (∑ i,rows i c)=∑ i, DiagonalTallyRAM.tallyRow (tally.numberScalars (Fintype.equivFin J)) i c) →
    ReaderImage reader S.pub (S.finish p ok).val.2.2 row col tally.exponents (fun x ↦ ∑ a : Fin (T+1), tally.counts a x) := by
  intro u v start packet pins boot tape op frame stride extent total fit sep placed index advice endFit keep canonical small sumFit columns
  have claims : fields.tallyWords = DiagonalTallyRAM.broadcast subt rows := by
    change splitFields subt ((T+1)*(par+Fintype.card J)) (List.ofFn fields.subtotals)=_
    rw [canonical,PositiveFields.ofFn_canonicalSubtotals,splitFields_broadcast]
  have alloc := receipt.allocation
  have counts := receipt.counts
  have capacity := receipt.capacity
  rw [post] at alloc
  have aligned := (congrArg (fun fields₀ : List (List Bool) =>
    DiagonalTallyRAM.AlignedAllocationInput (l.after.arenaFor receipt.operands.length receipt.raw
      (par+Fintype.card J) (T+1) 0 subt) S.pub receipt.selected receipt.operands fields₀ l.after.descriptors) claims).mp alloc
  rw [post] at counts capacity
  exact readerImageOfPacketFinish reader S p ok l A pdim gdim teams receipt.raw subt extension W star ext row col f off copied
    hdr receipt.operands rows receipt.bank receipt.selected receipt.earlier tally boot tape op frame stride extent total fit sep
    placed index advice endFit capacity keep receipt.prepare saved aligned counts small sumFit columns

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointVisitCalls
section
/-! # The private-call state at the end of an actual joint preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM BorderVNP.Cube TeamContraction CompactMachine CellMacro.Generator
open TeamContraction.ProcessorSlots

variable {R n w d b h K s : ℕ} (id : TableEntry d b h K s → ℕ)
    (U : Fin (R+1) → PinStart SparseExterior.driver n w)
local notation3 (prettyPrint := false) "mac(" u ")" => install SparseExterior.driver n (U u).routines

/-- The original full pre-call return and its last argument visit have the
same register and memory contents. -/
theorem visits_state {u} (p : (U u).Prefix id) : p.2.val.2=(visits id U p).arguments.val.2 := by
  have eq := SignedPrep.visitsEquiv_outState id (U u).pub mac(u) (visits id U p)
  simpa only [visits,Equiv.apply_symm_apply] using eq

/-- The very same private-call trace starting from the last actual argument
visit, with the same returned bank, memory and instruction transcript. -/
def callAtArguments {u} (p : (U u).Prefix id)
    (call : Returns callOwnedCells (U u).pub mac(u) p.2.val.2.1 p.2.val.2.2) :
    let v := visits id U p
    Returns callOwnedCells (U u).pub mac(u) v.arguments.val.2.1 v.arguments.val.2.2 :=
  ⟨call.val, by rw [← visits_state id U p]; exact call.property⟩

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointSparseInputClock
section
/-! # Charging the actual signed arguments of a jointly reachable private call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM TeamContraction CompactMachine CellDispatch CellMacro.Generator BorderVNP.Cube
open Cube.Physical Cube.TeamRowClock Cube.TeamRowSources ScheduleClock DiagonalTallyCellReports
open BorderVNP.FiniteEvaluator.OpenSuffix

set_option maxHeartbeats 2300000
set_option maxRecDepth 4500

variable {teamsPred n w X width publicDepth chunkDepth originalTeams parameters exponent description : ℕ}
    {Site E I A P : Type} [Fintype A] [Fintype P] {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (U : Fin (teamsPred+1) → PinStart SparseExterior.driver n w) (u : Fin (teamsPred+1))
    (localRun : (U u).Prefix id)
    {orig assigned : ℕ → ℕ} {D : LengthDeclaration ar.n ar.header.d}
    {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {recv : A → Fin ar.cells} {incoming : A → ℕ}
    (data : SparseSource id U localRun)
local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "mac" => install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "v" => visits id U localRun
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "weights" => LocalRow.weightLayout ar head D.1.val
local notation3 (prettyPrint := false) "teams" => LocalRow.teamLayout ar teamsPred
local notation3 (prettyPrint := false) "owner" => fun z : Fin ar.header.d => assigned (ar.ownerBase+z.val)
local notation3 (prettyPrint := false) "ownedMem" => (v).owned.val.2.2
local notation3 (prettyPrint := false) "reportMem" => (v).controls.val.2.2
local notation3 (prettyPrint := false) "argumentMem" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "args" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 argumentMem).symm (v).arguments
local notation3 (prettyPrint := false) "host" => HostScatter.Layout.fromFrame head (readings ownedMem)
local notation3 (prettyPrint := false) "pad" => Padding.Layout.fromFrame head (readings ownedMem)

/-- Every returning input on this native prefix uses the very same compact
directory and physical sparse rows as its positive continuation. Charge the
installed constants, owned traversal, controls, report choices, task writes
and private probes; later rejection of a local cell is allowed. -/
theorem arguments_source_clock (arena : SignedTaskArena.Layout) (copies : 1 ≤ ar.K) (room : ar.ReplayRoom w head)
    (schedule : GroupWeights.ScheduleResult weights teams orig assigned)
    (image : GroupWeights.PhysicalImage weights orig ar.header.blocks ar.b ar.K ar.h D label recv incoming)
    (positive : 0<ar.h*ar.b) (alphabet : 0<ar.header.d)
    (pass : (TeamBudget.Layout.mk (teamsPred+1) X ar.teamTotals).Passes assigned)
    (hw : 0<w) (descPositive : 1 ≤ description)
    (desc : LabelIndex.Layout) (before : ℕ → ℕ) (z axes : ℕ)
    (words : ar.ScannerWords head u.val D.1.val owner (readings pub) (readings (v).constants.val.2.2) D.2)
    (received : LocalReceived ar head u.val D owner (v).constants.val.2.2)
    (used : ℕ → ℕ) (tail : Padding.TailHeader D.1 owner (Function.Embedding.refl ℕ) u.val pad (readings ownedMem) used
      ar.header.blocks ar.b ar.h ar.K ar.s)
    (teamId : (host).team=u.val) (cables : (host).ScheduledCables (readings ownedMem) (ar.header.blocks*(ar.h*ar.b)) D.1 owner)
    (hostCount : (host).count ≤ desc.cableCount)
    (L : Inputs) (ready : Ready L head (readings ownedMem) w) (bundleCount : L.bundles.cells ≤ ar.cells)
    (fr : FragmentDirectoryInput pub argumentMem) (frCables : fr.layout.host.count ≤ desc.cableCount)
    (frRows : fr.layout.count ≤ desc.deliveryCount) (frCells : fr.layout.cells ≤ desc.cells)
    {places : ℕ → CellPacket.Placed Site} {geom : ℕ → ℕ} {extra : ℕ → List CellSparse.Record}
    (roster : ProducedRoster arena L.control (readings (args).1.val.2.2) places geom extra data.source)
    (source : SparseReportSources Site E I P ar D label recv incoming assigned u.val description publicDepth chunkDepth
      originalTeams parameters exponent data.source fr.layout (readings argumentMem) L.control (readings (args).1.val.2.2))
    (q : ReportCursor) (seed : PreparedReportInput pub reportMem source.reportRows q description) :
    let input := afterRoute id U localRun
    traceCost input.val.1+privateDirectoryTicks pub input.val.2.2 ≤
      (CubeConstants.install id).slots+argumentDirectory ar.cells L.bundles.bundles+32*descriptorTicks desc before z axes weights teams+
        (82*desc.cableCount+cubeCoefficient ar.n ar.b ar.h ar.K ar.s width*(ar.alphabet^2+X+1))+
        cellWork w (2^publicDepth+2^chunkDepth) (originalTeams*(parameters*exponent)) X := by
  let x := afterRoute id U localRun
  have h := signedInputs_source_charge (Site:=Site) (E:=E) (I:=I) (P:=P) (team:=u) (width:=width) (p:=publicDepth) (d:=chunkDepth) (R:=originalTeams) (H:=parameters) (B:=exponent) id copies room schedule image
    positive alphabet pass hw descPositive desc before z axes x
  let split := SignedPrep.inputVisitsEquiv id pub mac (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s)
    (v).routing.val.2.1 (v).routing.val.2.2
  have same : split.symm x = ⟨(v).constants,(v).owned,(v).controls,(v).reports,(v).arguments⟩ :=
    split.symm_apply_apply _
  let cost := InputVisitCost (Site:=Site) (E:=E) (I:=I) (A:=A) (P:=P) (team:=u) (X:=X) (width:=width)
    (p:=publicDepth) (d:=chunkDepth) (R:=originalTeams) (H:=parameters) (B:=exponent) (description:=description)
    (label:=label) (recv:=recv) (incoming:=incoming) (assigned:=assigned) (D:=D) id desc before z axes x
  have observed := Eq.mp (congrArg cost same) h
  exact observed words received used tail teamId cables hostCount L ready bundleCount fr frCables frRows frCells
    roster.fields roster.room data.source source q seed

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedArgumentWindowData
section
/-! # A public schedule and the charge of every sparse source reached on it -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM BorderVNP.Cube Physical ScheduleClock DiagonalTallyCellReports CellDispatch

/-- The owner table is chosen at the end of the true public schedule. A
report may be submitted afterwards on that table; its chronological
argument trace and all private directory probes fit the same allowance. -/
structure PublishedArgumentWindow {teams n w : ℕ} {A : Type} [Fintype A]
    (a : SignedTaskArena.Layout) (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {u : Fin (teams+1)} (p : (U u).Prefix id)
    (decl : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d) (recv : A → Fin a.cube.cells) (incoming : A → ℕ)
    (X description wp wd copies parameters expBits : ℕ) (fr : FragmentRows.Layout) (ctrl : CellControlRows.Layout)
    (emitted : ℕ → ℕ) (budget : ℕ) where
  /-- Grouping input read from the original public interval return. -/
  profile : ℕ → ℕ
  /-- Word image after the native greedy allocation. -/
  assigned : ℕ → ℕ
  /-- The owner table was written by the selected greedy program. -/
  scheduled : GroupWeights.ScheduleResult (LocalRow.weightLayout a.cube ((U u).pub 0).val decl.1.val)
    (LocalRow.teamLayout a.cube teams) profile assigned
  /-- Underlying network labels and delivered widths for those very weights. -/
  image : GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube ((U u).pub 0).val decl.1.val)
    profile a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv incoming
  /-- The actual local and joint group guards on the elected word image. -/
  pass : (TeamBudget.Layout.mk (teams+1) X a.cube.teamTotals).Passes assigned
  /-- A source on the elected table determines a bound for the original
  native prefix, including probes in the issued private directory. -/
  charge : let pub := (U u).pub
    let V := visits id U p
    let input := afterRoute id U p
    ∀ (Site E I P : Type) [Fintype P] (native : SparseSource id U p)
      (S : SparseReportSources Site E I P a.cube decl label recv incoming assigned u.val description wp wd copies
        parameters expBits native.source fr (readings V.reports.val.2.2) ctrl emitted),
      ProducedRoster a ctrl emitted S.places S.geometry S.extra native.source →
      ∀ cursor : ReportCursor, PreparedReportInput pub V.controls.val.2.2 S.reportRows cursor description →
      traceCost input.val.1+privateDirectoryTicks pub input.val.2.2 ≤ budget

/-- Identify the native fragment and emitter memory once, before choosing
the existential report source. This preserves both chosen schedule images. -/
theorem PublishedArgumentWindow.of_emitted {teams n w : ℕ} {A : Type} [Fintype A] (a : SignedTaskArena.Layout)
    (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) (u : Fin (teams+1)) (p : (U u).Prefix id)
    (decl : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d) (recv : A → Fin a.cube.cells) (incoming : A → ℕ)
    (X description wp wd copies parameters expBits : ℕ) (ctrl : CellControlRows.Layout)
    (emitted current : ℕ → ℕ) (budget : ℕ) (same : emitted=current)
    (fr : FragmentDirectoryInput (U u).pub (visits id U p).reports.val.2.2)
    (profile assigned : ℕ → ℕ)
    (schedule : GroupWeights.ScheduleResult (LocalRow.weightLayout a.cube ((U u).pub 0).val decl.1.val)
      (LocalRow.teamLayout a.cube teams) profile assigned)
    (image : GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube ((U u).pub 0).val decl.1.val)
      profile a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv incoming)
    (pass : (TeamBudget.Layout.mk (teams+1) X a.cube.teamTotals).Passes assigned)
    (charge : ∀ (Site E I P : Type) [Fintype P] (native : SparseSource id U p)
        (S : SparseReportSources Site E I P a.cube decl label recv incoming assigned u.val description wp wd copies
          parameters expBits native.source fr.layout (readings (visits id U p).reports.val.2.2) ctrl current),
        ProducedRoster a ctrl current S.places S.geometry S.extra native.source →
        ∀ cursor : ReportCursor, PreparedReportInput (U u).pub (visits id U p).controls.val.2.2 S.reportRows cursor description →
        traceCost (afterRoute id U p).val.1+privateDirectoryTicks (U u).pub (afterRoute id U p).val.2.2 ≤ budget) :
    ∃ window : PublishedArgumentWindow a id U (u:=u) p decl label recv incoming X description wp wd copies parameters expBits
      (FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings (visits id U p).reports.val.2.2)) ctrl emitted budget,
      window.profile=profile ∧ window.assigned=assigned := by
  have found : ∃ window : PublishedArgumentWindow a id U (u:=u) p decl label recv incoming X description wp wd copies parameters
      expBits fr.layout ctrl current budget, window.profile=profile ∧ window.assigned=assigned :=
    ⟨⟨profile,assigned,schedule,image,pass,charge⟩,rfl,rfl⟩
  rw [fr.loaded,←same] at found
  exact found

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootedJointClock
section
/-! # Measuring the profile and route of one actual supported signed prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM TeamScales Transmission TeamContraction ProcessorSlots Filter Finset

/-- The route estimate at one length, uniform over all choices of the actual
row range, width, packet, mutable memory and team at that length. -/
def CoreAt (α ξ : ℝ) (n : ℕ) : Prop :=
  ∀ {w : ℕ} (base count : ℕ) (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow)
      (orig : ℕ → ℕ) (m : Memory w) (self : Word w) (u : Fin l.teams),
      l.Image row orig (readings m) → l.Allocated w → l.recordsMatch row orig →
      (∀ i < l.count, (row i).first<l.teams ∧ (row i).second<l.teams) →
      self.val=u.val → f.Fits w base → (f).teams=l.teams → f.link=TeamScales.link ξ (f).teams n →
      (f).literal ≤ literal α n → w≤count → count≤(f).processors →
      (∀ v : Fin l.teams, (∑ i ∈ range l.count, endpointWidth (row i) v.val) ≤
        3*(f).processors*literal α n+exterior ξ (f).processors n/256) →
      coreTicks count f l row (tableRange l m) self ≤ 2048*(exterior ξ (f).processors n+(l.teams+1)^3+l.count+(f).processors+1)

/-- The cutoff for the route estimate is chosen before all physical inputs. -/
theorem eventually_core_at {α ξ : ℝ} (gap : ξ < α/3) : ∀ᶠ n in atTop, CoreAt α ξ n :=
  eventually_core_of_scheduled_endpoints gap

end RoutingISA.Evaluator.ScheduleClock

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical
open private groups_deterministic from OAI.Fused.W0018a

/-- The actual eleven-stage writer and its measured charge pay for every group
schedule from these same published words. -/
theorem ReturnedWriters.publicSchedule {n R w : ℕ} {ar : CubeArena.Layout} {dir : Packing.Directory.Layout}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)} {pins : Pins.Layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s t : Bank w} {m mt : Memory w}
    {es : List (TeamRAM.Event w)}
    {W : WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) pub mac s m es t mt}
    (returned : ReturnedWriters ar dir pp lp owner decl group pins W) (cost : traceCost es≤n) :
    PublicSchedule ar dir pp lp owner decl group pins pub mac s m n True := by
  refine ⟨fun _ => ⟨es,t,mt,W,returned,cost⟩,?_⟩
  intro tr z memory run
  obtain ⟨rfl,rfl,rfl⟩ := run.unique_of_deterministic (groups_deterministic ..) W.runs
  exact ⟨True.intro,W,returned⟩

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.Transmission
open Routing TeamScales Finset ProcessorSlots

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w} {before : Fin (R+1) → Memory w}
    {dst ib hb sb : Fin (R+1) → ℕ} {guess : Fin (R+1) → ℕ → Bool}

/-- Apply the uniform length estimate to the very team, row memory and physical
wire layout that actually returned on this instance. -/
theorem SharedRoutePrepared.core_at {α ξ : ℝ} {length : ℕ} (bound : CoreAt α ξ length)
    (ready : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (u : Fin (R+1)) (count : ℕ) (mt : Memory w) (image : tab.Image row (readings (before u)) (readings mt))
    (linkEq : link=TeamScales.link ξ (R+1) length) (lit : G.program.length+t ≤ literal α length)
    (wc : w≤count) (cr : count≤r) (load : ∀ v : Fin (R+1), (∑ i ∈ range tab.count, endpointWidth (row i) v.val) ≤
      3*r*literal α length+exterior ξ r length/256) :
    coreTicks count (G.transferFrame u L.header (dst u)) tab row (tableRange tab mt) (directoryFrame (pub u) mt 0) ≤
      2048*(exterior ξ r length+(R+1+1)^3+tab.count+r+1) := by
  let frame := G.transferFrame u L.header (dst u)
  let team : Fin tab.teams := Fin.cast ready.teams u
  have state := image.broadcast_of_ordered ready.ordered (ready.base u) (ready.frame u)
  have teamNum : (directoryFrame (pub u) mt 0).val=team.val := by
    simpa [directoryFrame,frameField,team,readings,Wiring.transferFrame] using state.1
  have bounds := bound (pub u 0).val count frame tab row (readings (before u)) mt (directoryFrame (pub u) mt 0) team
    image ready.allocated (ready.records u) (fun i hi => (ready.rowFit.labels i hi).2) teamNum
    (ready.fit u) ready.teams linkEq lit wc cr (fun v => load (Fin.cast ready.teams.symm v))
  simpa only [frame,Wiring.transferFrame,←ready.teams] using bounds


end TeamContraction

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.Transmission
open Routing PackedHistoryCircuit TeamScales Packing _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical Finset
open RoutingISA.CompactMachine CellMacro.Generator
open scoped BigOperators Classical
set_option maxRecDepth 5500
set_option maxHeartbeats 1100000

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {args : Fin (R+1) → UnitAddresses} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {ar : CubeArena.Layout} (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun u => (B u).start))
    (u : Fin (R+1))
local notation3 (prettyPrint := false) "vst(" i ")" => PinStart.visits id (fun k => (B k).start) (a i)
local notation3 (prettyPrint := false) "pins" => (B u).pins
local notation3 (prettyPrint := false) "mac" => install SparseExterior.driver n (B u).start.routines
local notation3 (prettyPrint := false) "f" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "F" => G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase

/-- Charge the actual chosen prefix, including its original pin substitution,
published demand array and group schedule, and the working route table produced
on this very exterior. Every private report later rejected by a tally check is
still covered by the same two length-only windows. -/
theorem early_on_joint_prefix {α ξ : ℝ} (bound : CoreAt α ξ n)
    {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {guess : Fin (R+1) → ℕ → Bool}
    (ready : SharedRoutePrepared G pin ext wire dir pp lp owner origin stride tab row pub
      (fun v => (vst(v)).profile.val.2.2) (fun v => (args v).dst) (fun v => (args v).ibase)
      (fun v => (args v).hbase) (fun v => (args v).starbase) guess)
    (profile : (Fin (B u).start.guessWidth → Bool) ≃ Returns (withStartup pinGeometry)
      (pub u) mac (reg u) (processorMemory F w))
    (spelling : ∀ b, (profile b).val.1.flatMap TeamRAM.Event.choices=List.ofFn b)
    (geometry count sites : ℕ)
    (paid : traceCost (profile (a u).1).val.1 ≤ jointBudget count w+(f).readTicks+2+
      (pinSetup.slots+17*((f).processors*(f).literal)+1)+geometry)
    (directory : Returns (.seq PrivatePlacement.program Directory.ISA.program) (pub u) mac
      (profile (a u).1).val.2.1 (profile (a u).1).val.2.2)
    (scan : traceCost directory.val.1 ≤ deliveryScanTicks dir.entries (R+1) sites)
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)} {pass : Prop}
    (scheduled : ℕ) (layout : Pins.Layout)
    (clocked : PublicSchedule ar dir pp lp owner decl group layout (pub u) mac directory.val.2.1 directory.val.2.2
      scheduled pass)
    (header : (args u).header=wire.header) (teamNum : (f).teams=tab.teams)
    (linkEq : link=TeamScales.link ξ (R+1) n) (lit : G.program.length+t ≤ literal α n)
    (wc : w≤count) (countFit : count≤r)
    (load : ∀ v : Fin (R+1), (∑ i ∈ range tab.count, endpointWidth (row i) v.val) ≤
      3*r*literal α n+exterior ξ r n/256)
    (budget : PhaseCharges)
    (coreRoom : 2048*(exterior ξ r n+(R+1+1)^3+tab.count+r+1) ≤ budget.core)
    (beforeRoom : geometry+beforeDirectory (R+1) sites dir.entries+
      scheduled ≤ budget.before) :
    (B u).used+traceCost (pins (a u).1).val.1+traceCost (vst(u)).profile.val.1+traceCost (vst(u)).routing.val.1 ≤
      budget.core+budget.before := by
  have boot := (B u).boot
  rw [siteLibrary_installed SparseExterior.driver n] at boot
  have front := profile_route_visit_charge f boot (B u).stable (B u).positive pins (fun b => ((B u).outputs b).1)
    profile spelling (a u).1 geometry count (R+1) sites ar dir layout _ paid directory scan clocked
    (vst(u)).profile (vst(u)).routing tab row ready.allocated ready.ordered ready.rowFit (ready.base u) (ready.fields u)
    (ready.records u) (header ▸ ready.frame u) (header ▸ ready.fit u) teamNum
    (fun i j => header ▸ ready.capacity u i j) (ready.written u).route
  obtain ⟨mt,image,time⟩ := front
  have core := ready.core_at bound u count mt image linkEq lit wc countFit load
  rw [header] at time
  exact time.trans (Nat.add_le_add (core.trans coreRoom) beforeRoom)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCheckedSeedReportRows
section
/-! # Read one original seed's report directly from the passing cell directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.AssignedCell

open Packing.BottomReports CellSparse
open scoped Classical
open private append_checked from OAI.Computability.BorderVNP.DiagonalCheckedCellReport

/-- The uniquely spelled canonical report on a passing local core really
passes its augmented directory. This uses the cell's saved guard and ordered
bottom bundles before the global tally check or the lead reader runs. -/
theorem Passing.canonical_augmented {l : ReportLayout} {s : AssignedCell l} {w order : ℕ}
    (h : s.Passing w order) (out : ReportCell l)
    (uses : (out.bundles.map ReportBundle.useCount).sum=(s.bundles.map Bundle.useBits).sum)
    (correct : out.bits=s.spelling) :
    (appendRows s.initial (supplements (s.pre.length+l.gadgets*l.countWidth) s.bundles)).guardedObservations
      (lookup (s.pre++out.bits)) = some s.observations := by
  have length : s.pre.length=s.privateWires+s.boundary.length := by simp [pre]
  let extra := supplements (s.pre.length+l.gadgets*l.countWidth) s.bundles
  let D := appendRows s.initial extra
  let raw := lookup (s.pre++out.bits)
  have weight := checked_report_weight out s.initial s.pre s.bundles s.observations h.unsigned (length ▸ h.layout)
    (h.seen _) h.core uses h.range h.fit
  have good : D.weight raw=1 := weight.trans (ite_eq_left correct)
  have unsigned : D.SignFree := h.unsigned
  rw [unsigned.weight_guarded] at good
  split at good
  · rename_i accepted
    obtain ⟨os,seen,_⟩ := accepted
    have old := ((append_checked extra (supplements_wiring _ _) raw os).mp seen).1
    have identified := Option.some.inj (old.symm.trans (h.seen _))
    exact seen.trans (congrArg some identified)
  · contradiction

end DiagonalTallyCellReports.AssignedCell

namespace Packing.DeckGrid.WiredWitness

open CellSparse BottomReports Inherited DiagonalTallyCellReports
open private append_checked from OAI.Computability.BorderVNP.DiagonalCheckedCellReport

/-- In a successful physical cell the copy's row tests belong to the actual
supplement at the cursor after the preceding report bundles. The report bits
are read directly after that cell's full private prefix and supply. -/
def SeedBirthReceipt.ofDirectory {copies base : ℕ} {layout : Slab} {birth : Site} {factors : List Factor}
    (report : ReportBundle) {l : ReportLayout} (out : ReportCell l) (before after : List ReportBundle)
    (parts : out.bundles=before++report::after) (pre : List Bool) (extent : pre.length=out.privateWires+out.supplied)
    (D : Directory) (previous rest : List Bundle) (source : Bundle)
    (header : source.header.boxBase=base ∧ source.header.orig=layout.orig ∧ source.header.cap=layout.capReport ∧
      source.header.copies=copies) (body : source.factors=factors)
    (prefixCount : (previous.map Bundle.useBits).sum=(before.map ReportBundle.useCount).sum)
    {obs : List (Bool × Option ℕ)}
    (accepted : (appendRows D (supplements (pre.length+l.gadgets*l.countWidth) (previous++source::rest))).guardedObservations
      (lookup (pre++out.bits))=some obs)
    (guess : Fin copies → Fin layout.guessed → Bool) (original : ℕ → Bool)
    (window : ∀ (i : Fin copies) (j : Fin layout.stride), lookup (pre++out.bits) (base+i.val*layout.stride+j.val)=
      original (i.val*layout.stride+j.val))
    (guesses : ∀ (i : Fin copies) (j : Fin layout.guessed), original (i.val*layout.stride+j.val)=guess i j)
    (seen : (birth.observe original).isSome=true) :
    SeedBirthReceipt copies base layout birth factors report (lookup (pre++out.bits)) guess l original := by
  refine ⟨D.boxes,out,before,after,parts,?_,window,guesses,seen,?_⟩
  · intro k hk
    rw [← extent]
    simp [lookup,List.head?_drop,hk]
  · have passed := ((append_checked _ (supplements_wiring _ _) _ _).mp accepted).2
    intro row hrow
    apply passed row
    rw [supplements_append,List.mem_append]
    right
    apply List.mem_append_left
    simpa only [nextCursor,extent,prefixCount,header.1,header.2.1,header.2.2.1,header.2.2.2,body] using hrow

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootedSupportedReaderClock
section
/-! # The charged lead reader on a booted positive prefix and returning private calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier Diagonal
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.JointHeader RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator
open BorderVNP.Cube
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {e : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField e aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult w pin : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)
local notation "par" => pairedTableParameters (k+1) s
local notation "J" => e.Entry ⊕ ι
local notation "bits" => (par+2)*pin
local notation "query" => Board.Physical par pin w J
local notation "guesses" => Guess (Fin par) reader.gridRank (Nat.clog 2 C.p+1) (Nat.clog 2 C.p)

variable {sites t link inner n : ℕ} {Edge : Type} {gen : Fragment IO}
    {W : Wiring R sites t ((pairedTableParameters (k+1) s+2)*pin) link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {col : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool} {ext : Exterior R sites link → Bool}
    (B : BootedPinStart gen W pub reg args col ext 0)
local notation3 (prettyPrint := false) "ad" => args 0
local notation3 (prettyPrint := false) "fr" => W.transferFrame 0 (args 0).header (args 0).dst
local notation3 (prettyPrint := false) "loc" => W.pinLayout 0 (args 0).ibase (args 0).hbase (args 0).starbase
local notation3 (prettyPrint := false) "src" => W.processorFields 0 col ext (args 0).ibase (args 0).hbase (args 0).starbase
local notation3 (prettyPrint := false) "mac" => install gen n B.start.routines

/-- Starting before the local deadline is assigned, every returning team-zero
reader uses at most its seven guard instructions and the charged chosen
circuit. The loaded registers and the branch-updated pin registers are read
at their own physical stages. -/
theorem BootedPinStart.supported_lead_ticks {dim box lanes sels syms : ℕ} {id : TableEntry dim box lanes sels syms → ℕ}
    (p : B.start.Prefix id) (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (teams : l.cube.teams=R+1)
    (subt : ℕ) (extension : Fin 81 → Word w) (hdr : List Bool)
    (iBase : (args 0).ibase=A.ibase) (hBase : (args 0).hbase=A.hbase) (dst : (args 0).advice.dst=A.dense)
    (frame : (pub 0 0).val=A.frame) (stride : (loc).stride<2^w)
    (total : sites*(W.program.length+t)<2^w) (width : bits ≤ sites*(W.program.length+t))
    (loop : Pins.LoopFits w loc) (sep : Pins.Separated loc)
    (geometry : A.next≤l.cube.header.header) (index : bits ≤ A.count)
    (call : Returns callOwnedCells (pub 0) mac p.2.val.2.1 p.2.val.2.2)
    (z : Returns (finishExpansion signedOccurrences) (pub 0) mac call.val.2.1 call.val.2.2)
    {claim : List (List Bool)} {rows : Fin (R+1) → Fin (par+Fintype.card J) → ℕ}
    (receipt : PositiveFields.FinishInput 0 rows subt (pub 0) mac call.val.2.1 call.val.2.2 claim)
    (placed : receipt.post=l.after)
    (protect : ∀ a<l.after.start, a≠(pub 0 0).val+35 → receipt.selected a=call.val.2.2 a) :
    let u := Fintype.card query
    let v := Fintype.card guesses
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    BootHeaderState src fr (ad).advice packet (pub 0) hdr B.out B.memory →
    pub 0 20=word w start → packet.entry.length*w ≤ A.copied → l.endAddress w u v reader.gates<2^w →
    ReaderKept A packet.entry.length bits B.memory (B.pins p.1).val.2.2 p.2.val.2.2 →
    ∀ ret : Returns leadEntry (pub 0) mac z.val.2.1 z.val.2.2, traceCost ret.val.1 ≤ 7+reader.charge := by
  intro u v start packet loaded op advice endFit before ret
  have same : (loc).guessWidth=bits := by simp [Pins.Layout.guessWidth,Wiring.pinLayout]
  let row : Fin bits → Bool := fun j => p.1 (Fin.cast same.symm j)
  have spell : (B.pins p.1).val.1.flatMap TeamRAM.Event.choices=List.ofFn row := by
    have castTape {a b : ℕ} (e : a=b) (g : Fin a → Bool) :
        List.ofFn g=List.ofFn (fun i : Fin b => g (Fin.cast e.symm i)) := by
      subst b
      rfl
    exact (B.outputs p.1).1.trans (castTape same p.1)
  have atCall := CellDispatch.memory_after_owned_calls call.property
  have carried : ReaderKept A packet.entry.length bits B.memory (B.pins p.1).val.2.2 call.val.2.2 := atCall.symm ▸ before
  rw [iBase,hBase] at loaded loop sep stride
  have adviceEq : (ad).advice=⟨(ad).advice.offset,(ad).advice.count,A.dense⟩ := by
    rcases h : (ad).advice with ⟨o,c,v⟩
    have eq := h ▸ dst
    exact congrArg (fun d => AdviceLayout.mk o c d) eq
  rw [adviceEq] at loaded
  exact reader.leadTicks_after_finish l A pdim gdim teams subt extension W (ad).starbase ext row col fr
    (ad).advice.offset (ad).advice.count (pub 0) mac hdr B.start.bank B.memory (B.pins p.1) spell claim rows receipt placed z
    loaded op frame stride total width loop sep geometry index advice endFit protect carried ret

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootedPinExecution
section
/-! # Building a live column from the actual booted and jointly returning teams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ChosenReader

open Branch Crossing ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {e : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField e aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pin exp t link inner : ℕ} (reader : ChosenReader chart (R+1) r mult tally w pin)
    {Edge : Type} {dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)

local notation "h" => pairedTableParameters (k+1) s
local notation "Idx" => Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin h) (chart.pinRadius (R+1) r)
local notation "codec" => boxPinCodec h reader.rankFits reader.boxFits
local notation "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock (k+1))

variable (G : Wiring R r t ((pairedTableParameters (k+1) s+2)*pin) link inner (k+1) Edge)
    (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (limit burst : ℕ) (cap : TeamScales.width (k+1) (1/2) ≤ burst)
    (Path : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Type) [∀ raw, Fintype (Path raw)]
    (assigned : ∀ raw, Path raw → Tally (Fin (R+1)) (Fin (pairedTableParameters (k+1) s)) (e.Entry ⊕ ι) exp)

set_option maxRecDepth 4500
set_option maxHeartbeats 1300000

variable (j : Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin (pairedTableParameters (k+1) s)) (chart.pinRadius (R+1) r))
    (B : (x : {ext // PositiveExterior G args ((boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j) w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args ((boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j) x.val u)

local notation3 (prettyPrint := false) "active" => PinStart.preCallSupport (fun x u => (B x u).start) id
local notation3 (prettyPrint := false) "X" => {ext // PositiveExterior G args ((boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j) w ext ∧ active ext}

variable (next : (x : {ext // PositiveExterior G args ((boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j) w ext ∧
        PinStart.preCallSupport (fun z u => (B z u).start) id ext}) → (u : Fin (R+1)) →
      let bt := B ⟨x.val,x.property.1⟩ u
      PositiveContinuation id gen (k+1) (pub u) (TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock (k+1))) bt.start.bank bt.memory bt.pins bt.used limit)

local notation3 (prettyPrint := false) "teams" => BootedPinStart.supportedTeam id B limit burst cap next

/-- On the chosen reader pin the physical boot fixes the support, local
pin dictionaries, native program, rejection of every losing exterior and the
remaining clocks. The cell checks and the path bijection use the complete
tuple of jointly returning teams. -/
noncomputable def executionOfBoots (paid : ∀ x u, (B x u).used ≤ limit)
    (joined : (x : X) → (a : (u : Fin (R+1)) → (teams x u).Prefix) →
      JoinedCells (fun u => (teams x u).pub) (fun u => (teams x u).postMemory) (fun u => (teams x u).generated) a)
    (fiber : NativeColumnFiber reader teams joined Path assigned j) :
    reader.WiredPinExecution id gen G args mac pub reg limit burst Path assigned j :=
  ⟨active,BootedPinStart.product_zero id B limit burst ((k+1)^25),teams,joined,
    BootedPinStart.supportedTeam_value id B limit burst cap next paid,fiber⟩

end Diagonal.ChosenReader

end BorderVNP
end Computability
end OAI
end
