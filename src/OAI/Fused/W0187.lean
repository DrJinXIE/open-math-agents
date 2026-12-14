-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0173
import OAI.Fused.W0116
import OAI.Fused.W0128
import OAI.Fused.W0103
import OAI.Fused.W0156

-- SOURCE OAI.Computability.BorderVNP.DiagonalSizedIssuedDecoder
section
/-! # Fix the reader and private clock before instantiating its source charts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)
    (portSource : (Fin d → Bool) → Ports bits) (ownedSite : ∀ h, Fin (core h).siteRows → ℕ)
    (bottom : ∀ h, Fin (core h).cells → List Bundle)
    (charts : (Fin d → Bool) → (h : Hist) → (core h).Route symbols → Fin (R+1) → ReportLayout)
    (rc : ∀ i h v, ReceivedRows (charts i h v) (core h).cells)
    (who : ∀ h, (core h).Route symbols → Fin (core h).cells → Fin (R+1))
    (owner : ∀ (i : Fin d → Bool) (h : Hist) (v : (core h).Route symbols) (u : Fin (R+1)) (j : Fin ((rc i h v).cells u).length),
      who h v ((rc i h v).order ⟨u,j⟩)=u)
    (taskBase : ℕ)
    (routed : ∀ (i : Fin d → Bool) (h : Hist) (c : Fin ((R+1)*dim*tally) → Bool), (Σ p : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code h,p,c⟩) ≃
        Σ v : (core h).Route symbols, CoreDirectory.Proposals core charts rc i h v)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

/-- Keep the physical reader and its measured continuation fixed while the
attained routing and original sparse source are supplied. -/
noncomputable def PreparedHistoryDecoder.issuerAtSize :=
  fun saved acquire =>
    PreparedHistoryDecoder.issuedAtCore core portSource ownedSite bottom charts rc who owner taskBase routed decoder
      saved acquire limit burst privateSize

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceRosterIssuer
section
/-! # The original report roster for an issued decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

/-- The original core, its free-input chart and the immutable cell and owner
assignment used by every continuation of this reader. -/
structure SourceRoster (d symbols : ℕ) where
  /-- The free-port values decoded from the original reader pins. -/
  ports : (Fin d → Bool) → Ports bits
  /-- The published owner number of each source site row. -/
  site : ∀ h, Fin (core h).siteRows → ℕ
  /-- The ordered original bottom bundles at each global core cell. -/
  bundles : ∀ h, Fin (core h).cells → List Bundle
  /-- The report layout for each team on the attained route. -/
  charts : (Fin d → Bool) → (h : Hist) → (core h).Route symbols → Fin (R+1) → ReportLayout
  /-- The ordered reported cells and their original global ordinal map. -/
  rows : ∀ i h v, ReceivedRows (charts i h v) (core h).cells
  /-- The team assigned to each global cell by the attained routing declaration. -/
  team : ∀ h, (core h).Route symbols → Fin (core h).cells → Fin (R+1)
  /-- A received ordinal is assigned to the team whose list contains it. -/
  order : ∀ i h v u j, team h v ((rows i h v).order ⟨u,j⟩)=u

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

/-- Apply a measured native decoder to a single coherent source roster. -/
noncomputable def PreparedHistoryDecoder.issuerFromRoster :=
  PreparedHistoryDecoder.issuerAtSize decoder limit burst privateSize core roster.ports roster.site roster.bundles
    roster.charts roster.rows roster.team roster.order taskBase

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuerRouteDomain
section
/-! # The routed input of the decoder with its original roster -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

private abbrev firstDomain {X : Sort*} {Y : X → Sort*} (_ : (x : X) → Y x) := X

/-- The preparation equivalences consumed by this particular native issuer.
Its input and output fibres are determined by the decoder and its acquired rows. -/
noncomputable def PreparedHistoryDecoder.RosterRoutes : Type _ :=
  firstDomain (PreparedHistoryDecoder.issuerFromRoster.{0} decoder limit burst privateSize core roster taskBase)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedHeaderAtRoster
section
/-! # Dependent native data on the original issued header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : decoder.RosterRoutes limit burst privateSize core roster taskBase)

variable (data : (x : {ext // PositiveExterior G args pin w ext}) →
    PinStart.JointPrefix id (fun i => (B x i).start) → Fin (R+1) →
    (fields : PositiveFields reserve axes groups cap (R+1) dim tally) →
    fields.bits = observed L x.val fixed → Type)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
/-- Each issued team carries native data indexed by its recovered header and
the observation of those bits on the original positive exterior. -/
noncomputable def PreparedHistoryDecoder.OriginalRouteHeaderData : Type :=
  (f : _) → (u : Fin (R+1)) →
    let z := routedBareTuple routed f
    let fields := issuedHeader routed f
    data z.1 z.2 u fields (routedBareTuple.observed routed f fixed).symm

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
/-- Apply the physical source to the actual header and observation supplied
by this roster's inverse, before any report or subtotal is tested. -/
noncomputable def PreparedHistoryDecoder.collectOnRouteHeaders
    (source : ∀ x active u (fields : PositiveFields reserve axes groups cap (R+1) dim tally)
      (seen : fields.bits = observed L x.val fixed), data x active u fields seen) :
    decoder.OriginalRouteHeaderData limit burst privateSize core roster taskBase routed data :=
  fun f u =>
    let z := routedBareTuple routed f
    source z.1 z.2 u (issuedHeader routed f) (routedBareTuple.observed routed f fixed).symm

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedDataAtRoster
section
/-! # Native requests on the original issued fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : decoder.RosterRoutes limit burst privateSize core roster taskBase)

variable (data : (x : {ext // PositiveExterior G args pin w ext}) →
    PinStart.JointPrefix id (fun i => (B x i).start) → Fin (R+1) → Type)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
/-- A data family carried by the actual exterior and full preparation at each
original issued field, including any field whose private continuation vanishes. -/
noncomputable def PreparedHistoryDecoder.OriginalRouteData : Type :=
  let bare := routedBareTuple routed
  (f : _) → (u : Fin (R+1)) → data (bare f).1 (bare f).2 u

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
/-- Supply the exact physical header of each prepared native tuple to a family
of computations that uses the actual bits observed on its support. -/
noncomputable def PreparedHistoryDecoder.collectOnRoutes
    (source : ∀ x active u (fields : PositiveFields reserve axes groups cap (R+1) dim tally),
      fields.bits=observed L x.val fixed → data x active u) :
    decoder.OriginalRouteData limit burst privateSize core roster taskBase routed data :=
  fun f u =>
    let z := routedBareTuple routed f
    source z.1 z.2 u (issuedHeader routed f) (routedBareTuple.observed routed f fixed).symm

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedHeaderAssertions
section
/-! # Consequences of assertions on the actual issued headers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : decoder.RosterRoutes limit burst privateSize core roster taskBase)

variable (P T : (x : {ext // PositiveExterior G args pin w ext}) →
    PinStart.JointPrefix id (fun i => (B x i).start) → Fin (R+1) →
    (fields : PositiveFields reserve axes groups cap (R+1) dim tally) →
    fields.bits = observed L x.val fixed → Prop)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
/-- A test evaluated on the exact exterior, joint prefix and observed header of every
team at every issued roster field. -/
def PreparedHistoryDecoder.HeaderAssertions : Prop :=
  ∀ (f : _) (u : Fin (R+1)),
    let z := routedBareTuple routed f
    P z.1 z.2 u (issuedHeader routed f) (routedBareTuple.observed routed f fixed).symm

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
/-- Apply an implication at the same recovered header and native preparation on which
its premise was established. -/
theorem PreparedHistoryDecoder.headerAssertionsMap
    (each : ∀ x active u fields seen, P x active u fields seen → T x active u fields seen) :
    decoder.HeaderAssertions limit burst privateSize core roster taskBase routed P →
      decoder.HeaderAssertions limit burst privateSize core roster taskBase routed T := by
  intro actual f u
  let z := routedBareTuple routed f
  exact each z.1 z.2 u (issuedHeader routed f) (routedBareTuple.observed routed f fixed).symm (actual f u)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedHeaderPostFamily
section
/-! # The measured post-call assertion on the issued roster -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : decoder.RosterRoutes limit burst privateSize core roster taskBase)

open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

variable (task : SignedTaskArena.Layout) (A : StartupArena) (cost : PhaseCharges)
    (entryWords indexBits tallyDim subt P L₀ F H : ℕ)

attribute [local irreducible] PinStart.ChargedPost routedBareTuple

set_option cleanup.letToHave false in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
/-- The complete native post-call charges at the original tuples of this roster. -/
def PreparedHistoryDecoder.allPostsAtRoster : Prop :=
  AllIssuedPost (id:=id) (B:=B) (routed:=routed) (task:=task) (A:=A) (cost:=cost)
    (entryWords:=entryWords) (indexBits:=indexBits) (tallyDim:=tallyDim) (subt:=subt)
    (P:=P) (L₀:=L₀) (F:=F) (H:=H)

set_option cleanup.letToHave false in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
/-- Collect the scalar charge established at each observed header in the normal
native clock's family, at the same original joint preparation and team. -/
theorem PreparedHistoryDecoder.allPostsOfHeaderAssertions :
    decoder.HeaderAssertions limit burst privateSize core roster taskBase routed
      (fun x active u _ _ => PinStart.ChargedPost id (fun v => (B x v).start) cost.argumentsCalls task A
        entryWords indexBits tallyDim subt P L₀ F H active u) →
      decoder.allPostsAtRoster limit burst privateSize core roster taskBase routed task A cost
        entryWords indexBits tallyDim subt P L₀ F H := by
  intro measured
  exact fun f u => measured f u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTypedRosterIssuance
section
/-! # Types for the native issued evidence at a fixed original roster -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : ∀ (i : Fin d → Bool) (h : Hist) (c : Fin ((R+1)*dim*tally) → Bool),
    (Σ p : Physical.Broadcast axes groups cap, ParsedPreCall G args pin L fixed hw size base fit headerWidth
      (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase)
      (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code h,p,c⟩) ≃
      Σ v : (core h).Route symbols, CoreDirectory.Proposals core roster.charts roster.rows i h v)

local notation3 (prettyPrint := false) "parsedFields" => PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool)
  (fun h : Hist => (core h).Route symbols) (CoreDirectory.Proposals core roster.charts roster.rows)
local notation3 (prettyPrint := false) "barePrefix" => (x : {ext // PositiveExterior G args pin w ext}) ×
  ((u : Fin (R+1)) → (B x u).start.Prefix id)
local notation3 (prettyPrint := false) "nativeAt(" z ")" => (u : Fin (R+1)) →
  PinStart.SparseSource id (fun t => (B ((z).1) t).start) ((z).2 u)

local notation3 (prettyPrint := false) "issue" =>
  decoder.issuerFromRoster limit burst privateSize core roster taskBase routed

/-- The full native issuing operation on one accepted routing decoder. -/
noncomputable def PreparedHistoryDecoder.CandidateIssuance : Type _ :=
  type_of% issue

/-- Name the actual operation without expanding its dependent call arguments. -/
noncomputable def PreparedHistoryDecoder.candidateIssuance :
    decoder.CandidateIssuance limit burst privateSize core roster taskBase routed :=
  issue

/-- The call operation on the particular retained packet evidence of this reader. -/
noncomputable def PreparedHistoryDecoder.HeldIssuance (kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*) : Type _ :=
  type_of% (issue kept)

/-- Expose the retained packet operation at its named dependent type. -/
noncomputable def PreparedHistoryDecoder.heldIssuance (kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*) :
    decoder.HeldIssuance limit burst privateSize core roster taskBase routed kept :=
  issue kept

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAcquiredRosterIssuance
section
/-! # Issued calls of the selected native source acquisition -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : ∀ (i : Fin d → Bool) (h : Hist) (c : Fin ((R+1)*dim*tally) → Bool),
    (Σ p : Physical.Broadcast axes groups cap, ParsedPreCall G args pin L fixed hw size base fit headerWidth
      (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase)
      (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code h,p,c⟩) ≃
      Σ v : (core h).Route symbols, CoreDirectory.Proposals core roster.charts roster.rows i h v)

local notation3 (prettyPrint := false) "parsedFields" => PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool)
  (fun h : Hist => (core h).Route symbols) (CoreDirectory.Proposals core roster.charts roster.rows)
local notation3 (prettyPrint := false) "barePrefix" => (x : {ext // PositiveExterior G args pin w ext}) ×
  ((u : Fin (R+1)) → (B x u).start.Prefix id)
local notation3 (prettyPrint := false) "nativeAt(" z ")" => (u : Fin (R+1)) →
  PinStart.SparseSource id (fun t => (B ((z).1) t).start) ((z).2 u)

local notation3 (prettyPrint := false) "issue" =>
  decoder.issuerFromRoster limit burst privateSize core roster taskBase routed

local notation3 (prettyPrint := false) "original(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "receipts(" f "," z "," ns ")" => PLift (∀ u : Fin (R+1),
  CoreDirectory.IssuedReceipt core roster.ports roster.site roster.bundles roster.charts roster.rows f u (pub u)
    ((Sigma.snd z u).2.val.2.2) taskBase (roster.team (Sigma.fst (Sigma.snd f))
      (Sigma.fst (Sigma.snd (Sigma.snd f)))) ((ns u).logicalAt))
local notation3 (prettyPrint := false) "acquisition(" k ")" =>
  (f : parsedFields) → (ns : nativeAt(original(f))) × (receipts(f,original(f),ns) × k f (original(f)) ns)

local notation3 (prettyPrint := false) "deployed(" k "," inputs ")" =>
  decoder.issuedNativeFamily routed (fun (f : parsedFields) (z : barePrefix) (ns : nativeAt(z)) =>
    receipts(f,z,ns) × k f z ns) inputs

/-- The call evidence of this fixed acquisition on each physical field. -/
noncomputable def PreparedHistoryDecoder.AcquiredIssuance
    (kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*) (source : acquisition(kept)) : Type _ :=
  type_of% (issue kept source)

/-- The original typed private calls in the measured returned team. -/
noncomputable def PreparedHistoryDecoder.IssuedTable
    (kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*) (source : acquisition(kept)) : Type _ :=
  type_of% (fun calls f => ((issue kept source) calls f).1)

/-- The complete array of original issued cells at a fixed measured native call. -/
noncomputable def PreparedHistoryDecoder.IssuedOnCalls
    (kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*) (source : acquisition(kept))
    (calls : NativeCalls id B limit burst privateSize (deployed(kept,source))) : Type _ :=
  type_of% (fun f => ((issue kept source) calls f).1)

variable {decoder limit burst privateSize core roster taskBase routed}

/-- Install one actual native acquisition in the retained source operation. -/
noncomputable def PreparedHistoryDecoder.HeldIssuance.acquire
    {kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*}
    (held : decoder.HeldIssuance limit burst privateSize core roster taskBase routed kept)
    (source : acquisition(kept)) :
    decoder.AcquiredIssuance limit burst privateSize core roster taskBase routed kept source :=
  held source

/-- Read the issued table on the same retained acquisition and continuation. -/
noncomputable def PreparedHistoryDecoder.AcquiredIssuance.issuedTable
    {kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*} {source : acquisition(kept)}
    (result : decoder.AcquiredIssuance limit burst privateSize core roster taskBase routed kept source) :
    decoder.IssuedTable limit burst privateSize core roster taskBase routed kept source :=
  fun calls f => (result calls f).1

/-- Specialize an issued table at the true continuation using the same sparse acquisition. -/
noncomputable def PreparedHistoryDecoder.IssuedTable.onCalls
    {kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*} {source : acquisition(kept)}
    (table : decoder.IssuedTable limit burst privateSize core roster taskBase routed kept source)
    (calls : NativeCalls id B limit burst privateSize (deployed(kept,source))) :
    decoder.IssuedOnCalls limit burst privateSize core roster taskBase routed kept source calls :=
  table calls

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOwnerTablesOnNativeCalls
section
/-! # The returned owner tables on a measured native call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : ∀ (i : Fin d → Bool) (h : Hist) (c : Fin ((R+1)*dim*tally) → Bool),
    (Σ p : Physical.Broadcast axes groups cap, ParsedPreCall G args pin L fixed hw size base fit headerWidth
      (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase)
      (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code h,p,c⟩) ≃
      Σ v : (core h).Route symbols, CoreDirectory.Proposals core roster.charts roster.rows i h v)

local notation3 (prettyPrint := false) "parsedFields" => PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool)
  (fun h : Hist => (core h).Route symbols) (CoreDirectory.Proposals core roster.charts roster.rows)
local notation3 (prettyPrint := false) "barePrefix" => (x : {ext // PositiveExterior G args pin w ext}) ×
  ((u : Fin (R+1)) → (B x u).start.Prefix id)
local notation3 (prettyPrint := false) "nativeAt(" z ")" => (u : Fin (R+1)) →
  PinStart.SparseSource id (fun t => (B ((z).1) t).start) ((z).2 u)

local notation3 (prettyPrint := false) "routeAt" => (fun h : Hist => (core h).Route symbols)
local notation3 (prettyPrint := false) "reportAt" => CoreDirectory.Proposals core roster.charts roster.rows
local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "has(" f "," z "," inputs ")" =>
  PLift (∀ u : Fin (R+1), CoreDirectory.IssuedReceipt core roster.ports roster.site roster.bundles roster.charts roster.rows
    f u (pub u) (((Sigma.snd z) u).2.val.2.2) taskBase
    (roster.team (Sigma.fst (Sigma.snd f)) (Sigma.fst (Sigma.snd (Sigma.snd f)))) ((inputs u).logicalAt))

local notation3 (prettyPrint := false) "record(" saved ")" => (fun (g : parsedFields) (z : barePrefix) (ss : nativeAt(z)) =>
  has(g,z,ss) × saved g z ss)
local notation3 (prettyPrint := false) "native(" saved "," acquire ")" => decoder.issuedNativeFamily routed (record(saved)) acquire
local notation3 (prettyPrint := false) "next(" calls ")" => (fun z u => @SelectedCalls.next _ _ _ calls z u)
local notation3 (prettyPrint := false) "team(" calls ")" => supportedTeam id B limit burst privateSize (next(calls))
local notation3 (prettyPrint := false) "prep(" calls ")" =>
  (decoder.supported limit burst privateSize (next(calls)) routeAt reportAt routed).val

/-- Read the owner column from the original issued receipt on the very source
and continuation selected by these measured native calls. -/
theorem PreparedHistoryDecoder.ownerTablesOnCalls
    (saved : parsedFields → (z : barePrefix) → nativeAt(z) → Type*)
    (acquire : ∀ f : parsedFields, Σ source : nativeAt(front(f)), has(f,front(f),source) × saved f (front(f)) source)
    (calls : NativeCalls id B limit burst privateSize (native(saved,acquire))) :
    PreparedOwned.OwnerTablesAt (team(calls)) (prep(calls)) (fun h => (core h).cells) roster.team (fun _ _ => taskBase) := by
  intro f u
  have facts := decoder.issuedFamilyFacts routed limit burst privateSize (next(calls)) (record(saved)) acquire f
  exact (facts.1.down u).ownerTable

/-- The selected public base and all its returned owner rows for the same
actual native call, with its input acquisition retained in the call's type. -/
noncomputable def PreparedHistoryDecoder.ownerBaseOnCalls
    (saved : parsedFields → (z : barePrefix) → nativeAt(z) → Type*)
    (acquire : ∀ f : parsedFields, Σ source : nativeAt(front(f)), has(f,front(f),source) × saved f (front(f)) source)
    (calls : NativeCalls id B limit burst privateSize (native(saved,acquire))) :
    {a : parsedFields → Fin (R+1) → ℕ //
      PreparedOwned.OwnerTablesAt (team(calls)) (prep(calls)) (fun h => (core h).cells) roster.team a} :=
  PreparedOwned.certifiedTableBase (team(calls)) (prep(calls)) (fun h => (core h).cells) roster.team taskBase
    (decoder.ownerTablesOnCalls limit burst privateSize core roster taskBase routed saved acquire calls)

local notation3 (prettyPrint := false) "baseOperation" => decoder.ownerBaseOnCalls limit burst privateSize core roster taskBase routed

/-- The operation on this particular reader and route; keeping its dependent call
arguments under this type lets the calendar specialize it before supplying the cells. -/
noncomputable def PreparedHistoryDecoder.OwnerBaseOperation : Type _ := type_of% baseOperation

/-- The complete base and owner certificate on the given source roster. -/
noncomputable def PreparedHistoryDecoder.ownerBaseOperation :
    decoder.OwnerBaseOperation limit burst privateSize core roster taskBase routed := baseOperation

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedRosterIssuance
section
/-! # Issuing at the actual decoder of the selected original roster -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : decoder.RosterRoutes limit burst privateSize core roster taskBase)

local notation3 (prettyPrint := false) "parsedFields" => PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool)
  (fun h : Hist => (core h).Route symbols) (CoreDirectory.Proposals core roster.charts roster.rows)
local notation3 (prettyPrint := false) "barePrefix" => (x : {ext // PositiveExterior G args pin w ext}) ×
  ((u : Fin (R+1)) → (B x u).start.Prefix id)
local notation3 (prettyPrint := false) "nativeAt(" z ")" => (u : Fin (R+1)) →
  PinStart.SparseSource id (fun t => (B ((z).1) t).start) ((z).2 u)

/-- With the original route already checked at the reader's exact source,
retain the candidate's native issuing operation. -/
noncomputable def PreparedHistoryDecoder.candidateAtRoutes :
    decoder.CandidateIssuance limit burst privateSize core roster taskBase routed :=
  decoder.candidateIssuance limit burst privateSize core roster taskBase routed

/-- The retained operation uses the same source chart as its routed return. -/
noncomputable def PreparedHistoryDecoder.heldAtRoutes
    (kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*) :
    decoder.HeldIssuance limit burst privateSize core roster taskBase routed kept :=
  decoder.heldIssuance limit burst privateSize core roster taskBase routed kept

variable {Keys Slots : Hist → Type} {cells : Hist → ℕ}
    (directory : (h : Hist) → CellPacketGeometry.SiteWords.Directory (Keys h) (Slots h) (cells h+1))

local notation3 (prettyPrint := false) "originalPlacement" =>
  PinStart.savedPlacements (fun f : parsedFields => directory f.2.1) id (fun x u => (B x u).start)

/-- For the returned original roster, the saved part is the very placement
and sparse-field array at each selected history's true source directory. -/
noncomputable def PreparedHistoryDecoder.originalHeldAtRoutes :
    decoder.HeldIssuance limit burst privateSize core roster taskBase routed originalPlacement :=
  decoder.heldAtRoutes limit burst privateSize core roster taskBase routed originalPlacement

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end
