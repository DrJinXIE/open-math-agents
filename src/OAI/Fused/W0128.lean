-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0080
import OAI.Fused.W0085
import OAI.Fused.W0116
import OAI.Fused.W0093
import OAI.Fused.W0117
import OAI.Fused.B0358
import OAI.Fused.W0077
import OAI.Fused.W0016
import OAI.Fused.W0066
import OAI.Fused.B0268x0

-- SOURCE OAI.Computability.BorderVNP.DiagonalJointPhysicalPost
section
/-! # The all-team clock from a physical receipt on each returning owned finish -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube BorderVNP.Cube.Tally ScheduleClock
open TeamContraction TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields TeamContraction.ProcessorSlots
open DiagonalTallyCellReports SignedTaskArena

variable {R n w dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (U : Fin (R+1) → PinStart SparseExterior.driver n w)
local notation3 (prettyPrint := false) "mac(" u ")" => install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "pin(" a "," u ")" => (U u).pins (a u).1

variable (used : Fin (R+1) → ℕ) (l : Fin (R+1) → SignedTaskArena.Layout) (A : Fin (R+1) → StartupArena)
    (batch X P L fixed K F H d subt read : ℕ)
local notation3 (prettyPrint := false) "cost" => uniformWindows batch (R+1) X P L K fixed F H

/-- Combine each real local finish, including those obtained from inconsistent
shared subtotals, into the uniform window. On the lead team the claimed bits
are passed to the staged reader. On all other teams the original team number
is retained and the reader's ordinary guard returns immediately. -/
theorem JointClock.ofPhysicalPost
    (before : ∀ (a : JointPrefix id U) u, let v := visits id U (a u)
      used u+traceCost pin(a,u).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤ (cost).core+(cost).before)
    (arguments : ∀ (a : JointPrefix id U) u, let input := afterRoute id U (a u)
      traceCost input.val.1+privateDirectoryTicks (U u).pub input.val.2.2 ≤ (cost).argumentsCalls)
    (post : ∀ (a : JointPrefix id U) u, let p := (a u).2
      ∀ q : Returns callOwnedCells (U u).pub mac(u) p.val.2.1 p.val.2.2,
      ∀ z : Returns (finishExpansion signedOccurrences) (U u).pub mac(u) q.val.2.1 q.val.2.2,
        Nonempty (PhysicalPost (d:=d) (width:=subt) u (l u) P L F H (U u).pub mac(u) q.val.2.1 q.val.2.2 z))
    (frame : ∀ u, ((U u).pub 0).val=(A u).frame)
    (placement : ∀ u,(A u).next ≤ (l u).cube.header.header)
    (number : ∀ (a : JointPrefix id U) u, let p := (a u).2
      ∀ q : Returns callOwnedCells (U u).pub mac(u) p.val.2.1 p.val.2.2, (q.val.2.2 ((U u).pub 0).val).val=u.val)
    (rectangle : 512*((R+1)+1)*(d+1)*(w+1)+(7+read) ≤ batch)
    (lead : ∀ (a : JointPrefix id U), let p := (a (0 : Fin (R+1))).2
      ∀ q : Returns callOwnedCells (U 0).pub mac(0) p.val.2.1 p.val.2.2,
      ∀ z : Returns (finishExpansion signedOccurrences) (U 0).pub mac(0) q.val.2.1 q.val.2.2,
      PhysicalPost (d:=d) (width:=subt) (0 : Fin (R+1)) (l 0) P L F H (U 0).pub mac(0) q.val.2.1 q.val.2.2 z →
      ∀ v : Returns leadEntry (U 0).pub mac(0) z.val.2.1 z.val.2.2, traceCost v.val.1 ≤ 7+read) :
    JointClock id U used cost := by
  refine ⟨before,arguments,?_,?_⟩
  · intro a u p q z
    obtain ⟨b⟩ := post a u q z
    exact uniform_finish_of_packet b.measured b.occupied b.slots b.localUnits (by omega)
  · intro a u p q z v
    obtain ⟨b⟩ := post a u q z
    change traceCost v.val.1 ≤ batch
    by_cases same : u=0
    · subst u
      exact (lead a q z b v).trans (by omega)
    · have off : u.val≠0 := fun h => same (Fin.ext (by simpa only [Fin.val_zero] using h))
      exact (b.receipt.nonleadTicks (l u) (A u) b.location b.retained (frame u) (placement u) (number a u q)
        off z v).trans (by omega)

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedJointCharge
section
/-! # Full native clock on the original returned source tuples -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator TeamContraction.ProcessorSlots
open RoutingISA.SignedTaskArena ScheduleClock

/-- The measured front and constructor on one genuine native prefix, together
with the preserved reader and actual physical receipts for every returning call
and its suffix. All registers, traces and memories come from the same visit. -/
def ChargedVisit {R n w a b h K s : ℕ} (id : Cube.TableEntry a b h K s → ℕ)
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) (used : Fin (R+1) → ℕ)
    (cost : PhaseCharges) (task : SignedTaskArena.Layout) (A : StartupArena)
    (entryWords indexBits dim subt P L F H : ℕ) (run : JointPrefix id U) (u : Fin (R+1)) : Prop :=
  let p := run u
  let v := visits id U p
  let input := afterRoute id U p
  let mac := install SparseExterior.driver n (U u).routines
  used u+traceCost ((U u).pins p.1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤
      cost.core+cost.before ∧
  traceCost input.val.1+privateDirectoryTicks (U u).pub input.val.2.2≤cost.argumentsCalls ∧
  ReaderKept A entryWords indexBits (U u).memory ((U u).pins p.1).val.2.2 p.2.val.2.2 ∧
  ∀ call : Returns callOwnedCells (U u).pub mac p.2.val.2.1 p.2.val.2.2,
    ∀ z : Returns (finishExpansion signedOccurrences) (U u).pub mac call.val.2.1 call.val.2.2,
      Nonempty (PhysicalPost (teams:=R+1) (d:=dim) (width:=subt) u task P L F H
        (U u).pub mac call.val.2.1 call.val.2.2 z)

end RoutingISA.Evaluator.PinStart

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

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val



open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

variable (task : SignedTaskArena.Layout) (A : StartupArena) (cost : PhaseCharges)
    (entryWords indexBits tallyDim subt P L₀ F H : ℕ)
local notation3 (prettyPrint := false) "measuredAt(" z ")" =>
  ∀ u : Fin (R+1), PinStart.ChargedVisit id (U (z).1) (fun u => (B (z).1 u).used) cost task A entryWords
    indexBits tallyDim subt P L₀ F H (z).2 u

set_option maxHeartbeats 1100000 in
include decoder in
/-- The issued source suffices for every supported native tuple: invert the
public routing and reporting returns, keeping the reached memory of every
team, then assemble the calibrated clock on the original tuple. No terminal
consistency is required of the issued reports. -/
theorem PreparedHistoryDecoder.clockFromIssued
    (source : ∀ f : Issued, measuredAt(routedBareTuple routed f))
    (x : {e // PositiveExterior G args pin w e ∧ active e}) :
    let nodes := B ⟨x.val,x.property.1⟩
    let starts := fun i => (nodes i).start
    let used := fun i => (nodes i).used
    ((∀ (tuple : PinStart.JointPrefix id starts) u, let v := PinStart.visits id starts (tuple u)
        used u+traceCost ((starts u).pins (tuple u).1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤
          cost.core+cost.before) →
      (∀ (tuple : PinStart.JointPrefix id starts) u, let arg := PinStart.afterRoute id starts (tuple u)
        traceCost arg.val.1+privateDirectoryTicks (pub u) arg.val.2.2 ≤ cost.argumentsCalls) →
      (∀ (tuple : PinStart.JointPrefix id starts) u, let path := tuple u
        let lib := install SparseExterior.driver n (starts u).routines
        ReaderKept A entryWords indexBits (nodes u).memory ((nodes u).pins path.1).val.2.2 path.2.val.2.2 ∧
        ∀ call : Returns callOwnedCells (pub u) lib path.2.val.2.1 path.2.val.2.2,
          ∀ z : Returns (finishExpansion signedOccurrences) (pub u) lib call.val.2.1 call.val.2.2,
            Nonempty (PinStart.PhysicalPost (teams:=R+1) (d:=tallyDim) (width:=subt) u task P L₀ F H (pub u) lib
              call.val.2.1 call.val.2.2 z)) →
      PinStart.JointClock id starts used cost) →
    PinStart.JointClock id starts used cost := by
  intro nodes starts used close
  let original := decoder.issuedNative routed (fun z : Bare => measuredAt(z)) source
  have observations (tuple : PinStart.JointPrefix id starts) :=
    original ⟨⟨x.val,x.property.1⟩,tuple⟩
  exact close (fun tuple u => (observations tuple u).1) (fun tuple u => (observations tuple u).2.1)
    (fun tuple u => (observations tuple u).2.2)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalChargedPostProjection
section
/-! # The argument and post-call part of a charged native visit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator TeamContraction.ProcessorSlots
open RoutingISA.SignedTaskArena ScheduleClock

/-- The argument, input reader, and post executions of one original prefix,
with the same continuation register bank in each returned call. -/
def ChargedPost {R n w a b h K s : ℕ} (id : Cube.TableEntry a b h K s → ℕ)
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) (budget : ℕ)
    (task : SignedTaskArena.Layout) (A : StartupArena)
    (entryWords indexBits dim subt P L F H : ℕ) (run : JointPrefix id U) (u : Fin (R+1)) : Prop :=
  let p := run u
  let input := afterRoute id U p
  let mac := install SparseExterior.driver n (U u).routines
  traceCost input.val.1+privateDirectoryTicks (U u).pub input.val.2.2≤budget ∧
  ReaderKept A entryWords indexBits (U u).memory ((U u).pins p.1).val.2.2 p.2.val.2.2 ∧
  ∀ call : Returns callOwnedCells (U u).pub mac p.2.val.2.1 p.2.val.2.2,
    ∀ z : Returns (finishExpansion signedOccurrences) (U u).pub mac call.val.2.1 call.val.2.2,
      Nonempty (PhysicalPost (teams:=R+1) (d:=dim) (width:=subt) u task P L F H
        (U u).pub mac call.val.2.1 call.val.2.2 z)


/-- Join the genuine front cost to the argument and post on this same return. -/
theorem ChargedPost.withFront {R n w a b h K s : ℕ} {id : Cube.TableEntry a b h K s → ℕ}
    {U : Fin (R+1) → PinStart SparseExterior.driver n w} {used : Fin (R+1) → ℕ}
    {cost : PhaseCharges} {task : SignedTaskArena.Layout} {A : StartupArena}
    {entryWords indexBits dim subt P L F H : ℕ} {run : JointPrefix id U} {u : Fin (R+1)}
    (post : ChargedPost id U cost.argumentsCalls task A entryWords indexBits dim subt P L F H run u)
    (front : used u+traceCost ((U u).pins (run u).1).val.1+
      traceCost (visits id U (run u)).profile.val.1+traceCost (visits id U (run u)).routing.val.1 ≤ cost.core+cost.before) :
    ChargedVisit id U used cost task A entryWords indexBits dim subt P L F H run u :=
  ⟨front,post⟩

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootChargeDomains
section
/-! # Clocks and charged visits of one physical boot family -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine BorderVNP.Cube

variable {R r time width link inner n w : ℕ} {Edge : Type}
    {G : Wiring R r time width link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin width → Bool}
    (B : (x : {e // PositiveExterior G args pin w e}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    {cn cb ch cK cs : ℕ} (id : TableEntry cn cb ch cK cs → ℕ)
    (cost : ScheduleClock.PhaseCharges)

/-- Every exterior with an attained tuple of positive prefixes obeys the
phase clock on this same family of booted original processors. -/
def SupportedBootClock : Prop :=
  ∀ x : {e // PositiveExterior G args pin w e ∧
      PinStart.preCallSupport (fun y u => (B y u).start) id e},
    let nodes := B ⟨x.val,x.property.1⟩
    PinStart.JointClock id (fun u => (nodes u).start) (fun u => (nodes u).used) cost

/-- The reader, argument and returning-call receipts at every team of each
actually attained prefix tuple. -/
def AllBootChargedVisits (task : SignedTaskArena.Layout) (A : StartupArena)
    (entryWords indexBits dim tallyWidth publicTicks localTicks finishTicks readerTicks : ℕ) : Prop :=
  ∀ (x : {e // PositiveExterior G args pin w e})
      (a : PinStart.JointPrefix id (fun v => (B x v).start)) (u : Fin (R+1)),
    PinStart.ChargedVisit id (fun v => (B x v).start) (fun v => (B x v).used)
      cost task A entryWords indexBits dim tallyWidth publicTicks localTicks finishTicks readerTicks a u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRecoveredBootVisitCharges
section
/-! # Measured native visits recovered on the original boot family -/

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

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val



open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

variable (task : SignedTaskArena.Layout) (A : StartupArena) (cost : PhaseCharges)
    (entryWords indexBits tallyDim subt P L₀ F H : ℕ)
local notation3 (prettyPrint := false) "measuredAt(" z ")" =>
  ∀ u : Fin (R+1), PinStart.ChargedVisit id (U (z).1) (fun u => (B (z).1 u).used) cost task A entryWords
    indexBits tallyDim subt P L₀ F H (z).2 u

set_option cleanup.letToHave false in
set_option maxHeartbeats 1400000 in
include decoder in
/-- Inverting the actual finite preparation bijection transports every local
charge to the original bare prefix, preserving every team's reached memory. -/
theorem PreparedHistoryDecoder.chargedVisitsFromIssued
    (source : ∀ f : Issued, measuredAt(routedBareTuple routed f)) :
    AllBootChargedVisits B id cost task A entryWords indexBits tallyDim subt P L₀ F H := by
  intro x a u
  exact decoder.issuedNative routed (fun z : Bare => measuredAt(z)) source ⟨x,a⟩ u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedPostCharges
section
/-! # Joining the front and post-call charges on issued returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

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

variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  {routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v}

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
variable {task : SignedTaskArena.Layout} {A : StartupArena} {cost : PhaseCharges}
    {entryWords indexBits tallyDim subt P L₀ F H : ℕ}

attribute [local irreducible] PinStart.ChargedPost PinStart.ChargedVisit routedBareTuple

local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report

/-- The issued field fixes the exterior and the full team tuple for both clock bounds. -/
theorem routedBareTuple.chargedVisitsOfPost
    (early : ∀ f : Issued, let z := routedBareTuple routed f
      let U := fun v => (B z.1 v).start
      ∀ u, let v := PinStart.visits id U (z.2 u)
        (B z.1 u).used+traceCost ((U u).pins (z.2 u).1).val.1+
          traceCost v.profile.val.1+traceCost v.routing.val.1 ≤ cost.core+cost.before)
    (post : ∀ f : Issued, let z := routedBareTuple routed f
      let U := fun v => (B z.1 v).start
      ∀ u, PinStart.ChargedPost id U cost.argumentsCalls task A entryWords indexBits tallyDim subt P L₀ F H z.2 u) :
    ∀ f : Issued, let z := routedBareTuple routed f
      ∀ u, PinStart.ChargedVisit id (fun v => (B z.1 v).start) (fun v => (B z.1 v).used)
        cost task A entryWords indexBits tallyDim subt P L₀ F H z.2 u := by
  intro f z u
  exact (post f u).withFront (early f u)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedChargeDomains
section
/-! # The three measured families on the same issued route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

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

variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  {routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v}

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
variable {task : SignedTaskArena.Layout} {A : StartupArena} {cost : PhaseCharges}
    {entryWords indexBits tallyDim subt P L₀ F H : ℕ}

attribute [local irreducible] PinStart.ChargedPost PinStart.ChargedVisit routedBareTuple

local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report

set_option cleanup.letToHave false

variable (B id cost routed)

/-- The real public boot, pin, profile and routing traces at every field
and team of one issued family. -/
def AllIssuedFront : Prop :=
  ∀ f : Issued, let z := routedBareTuple routed f
    let U := fun v => (B z.1 v).start
    ∀ u, let v := PinStart.visits id U (z.2 u)
      (B z.1 u).used + traceCost ((U u).pins (z.2 u).1).val.1 +
        traceCost v.profile.val.1 + traceCost v.routing.val.1 ≤ cost.core + cost.before

variable (task A entryWords indexBits tallyDim subt P L₀ F H)

/-- The per-team private and terminal receipts on the same full original
tuple recovered from its issued field. -/
def AllIssuedPost : Prop :=
  ∀ f : Issued, let z := routedBareTuple routed f
    let U := fun v => (B z.1 v).start
    ∀ u, PinStart.ChargedPost id U cost.argumentsCalls task A
      entryWords indexBits tallyDim subt P L₀ F H z.2 u

/-- Every issued field carries the combined physical charge at each team
of its recovered start and original register bank. -/
def AllIssuedChargedVisits : Prop :=
  ∀ f : Issued, let z := routedBareTuple routed f
    ∀ u, PinStart.ChargedVisit id (fun v => (B z.1 v).start) (fun v => (B z.1 v).used)
      cost task A entryWords indexBits tallyDim subt P L₀ F H z.2 u

variable {B id cost routed task A entryWords indexBits tallyDim subt P L₀ F H}

set_option maxHeartbeats 1400000 in
/-- Join the two charged families at the original routed fields, preserving
the entire phase clock and physical boot and reader inputs. -/
theorem AllIssuedPost.withFront
    (post : AllIssuedPost (B:=B) (id:=id) (routed:=routed) (cost:=cost) (task:=task) (A:=A)
      (entryWords:=entryWords) (indexBits:=indexBits) (tallyDim:=tallyDim) (subt:=subt)
      (P:=P) (L₀:=L₀) (F:=F) (H:=H))
    (front : AllIssuedFront (B:=B) (id:=id) (routed:=routed) (cost:=cost)) :
    AllIssuedChargedVisits (B:=B) (id:=id) (routed:=routed) (cost:=cost) (task:=task) (A:=A)
      (entryWords:=entryWords) (indexBits:=indexBits) (tallyDim:=tallyDim) (subt:=subt)
      (P:=P) (L₀:=L₀) (F:=F) (H:=H) := by
  unfold AllIssuedFront at front
  unfold AllIssuedPost at post
  unfold AllIssuedChargedVisits
  exact routedBareTuple.chargedVisitsOfPost (B:=B) (id:=id) (cost:=cost) (routed:=routed) front post

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedSupportedReader
section
/-! # Reader operands on every supported return from a measured source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube Diagonal

section Sources

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id

variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)

variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
include decoder in
/-- The reader words observed on each reconstructed bare source survive on
every supported prefix of the same boot and continuation. -/
theorem PreparedHistoryDecoder.supportedReaderKept
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (A : StartupArena) (entryWords indexBits : ℕ) (u : Fin (R+1))
    (observed : ∀ f : Issued, let z := routedBareTuple routed f
      let b := B z.1 u
      ReaderKept A entryWords indexBits b.memory (b.pins (z.2 u).1).val.2.2 (z.2 u).2.val.2.2)
    (z : JointBeforeCells (supportedTeam id B limit burst room next)) :
    let b := B ⟨z.1.val,z.1.property.1⟩ u
    ReaderKept A entryWords indexBits b.memory (b.pins (z.2 u).1).val.2.2 (z.2 u).2.val.2.2 := by
  let predicate := fun y : Bare => let b := B y.1 u
    ReaderKept A entryWords indexBits b.memory (b.pins (y.2 u).1).val.2.2 (y.2 u).2.val.2.2
  exact decoder.issuedNative routed predicate observed ⟨⟨z.1.val,z.1.property.1⟩,z.2⟩

end Sources

section Charged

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

local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id

variable (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
include decoder in
/-- The measured post of the clock protects the same reader on a supported
return. The decoder fixes the heterogeneous bare prefix types before its
routed source and the later continuation are instantiated. -/
theorem PreparedHistoryDecoder.supportedKeptOfChargedPost
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id SparseExterior.driver n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (task : SignedTaskArena.Layout) (A : StartupArena) (entryWords indexBits : ℕ) (u : Fin (R+1))
    {budget tallyDim subt publicCost localCost finishCost readCost : ℕ}
    (post : ∀ f : Issued, let z := routedBareTuple routed f
      PinStart.ChargedPost id (fun v => (B z.1 v).start) budget task A entryWords indexBits
        tallyDim subt publicCost localCost finishCost readCost z.2 u)
    (z : JointBeforeCells (supportedTeam id B limit burst room next)) :
    let b := B ⟨z.1.val,z.1.property.1⟩ u
    ReaderKept A entryWords indexBits b.memory (b.pins (z.2 u).1).val.2.2 (z.2 u).2.val.2.2 :=
  decoder.supportedReaderKept routed limit burst room next A entryWords indexBits u (fun f => (post f).2.1) z

end Charged

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRecoveredIssuedPost
section
/-! # The original boot charges from front and post on the registered route -/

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

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val



open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

variable (task : SignedTaskArena.Layout) (A : StartupArena) (cost : PhaseCharges)
    (entryWords indexBits tallyDim subt P L₀ F H : ℕ)
set_option cleanup.letToHave false in
set_option maxHeartbeats 1500000 in
include decoder in
/-- The original route inverse recovers all charges on every bare tuple
directly from the front and post families on that same issued field. -/
theorem PreparedHistoryDecoder.bareChargesOfPost
    (post : AllIssuedPost id B routed task A cost entryWords indexBits tallyDim subt P L₀ F H)
    (front : AllIssuedFront id B routed cost) :
    AllBootChargedVisits B id cost task A entryWords indexBits tallyDim subt P L₀ F H := by
  have combined := post.withFront front
  unfold AllIssuedChargedVisits at combined
  exact decoder.chargedVisitsFromIssued routed task A cost entryWords indexBits tallyDim subt P L₀ F H combined

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalProfilePostBootCharge
section
/-! # The original boot clock from the observed profile and nominal post -/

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

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val



open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

variable (task : SignedTaskArena.Layout) (A : StartupArena) (cost : PhaseCharges)
    (entryWords indexBits tallyDim subt P L₀ F H : ℕ)
local notation3 (prettyPrint := false) "frontCost(" x "," a "," u ")" =>
  let team := B x
  let v := PinStart.visits id (fun i => (team i).start) (a u)
  (team u).used+traceCost ((team u).pins (a u).1).val.1+
    traceCost v.profile.val.1+traceCost v.routing.val.1

set_option cleanup.letToHave false in
set_option maxHeartbeats 1700000 in
include decoder in
/-- On each original issued field, pay the front with its own observed
header and decoded history; transport that charge and the post back to the
same original bare tuple. -/
theorem PreparedHistoryDecoder.bareChargesFromMeasuredProfile
    (post : AllIssuedPost id B routed task A cost entryWords indexBits tallyDim subt P L₀ F H)
    (profile : ∀ (h : Hist) (p : Fields) (x : {e // PositiveExterior G args pin w e}),
      (∀ c, JointHeader.observed L x.val c = p.bits) → code h = p.profile →
      ∀ (a : PinStart.JointPrefix id (fun i => (B x i).start)) (u : Fin (R+1)),
        frontCost(x,a,u) ≤ cost.core + cost.before) :
    AllBootChargedVisits B id cost task A entryWords indexBits tallyDim subt P L₀ F H := by
  apply decoder.bareChargesOfPost routed task A cost entryWords indexBits tallyDim subt P L₀ F H post
  unfold AllIssuedFront
  intro f z starts u
  exact routedBareTuple.prefixEarly (B:=B) (cost:=cost) routed profile f u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootedLeadPacket
section
/-! # Lead reader input at the actual joint-header boot and supported positive prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins ProcessorSlots

/-- Selecting the positive branch updates register ten. Every saved
register read by the broadcast frame and the full boot memory agree. -/
theorem BootHeaderState.branchRegister {w d : ℕ} {l : Pins.Layout} {F : ProcessorFields l} {f : BroadcastFrame}
    {A : AdviceLayout} {ref : ReferencePacket w d} {pub : Arg → Word w} {hdr : List Bool} {s : Bank w} {m : Memory w}
    (h : BootHeaderState F f A ref pub hdr s m) (flag : Word w) :
    BootHeaderState F f A ref pub hdr (Function.update s 10 flag) m := by
  refine ⟨h.input,h.frame,h.core,h.extension,h.entry,h.reference,h.header,?_⟩
  simpa [BroadcastFrame.Stable,readings,Function.update] using h.registers

end TeamContraction.JointHeader

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {e : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField e aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult w psize pc routines a link n ec : ℕ} (reader : ChosenReader chart (R+1) r mult w w psize)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n ec)
    (L : Routing.WireLayout (R+1) r link)
    (sa : Fin (R+1) → SignedTaskArena.Layout) (cable plan : Fin (R+1) → ℕ)
    (extension : Fin (R+1) → Fin 81 → Word w)
    (dir : Packing.Directory.Layout) (bootStripe geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin dir.entries → Fin dir.description → Bool)
local notation "bits" => (pairedTableParameters (k+1) s+2)*psize
local notation "Q" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) psize w (e.Entry ⊕ ι))
local notation3 (prettyPrint := false) "N" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))

/-- Install the ordinary and packed operands first, then read the packet at
the actual positive program's memory. The selected row is the spelling of
this native prefix's own pin guesses. -/
noncomputable def ChosenReader.leadPacketOfBootedSource {x b h j z : ℕ}
    (id : TableEntry x b h j z → ℕ) (gen : Fragment IO) (col : Fin bits → Bool)
    (ext : Exterior R r link → Bool) (header : List Bool) (positiveHeader : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst) :
    let A := reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
    let starts := fun u : Fin (R+1) => (sa u).entry w Q N reader.gates
    let values := fun u : Fin (R+1) => (sa u).valuation w
    let totals := fun u : Fin (R+1) => (sa u).tallyBits
    let place := fun u : Fin (R+1) => ReaderPlacement.inArena A (values u) (starts u) (totals u) (extension u)
    let ordinary := withOrdinary S sa A cable plan (fun _ => Q) (fun _ => N) (fun _ => reader.gates)
    let site := reader.startupSitesWith physical P ordinary place fit dir bootStripe geom bootBits geomBits strings L.header
    let W := wiringWith physical P site bits link n ec fit
    let pack := fun u : Fin (R+1) => reader.packetAt (place u)
    let off := adviceOffsetWith physical r 32 64 w n
    let args := fun u : Fin (R+1) => A.unitAddresses off (pack u)
    let star := (args 0).starbase
    let f := W.transferFrame 0 L.header A.broadcastBase
    ∀ B : BootedPinStart gen W site.publicWords site.registers args col ext 0,
      ∀ next : PositiveContinuation id gen n (site.publicWords 0) B.start.routines B.start.bank B.memory B.pins B.used limit,
      let T := next.team burst cap B.frameFit
      ∀ p : T.Prefix,
      BootHeaderState (W.processorFields 0 col ext A.ibase A.hbase star) f (args 0).advice (pack 0)
        (site.publicWords 0) header B.out B.memory →
      A.next < 2^w → (sa 0).endAddress w Q N reader.gates < 2^w →
      ReaderKept A (6+3*reader.gates+Q) bits B.memory (B.pins p.1).val.2.2 p.2.val.2.2 →
      reader.LeadPacketAt (sa 0) A W T p p.1 col := by
  intro A starts values totals place ordinary site W pack off args star f B next T p stored ceiling endRoom kept
  have bounds := reader.chosen_packet_pin_bounds physical P site fit values starts totals extension L 0 positiveHeader copies ceiling
  have boot := stored.branchRegister (B.memory (W.transferFrame 0 (args 0).header (args 0).dst).dst)
  have inputs := SignedTaskArena.joint_ordinary S sa A cable plan (fun _ => Q) (fun _ => N) (fun _ => reader.gates)
    (reader.siteOperandsWith physical P ordinary place fit L.header) dir (freeStartWith physical r 32 64 w n)
    pack bootStripe geom bootBits geomBits strings 0
  exact ⟨extension 0,star,ext,f,off,A.copied,header,boot,(B.outputs p.1).1,inputs.2.2.2.2.2,
    bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2.1,bounds.2.2.2.2.1,bounds.2.2.2.2.2.1,
    bounds.2.2.2.2.2.2,endRoom,kept⟩


/-- Transport the real lead packet across the decoded pin spelling of a
reconstructed physical prefix. Only the lead team chooses these bits, so
applying the joint pin wiring to its inverse yields exactly the requested row. -/
def ChosenReader.LeadPacketAt.decodedRow {x b h j z sites t wires length : ℕ} {Edge : Type}
    {id : TableEntry x b h j z → ℕ} {gen : Fragment IO} {team : PositiveTeam id gen n w} {phase : team.Prefix}
    {l : SignedTaskArena.Layout} {A : StartupArena} {W : Wiring R sites t bits link wires length Edge}
    {row src col : Fin bits → Bool} (data : reader.LeadPacketAt l A W team phase row col)
    (ib hb sb : Fin (R+1) → ℕ)
    (digits : List.ofFn row=List.ofFn ((W.jointGuess ib hb sb).symm src 0)) :
    reader.LeadPacketAt l A W team phase src col := by
  have lead : (W.jointGuess ib hb sb).symm src 0=src := (W.jointGuess ib hb sb).apply_symm_apply src
  exact (List.ofFn_injective digits |>.trans lead) ▸ data

end Diagonal

end BorderVNP
end Computability
end OAI
end
