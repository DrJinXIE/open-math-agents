-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0093
import OAI.Fused.W0080
import OAI.Fused.W0105
import OAI.Fused.W0106
import OAI.Fused.W0101
import OAI.Fused.W0094
import OAI.Fused.W0016
import OAI.Fused.W0068
import OAI.Fused.W0067a
import OAI.Fused.W0045
import OAI.Fused.W0085

-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedNativeSources
section
/-! # Restoring the native source and its certified report and geometry together -/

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



local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "Inputs(" z ")" =>
  ∀ u, PinStart.SparseSource id (fun j => (B (Sigma.fst z) j).start) (Sigma.snd z u)

set_option maxHeartbeats 900000 in
/-- Retain the exact data chosen at the routed report and the evidence about
its marker rows, signed private width and published report. This operation is
defined on every original bare visit, including arbitrarily chosen reports. -/
noncomputable def PreparedHistoryDecoder.issuedSources
    (Data : (z : Bare) → (Inputs(z)) → Type*)
    (make : ∀ f : Issued, Σ source : Inputs(front(f)), Data (front(f)) source)
    (z : Bare) : Σ source : Inputs(z), Data z source :=
  decoder.issuedNative routed (fun a => Σ source : Inputs(a), Data a source) make z

/-- At a source tuple, all the original sparse inputs and the proofs about
the actual geometric arrays are recovered at once. -/
theorem PreparedHistoryDecoder.issuedSources_routed
    (Data : (z : Bare) → (Inputs(z)) → Type*)
    (make : ∀ f : Issued, Σ source : Inputs(front(f)), Data (front(f)) source)
    (f : Issued) : decoder.issuedSources routed Data make (front(f)) = make f :=
  decoder.issuedNative_routed routed (fun a => Σ source : Inputs(a), Data a source) make f

set_option maxHeartbeats 900000 in
/-- On the positive jointly supported part, the same family of inputs is
available before choosing a private continuation. The retained certificate
is indexed by these precise inputs and their reached team memories. -/
noncomputable def PreparedHistoryDecoder.supportedIssuedSources
    (Data : (z : Bare) → (Inputs(z)) → Type*)
    (make : ∀ f : Issued, Σ source : Inputs(front(f)), Data (front(f)) source)
    (x : {ext // PositiveExterior G args pin w ext ∧ active ext})
    (p : PinStart.JointPrefix id (fun u => (B ⟨x.val,x.property.1⟩ u).start)) :
    let z : Bare := ⟨⟨x.val,x.property.1⟩,p⟩
    Σ source : Inputs(z), Data z source :=
  decoder.issuedSources routed Data make ⟨⟨x.val,x.property.1⟩,p⟩

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedIssuedFacts
section
/-! # The issued-source observations on the positive continuation's actual prefix -/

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



local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "Inputs(" z ")" =>
  ∀ u, PinStart.SparseSource id (fun j => (B (Sigma.fst z) j).start) (Sigma.snd z u)


variable (limit burst : ℕ) (privateSize : TeamScales.width n (1/2)≤burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun x u => (B x u).start) id ext})
      (u : Fin (R+1)), let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id SparseExterior.driver n (pub u)
        (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)

/-- On the actual all-team pre-call tuple for any proposed report, the decoded
source index is that very proposal, after dropping the derived support proof. -/
theorem PreparedHistoryDecoder.issued_on_positive_prefix (f : Issued) :
    let s := (decoder.supported limit burst privateSize next Route Report routed).val.symm f
    let z : Bare := ⟨⟨s.1.val,s.1.property.1⟩,s.2⟩
    decoder.issuedEquiv routed z=f := by
  intro s z
  have pre := decoder.supported_bare_symm SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw
    size base fit B routed limit burst privateSize next f
  have original : z=(decode).symm f := pre
  change (decode) z=f
  rw [original,Equiv.apply_symm_apply]

/-- Keep a source-indexed certificate while reindexing authentic sparse tables
from the original routed prefix. The recovered evidence belongs to exactly the
same report and native source at which the private continuation will read. -/
noncomputable def PreparedHistoryDecoder.supportedIssuedFacts
    (Fact : Issued → (z : Bare) → Inputs(z) → Type*)
    (actual : ∀ f : Issued, Σ native : Inputs(front(f)), Fact f (front(f)) native)
    (f : Issued) :
    let data := fun (z : Bare) (s : Inputs(z)) => Fact (decoder.issuedEquiv routed z) z s
    let make : ∀ g : Issued, Σ n : Inputs(front(g)), data (front(g)) n := fun g =>
      ⟨(actual g).1,(congrArg (fun h => Fact h (front(g)) (actual g).1)
        ((decoder.issuedEquiv routed).apply_symm_apply g).symm).mp (actual g).2⟩
    let orig := (decoder.supported limit burst privateSize next Route Report routed).val.symm f
    let z : Bare := ⟨⟨orig.1.val,orig.1.property.1⟩,orig.2⟩
    let sampled := decoder.supportedIssuedSources routed data make orig.1 orig.2
    Fact f z sampled.1 := by
  intro data make orig z sampled
  exact (congrArg (fun g => Fact g z sampled.1)
    (decoder.issued_on_positive_prefix routed limit burst privateSize next f)).mp sampled.2

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedFactFamily
section
/-! # The native source family retained together with its issued facts -/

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



local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "Inputs(" z ")" =>
  ∀ u, PinStart.SparseSource id (fun j => (B (Sigma.fst z) j).start) (Sigma.snd z u)



set_option maxHeartbeats 1200000 in
/-- Select the booted native source from the same original packet that retains
the owner and placement evidence. This family is available before continuing. -/
noncomputable def PreparedHistoryDecoder.issuedNativeFamily
    (record : Issued → (z : Bare) → Inputs(z) → Type*)
    (packet : ∀ f : Issued, Σ native : Inputs(front(f)), record f (front(f)) native) : NativeSources id B :=
  let data := fun (z : Bare) (ss : Inputs(z)) => record (decoder.issuedEquiv routed z) z ss
  let make : ∀ f : Issued, Σ ns : Inputs(front(f)), data (front(f)) ns := fun f =>
    ⟨(packet f).1,(congrArg (fun g => record g (front(f)) (packet f).1)
      ((decoder.issuedEquiv routed).apply_symm_apply f).symm).mp (packet f).2⟩
  fun x p => (decoder.supportedIssuedSources routed data make x p).1

variable (limit burst : ℕ) (privateSize : TeamScales.width n (1/2)≤burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun x u => (B x u).start) id ext})
      (u : Fin (R+1)), let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id SparseExterior.driver n (pub u)
        (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)

set_option maxHeartbeats 1400000 in
/-- Recover the simultaneous stored data on the very same native family at
every selected supported positive prefix. -/
noncomputable def PreparedHistoryDecoder.issuedFamilyFacts
    (record : Issued → (z : Bare) → Inputs(z) → Type*)
    (packet : ∀ f : Issued, Σ native : Inputs(front(f)), record f (front(f)) native) (f : Issued) :
    let a := (decoder.supported limit burst privateSize next Route Report routed).val.symm f
    let z : Bare := ⟨⟨a.1.val,a.1.property.1⟩,a.2⟩
    record f z (decoder.issuedNativeFamily routed record packet a.1 a.2) :=
  decoder.supportedIssuedFacts routed limit burst privateSize next record packet f

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedLeadDigits
section
/-! # Lead pin digits on the fixed source decoder -/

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

local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
variable (limit burst : ℕ) (privateSize : TeamScales.width n (1/2)≤burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun x u => (B x u).start) id ext})
      (u : Fin (R+1)), let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id SparseExterior.driver n (pub u)
        (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)


/-- The prepared source inverse recovers the original lead pin on every
reported tuple. The physical lead reader uses precisely this vector when
it signs the terminal packet for a guarded completion. -/
theorem PreparedHistoryDecoder.supportedLeadDigits (f : Issued) :
    let found := decoder.supported limit burst privateSize next Route Report routed
    let z := found.val.symm f
    List.ofFn (z.2 0).1=List.ofFn ((G.jointGuess (fun u => (args u).ibase) (fun u => (args u).hbase)
      (fun u => (args u).starbase)).symm f.1 0) := by
  obtain ⟨i,q,v,c,a⟩ := f
  exact (((decoder.supported limit burst privateSize next Route Report routed).property i q v c a).2 0).2

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedObservedFields
section
/-! # The physical header of the restored source tuple -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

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

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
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
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val


set_option maxRecDepth 6000
set_option maxHeartbeats 1100000

/-- The unfiltered issued header includes its actual raw declaration and all
announced subtotals as well as the padded history. -/
noncomputable def issuedHeader (f : Issued) : Fields :=
  ⟨code f.2.1,((routed f.1 f.2.1 f.2.2.2.1).symm ⟨f.2.2.1,f.2.2.2.2⟩).1,f.2.2.2.1⟩

/-- The native inverse returns exactly the bits of its original header. -/
theorem routedBareTuple.observed (f : Issued) (e : Block (R+1)) :
    JointHeader.observed L (routedBareTuple routed f).1.val e=(issuedHeader routed f).bits := by
  rcases f with ⟨i,q,v,claim,reports⟩
  exact ((routed i q claim).symm ⟨v,reports⟩).2.1.property e

/-- All three header fields of the restored source are the words on the
actual exterior before validating any later private choice. -/
theorem PreparedHistoryDecoder.issued_observed_fields (z : Bare) (p : Fields)
    (seen : ∀ e, JointHeader.observed L z.1.val e=p.bits) :
    p=issuedHeader routed (decoder.issuedEquiv routed z) := by
  let f := decoder.issuedEquiv routed z
  have back : routedBareTuple routed f=z := (decoder.issuedEquiv routed).symm_apply_apply z
  have stored := congrArg (fun x : Bare => JointHeader.observed L x.1.val fixed) back
  exact PositiveFields.bits_injective ((seen fixed).symm.trans (stored.symm.trans (routedBareTuple.observed routed f fixed)))

/-- The original history recovered before the nominal route is the very
history indexing the source, even if the chosen reports are inconsistent. -/
theorem PreparedHistoryDecoder.issued_history_of_profile (z : Bare) (p : Fields) (h : Hist)
    (seen : ∀ e, observed L z.1.val e=p.bits) (encoded : code h=p.profile) :
    (decoder.issuedEquiv routed z).2.1=h := by
  have actual := decoder.issued_observed_fields routed z p seen
  exact code.injective ((congrArg PositiveFields.profile actual).symm.trans encoded.symm)

/-- Recover a source payload indexed by the observed header and its
pre-call geometry history. Its native tuple retains the original banks and
memories, also for a report proposal whose eventual return is empty. -/
noncomputable def PreparedHistoryDecoder.issuedAtProfile (Data : Hist → Fields → Bare → Sort*)
    (build : ∀ f : Issued, Data f.2.1 (issuedHeader routed f) (routedBareTuple routed f))
    (z : Bare) (p : Fields) (h : Hist) (seen : ∀ e, JointHeader.observed L z.1.val e=p.bits)
    (encoded : code h=p.profile) : Data h p z := by
  let E := decoder.issuedEquiv routed
  let witness (a : Bare) := Data (E a).2.1 (issuedHeader routed (E a)) a
  have give (f : Issued) : witness (routedBareTuple routed f) := by
    change Data (E (routedBareTuple routed f)).2.1 (issuedHeader routed (E (routedBareTuple routed f))) _
    rw [show E (routedBareTuple routed f)=f from E.apply_symm_apply f]
    exact build f
  have result : Data (E z).2.1 (issuedHeader routed (E z)) z := decoder.issuedNative routed witness give z
  have profile : (E z).2.1=h := decoder.issued_history_of_profile routed z p h seen encoded
  have fields : p=issuedHeader routed (E z) := decoder.issued_observed_fields routed z p seen
  rw [profile,←fields] at result
  exact result

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedPrefixEarly
section
/-! # The measured early clock on the inverse of an issued joint prefix -/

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

local notation3 (prettyPrint := false) "frontCost(" x "," a "," u ")" =>
  let team := B x
  let v := PinStart.visits id (fun i => (team i).start) (a u)
  (team u).used+traceCost ((team u).pins (a u).1).val.1+
    traceCost v.profile.val.1+traceCost v.routing.val.1

/-- Restoring an issued prefix gives its own decoded history and header. Transport a
measured front bound onto that tuple before any later private postcondition. -/
theorem routedBareTuple.prefixEarly {cost : PhaseCharges}
    (measured : ∀ (h : Hist) (p : Fields) (x : {e // PositiveExterior G args pin w e}),
      (∀ c, JointHeader.observed L x.val c=p.bits) → code h=p.profile →
      ∀ (a : PinStart.JointPrefix id (fun i => (B x i).start)) (u : Fin (R+1)), frontCost(x,a,u)≤cost.core+cost.before) :
    ∀ f : Issued, let z := routedBareTuple routed f
      ∀ u : Fin (R+1), frontCost(z.1,z.2,u)≤cost.core+cost.before := by
  intro f z u
  exact measured f.2.1 (issuedHeader routed f) z.1 (routedBareTuple.observed routed f) rfl z.2 u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedRetainedPacket
section
/-! # Original packet readback across the entire signed routing and report prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Packing Packing.RoutingOutputs PackedHistoryCircuit FiniteEvaluator DiagonalTallyAllocation
open DiagonalTallyCellReports CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry.History.Native

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {origin cables cells entries desc gap next rect team offsets live ports bundles b : ℕ}
    {a : SignedTaskArena.Layout} {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {before placed : Memory w} (rows : List Directory.Row) (V : SignedPrep.Visits id pub mac s m)
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
local notation "frame₀" => readings pub 0
local notation "ctl₀" => controlsBase origin cables cells entries rect
local notation "H" => a.openInputs team frame₀ offsets ctl₀ live ports bundles b owner header
local notation "initial" => readings (Directory.ISA.publish placed frame₀ next rows)
variable (slots : (privateLayout (readings pub 0) origin cables cells entries desc gap).Image
      (readings before) entries (readings placed))
    (lower : readings pub 0+112≤next) (space : next+7*rows.length≤origin)
    {written : ℕ → ℕ} (retained : CubeAllocation.HostRetention a.cube (readings pub 0)
      (readings (Directory.ISA.publish placed (readings pub 0) next rows)) written (readings V.owned.val.2.2))
    (position : OpenSuffix.Placement (a.openInputs team (readings pub 0) offsets (controlsBase origin cables cells entries rect) live ports bundles b owner header) a.cube a.before (readings pub 0) (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready (a.openInputs team (readings pub 0) offsets (controlsBase origin cables cells entries rect) live ports bundles b owner header) (readings pub 0) (readings V.owned.val.2.2) w)

include slots lower space retained position ready in
/-- Every word from the signed public packet survives the private-slot writer,
seven-word demand compaction, checked schedule/ownership and all four control
passes. The address is compared to the original geometry result, before all
route and private assignments. -/
theorem signed_geometry_word_on_visits (z : ℕ) (lo : ctl₀+37≤z) (hi : z<a.cube.header.header) :
    V.controls.val.2.2 z=before z := by
  have start : origin ≤ ctl₀ := by dsimp only [controlsBase,bases]; omega
  have control : ctl₀+(z-ctl₀)=z := by omega
  have raw := directoryPublished_control (live:=rect) rows slots lower space (z-ctl₀)
  change Directory.ISA.publish placed frame₀ next rows (ctl₀+(z-ctl₀)) = before (ctl₀+(z-ctl₀)) at raw
  rw [control] at raw
  have h := congrFun ((OpenSuffix.run (H) ready).sound V.controls.property).2 z
  change readings V.controls.val.2.2 z=(H).image frame₀ (readings V.owned.val.2.2) z at h
  have frame : frame₀+112≤z := by omega
  have openWord := a.open_image_low owner header position z (hi.trans_le a.open_table_order.1) (by omega)
  apply Fin.ext
  exact (h.trans openWord).trans ((retained.lower z hi (by omega) (by omega)).trans (congrArg Fin.val raw))

include slots lower space retained position ready in
/-- At the actual report return, each original descriptor, public geometry
block and reserved triple still equals the data emitted by the geometry DAG.
The reported counts and use digits can be arbitrary. -/
theorem signed_report_packet_on_visits {O : Type} {P : Placed O} {g last description : ℕ}
    {l : ReportLayout} {reports : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout}
    (source : CellMemory P g last (readings before))
    (allocated : ReportAllocation a.before a.after banks l reports q)
    (seed : PreparedReportInput pub V.controls.val.2.2 reports q description)
    (bank : a.cube.header.header ≤ banks.bankStart)
    (descriptors : ctl₀+37≤P.descriptorBase ∧ last≤a.cube.header.header)
    (publicRange : ctl₀+37≤P.publicBase ∧ P.publicBase+((Supplement.prefixParts P).flatMap Part.publicBuffer).length≤a.cube.header.header)
    (geom : ctl₀+37≤g ∧ g+(fieldList record P.rows++fieldList vector P.reports).length≤a.cube.header.header) :
    CellMemory P g last (readings V.reports.val.2.2) := by
  have sourceAt : CellMemory P g last (readings V.controls.val.2.2) :=
    source.at_checkpoint descriptors publicRange geom (fun z lo hi =>
      congrArg Fin.val (signed_geometry_word_on_visits rows V owner header slots lower space retained position ready z lo hi))
  have start : origin ≤ ctl₀ := by dsimp only [controlsBase,bases]; omega
  have same : frame₀=l.frame := seed.framePointer
  exact sourceAt.report_return allocated seed V.reports ⟨by rw [←same]; omega,bank⟩ descriptors publicRange geom

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOpenedPacketBody
section
/-! # The published packet body at the attained signed control cut -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM FiniteEvaluator Packing Packing.RoutingOutputs PackedHistoryCircuit

variable {w team offsets ctl live ports bundles b : ℕ} {sa : SignedTaskArena.Layout}
    (owner : Fin bundles → Fin sa.cube.cells) (headers : Fin bundles → Packing.BottomReports.BundleHeader)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {entry : Memory w}
local notation3 (prettyPrint := false) "frame" => readings pub 0
local notation3 (prettyPrint := false) "H" => sa.openInputs team (readings pub 0) offsets ctl live ports bundles b owner headers

/-- Every published packet word above the control table and below the
secondary cube header is unchanged at the return of the four signed
opening programs. No report or argument return is required. -/
theorem opened_body_from_publication (opened : Returns controls pub mac s entry)
    {initial written : ℕ → ℕ}
    (keep : CubeAllocation.HostRetention sa.cube frame initial written (readings entry))
    (ready : OpenSuffix.Ready H frame (readings entry) w) (place : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (above : frame+112 ≤ ctl) (j : ℕ) (lo : ctl+37 ≤ j) (hi : j<sa.cube.header.header) :
    readings opened.val.2.2 j=initial j := by
  have body := ((OpenSuffix.run H ready).sound opened.property).2
  exact (congrFun body j).trans ((sa.open_image_low owner headers place j (hi.trans_le sa.open_table_order.1)
    (by omega)).trans (keep.lower _ hi (by omega) (by omega)))

/-- The same control RAM also agrees with the pre-placement geometry RAM
throughout that interval. Private-slot overwrites precede the returned
region, and the compact raw directory fits below the geometry output. -/
theorem opened_body_from_geometry {origin cables cells entries rect desc gap next : ℕ}
    {geometry placed : Memory w} (rows : List Directory.Row)
    (slots : (privateLayout frame origin cables cells entries desc gap).Image (readings geometry) entries (readings placed))
    (low : frame+112 ≤ next) (space : next+7*rows.length ≤ origin)
    {written : ℕ → ℕ} (keep : CubeAllocation.HostRetention sa.cube frame
      (readings (Directory.ISA.publish placed frame next rows)) written (readings entry))
    (opened : Returns controls pub mac s entry)
    (ready : OpenSuffix.Ready H frame (readings entry) w) (place : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (control : ctl=controlsBase origin cables cells entries rect) (j : ℕ) (lo : ctl+37 ≤ j) (hi : j<sa.cube.header.header) :
    readings opened.val.2.2 j=readings geometry j := by
  subst ctl
  let base := controlsBase origin cables cells entries rect
  have above : origin ≤ base := by dsimp only [base,controlsBase,bases]; omega
  have after := opened_body_from_publication owner headers opened keep ready place (by omega) j lo hi
  have raw := directoryPublished_control (live:=rect) rows slots low space (j-base)
  change Directory.ISA.publish placed frame next rows (base+(j-base))=geometry (base+(j-base)) at raw
  have split : base+(j-base)=j := by change base+37 ≤ j at lo; omega
  rw [split] at raw
  exact after.trans (congrArg Fin.val raw)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedArgumentReadback
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Saved operands across the six signed cell argument writers -/

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM TypedTaskBuilder CellPacket.Supplement.Batch
open DiagonalTallyAllocation

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
variable {Site : Type} (a : SignedTaskArena.Layout) (team offsets ctl live ports : ℕ)
set_option quotPrecheck false
local notation "head" => (pub 0).val
local notation "rows" => a.controlRows team head offsets ctl live ports
local notation "task" => a.tasks team head offsets ctl
local notation "fr" => FragmentRows.Layout.fromFrame head (readings m)

private theorem outside_after_tasks {l : Layout} {raw : ℕ → ℕ} {tasks : ℕ → TypedBatch.Task}
    (ar : l.Arenas raw w tasks) {i addr : ℕ} (hi : i<l.before raw l.cells)
    (high : l.bursts+l.burstStride*l.cells ≤ addr) : (tasks i).Outside w addr := by
  obtain ⟨cr,sr,br⟩ := ar.starts i hi
  obtain ⟨p,b⟩ := ar.widths i hi
  have hc := (global_spec l raw hi).1
  have srEnd := Nat.mul_le_mul_left l.scratchStride hc
  have brEnd := Nat.mul_le_mul_left l.burstStride hc
  rw [Nat.mul_succ] at srEnd brEnd
  have cs := ar.calls
  have bs := ar.scratch
  simp only [TypedBatch.Task.Outside,cr,sr,br,Layout.call]
  exact ⟨Or.inr (by omega),Or.inr (by omega),by omega,by omega⟩

/-- The actual sparse argument return keeps both the earlier packet/ID
words and the later operand ledger. The two fixed frame writes and the
short sorted-descriptor patches are excluded at their true addresses. -/
theorem arguments_saved_word {u v k : ℕ} (res : Returns SignedPrep.arguments pub mac s m)
    (place : a.SparsePlacement head ctl) (fit : (fr).Fits w (readings m)) (pointer : readings m (head+92)=ctl)
    (controls : ∀ j : Fin 37, readings m (ctl+j.val)=a.controls j.val)
    (nc : (fr).host.count=a.cube.cables) (nr : readings m (head+9)≤a.cube.maxRows)
    (cc : readings m (head+11)=a.cube.cells) (space : a.endAddress w u v k<2^w)
    (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let parts := (argumentVisitsEquiv pub mac s m).symm res
    let old := readings parts.1.val.2.2
    ∀ src : SparseCallInput pub parts.2.1.val.2.2, ProducedRoster a rows old placed geom extra src →
    ∀ addr, addr≠ctl+29 → addr≠head+90 → (addr<(rows).sorted ∨ (rows).sorted+(rows).padded≤addr) →
      (addr<a.fragments.start ∨ (a.fragments.limit≤addr ∧ addr<a.before.merged) ∨ a.after.start≤addr) → res.val.2.2 addr=m addr := by
  intro parts old src data addr ctl29 frame90 sorted region
  let t := (rows).toLayout
  have taskBefore := a.task_bounds team head offsets ctl
  change a.before.merged ≤ t.calls ∧ a.before.merged ≤ t.tasks ∧
    t.bursts+t.burstStride*t.cells=a.after.start ∧ t.frame=head at taskBefore
  have taskRoom : t.Arenas old w src.tasks := data.taskArena
  have sc := taskRoom.calls
  have tbl := taskRoom.table
  have bs := taskRoom.scratch
  have merged : a.before.start ≤ a.before.merged := by
    unfold BeforeTasks.merged BeforeTasks.counters BeforeTasks.supplement BeforeTasks.tailWidths; omega
  have cm : (rows).merged+t.cells ≤ t.calls := data.callsHigh.2
  have frag : a.fragments.start ≤ a.fragments.limit := by rw [a.fragments.footprint]; omega
  have external : a.fragments.start ≤ a.fragments.external := by
    unfold FragmentArena.Layout.external FragmentArena.Layout.cursors FragmentArena.Layout.triples
      FragmentArena.Layout.pairs FragmentArena.Layout.quads
    omega
  have floor : a.fragments.limit=a.before.start := rfl
  have merged₀ : (rows).merged=a.before.merged := rfl
  have control₀ : (rows).control=ctl := rfl
  have low₀ : a.fragments.start≤t.calls := by omega
  have ptr₀ : t.frame=head := rfl
  obtain ⟨callLo,tableLo,burstEnd,_⟩ := taskBefore
  have quiet : t.scratch ≤ t.bursts := (Nat.le_add_right ..).trans bs
  have burstUpper : t.bursts ≤ a.after.start := (Nat.le_add_right ..).trans burstEnd.le
  have endCall := sc.trans (quiet.trans burstUpper)
  have endTable := tbl.trans (quiet.trans burstUpper)
  have endFrag := floor.le.trans (merged.trans (callLo.trans ((Nat.le_add_right ..).trans endCall)))
  have ctrl : (fr).control=ctl := pointer
  have emit := FragmentRows.emission_of_return pub mac s m a fit pointer controls place.beforeControl
    (place.beforeBank.trans ((a.sparse_order place.cells).1.trans (a.sparse_order place.cells).2.1))
    nc nr cc space parts.1.property
  obtain ⟨e,_,emission⟩ := emit
  have orig : old addr=readings m addr := by
    change readings parts.1.val.2.2 addr=_
    rw [←emission]
    exact e.original addr (by change addr≠(fr).control+29; rw [ctrl]; exact ctl29) (region.imp_right fun high => high.elim And.left (fun h => endFrag.trans h))
  obtain ⟨es,z,mt,run,_,image⟩ := program_run pub mac parts.1.val.2.1 parts.1.val.2.2 t rfl data.fields data.room
  have actual : readings parts.2.1.val.2.2=t.published old := by
    rw [(parts.2.1.property.unique_of_deterministic (by decide) run).2.2]
    exact image
  let patch : SignedTaskArena.SparsePatch Site rows old :=
    ⟨parts.2.1.val.2.2,placed,geom,extra,data.room,actual,data.span⟩
  have no : ¬t.outputAt addr := by
    rintro (h|⟨c,hc,eqn⟩|eqn)
    · rcases region with low|mid|hi <;> omega
    · change addr=t.calls+3*c at eqn
      rcases region with low|mid|hi <;> omega
    · exact frame90 (ptr₀ ▸ eqn)
  have outsideMerge : addr<(rows).merged ∨ (rows).merged+t.cells≤addr := by
    rcases region with lo|mid|hi <;> omega
  have saved := patch.original addr sorted outsideMerge no
  have comp : readings src.compressed addr=old addr := by
    rw [src.image]
    rw [SparseExterior.written_preserve _ _ _ (i:=0) (Nat.zero_le _) addr]
    · change readings (written _ _ _) addr=_
      rw [data.merge,data.count]
      exact saved
    · intro i _ hi
      rw [data.layout] at hi ⊢
      apply SparseExterior.inputRegion_outside a (rows).frame (rows).control src.count src.owned data.globals data.widths hi
      change addr<a.fragments.external ∨ _ ∨ (a.tasks 0 0 0 0).tasks+7*src.count≤addr
      have countMax : src.count≤t.cells := data.count.trans_le (t.before_le old t.cells)
      change addr<a.fragments.external ∨ (a.fragments.limit≤addr ∧ addr<t.tasks) ∨ t.tasks+7*src.count≤addr
      rcases region with h|h|h <;> omega
  have final := congrArg (fun z : Returns SignedPrep.arguments pub mac s m => z.val.2.2)
    ((argumentVisitsEquiv pub mac s m).apply_symm_apply res)
  change parts.2.2.val.2.2=res.val.2.2 at final
  rw [←final,src.return_memory parts.2.2]
  apply Fin.ext
  rw [TypedBatch.preserve src.compressed src.tasks (i:=0) (Nat.zero_le _) addr]
  · exact comp.trans orig
  · intro i _ hi
    rw [data.count] at hi
    rcases region with lo|mid|high
    · exact below t old taskRoom hi (by omega) (.inl (by omega))
    · exact below t old taskRoom hi (by omega) (.inl (by omega))
    · exact outside_after_tasks taskRoom hi (by omega)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPreparedOperands
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Report operands and raw lookup words on one complete signed preparation -/

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyRAM DiagonalTallyMaterialize BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks
open private supplied_unchanged from OAI.Fused.B0282x1b

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : Layout) (team offsets ctl live ports : ℕ)
    (owner : Fin a.cube.header.d → ℕ) (demand : ℕ)
    (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)
set_option quotPrecheck false
local notation "X" => gadgetLookup a pub owner team demand A
local notation "head" => (pub 0).val
local notation "controlRows" => a.controlRows team head offsets ctl live ports

/-- These are exactly the three dynamic inputs of the final operand scan,
on the memory reached by the entire argument writer of the native team. -/
theorem prepared_operands_on_visits {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {description : ℕ} {banks : CellBanks.Layout} (V : SignedPrep.Visits a.id pub mac s m)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (deck : CubePacket.WordPrepared X a.id pub V.owned.val.2.2)
    (H : OpenSuffix.Inputs) (openPlace : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (openReady : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (packet : A.packetBase=a.cube.header.packetBase)
    (start : banks.bankStart=a.cube.cellBank) (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (zero : l.zeroAddr=a.cube.stop) (wpos : 0<w) (dim : l.parameters+l.gadgets≤2^w) (width : l.countWidth≤w)
    (source : ∀ c∈cs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w)
    (sortedLo : head+112≤(controlRows).sorted) (sortedHi : (controlRows).sorted+(controlRows).padded≤a.cube.header.packetBase)
    (ctlLo : head+112≤ctl) (ctlHi : ctl+37≤a.cube.header.packetBase)
    {u v k : ℕ} (place : a.SparsePlacement head ctl)
    (fit : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (pointer : readings V.reports.val.2.2 (head+92)=ctl)
    (controls : ∀ j : Fin 37, readings V.reports.val.2.2 (ctl+j.val)=a.controls j.val)
    (nc : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).host.count=a.cube.cables)
    (nr : readings V.reports.val.2.2 (head+9)≤a.cube.maxRows) (cc : readings V.reports.val.2.2 (head+11)=a.cube.cells)
    (space : a.endAddress w u v k<2^w)
    {Site : Type} (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
      ∃ src : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster a controlRows (readings parts.1.val.2.2) placed geom extra src) :
    let rows := cellsOfTape cs ((reportReturnEquiv seed mac V.controls.val.2.1).symm V.reports)
    CubePacket.WordPrepared X a.id pub V.arguments.val.2.2 ∧
      supplied V.arguments.val.2.2 (cellEnd rows q) q.descriptors (cellOperands rows q) ∧
      (V.arguments.val.2.2 (head+35)).val=(cellOperands rows q).length := by
  intro rows
  obtain ⟨src,produced⟩ := production
  have keep := ScheduleClock.arguments_saved_word a team offsets ctl live ports V.arguments place fit pointer controls
    nc nr cc space placed geom extra src produced
  have readyDeck := wordPrepared_on_reports a owner team demand A V H deck packet (ctlLo.trans (by omega))
    openPlace openReady seed alloc seed.framePointer.symm start count stride
  have actual : ReportAllocation a.before a.after banks l rows q := alloc.tape _ _
  have lo : a.cube.header.packetBase≤a.cube.cellBank := by
    have base := a.cube.group_order.1
    have sp := a.cube.separated
    have b : a.cube.pairBase ≤ a.cube.cellBank := Nat.le_add_right ..
    have p : a.cube.header.packetBase ≤ a.cube.packetEnd := Nat.le_add_right ..
    have q : a.cube.packetEnd ≤ a.cube.singleBank := by unfold CubeArena.Layout.singleBank; omega
    omega
  have past : a.cube.stop<a.fragments.start := by
    change a.cube.stop < CubeConstants.arenaEnd a.cube.stop a.id
    simp only [CubeConstants.arenaEnd,CubeConstants.idBase]
    omega
  have before := a.literal_bounds.2
  have cb := a.literal_bounds.1
  have cd : a.cube.cellBank≤a.cube.stop := cb ▸ Nat.le_add_right ..
  have frame := seed.framePointer
  have hz : a.cube.stop ≠ l.frame+35 := by have h := alloc.frameBefore; omega
  have zd := alloc.read_before_tasks seed mac _ V.reports a.cube.stop hz (.inr (by rw [start,count,stride,cb]; omega))
  have passed : (V.controls.val.2.2 l.zeroAddr).val=0 := by rw [zero,←zd]; exact readyDeck.zero
  obtain ⟨os,num⟩ := receivedOperands alloc seed mac _ V.reports start count stride zero passed wpos dim width source
  constructor
  · apply CubePacket.WordPrepared.transfer X readyDeck
    intro addr read
    rcases gadgetLookup_readAt a pub owner team demand A packet read with ⟨j,hj,rfl⟩ | h | h
    · simp only [CubePacket.frameWords,List.mem_cons,List.not_mem_nil,or_false] at hj
      exact keep _ (by omega) (by omega) (.inl (by omega)) (.inl (by omega))
    · exact keep _ (by omega) (by omega) (.inr (by omega)) (.inl (by omega))
    · change a.cube.stop ≤ addr ∧ addr<a.fragments.start at h
      exact keep _ (by omega) (by omega) (.inr (by omega)) (.inl (by omega))
  constructor
  · apply supplied_unchanged V.reports.val.2.2 _ _ _ (cellOperands rows q) os
    intro addr read
    obtain ⟨lower,region⟩ := actual.signedOperand_region addr read start count stride zero
    exact keep addr (by omega) (by omega) (.inr (by omega)) region
  · exact (congrArg Fin.val (keep _ (by omega) (by omega) (.inl (by omega)) (.inl (by omega)))).trans num

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedVisitFinish
section
/-! # Actual finish receipts and clocks after the full supported pre-call program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyRAM DiagonalTallyMaterialize BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.Evaluator.ScheduleClock

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : Layout) (team : Fin a.cube.teams) (offsets ctl live ports : ℕ)
    (owner : Fin a.cube.header.d → ℕ) (demand : ℕ)
    (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)
set_option quotPrecheck false
local notation "X" => gadgetLookup a pub owner team.val demand A
local notation "head" => (pub 0).val
local notation "controlRows" => a.controlRows team.val head offsets ctl live ports

/-- From the original owned packet and actually returned pin/route/report/task
instructions, construct the receipt and uniform finish charge at each subsequent
private-call return. Guesses from the report tape may be arbitrary. -/
theorem finish_on_supported_visits {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {description : ℕ} {banks : CellBanks.Layout} (V : SignedPrep.Visits a.id pub mac s m)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (deck : CubePacket.WordPrepared X a.id pub V.owned.val.2.2)
    (H : OpenSuffix.Inputs) (openPlace : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (openReady : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (packet : A.packetBase=a.cube.header.packetBase)
    (start : banks.bankStart=a.cube.cellBank) (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (zero : l.zeroAddr=a.cube.stop) (wpos : 0<w) (dim : l.parameters+l.gadgets≤2^w) (width : l.countWidth≤w)
    (source : ∀ c∈cs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w)
    (sortedLo : head+112≤(controlRows).sorted) (sortedHi : (controlRows).sorted+(controlRows).padded≤a.cube.header.packetBase)
    (ctlLo : head+112≤ctl) (ctlHi : ctl+37≤a.cube.header.packetBase)
    {u v k : ℕ} (place : a.SparsePlacement head ctl)
    (fit : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (pointer : readings V.reports.val.2.2 (head+92)=ctl)
    (controls : ∀ j : Fin 37, readings V.reports.val.2.2 (ctl+j.val)=a.controls j.val)
    (nc : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).host.count=a.cube.cables)
    (nr : readings V.reports.val.2.2 (head+9)≤a.cube.maxRows) (cc : readings V.reports.val.2.2 (head+11)=a.cube.cells)
    (space : a.endAddress w u v k<2^w)
    {Site : Type} (placedSide : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
      ∃ src : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster a controlRows (readings parts.1.val.2.2) placedSide geom extra src)
    {reserve axes groups hdrCap subt : ℕ} (startup : StartupArena)
    (fields : PositiveFields reserve axes groups hdrCap a.cube.teams a.dim subt)
    (initial : HeaderSeed a fields pub (rawAddress startup reserve axes groups hdrCap) team.val V.arguments.val.2.2)
    (headEq : head=startup.frame) (layout : l.parameters=a.p.parameters ∧ l.gadgets=a.p.report.gadgets)
    (vertices : (X).frame.count ≤ a.p.report.vertices)
    (digits : argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ≤ a.p.report.cubeWidth)
    (ids : ∀ i,a.id (((X).visits i).entry demand)<l.gadgets)
    (header : startup.header=PositiveFields.width reserve axes groups hdrCap a.cube.teams a.dim subt)
    (position : startup.next≤a.cube.header.header) (teamFit : a.cube.teams<2^w) (subtWidth : subt≤w)
    (call : Returns callOwnedCells pub mac V.arguments.val.2.1 V.arguments.val.2.2)
    (z : Returns (finishExpansion signedOccurrences) pub mac call.val.2.1 call.val.2.2) :
    let reports := cellsOfTape cs ((reportReturnEquiv seed mac V.controls.val.2.1).symm V.reports)
    ∃ rows : Fin a.cube.teams → Fin a.dim → ℕ,
    ∃ receipt : FinishInput team rows subt pub mac call.val.2.1 call.val.2.2 fields.tallyWords,
      receipt.post=a.after ∧
      (∀ i<a.after.start, i≠head+35 → receipt.selected i=call.val.2.2 i) ∧
      ∀ pubWords powers units, reports.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pubWords →
        teamWeighted reports ≤ powers → 1 ≤ units →
        (X).frame.count ≤ TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s * units →
        traceCost z.val.1 ≤ cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s (X).frame.width*units +
          64*(pubWords+powers+TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s*units)+
          512*(a.cube.teams+1)*(a.dim+1)*(w+1) ∧
        ∀ P L, pubWords≤P → powers≤L → units≤2*L →
          Nonempty (PinStart.PhysicalPost (d:=a.dim) (width:=subt) team a P L
            (cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s (X).frame.width)
            (TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s)
            pub mac call.val.2.1 call.val.2.2 z) := by
  intro reports
  have generated := prepared_operands_on_visits a team.val offsets ctl live ports owner demand A V seed alloc deck H
    openPlace openReady packet start count stride zero wpos dim width source sortedLo sortedHi ctlLo ctlHi place fit
    pointer controls nc nr cc space placedSide geom extra production
  obtain ⟨ready,words,written⟩ := generated
  have unchanged := CellDispatch.memory_after_owned_calls call.property
  have actual : ReportAllocation a.before a.after banks l reports q := alloc.tape _ _
  have result := localPacketFinish a startup fields pub owner team demand A reports q actual mac call.val.2.1 call.val.2.2
    start count stride zero seed.framePointer.symm layout.1 headEq layout.2 (unchanged.symm ▸ initial)
    (unchanged.symm ▸ ready) (unchanged.symm ▸ words) (by rw [unchanged,←seed.framePointer]; exact written)
    vertices digits ids header position space teamFit subtWidth wpos z
  obtain ⟨receipt,post,_,_,keep,_,cost⟩ := result
  refine ⟨_,receipt,post,keep,?_⟩
  intro pubWords powers units fieldsFit useFit liveUnits verticesFit
  have bound := cost pubWords powers units fieldsFit useFit liveUnits verticesFit
  exact ⟨bound,fun _ _ words slots paid =>
    ⟨⟨_,_,receipt,post,keep,pubWords,powers,units,words,slots,paid,bound⟩⟩⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end
