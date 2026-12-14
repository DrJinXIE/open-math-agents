-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0077
import OAI.Fused.W0066
import OAI.Fused.B0358
import OAI.Fused.B0321x0
import OAI.Fused.W0040
import OAI.Fused.B0299x2
import OAI.Fused.W0054
import OAI.Fused.B0308x1
import OAI.Fused.B0382x1
import OAI.Fused.W0011
import OAI.Fused.B0346
import OAI.Fused.W0060
import OAI.Fused.W0039
import OAI.Fused.W0082

-- SOURCE OAI.Computability.BorderVNP.DiagonalChosenBootPinStart
section
/-! # The signed pin state on the chosen reader's physical site table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins TeamScales
open Branch Crossing MvPolynomial TeamContraction TeamContraction.ProcessorSlots
open RoutingISA.CompactMachine CellMacro.Generator JointHeader
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
    {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {C : CommonField paid aux q k s ord}
    {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pinSize pc routines a link n ec : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally w pinSize)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n ec)
    (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
    (L : Routing.WireLayout (R+1) r link)
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
local notation "place" => fun u : Fin (R+1) => ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "pack" => fun u : Fin (R+1) => reader.packetAt (place u)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinSize
local notation "off" => adviceOffsetWith physical r 32 64 w n
local notation "start" => freeStartWith physical r 32 64 w n
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2200000 in
/-- Choose the actual native-valued positive pin start on any exterior with the
common positive header. Its preserved source contains the installed boot,
geometry and private description bits, before joining any routed payloads. -/
theorem ChosenReader.booted_sitesCommon (gen : Fragment IO) (tail : List Bool) (length : (true::tail).length=L.header)
    (ext : Exterior R r link → Bool)
    (common : ∀ b, (L.exteriorEquiv ext).broadcast b = headerBits (true::tail) length)
    (u : Fin (R+1)) (pin : Fin indexWidth → Bool) (regions : JointRoom D start a boot geom)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^w) :
    let T := reader.startupSitesWith physical P S place fit D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical P T indexWidth link n ec fit
    let args := fun v : Fin (R+1) => (arena).unitAddresses off (pack v)
    let ad := args u
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let f := G.transferFrame u ad.header ad.dst
    ad.Fitted G u (pack u) (T.publicWords u) off → modeTag (w := w) G args pin ext u ≠ 0 →
    ∃ B : BootedPinStart gen G T.publicWords T.registers args pin ext u,
      B.used ≤ jointBudget ad.advice.count w+f.readTicks+2 ∧
      BootHeaderState F f ad.advice (pack u) (T.publicWords u) (true::tail) B.out B.memory ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  intro T G args ad F f ready tag
  let mac := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
  have hdr : 0 < L.header := by rw [←length]; simp
  have fields := reader.arena_fitsWith physical P S fit valuation entry totals extension L u hdr copies ceiling
  have operands := reader.siteOperands_arenaWith physical P S fit valuation entry totals extension L u
  rw [operands] at fields
  have loops : LoopFits w (G.pinLayout u ad.ibase ad.hbase ad.starbase) := fields.2.2.2.2.1
  obtain ⟨es,z,mz,run,cost,_,post,image⟩ := reader.arena_header_startupCommonWith physical P S fit
    valuation entry totals extension L D boot geom bootBits geomBits strings (true::tail) length ext common u pin
    mac (T.registers u) regions hdr copies ceiling
  rw [operands] at run cost post image
  have paid : traceCost es ≤ jointBudget ad.advice.count w+f.readTicks := by
    change traceCost es ≤ jointBudget reader.packetBitCount w+f.readTicks
    rw [reader.packetAt_length] at cost
    exact cost
  obtain ⟨B,small,_,out,mem⟩ := bootedPinStart_of_header gen G T.publicWords T.registers args pin ext u tail
    ready loops tag es z mz run paid post
  exact ⟨B,small,out ▸ mem ▸ post,image⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalChosenJointBoot
section
/-! # Positive pre-call support on the chosen residue reader's installed tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins TeamScales
open Branch Crossing MvPolynomial TeamContraction TeamContraction.ProcessorSlots
open CellMacro.Generator JointHeader
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
    {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {C : CommonField paid aux q k s ord}
    {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pinSize pc routines a link n ec : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally w pinSize)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n ec)
    (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
    (L : Routing.WireLayout (R+1) r link)
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
local notation "place" => fun u : Fin (R+1) => ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "pack" => fun u : Fin (R+1) => reader.packetAt (place u)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinSize
local notation "off" => adviceOffsetWith physical r 32 64 w n
local notation "start" => freeStartWith physical r 32 64 w n
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2200000 in
/-- Select the signed pin states for all positive exteriors of the actual
reader in one family. Both the gathered reference packet and the copies of
the geometric and private source bits are read from this same physical
site table, including arbitrary payload and padding positions. -/
theorem ChosenReader.booted_positive_sites (gen : Fragment IO) (fixed : Routing.Block (R+1))
    (pin : Fin indexWidth → Bool) (regions : JointRoom D start a boot geom)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^w) (hw : 0 < w) :
    let T := reader.startupSitesWith physical P S place fit D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical P T indexWidth link n ec fit
    let args := fun u : Fin (R+1) => (arena).unitAddresses off (pack u)
    let frame := fun u => G.transferFrame u (args u).header (args u).dst
    let loc := fun u => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, (args u).Fitted G u (pack u) (T.publicWords u) off ∧
      packetUnitBudget (args u).advice.count w (frame u) (loc u) ≤ T.limit.val) →
    ∃ B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
        BootedPinStart gen G T.publicWords T.registers args pin x.val u,
      ∀ x u, let ad := args u
        let F := G.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
        (B x u).used ≤ T.limit.val ∧
        BootHeaderState F (frame u) ad.advice (pack u) (T.publicWords u)
          (observed L x.val fixed) (B x u).out (B x u).memory ∧
        JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  intro T G args frame loc ready
  have choose (x : {ext // PositiveExterior G args pin w ext}) (u : Fin (R+1)) :
      ∃ B : BootedPinStart gen G T.publicWords T.registers args pin x.val u,
      let ad := args u
      let F := G.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
      B.used ≤ T.limit.val ∧
      BootHeaderState F (frame u) ad.advice (pack u) (T.publicWords u) (observed L x.val fixed) B.out B.memory ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
    obtain ⟨tail,same,length,header⟩ := positive_common_boot_header G args pin L fixed hw (fun _ => rfl)
      (fun u => (T.publicWords u 0).val) (fun u => (ready u).1.physical) x.val x.property
    obtain ⟨B,paid,read,source⟩ :=
      reader.booted_sitesCommon physical P S fit valuation entry totals extension L D boot geom bootBits geomBits strings
        gen tail length x.val header u pin regions copies ceiling (ready u).1 (x.property u).1
    change B.used ≤ jointBudget (args u).advice.count w+(frame u).readTicks+2 at paid
    have room := (ready u).2
    unfold packetUnitBudget at room
    refine ⟨B,paid.trans (by omega),?_,source⟩
    rw [same]
    exact read
  exact ⟨fun x u => (choose x u).choose,fun x u => (choose x u).choose_spec⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedBootedSites
section
/-! # The installed signed task and cube fields on the reachable physical pin starts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine TeamScales
open Branch Crossing TeamContraction TeamContraction.ProcessorSlots GeometryAdvice
open CellMacro.Generator JointHeader BorderVNP.Cube TeamSite
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
    {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {C : CommonField paid aux q k s ord}
    {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pinSize a link n ec cubeN box lanes copies symbols : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally w pinSize)
    (id : TableEntry cubeN box lanes copies symbols → ℕ)
    (S : SiteData R r 64 32 w a)
local notation3 (prettyPrint := false) "prog" => (withStartup (signedBody id)).program
local notation3 (prettyPrint := false) "physical" => TimedProcessor.machine prog (siteLibrary SparseExterior.driver) (fun _ => some false)
variable (fit : fitsWith (TimedProcessor.machine (withStartup (signedBody id)).program
      (siteLibrary SparseExterior.driver) (fun _ => some false)) 64 32 r w a R link n ec)
    (valuation entry totals : Fin (R+1) → ℕ)
    (L : Routing.WireLayout (R+1) r link)
    (layout : Fin (R+1) → SignedTaskArena.Layout) (raw team subtotal : Fin (R+1) → ℕ)
    (old : Fin (R+1) → Fin 81 → Word w) (fresh profile gates outputCount outputWidth geomOff ell d blocks : ℕ)
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
local notation3 (prettyPrint := false) "overlay" => fun v => CubeHeaderInstall.jointFields v
  fresh profile gates outputCount outputWidth geomOff ell d cubeN blocks box lanes symbols
local notation3 (prettyPrint := false) "exts" => fun u : Fin (R+1) =>
  overlay ((layout u).extension (raw u) (team u) (subtotal u) (old u))
local notation3 (prettyPrint := false) "place" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (exts u)
local notation3 (prettyPrint := false) "packs" => fun u : Fin (R+1) => reader.packetAt (place u)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinSize
local notation3 (prettyPrint := false) "off" => adviceOffsetWith physical r 32 64 w n
local notation3 (prettyPrint := false) "startAt" => freeStartWith physical r 32 64 w n
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 6500 in
/-- The one timed signed program with its sparse private routine starts on the
actual reader packet with the complete cube, signed-task and geometry words.
Every positive exterior gives these same fields at the selected boot memory. -/
theorem ChosenReader.signed_booted_sites (fixed : Routing.Block (R+1)) (pin : Fin indexWidth → Bool)
    (regions : JointRoom D startAt a boot geom)
    (copyRoom : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^w) (hw : 0 < w) :
    let T := reader.startupSitesWith physical prog S place fit D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical prog T indexWidth link n ec fit
    let args := fun u : Fin (R+1) => (arena).unitAddresses off (packs u)
    let frame := fun u => G.transferFrame u (args u).header (args u).dst
    let loc := fun u => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, (args u).Fitted G u (packs u) (T.publicWords u) off ∧
      packetUnitBudget (args u).advice.count w (frame u) (loc u) ≤ T.limit.val) →
    ∃ B : (x : {z // PositiveExterior G args pin w z}) → (u : Fin (R+1)) →
        BootedPinStart SparseExterior.driver G T.publicWords T.registers args pin x.val u,
      ∀ x u, let ad := args u
        let F := G.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
        let hdr := observed L x.val fixed
        let pub := T.publicWords u
        let mem := (B x u).memory
        (B x u).used ≤ T.limit.val ∧
        BootHeaderState F (frame u) ad.advice (packs u) pub hdr (B x u).out mem ∧
        JointImage D startAt a boot geom (bootBits u) (geomBits u) strings u.val F ∧
        LocalRow.BootPins pub (frame u) (exts u) hdr mem ∧
        ∀ j : Fin 81, mem ((pub 0).val+31+j.val) =
          (layout u).extension (raw u) (team u) (subtotal u) (overlay (old u)) j := by
  intro T G args frame loc ready
  obtain ⟨B,kept⟩ := reader.booted_positive_sites physical prog S fit valuation entry totals exts L
    D boot geom bootBits geomBits strings SparseExterior.driver fixed pin regions copyRoom ceiling hw ready
  refine ⟨B,?_⟩
  intro x u ad F hdr pub mem
  obtain ⟨paid,packet,image⟩ := kept x u
  obtain ⟨pins,fields⟩ := reader.signedStartup_boot (layout u) arena (valuation u) (entry u) (totals u)
    (raw u) (team u) (subtotal u) (old u) fresh profile gates outputCount outputWidth geomOff ell d cubeN blocks box
    lanes symbols packet
  rw [(layout u).cube_extension_signed (raw u) (team u) (subtotal u) (old u)] at pins
  exact ⟨paid,packet,image,pins,fields⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSharedDeclarationCapacity
section
/-! # The same cube declaration capacity on every prepared positive team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.BurstRAM GroupWeights RoutingISA RoutingISA.LocalRow
open scoped BigOperators
open private loads_congr from OAI.Fused.B0299x2

/-- Public group and total checks expressed on the common physical cells and
delivery rows. These amounts include the chosen cube coordinate, all incident
lists, delivered data, and the raw slot charge. -/
def declarationCapacity {n d : ℕ} {A Cell : Type*} [Fintype A]
    (R X blocks b K h : ℕ) (decl : LengthDeclaration n d)
    (label : Cell → Label (n+1) d) (recv : A → Cell) (size : A → ℕ) : Prop :=
  let weight := declarationWeight blocks b K h decl label recv size
  let budget : TeamBudget.Layout := ⟨R+1,X,0⟩
  (∀ j, TeamNative.loads R weight d j ≤ budget.teamLimit) ∧
    (∑ i ∈ Finset.range d, weight i) ≤ budget.totalLimit

/-- A native weight table representing the fixed public rows performs the two
checks on their actual, shared numerical values. Thus a successful preparation
on one team certifies the same bound at every equivalent row layout. -/
theorem declarationCapacity_iff {n blocks b K h X : ℕ} {l : GroupWeights.Layout} {t : TeamNative.Layout}
    {input : ℕ → ℕ} {decl : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {size : A → ℕ}
    (image : PhysicalImage l input blocks b K h decl label recv size) :
    capacities l t X input ↔ declarationCapacity t.r X blocks b K h decl label recv size := by
  let weight := declarationWeight blocks b K h decl label recv size
  have words (i : ℕ) (hi : i < l.groups) : l.weight input i = weight i :=
    (image.weight_eq ⟨i,hi⟩).trans (by simp only [weight,declarationWeight,dite_eq_left hi])
  have load := loads_congr t.r l.groups (l.weight input) weight words
  have total : (∑ i ∈ Finset.range l.groups, l.weight input i) = ∑ i ∈ Finset.range l.groups, weight i :=
    Finset.sum_congr rfl (fun i hi => words i (Finset.mem_range.mp hi))
  unfold capacities declarationCapacity
  rw [load,total]
  rfl

/-- At a fixed public geometry a header is eligible exactly when its
coordinate minimizes its announced row sums and those rows fit the shared
greedy schedule. Range is checked separately on the incoming bits. -/
def broadcastAllowed {n d cap : ℕ} {A Cell : Type*} [Fintype A]
    (R X blocks b K h : ℕ) (label : Cell → Label (n+1) d) (recv : A → Cell) (size : A → ℕ)
    (raw : Broadcast n d cap) : Prop :=
  let decl : LengthDeclaration n d := (Fin.ofNat (n+1) (readCode (n+1) raw.1),
    fun pair j => readCode (cap+1) (raw.2 pair j))
  LocalRow.declaredMinimum raw ∧ declarationCapacity R X blocks b K h decl label recv size

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalHonestDeclarationBudget
section
/-! # Admission of the true cube declaration before its native execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical VPVNP VPVNP.MotifBase TeamScales Filter
open scoped BigOperators
open private range_sum from OAI.Fused.B0299x2

variable {l : Layout} {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
    {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {w : A → ℕ}

/-- The pure row declaration satisfies both integer guards as soon as the
total cost and each individual symbol obey the paper's balancing estimates. -/
theorem declarationCapacity_of_cost {X R : ℕ}
    (total : (∑ u, jointCost blocks b K h D label recv w u) ≤ ((X*(R+1) : ℕ) : ℚ)/1024)
    (maxGroup : ∀ u, jointCost blocks b K h D label recv w u ≤ (X : ℚ)/1024) :
    declarationCapacity R X blocks b K h D label recv w := by
  let weight := declarationWeight blocks b K h D label recv w
  let f := fun i => TeamNative.unscale (weight i)
  let budget : TeamBudget.Layout := ⟨R+1,X,0⟩
  have word (i : Fin l.groups) : f i.val = jointCost blocks b K h D label recv w i := by
    simp only [f,weight,declarationWeight,dite_eq_left i.isLt,TeamNative.unscale_scaledWeight,jointCost]
  have sum : (∑ i ∈ Finset.range l.groups, f i) = ∑ u, jointCost blocks b K h D label recv w u := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun i _ => word i)
  have mean : (∑ i ∈ Finset.range l.groups, f i)/((R : ℚ)+1) ≤ (X : ℚ)/1024 := by
    rw [sum]
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast at total
    linarith only [total]
  refine ⟨fun j => (budget.le_teamLimit _).mpr ?_,(budget.le_totalLimit _).mpr ?_⟩
  · have seen (v : ℚ) (hv : v ∈ (List.range l.groups).map f) : 0≤v ∧ v≤(X:ℚ)/1024 := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
      exact ⟨by dsimp only [f,TeamNative.unscale]; positivity, (word ⟨i,List.mem_range.mp hi⟩).trans_le (maxGroup _)⟩
    have load := assigned_weight_le _ ((X:ℚ)/1024) (by positivity) seen j
    rw [range_sum] at load
    change TeamNative.unscale (TeamNative.loads R weight l.groups j) ≤ (X : ℚ)/256
    rw [congrFun (TeamNative.loads_unscale R weight l.groups) j]
    change assignGroups ((List.range l.groups).map f) (fun _ => 0) j ≤ _
    linarith only [load,mean,show (0:ℚ)≤X by positivity]
  · have additive : TeamNative.unscale (∑ i ∈ Finset.range l.groups, weight i) = ∑ i ∈ Finset.range l.groups,f i := by
      simp only [f, TeamNative.unscale, Nat.cast_sum, Finset.sum_div]
    change TeamNative.unscale (∑ i ∈ Finset.range l.groups, weight i) ≤ (X:ℚ)*((R+1 : ℕ) : ℚ)/1024
    rw [additive,sum]
    exact_mod_cast total

end Cube.GroupWeights

namespace Diagonal.FixedCube

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights VPVNP TeamScales Filter
open scoped BigOperators

/-- A single eventual range suffices for every selector of the fixed integer
family and every published network satisfying the group and delivery volume
estimates. Both integral capacity guards hold before a native run is chosen. -/
theorem eventually_declarationCapacity {F : Type*} [Field F] (cube : FixedCube F)
    {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(cube.pred+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r R : ℕ) (l : Layout) (blocks : ℕ) (A : Type*) [Fintype A]
      (decl : LengthDeclaration cube.pred l.groups) (select : Packet cube.pred l.groups blocks → Selector cube.pred cube.copies cube.h)
      (label : Fin l.cells → Label (cube.pred+1) l.groups) (recv : A → Fin l.cells) (size : A → ℕ),
      1 ≤ r → (R+1 : ℝ) ≤ (k:ℝ)^(2*α) → l.groups=alphabet α k →
      blocks=blocksFor (exterior ξ r k*(R+1) : ℕ) (cube.h*cube.b) (l.groups^(cube.pred+1)) →
      passesLengths cube.b cube.width select decl →
      (∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits size => recv j.1) u) label ≤
        4*((exterior ξ r k*(R+1) : ℕ) : ℝ)/((l.groups^(cube.pred+1) : ℕ) : ℝ)) →
      (∑ j, size j) ≤ 3*(R+1)*r*literal α k →
      declarationCapacity R (exterior ξ r k) blocks cube.b cube.copies cube.h decl label recv size := by
  let M := cube.h*cube.width+MotifWidths.selectorBits cube.copies (Fintype.card (Edge (cube.pred+1))) cube.h+1
  have gap : 8*α*((cube.pred+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using hgap
  filter_upwards [eventually_group_charge_room hα hξ (cube.pred+1) (cube.h*cube.b) M cube.block_pos gap,
    eventually_ge_atTop 1] with k room hk
  intro r R l blocks A _ decl select label recv size hr hR groups count pass balanced data
  obtain ⟨small,localCap,pad,dataCap⟩ := room r (R+1) hr (by omega) (by exact_mod_cast hR)
  rw [←groups] at small localCap pad
  rw [←count] at pad
  have hd : 0 < l.groups := groups ▸ Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)
  have packet : M ≤ M*(2^cube.pred*(cube.h*cube.b)) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) cube.block_pos)
  apply declarationCapacity_of_cost (l := l)
  · exact sum_jointCost_le_cut (label := label) (recv := recv) cube.width select pass (exterior ξ r k*(R+1))
      cube.tolerance cube.scale_sqrt (cube.cost _ _ hd select) (by simpa only [Nat.cast_add,Nat.cast_one] using small)
      pad (dataCap _ data)
  · exact jointCost_le_symbol_budget cube.width select pass (exterior ξ r k) R M
      (Nat.succ_pos _) hd ((Nat.le_succ _).trans packet) balanced localCap pad

end Diagonal.FixedCube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAdmittedEndpointWidths
section
/-! # Actual source and receiver incidence of the admitted signed declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open RoutingISA RoutingISA.Evaluator.ScheduleClock RouteRecords TeamScales Finset
open private loads_owned from OAI.Computability.BorderVNP.CubeTeamRowClock

/-- The shared and received portions of every symbol fit the true native
load of its first-minimum team on any admitted declaration. -/
theorem declarationCapacity.incident_cap {n d R X blocks b K h : ℕ} {A Cell : Type*} [Fintype A]
    {decl : LengthDeclaration n d} {label : Cell → Label (n+1) d} {recv : A → Cell} {size : A → ℕ}
    (admitted : declarationCapacity R X blocks b K h decl label recv size) (u : Fin (R+1)) :
    let weight := declarationWeight blocks b K h decl label recv size
    let group := fun x : Fin d => TeamNative.owner R weight x.val
    (∑ x : Fin d, if group x=u then SharedRows.incident blocks K h decl x+
      incomingWidth label recv size decl.1 x else 0) ≤ X/256 := by
  intro weight group
  have loaded := admitted.1 u
  change TeamNative.loads R weight d u ≤ 1000000*X/256 at loaded
  rw [loads_owned,←Fin.sum_univ_eq_sum_range] at loaded
  have share : 1000000*(∑ x : Fin d, if group x=u then SharedRows.incident blocks K h decl x+
      incomingWidth label recv size decl.1 x else 0) ≤
      (∑ x : Fin d, if group x=u then weight x.val else 0) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro x _
    by_cases hit : group x=u
    · simp only [hit,ite_true,weight,declarationWeight,dite_eq_left x.isLt,GroupWeights.incidentWidth_eq_strict,
        TeamNative.scaledWeight]
      exact Nat.le_add_right _ _
    · simp [hit]
  have bound := share.trans loaded
  omega

/-- The published seven-word directory supplies the actual width and host of
each receiver. Its data and shared rows obey the incidence bound on every team,
including when both endpoints of a row are local. -/
theorem declarationCapacity.row_endpoints {n d R X blocks b K h cells : ℕ} {decl : LengthDeclaration n d}
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (label : Fin cells → Label (n+1) d)
    (recv : Fin (dir.directory pp lp).length → Fin cells)
    (hosts : ∀ i, (recv i).val=(dir.directory pp lp)[i.val].cell)
    (admitted : declarationCapacity R X blocks b K h decl label recv (fun i => (dir.directory pp lp)[i.val].width))
    (processors : 0<dir.processors) (fields : 0<dir.fields) (two : dir.fields≤2) (block : 0<dir.block)
    (u : Fin (R+1)) :
    let data := dir.directory pp lp
    let weight := declarationWeight blocks b K h decl label recv (fun i => data[i.val].width)
    let group := fun x : Fin d => TeamNative.owner R weight x.val
    let owner := fun c : ℕ => if e : c<cells then group (label ⟨c,e⟩ decl.1) else 0
    let row := combinedRow data owner blocks K h decl group
    (∑ i ∈ range (data.length+d.choose 2), endpointWidth (row i) u.val) ≤
      3*dir.processors*dir.literal+X/256 := by
  intro data weight group owner row
  have same (i : Fin data.length) : owner data[i.val].cell=group (label (recv i) decl.1) := by
    rw [←hosts i]
    exact dite_eq_left (recv i).isLt
  have full := endpointWidths_le data owner blocks K h decl group (fun i => label (recv i) decl.1) same u
  have sent := dir.populated_outgoing pp lp u.val processors fields block
  have factor : (dir.fields+1)*(dir.processors*dir.literal) ≤ 3*dir.processors*dir.literal := by
    rw [Nat.mul_assoc 3]
    exact Nat.mul_le_mul_right _ (by omega)
  exact full.trans (Nat.add_le_add (sent.trans factor) (admitted.incident_cap u))

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeDemandAdmission
section
/-! # Every honest declaration of the signed seven-word packet is admitted -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical Diagonal Diagonal.CellEntries
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights TeamScales Filter
open scoped BigOperators Classical
open private list_get_sum from OAI.Fused.B0346

open private read_write from OAI.Fused.B0197x1

private theorem allowed_of_canonical {n d blocks b h K s R X : ℕ} {Cell A : Type*} [Fintype A]
    (label : Cell → Label (n+1) d) (recv : A → Cell) (amount : A → ℕ)
    (sel : Packet n d blocks → Selector n K h)
    (ok : declarationCapacity R X blocks b K h
      (chosen b s sel,subtotals itemRow (crossCount b s sel) (chosen b s sel)) label recv amount) :
    broadcastAllowed R X blocks b K h label recv amount (broadcast b s sel) := by
  refine ⟨(RoutingISA.LocalRow.broadcast_passes_minimum b s sel).2,?_⟩
  let raw := broadcast b s sel
  have eqn : (Fin.ofNat (n+1) (readCode (n+1) raw.1),
      fun (pair : Sym2 (Fin d)) (j : Fin (n+1)) => readCode (declarationCap n d blocks b h s+1) (raw.2 pair j)) =
      (chosen b s sel,subtotals itemRow (crossCount b s sel) (chosen b s sel)) := by
    apply Prod.ext
    · apply Fin.ext
      simp only [raw,broadcast,read_write,Fin.ofNat,Fin.val_mk,Nat.mod_eq_of_lt (chosen b s sel).isLt]
    · funext pair j
      simp only [raw,broadcast,read_write]
  exact eqn.symm ▸ ok

/-- On the calibrated range, every selector on the physical mean-balanced
packet passes the independent public-capacity test. The rows, their
destinations and their widths come from the actual seven-word directory. -/
theorem eventually_packet_admission {F : Type} [Field F] (cube : FixedCube F)
    {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(cube.pred+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r R d C : ℕ) {netDim ne np : ℕ}
      {P : Type} [Fintype P] {bits : P → ℕ} (N : Network netDim P bits)
      (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
      (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
      (gap : ℕ) (bounds : dir.DestinationBounds) {Team : Type} [Fintype Team] (teams : Fin (R+1) ≃ Team)
      (hd : 0 < d) (localMass : ℕ),
      let X := exterior ξ r k
      let list := rows N cell edge port dir old live gap
      let recv := receiver N cell edge port dir old live gap bounds
      let amount := fun j : Fin list.length => list[j.val].width
      ∀ budget : PackedLabelBudget N cell recv amount ((R+1)*X : ℕ) localMass (d^(cube.pred+1)),
      let placed := packet N cell edge port dir old live gap bounds cube teams hd budget
      1 ≤ r → (R+1 : ℝ) ≤ (k:ℝ)^(2*α) → d = alphabet α k →
      dir.teams=R+1 → dir.processors=r → dir.literal=literal α k → 0<dir.fields →
      dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) →
      ∀ select : Packet cube.pred d placed.blocks → Selector cube.pred cube.copies cube.h,
      broadcastAllowed R X placed.blocks cube.b cube.copies cube.h placed.label recv amount
        (broadcast cube.b cube.width select) := by
  filter_upwards [cube.eventually_declarationCapacity hα hξ hgap] with k charge
  intro r R d C netDim ne np P _ bits N cell edge port dir old live gap bounds Team _ teams hd localMass X list recv
    amount budget placed hr hR groups dt dp dl fields tail select
  let index := chosen cube.b cube.width select
  let decl := (index,subtotals itemRow (crossCount cube.b cube.width select) index)
  apply allowed_of_canonical placed.label recv amount select
  have written := dir.populated_width (privatePair N cell edge port dir old live gap)
    (livePair N cell edge port dir old live gap) bounds.processors fields bounds.block tail
  change (list.map Directory.Row.width).sum ≤ dir.teams*((dir.fields+1)*(dir.processors*dir.literal)) at written
  rw [list_get_sum,dt,dp,dl] at written
  have f : dir.fields+1≤3 := by have hi := bounds.fields; omega
  have total : (∑ i, amount i) ≤ 3*(R+1)*r*literal α k := by
    exact written.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ f)).trans_eq (by ring))
  have bal := (meanPackedLoads N cell recv amount (List.finRange C) (List.nodup_finRange _) (by ext; simp)
    cube.pred d hd budget).2
  have block : placed.blocks=blocksFor (X*(R+1) : ℕ) (cube.h*cube.b) (d^(cube.pred+1)) := by
    rw [Nat.mul_comm X]; rfl
  -- The arithmetic estimate uses just the symbol and cell dimensions.
  let dimensions : GroupWeights.Layout := ⟨0,0,d,cube.pred+1,0,0,0,0,C,0,0,0,0,0,0⟩
  apply charge r R dimensions placed.blocks (Fin list.length) decl select placed.label recv amount hr hR groups block
    ((passesLengths_iff cube.b cube.width select decl).2 rfl)
  · rw [Nat.mul_comm X]
    exact bal
  · exact total

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedDeclarationImage
section
/-! # The fixed signed network's capacity predicate on arbitrary copied declarations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing VPVNP.BurstRAM _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights Cube.LabelIndex
open Cube.MeanChoice LocalRow CubeHeaderInstall TeamContraction TeamContraction.JointHeader Transmission
open scoped Classical

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (ar : CubeArena.Layout) {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {slotted : Memory w} {base : ℕ}
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap)
    (R X : ℕ)
    (room : PinnedRawInput (ar := ar) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f old fresh gates outputs width off ell controls G claims pad rawDecl R X)
    {dim : ℕ} {P A : Type*} [Fintype A] {bits : P → ℕ} (N : Network dim P bits)
    (cell : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (amount : A → ℕ)
local notation3 (prettyPrint := false) "m₀" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "dir₀" => LabelIndex.layout (pub 0).val (readings m₀)
local notation3 (prettyPrint := false) "index" => readCode (ar.n+1) rawDecl.1
local notation3 (prettyPrint := false) "axis" => Fin.ofNat (ar.n+1) index
local notation3 (prettyPrint := false) "decl" => (axis,fun (pair : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (rawDecl.2 pair j))
local notation3 (prettyPrint := false) "wl" => weightLayout ar (pub 0).val (axis).val

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1400000 in
/-- The first two public scheduling passes on an in-range raw declaration
recover the common history's original cell labels and seven-word deliveries.
This holds for every return, before checking its least coordinate or team loads. -/
theorem pinned_declaration_image (hd : 0 < ar.header.d) {edgeOrd : N.CrossingEdge cell ↪ Fin (dir₀).cableCount}
    {dataOrd : A ↪ Fin (dir₀).deliveryCount}
    (placed : RowPlacement (networkRows N cell recv amount) (fromTables dir₀ (readings m₀) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd))
    (valid : declarationInRange rawDecl) (reg : Bank w)
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg m₀) :
    PhysicalImage wl (powerHeaderImage ar f.dst (readings z.val.2.2)) ar.header.blocks ar.b ar.K ar.h decl
      (meanPackedLabel N cell recv amount (List.finRange ar.cells) ar.n ar.header.d hd) recv amount := by
  obtain ⟨_,_,last,first,_,_,_,read⟩ := labelBoot_pinned pub f ar old fresh gates outputs width off ell mac reg
    m₀ G claims pad rawDecl room.boot room.geometry room.frameSpace room.copied hd room.blocks room.bank room.arena room.labels
  obtain rfl : last=z.val.2.2 := (first.unique_of_deterministic (by decide) z.property).2.2
  obtain ⟨_,lastReg,lastMem,_,_,decoded⟩ := read.complete valid
  have fit : ar.alphabet < 2^w := by
    have low : ar.alphabet ≤ ar.alphabet^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos hd _)
    have stop := room.arena
    obtain ⟨_,_,_,_,_,_,_,_⟩ := ar.writer_order
    omega
  have native := groupImage_pinned pub mac f ar old fresh G.length gates outputs width off ell reg m₀ room.boot
    z.property room.labels room.arena fit room.cells hd axis rawDecl (.ofWords lastReg lastMem) decoded
  exact numbered_directory_image (l := wl) («dir» := dir₀) (before := readings m₀)
    (m := powerHeaderImage ar f.dst (readings z.val.2.2)) (ep := room.labels.endpoints) (n := ar.n)
    (blocks := ar.header.blocks) (b := ar.b) (K := ar.K) (h := ar.h)
    (edgeOrd := edgeOrd) (dataOrd := dataOrd) N cell recv amount room.cells.symm placed hd decl native

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
/-- The eligible raw declarations are independent of the team, substituted
pin, and discarded external bits. The selected native state tests exactly
the common candidate predicate at every in-range header. -/
theorem pinned_allowed_iff (hd : 0 < ar.header.d) {edgeOrd : N.CrossingEdge cell ↪ Fin (dir₀).cableCount}
    {dataOrd : A ↪ Fin (dir₀).deliveryCount}
    (placed : RowPlacement (networkRows N cell recv amount) (fromTables dir₀ (readings m₀) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd))
    (valid : declarationInRange rawDecl) (reg : Bank w)
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg m₀) :
    broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h
        (meanPackedLabel N cell recv amount (List.finRange ar.cells) ar.n ar.header.d hd) recv amount rawDecl ↔
      declaredMinimum rawDecl ∧ capacities (weightLayout ar (pub 0).val index) (teamLayout ar R) X
        (powerHeaderImage ar f.dst (readings z.val.2.2)) := by
  have img := pinned_declaration_image ar f old fresh gates outputs width off ell controls G claims pad rawDecl R X
    room N cell recv amount hd placed valid reg z
  have bound := declarationCapacity_iff (t := teamLayout ar R) (X := X) img
  have ix : (axis).val=index := Nat.mod_eq_of_lt valid.1
  apply and_congr_right
  intro _
  simpa only [ix, weightLayout, teamLayout] using bound.symm

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedHeaderWriterRun
section
/-! # Running the signed writer from the common geometric eligibility test -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing Packing Packing.Directory VPVNP.BurstRAM TeamContraction JointHeader
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights Cube.LabelIndex Cube.MeanChoice Cube.Tally LocalRow
open private loads_congr from OAI.Fused.B0299x2
open scoped Classical

variable {w R X : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w}
  {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ} {pins : Pins.Layout}
  {slotted : Memory w} {base : ℕ} {I : Type*} [Fintype I] {host : I → Fin ar.cells}
  {id : I ↪ ℕ} {width : I → ℕ} (writer : SlottedWriter ar D pp lp pins pub slotted base host id width)
  (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ)
  (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
  (room : PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
    f old fresh gates outputs bitWidth off ell controls G claims pad word R X)
  {dim : ℕ} {P A : Type*} [Fintype A] {bits : P → ℕ}
  (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (size : A → ℕ)
local notation3 (prettyPrint := false) "ram" => ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "dir" => LabelIndex.layout (pub 0).val (readings ram)
local notation3 (prettyPrint := false) "ix" => readCode (ar.n+1) word.1
local notation3 (prettyPrint := false) "axis" => Fin.ofNat (ar.n+1) ix
local notation3 (prettyPrint := false) "decl" => Prod.mk axis (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) =>
  readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "hd" => (Nat.zero_lt_of_lt room.alphabet : 0 < ar.header.d)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange ar.cells) ar.n ar.header.d hd
local notation3 (prettyPrint := false) "wl" => weightLayout ar (pub 0).val ix
local notation3 (prettyPrint := false) "tl" => teamLayout ar R
local notation3 (prettyPrint := false) "input" m => powerHeaderImage ar f.dst (readings m)
local notation3 (prettyPrint := false) "labelTicks" => labelPrefixCost (pub 0).val (readings ram)
local notation3 (prettyPrint := false) "ticks" => ((labelTicks+publicBootCost ar f.dst)+(minimumCost ar.n+
  (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+
  directoryTicks ar (pub 0).val
local notation3 (prettyPrint := false) "charge" => declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv size
local notation3 (prettyPrint := false) "group" => fun j : Fin ar.header.d => TeamNative.owner R charge j.val
local notation3 (prettyPrint := false) "owner" => fun c : ℕ => if h : c < ar.cells then group (label ⟨c,h⟩ axis) else 0

set_option maxHeartbeats 2200000 in
/-- For each permitted raw declaration, execute the physical unsigned scheduling
prefix on this pin. Every actual receiver and symbol uses the same fixed
geometric weight and least-loaded owner. The resulting signed writer receipt
retains the reference directory, including the original live zero-width slots. -/
theorem geometric_header_writers {edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount}
    {dataOrd : A ↪ Fin (dir).deliveryCount}
    (placed : RowPlacement (networkRows N cell recv size) (fromTables dir (readings ram) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd))
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv size word)
    (ref : BankPlacement D pp' lp' I host id width) (same : ∀ k,writer.placement.key k=ref.key k) :
    ∃ es z selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg ram es z selected ∧
      traceCost es ≤ labelTicks ∧ (∀ j<ar.publicBase,readings selected j=readings ram j) ∧
      (∀ j : Fin ar.header.d, TeamNative.owner R ((wl).weight (input selected)) j.val = group j) ∧
      (∀ c : Fin ar.cells, ar.receivingOwner (pub 0).val axis R (input selected) c.val = owner c.val) ∧
      ∃ events endReg out, ∃ W : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg ram events endReg out,
        ReturnedWriters ar D pp' lp' owner decl group pins W ∧
        traceCost events ≤ ticks+writerTicks (D.directory pp' lp').length ar.header.d := by
  have get (p : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg ram) :=
    pinned_allowed_iff ar f old fresh gates outputs bitWidth off ell controls G claims pad word R X room N cell recv
      size hd placed valid reg p
  obtain ⟨es,z,m,run,paid,low,_,events,endReg,out,W,report,bound⟩ :=
    admitted_writers writer f old fresh gates outputs bitWidth off ell controls G claims pad word room valid
      allowed.1 (fun {es z m} run => ((get ⟨(es,z,m),run⟩).mp allowed).2)
  let p : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg ram := ⟨(es,z,m),run⟩
  have image := pinned_declaration_image ar f old fresh gates outputs bitWidth off ell controls G claims pad word
    R X room N cell recv size hd placed valid reg p
  have read : (axis).val=ix := Nat.mod_eq_of_lt valid.1
  let W₀ := weightLayout ar (pub 0).val (axis).val
  have groups (j : Fin ar.header.d) : TeamNative.owner R (W₀.weight (input m)) j.val = group j := by
    apply congrArg firstMinimum
    apply loads_congr
    intro i hi
    have h : i<ar.header.d := hi.trans j.isLt
    exact (image.weight_eq ⟨i,h⟩).trans (by simp only [declarationWeight,dite_eq_left h]; rfl)
  have owners (c : Fin ar.cells) : ar.receivingOwner (pub 0).val axis R (input m) c.val = owner c.val := by
    change TeamNative.owner R (W₀.weight (input m)) (W₀.symbol (input m) c.val) = if h : c.val < ar.cells then group (label ⟨c.val,h⟩ axis) else 0
    rw [dite_eq_left c.isLt]
    rw [image.symbol_eq c]
    exact groups _
  have equal := writer.placement.directory_eq ref same writer.destinations
  refine ⟨es,z,m,run,paid,low,?_,owners,events,endReg,out,W,?_,?_⟩
  · simpa only [W₀,read] using groups
  · apply report.congr_tables equal ref writer.destinations
    · intro c hc
      exact owners ⟨c,hc⟩
    · funext j
      simpa only [W₀,read] using groups j
  · simpa only [←equal] using bound

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedWriterReceipt
section
/-! # The physical return attached to a chosen signed header and pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing Packing Packing.Directory VPVNP.BurstRAM TeamContraction JointHeader
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights Cube.LabelIndex Cube.MeanChoice Cube.Tally LocalRow
open private loads_congr from OAI.Fused.B0299x2
open scoped Classical

/-- One actual signed-prefix execution, including the measured label pass inside the schedule and the
complete writer at this team's own memory. The owners used by its directory are common on live cells. -/
structure HeaderWriterReceipt (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    {R w : ℕ} (representative : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (pins : Pins.Layout) (f : BroadcastFrame)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (reg : Bank w) (mem : Memory w) where
  /-- The actual label-index and interval pass before the group scheduler. -/
  labeling : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg mem
  labelCost : traceCost labeling.val.1 ≤ labelPrefixCost (pub 0).val (readings mem)
  kept : ∀ j < ar.publicBase,readings labeling.val.2.2 j=readings mem j
  groups : ∀ j : Fin ar.header.d,TeamNative.owner R
    ((weightLayout ar (pub 0).val decl.1.val).weight (powerHeaderImage ar f.dst (readings labeling.val.2.2))) j.val=group j
  owners : ∀ c : Fin ar.cells,ar.receivingOwner (pub 0).val decl.1 R
    (powerHeaderImage ar f.dst (readings labeling.val.2.2)) c.val=representative c.val
  /-- The events of the entire native eleven-stage writer. -/
  events : List (TeamRAM.Event w)
  /-- Registers after the last shared-row writer. -/
  endReg : Bank w
  /-- The physical output RAM at that return. -/
  out : Memory w
  /-- The ordered decomposition of these events into the actual writer stages. -/
  history : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg mem events endReg out
  done : ReturnedWriters ar D pp lp representative decl group pins history
  cost : traceCost events ≤ ScheduleClock.rawScheduleTicks ar (pub 0).val f.dst decl.1.val R (D.directory pp lp).length
    (readings mem)

variable {w R X : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w}
  {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ} {pins : Pins.Layout}
  {slotted : Memory w} {base : ℕ} {I : Type*} [Fintype I] {host : I → Fin ar.cells}
  {id : I ↪ ℕ} {width : I → ℕ} (writer : SlottedWriter ar D pp lp pins pub slotted base host id width)
  (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ)
  (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
  (room : PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
    f old fresh gates outputs bitWidth off ell controls G claims pad word R X)
  {dim : ℕ} {P A : Type*} [Fintype A] {bits : P → ℕ}
  (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (size : A → ℕ)
local notation3 (prettyPrint := false) "ram" => ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "dir" => LabelIndex.layout (pub 0).val (readings ram)
local notation3 (prettyPrint := false) "ix" => readCode (ar.n+1) word.1
local notation3 (prettyPrint := false) "axis" => Fin.ofNat (ar.n+1) ix
local notation3 (prettyPrint := false) "decl" => Prod.mk axis (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) =>
  readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "hd" => (Nat.zero_lt_of_lt room.alphabet : 0 < ar.header.d)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange ar.cells) ar.n ar.header.d hd
local notation3 (prettyPrint := false) "wl" => weightLayout ar (pub 0).val ix
local notation3 (prettyPrint := false) "tl" => teamLayout ar R
local notation3 (prettyPrint := false) "input" m => powerHeaderImage ar f.dst (readings m)
local notation3 (prettyPrint := false) "labelTicks" => labelPrefixCost (pub 0).val (readings ram)
local notation3 (prettyPrint := false) "ticks" => ((labelTicks+publicBootCost ar f.dst)+(minimumCost ar.n+
  (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+
  directoryTicks ar (pub 0).val
local notation3 (prettyPrint := false) "charge" => declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv size
local notation3 (prettyPrint := false) "group" => fun j : Fin ar.header.d => TeamNative.owner R charge j.val
local notation3 (prettyPrint := false) "owner" => fun c : ℕ => if h : c < ar.cells then group (label ⟨c,h⟩ axis) else 0

set_option maxHeartbeats 1500000 in
/-- Execute the common broadcast on the true directory-published memory and retain the returned writer. -/
noncomputable def geometricHeaderReceipt {edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount}
    {dataOrd : A ↪ Fin (dir).deliveryCount}
    (placed : RowPlacement (networkRows N cell recv size) (fromTables dir (readings ram) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd))
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv size word)
    (ref : BankPlacement D pp' lp' I host id width) (same : ∀ k,writer.placement.key k=ref.key k)
    (published : Memory w) (after : published=ram) :
    HeaderWriterReceipt ar D pp' lp' owner decl group pins f pub mac reg published := Classical.choice <| by
  subst published
  obtain ⟨ev,lb,selected,run,cost,kept,groups,owners,log,r,mt,W,done,paid⟩ :=
    geometric_header_writers writer f old fresh gates outputs bitWidth off ell controls G claims pad word room
      N cell recv size placed valid allowed ref same
  have ixEq : (axis).val=ix := Nat.mod_eq_of_lt valid.1
  exact ⟨{ labeling := ⟨(ev,lb,selected),run⟩
           labelCost := cost
           kept := kept
           groups := by simpa only [ixEq] using groups
           owners := owners
           events := log
           endReg := r
           out := mt
           history := W
           done := done
           cost := by simpa only [ScheduleClock.rawScheduleTicks,ixEq] using paid }⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPreparedBroadcastAdmission
section
/-! # Exact checked input to the global pinned routing equivalence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots Transmission DiagonalResidueRAM
open CellMacro.Generator PackedHistoryCircuit Crossing _root_.OAI.Computability.BorderVNP.Cube.GroupWeights Cube.MeanChoice Cube.LabelIndex

variable {w n k : ℕ} {pub : Arg → Word w} {baseMac : TeamOpcode.Macros w 8} {gen : Fragment IO}
    {s : Bank w} {initial : Memory w} {trace out saved} (f : BroadcastFrame)
variable (boot : Runs pub (CompactMachine.install gen n baseMac) bootHeader s initial trace out saved) (stable : f.Stable (readings out))
    (positive : (saved f.dst).val ≠ 0)
    (pinRun : (Fin k → Bool) ≃ Pins.Return pub (CompactMachine.install gen n baseMac) (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pinRun v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub (CompactMachine.install gen n baseMac) s initial)
    (readChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {widths : I → ℕ}
    (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
    (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap)
    (R X : ℕ)
    (room : PinnedRawInput (ar := ar) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f old fresh gates outputs width off ell controls G claims pad rawDecl R X)
local notation3 (prettyPrint := false) "published" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "mac" => CompactMachine.install gen n baseMac

local notation3 (prettyPrint := false) "layout₀" => LabelIndex.layout (pub 0).val (readings published)

include P room boot stable positive pinChoices readChoices in
/-- Every simultaneous candidate preparation in particular reaches the complete
lead-team prefix. On its genuine directory that prefix forces both the raw range
and the eligible common declaration, even when its scalar weight later vanishes. -/
theorem prepared_allowed (table : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (v : Fin k → Bool)
    (prep : SignedPreps table pub baseMac gen n _ saved pinRun v) {events : List (TeamRAM.Event w)} {reg : Bank w}
    (directory : Runs pub mac (.seq PrivatePlacement.program Packing.Directory.ISA.program)
      (profile v).val.2.1 (profile v).val.2.2 events reg published)
    {d : ℕ} {Names A : Type*} [Fintype A] {bits : Names → ℕ} (N : Network d Names bits)
    (tile : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (amount : A → ℕ)
    {edgeOrd : N.CrossingEdge tile ↪ Fin (layout₀).cableCount} {dataOrd : A ↪ Fin (layout₀).deliveryCount}
    (placed : RowPlacement (networkRows N tile recv amount) (fromTables layout₀ (readings published) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd)) (hd : 0<ar.header.d) :
    declarationInRange rawDecl ∧ broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h
      (meanPackedLabel N tile recv amount (List.finRange ar.cells) ar.n ar.header.d hd) recv amount rawDecl := by
  obtain ⟨range,least,tr,t,m,run,_,cap⟩ := prepared_raw_guards f boot stable positive pinRun pinChoices profile readChoices
    P old fresh gates outputs width off ell controls G claims pad rawDecl R X room table v prep directory
  have transfer := pinned_allowed_iff ar f old fresh gates outputs width off ell controls G claims pad rawDecl R X
    room N tile recv amount hd placed range reg ⟨(tr,t,m),run⟩
  exact ⟨range,transfer.mpr ⟨least,cap⟩⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end
