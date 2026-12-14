-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0272
import OAI.Computability.BorderVNP.DiagonalCalendarEarnedOriginalReportPoints
import OAI.Fused.W0270
import OAI.Fused.W0213
import OAI.Fused.B0332

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarFrozenRun
section
/-! # The complete physical execution at each selected original pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
set_option cleanup.letToHave false

private def headerSlot (parameters : Array Expr) : MetaM (Option Nat) :=
  parameters.findIdxM? fun x => do
    let ty := (← inferType x).consumeMData
    unless ty.isAppOfArity ``Fact 1 do return false
    let condition := ty.appArg!.consumeMData
    return condition.isAppOf ``LE.le || condition.isAppOf ``Nat.le

private def operatorHeaderSlot (op : Expr) : MetaM (Option Nat) := do
  forallBoundedTelescope (← inferType op) (some 52) (whnfType := true) fun xs _ => headerSlot xs

local elab "runAtOriginalPin%" : term => do
  let raw ← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupReports
  let exec ← mkConstWithLevelParams ``SignedCalendarAt.executionOnStoredOriginalReports
  let earn ← mkConstWithLevelParams ``SignedCalendarAt.earnedStoreOnOriginalReports
  let earnedSlot ← operatorHeaderSlot earn
  let execSlot ← operatorHeaderSlot exec
  forallBoundedTelescope (← inferType raw) (some 52) (whnfType:=true) fun xs _ => do
    let tail ← (xs.extract 50 52).mapM fun x => return (← x.fvarId!.getDecl).userName.eraseMacroScopes
    unless tail == #[`values,`h] do throwError "expected the original table and pin"
    let observation := mkAppN raw xs
    let some sourceSlot ← headerSlot xs | throwError "missing original reader header bound"
    let bound := xs[sourceSlot]!
    let ordinary := xs.extract 0 sourceSlot ++ xs.extract (sourceSlot+1) xs.size
    let calibratedInputs (slot : Option Nat) := match slot with
      | none => ordinary
      | some index => ordinary.extract 0 index ++ #[bound] ++ ordinary.extract index ordinary.size
    let actual := mkAppN earn ((calibratedInputs earnedSlot).push observation)
    let pin := mkAppN exec (((calibratedInputs execSlot).push observation).push actual)
    let ctx ← instantiateLCtxMVars (← getLCtx)
    let .ok result := Kernel.check (← getEnv) ctx pin
      | throwError "the proved original reports do not fit this physical pin"
    unless (← whnfUntil result ``ChosenReader.WiredPinExecution).isSome do
      throwError "expected an unconditional wired pin execution"
    let (claim,program) := ShareCommon.shareCommon' (← mkForallFVars xs result, ← mkLambdaFVars xs pin)
    let level ← getLevel claim
    let sort := mkSort level
    return mkAppN (mkConst ``PSigma.mk [level.succ,level])
      #[sort,mkLambda `Result .default sort (mkBVar 0),claim,program]

set_option Elab.async false in
private noncomputable def originalProgram : (Result : Type 1) ×' Result := runAtOriginalPin%

/-- The original machine supplies every observation used by the native column at this pin. -/
noncomputable def SignedCalendarAt.frozenRun : originalProgram.1 := originalProgram.2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarNativeReaderExists
section
/-! # A realization for each charged reader on the actual calendar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open Diagonal.ExternalSew GridHosts
open scoped Classical BorderVNP.Epoch.Cube


open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
attribute [local instance] portFintype
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8200
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1))
    (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "copies₁" => TeamScales.width (l+1) scales.α
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

include cal oper qpos chargeFit in
/-- The common installed site realizes this reader with all of its true
input pins. The original tensors and positions remain parameters throughout
the native execution and the finite sum. -/
theorem SignedCalendarAt.frozenRealizationExists [Fact (8 ≤ header)]
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) :
    ∃ t inner, Nonempty (reader.Realization t ℓ₁ inner (Wires.Edge r₁ 64 w₁ ec₁ (w₁+1))) := by
  exact ⟨TeamContraction.cutWidth (l+1)+extra₁,Wires.innerWidth (r₁) 64 w₁ ec₁ (w₁+1),
    ⟨cal.realizeIssuedFrozenSites oper.grid qpos position chart reader chargeFit values (fun h =>
    cal.frozenRun oper qpos position chart reader chargeFit values h)⟩⟩

include cal oper qpos chargeFit in
/-- Every charged reader on this attained length has a native realization
with the selected link and original sorter edges. The preceding result is
uniform in the position and initial tensor values. -/
theorem SignedCalendarAt.nativeReaderExists [Fact (8 ≤ header)] :
    ∃ t inner, Nonempty (reader.Realization t ℓ₁ inner (Wires.Edge r₁ 64 w₁ ec₁ (w₁+1))) := by
  let point : (Fin axes → Deck (d₁+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1} := fun _ => ⟨0,by simp⟩
  let blank : (seedBundle (tape₁) axes d₁ (order₁) point copies₁).Tables F := fun _ _ _ => 0
  exact cal.frozenRealizationExists oper qpos point chart reader chargeFit blank

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPaidColumns
section
/-! # The signed native columns and the border stretch lemma -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Filter VPVNP

/-- Each fixed shortening gives one schedule for all sufficiently large
lengths, with the original paid scalars and the scalar entries of one cube.
The field chart and its charged reader are supplied after the threshold. -/
theorem paid_native_columns {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K]
    (G : PaidIdentity F D m) (φ : K →+* F) (q : ℕ) [CharP F q] (hm : 0 < m) :
    ∃ (cube : FixedCube K) (S : StretchSchedule), NativeColumns q G (φ ∘ cube.table) S := by
  obtain ⟨cube,_,S,_,scales,C,p,coeff,A₀,a,B₀,b₀,J,j,b,select⟩ := exists_frozen_execution_calendar G φ q hm
  refine ⟨cube,b.physical,?_⟩
  intro f hf c k
  obtain ⟨addr,pow,lengths⟩ := select 1 f hf c k 1
  filter_upwards [lengths] with n length
  dsimp only
  intro l eqn
  subst n
  obtain ⟨cal,oper⟩ := length
  intro ord common chart
  let : Fact common.p.Prime := ⟨common.prime⟩
  let : Algebra (ZMod common.p) chart.E := ZMod.algebra _ _
  intro _ _ _ reader charged
  let : Fact (8 ≤ (8 : ℕ)) := ⟨le_rfl⟩
  rw [oper.grid.link_eq]
  exact cal.nativeReaderExists oper (by decide) chart reader charged

end Diagonal

namespace ProvedStretch

open Crossing Diagonal Filter MvPolynomial

/-- The algebraic closure of the scalar field satisfies the border stretch
implication for each fixed paid shortening. -/
theorem over_field (K : Type) [Field K] (q : ℕ) [CharP K q] : Rate.PrimeFieldStretch K := by
  apply Rate.primeFieldStretch_of_native_columns K q
  intro D hD m hm G
  let : NeZero D := ⟨by omega⟩
  obtain ⟨cube,S,cols⟩ := paid_native_columns G (algebraMap K (AlgebraicClosure K)) q hm
  exact ⟨Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width,inferInstance,
    algebraMap K (AlgebraicClosure K) ∘ cube.table,S,cols⟩

/-- Theorem 3.2 in the ground-field image closure, from the original
profile shortening of Section 3.1. -/
theorem profile (K : Type) [Field K] (q : ℕ) [CharP K q]
    (shortening : HasProfileShortening (AlgebraicClosure K)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^ε) ≤
      groundBorderSize n (map (Int.castRingHom (AlgebraicClosure K)) (Pstar n)) :=
  (Rate.primeFieldStretch_iff_profile K).mp (over_field K q) shortening

/-- The characteristic-zero prime field used in the uniform rate transfer. -/
theorem rational : Rate.PrimeFieldStretch ℚ := over_field ℚ 0

/-- The positive-characteristic prime fields used in the same transfer. -/
theorem prime (p : ℕ) (hp : p.Prime) : letI : Fact p.Prime := ⟨hp⟩; Rate.PrimeFieldStretch (ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  exact over_field (ZMod p) p

end ProvedStretch

end BorderVNP
end Computability
end OAI
end
