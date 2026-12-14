-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0157
import OAI.Fused.W0126
import OAI.Fused.W0141
import OAI.Fused.W0057
import OAI.Fused.B0363x0
import OAI.Fused.B0364
import OAI.Fused.W0151
import OAI.Fused.W0095
import OAI.Fused.W0094
import OAI.Fused.W0138
import OAI.Computability.BorderVNP.DiagonalScheduledVisitFinish
import OAI.Fused.W0106
import OAI.Fused.B0374x1
import OAI.Fused.W0101
import OAI.Fused.W0045
import OAI.Fused.W0148
import OAI.Fused.W0071
import OAI.Fused.W0019
import OAI.Fused.W0118
import OAI.Fused.W0043
import OAI.Computability.BorderVNP.DiagonalSignedReportEntry
import OAI.Fused.W0147
import OAI.Fused.B0374x0
import OAI.Fused.W0076

-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenPrefixFinishCalibration
section
/-! # The selected signed finish fits the original reader and real geometry directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open DiagonalTallyAllocation BorderVNP.Cube

/-- Length-only data for the positive finish, common to all teams, histories
and private outcomes. The two directory bounds reach the packet base because
the installed problem may read that bank after the sparse instruction. -/
structure Layout.FinishAddresses (task : Layout) (initial : StartupArena)
    (ctl reserve axes groups cap width w query guesses gates : ℕ) : Prop where
  endFit : task.endAddress w query guesses gates < 2^w
  position : initial.next ≤ task.cube.header.header
  headerSize : initial.header = PositiveFields.width reserve axes groups cap task.cube.teams task.dim width
  widthFit : width ≤ w
  wordPos : 0<w
  reportDim : task.dim<2^w
  teamsFit : task.cube.teams<2^w
  place : task.SparsePlacement initial.frame ctl
  sortedHi : task.p.sorted+task.p.padded ≤ task.cube.header.packetBase
  ctlHi : ctl+37 ≤ task.cube.header.packetBase
  reportWidth : task.p.report.countWidth = w
  digitsFit : Tally.argumentWidth task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s = task.p.report.cubeWidth
  vertices : task.cube.vertexCap = task.p.report.vertices
  idFit : ∀ e, task.id e < task.p.report.gadgets
  controlAbove : initial.next ≤ ctl
  geometryAbove : initial.next ≤ task.p.sorted

end RoutingISA.SignedTaskArena

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP VPVNP.BurstRAM
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

open PackedHistoryCircuit PackedHistoryCircuit.TerminalCells CellPacketGeometry Packing.RoutingOutputs VPVNP.VerifierNetwork

/-- One length threshold certifies the true signed call and finish addresses
of every admitted reader on the frozen installation. The public header and
the gate ceiling are fixed before an individual report return is chosen. -/
theorem JointSchedule.eventually_frozen_finish_addresses (φ : K →+* F) (q : ℕ)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let W := b.physical.word n
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let reserve := SeedPlan.profileReserve r n
      let symbols := alphabet s.α n
      let X := (R+1)*exterior ((s.τ:ℝ)/5) r n
      let cap := declarationCap cube.pred symbols (blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1)))
        cube.b cube.h cube.width
      let lim := f (adviceScale b.σ b.ρ n)
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r W W W (lim+6)), reader.charge≤c*(lim+1)^k →
        let par := pairedTableParameters (l+1) size
        let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
        let len := PositiveFields.width reserve cube.pred symbols cap (R+1) (par+scalars) W
        let initial : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        let query := Fintype.card (Board.Physical par (lim+6) W (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
        let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
        ∀ (desc U degree field live p d depth chunks : ℕ),
          let ceiling := geometryGateCeiling U degree r n
          let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
          let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
          let cables := (boundary S start T).edges+4*((R+1)*V)
          let ordinary := signedGridOutputCount cables cells entries live 37 (Total p d)
          let outputs := ordinary+(2^depth+2^depth)
          let dest := Allocation.dest (initial.next+7*dir.candidates) reserve ceiling outputs field
          let ctl := controlsBase dest cables cells entries live
          let startWords := Retained.packetBase dest cables cells entries live 37
          let dirs := GeometryDirectories.published startWords p d (cells+1) chunks ctl (Total p d) depth
          let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs
          ∀ {Input History Port : Type} [Fintype Input] [Fintype History] [Fintype Port] {active : ℕ}
            (hist : Frame (Input ⊕ History) (Port ⊕ Unit)) (order : History ≃ Fin active) (fit : active ≤ reserve)
            (emit : Frame ((Input ⊕ Fin reserve) ⊕ Port) (Fin outputs × Fin field)) (x : Input → Bool),
            1 ≤ field → NativeGeometryReceipt U degree n r W (R+1) V entries hist order fit emit x →
            task.FinishAddresses initial ctl reserve cube.pred symbols cap W W query guesses reader.gates := by
  obtain ⟨_,_,calibrated⟩ := b.eventually_frozen_signed_task cube φ q f hf c k headerFactor
  filter_upwards [calibrated] with n selected
  intro l index r R W link lit start V T entries reserve symbols X cap lim seed size ord common chart _ _
    reader charged par scalars len initial query guesses desc U degree field live p d depth chunks
    ceiling dir cells cables ordinary outputs dest ctl startWords dirs task Input History Port _ _ _ active
    hist order fit emit x fieldPos receipt
  have outputRoom : GeometryAdviceRate.packetWords ceiling reserve outputs field*W ≤ r*width n (95/100:ℝ) :=
    (Nat.le_add_left ..).trans receipt.2.2.2
  have measured := selected l index seed chart reader charged desc ceiling outputs field dirs fieldPos outputRoom
  have endFit : task.endAddress W query guesses reader.gates < 2^W := measured.2.1
  have bounds := task.finish_word_room endFit
  obtain ⟨place,sortBound,ctlBound⟩ := Retained.signed_finish_directories task initial dir.candidates
    reserve ceiling entries live p d depth field W chunks rfl rfl rfl le_rfl
  have fromFresh : initial.next+7*dir.candidates ≤ dest := by dsimp only [dest,Allocation.dest,Allocation.temp]; omega
  have controlAbove : initial.next ≤ ctl := ((Nat.le_add_right ..).trans fromFresh).trans
    (by dsimp only [ctl,controlsBase,bases]; omega)
  have geometryAbove : ctl ≤ task.p.sorted := by
    change ctl ≤ (ctl+37)+(2^p+2^p)
    exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  exact ⟨endFit,measured.2.2.1,rfl,le_rfl,bounds.1,bounds.2.1,bounds.2.2.1,
    place,sortBound,ctlBound,rfl,rfl,rfl,
    fun e => (Fintype.equivFin (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width) (.inr e)).isLt,
    controlAbove,controlAbove.trans geometryAbove⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenSignedPostWindows
section
/-! # Post-call capacities of the selected signed geometry and reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP VPVNP.BurstRAM
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

open PackedHistoryCircuit PackedHistoryCircuit.TerminalCells CellPacketGeometry Packing.RoutingOutputs VPVNP.VerifierNetwork

/-- At one length threshold, every admitted chart and frozen signed emitter
has the same public and local work windows. The capacities refer to the
actual task above its appended bank packet, including the separate reader
and the report widths of that chosen chart. -/
theorem JointSchedule.eventually_frozen_signed_post_windows (φ : K →+* F) (q : ℕ)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor U degree lg : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let W := b.physical.word n
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let reserve := SeedPlan.profileReserve r n
      let symbols := alphabet s.α n
      let X := (R+1)*exterior ((s.τ:ℝ)/5) r n
      let cap := declarationCap cube.pred symbols (blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1)))
        cube.b cube.h cube.width
      let lim := f (adviceScale b.σ b.ρ n)
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r W W W (lim+6)), reader.charge≤c*(lim+1)^k →
        let par := pairedTableParameters (l+1) size
        let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
        let len := PositiveFields.width reserve cube.pred symbols cap (R+1) (par+scalars) W
        let initial : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        let query := Fintype.card (Board.Physical par (lim+6) W (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
        let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
        ∀ (desc field live p d depth chunks : ℕ),
          let ceiling := geometryGateCeiling U degree r n
          let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
          let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
          let cables := (boundary S start T).edges+4*((R+1)*V)
          let ordinary := signedGridOutputCount cables cells entries live 37 (Total p d)
          let outputs := ordinary+(2^depth+2^depth)
          let dest := Allocation.dest (initial.next+7*dir.candidates) reserve ceiling outputs field
          let ctl := controlsBase dest cables cells entries live
          let startWords := Retained.packetBase dest cables cells entries live 37
          let dirs := GeometryDirectories.published startWords p d (cells+1) chunks ctl (Total p d) depth
          let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs
          ∀ {Input History Port : Type} [Fintype Input] [Fintype History] [Fintype Port] {active : ℕ}
            (hist : Frame (Input ⊕ History) (Port ⊕ Unit)) (order : History ≃ Fin active) (fit : active ≤ reserve)
            (emit : Frame ((Input ⊕ Fin reserve) ⊕ Port) (Fin outputs × Fin field)) (x : Input → Bool),
            1 ≤ field → NativeGeometryReceipt U degree n r W (R+1) V entries hist order fit emit x →
            task.FinishAddresses initial ctl reserve cube.pred symbols cap W W query guesses reader.gates ∧
            task.FinishWindows r W p d (Nat.clog 2 (r*(2*l+1)+1)) (exterior ((s.τ:ℝ)/5) r n)
              ⌈RoutingISA.Evaluator.publicWork (cube.pred+1) s.α r n (R+1)⌉₊
              ⌈RoutingISA.Evaluator.localWork (cube.pred+1) lg s.α ((s.τ:ℝ)/5) r n (R+1)⌉₊ reader.charge := by
  filter_upwards [b.eventually_startup_post_rates (aux:=φ ∘ cube.table) (q:=q) cube f hf c k,
    b.eventually_frozen_finish_addresses cube φ q f hf c k headerFactor,eventually_ge_atTop 1] with n rates addresses hn
  intro l index r R W link lit start V T entries reserve symbols X cap lim seed size ord common chart _ _
    reader charged par scalars len initial query guesses desc field live p d depth chunks
    ceiling dir cells cables ordinary outputs dest ctl startWords dirs task Input History Port _ _ _ active
    hist order fit emit x fieldPos receipt
  have room := addresses l index seed chart reader charged desc U degree field live p d depth chunks
    hist order fit emit x fieldPos receipt
  let axes := Fintype.card (Epoch.Cube D)
  have cost := rates l index chart reader charged
    (Allocation.stop (initial.next+7*dir.candidates) reserve ceiling outputs field W) X
    cells cables dir.candidates reserve entries (DeckGrid.seedSiteCapacity n r axes (start-1))
    (headerFactor*logWidth r n)
    (BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r axes (start-1) (Fintype.card (DeckGrid.Direction axes))))
    (cube.cubeID G) dirs
  let bits := Nat.clog 2 (r*(2*l+1)+1)
  have slots : task.cube.teams*(task.p.parameters*bits) ≤ r := cost.1
  have emitted : Total p d ≤ outputs :=
    ((((Nat.le_add_left (Total p d) 37).trans (Nat.le_add_left ..)).trans (Nat.le_add_left ..)).trans
      (Nat.le_add_left ..)).trans (Nat.le_add_right ..)
  have ξle : (s.τ:ℝ)/5≤1 := by linarith [s.tau_small,s.alpha_small]
  have caps := RoutingISA.Evaluator.ScheduleClock.post_window_capacities (a:=cube.pred+1) (D:=lg) (α:=s.α) (ξ:=(s.τ:ℝ)/5)
    hn (stretch_one b.ρ n) (Nat.succ_pos R) ξle room.wordPos fieldPos emitted receipt.2.2.2 slots
  exact ⟨room,slots,cost.2,caps.1,caps.2.1,caps.2.2⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenReportSupplyStride
section
/-! # The returned source word and real report tail fit a single frozen cell bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open TeamScales DiagonalTallyCellReports Packing
open scoped BigOperators

private theorem groupWeight_le_total {J C : ℕ} (home : Fin J → Fin C) (source : Fin J → ReportBundle) (c : Fin C) :
    weightedCopies ((BundleDirectory.sourceRows home c.val).map source) ≤ ∑ j, (source j).useCount := by
  let f := fun j => (source j).useCount
  have sub : (BundleDirectory.sourceRows home c.val).Sublist (List.finRange J) := List.filter_sublist
  have charge := (sub.map f).sum_le_sum (fun x _ => Nat.zero_le x)
  simpa only [weightedCopies,List.map_map,Function.comp_def,List.finRange,List.map_ofFn,List.sum_ofFn,f] using charge

/-- A single receiving team's source report fits its actual cell stride.
Only the immutable original bundle roster is counted when bounding one
bucket of locally observed multiplicities. -/
theorem Layout.FinishWindows.reportSupplyStride {t : Layout} {r w p d expBits X P L reader n J : ℕ}
    (windows : t.FinishWindows r w p d expBits X P L reader) (hr : 1≤r) (hn : 1≤n)
    (word : t.p.report.countWidth=w) (uses : t.p.report.uses=t.cube.teams*(t.p.parameters*expBits))
    (stride : 3*(r*n)^2+1 ≤ t.cube.cellStride) (source : Fin J → ReportBundle)
    (home : Fin J → Fin t.cube.cells) (expanded : ∑ j,(source j).useCount ≤ t.p.report.uses)
    (m : ℕ → ℕ) (offsets : ℕ) (c : Fin t.cube.cells)
    (supplied : m (offsets+2*t.cube.cables+c.val) ≤ TeamScales.width n (1/5:ℝ)) :
    m (offsets+2*t.cube.cables+c.val) +
      (t.p.report.gadgets*t.p.report.countWidth + weightedCopies ((BundleDirectory.sourceRows home c.val).map source)) ≤ t.cube.cellStride := by
  have small : TeamScales.width n (1/5:ℝ) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ)) (by norm_num : (1/5:ℝ)≤1)).trans_eq (Real.rpow_one _))
  have dim : t.p.report.gadgets ≤ t.dim+1 := (Nat.le_add_left ..).trans (Nat.le_succ _)
  have rectangle := windows.rectangle
  have counts : t.p.report.gadgets*t.p.report.countWidth ≤ r := by
    rw [word]
    calc
      _ ≤ (t.dim+1)*(w+1) := Nat.mul_le_mul dim (Nat.le_succ _)
      _ ≤ (512*(t.cube.teams+1))*((t.dim+1)*(w+1)) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = 512*(t.cube.teams+1)*(t.dim+1)*(w+1) := by ring
      _ ≤ _ := (Nat.le_add_right ..).trans rectangle
  have bits := (groupWeight_le_total home source c).trans (expanded.trans (uses ▸ windows.slots))
  have square := Nat.le_self_pow (by decide : 2≠0) (r*n)
  have size := (Nat.le_mul_of_pos_left n hr).trans square
  have batches := (Nat.le_mul_of_pos_right r hn).trans square
  omega

end RoutingISA.SignedTaskArena

namespace Diagonal

open Crossing Branch Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open RoutingISA RoutingISA.SignedTaskArena GeometryAdvice TeamScales TeamContraction.ProcessorSlots
open DiagonalTallyCellReports
open scoped BigOperators

variable {F K : Type} [Field F] [Field K] {D M : ℕ} [NeZero D] {G : PaidIdentity F D M}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

/-- The selected arena's width, global occurrence capacity and cell stride
are exactly those used by the emitted local allocation. The threshold data
and original roster suffice for arbitrary receiving memory. -/
theorem JointSchedule.frozenSignedTask_reportSupplyStride (n l size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories) (hn : 1≤n) :
    let r := stretch b.ρ n
    let w := b.physical.word n
    let expBits := Nat.clog 2 (r*(2*l+1)+1)
    let task := b.frozenSignedTask cube n l size headerFactor initial dir profile ceiling outputs field dirs
    ∀ {p d X P L reader J : ℕ}, task.FinishWindows r w p d expBits X P L reader →
      ∀ (source : Fin J → ReportBundle) (home : Fin J → Fin task.cube.cells),
      (∑ j,(source j).useCount) ≤ task.p.report.uses → ∀ (m : ℕ → ℕ) (offsets : ℕ) (c : Fin task.cube.cells),
      m (offsets+2*task.cube.cables+c.val) ≤ TeamScales.width n (1/5:ℝ) →
      m (offsets+2*task.cube.cables+c.val) +
        (task.p.report.gadgets*task.p.report.countWidth + weightedCopies ((BundleDirectory.sourceRows home c.val).map source)) ≤ task.cube.cellStride := by
  intro r w expBits task p d X P L reader J windows source home expanded
  exact windows.reportSupplyStride (stretch_one b.ρ n) hn rfl rfl le_rfl source home expanded

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedPrefixAssembly
section
/-! # Building a positive-prefix finish from its returned source reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena RoutingISA.Evaluator FiniteEvaluator NativeAssignments
open scoped BigOperators Classical

open CompactMachine CellMacro.Generator

variable {D w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {gen : Fragment IO} {n : ℕ} (S : PositiveTeam sa.id gen n w) (pr : S.Prefix) (control fieldWidth bodyCap : ℕ)
set_option quotPrecheck false
set_option autoImplicit false
local notation "pub" => S.pub
local notation "mac" => install gen n S.routines
local notation "visited" => prefixVisits S pr
local notation "reportL" => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local notation "nteams" => sa.cube.teams
variable {cell : N.Site → Fin sa.cube.cells}
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (rc : ReceivedRows (fun _ : Fin sa.cube.teams => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (t : Fin sa.cube.teams)

local notation "cursor" => sa.after.reportCursor
local notation "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local notation "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local notation "raw" => rawAddress A reserve axes groups cap


set_option synthInstance.maxSize 4000
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

open SignedPrep

/-- Assemble the selected-team hardware record from the original returned
report cut, the immutable boot and owned deck, the measured public allocation
and the six scalar observations of the native report frame. -/
noncomputable def PrefixFinishRun.ofReportCut
    (src : ∀ u : Fin nteams, ReportAssignments (rc.cells u)) {description : ℕ}
    (cut : ReportArgumentCut (visited).reports (src t) cursor description)
    (bankControl : ℕ) (axis : Fin (sa.cube.n+1))
    (alloc : ReportAllocation sa.before sa.after (sa.cube.cellWriter (pub 0).val bankControl axis)
      reportL (rc.cells t) cursor)
    (sameFrame : (pub 0).val=A.frame)
    (header : HeaderSeed sa p pub raw t.val (visited).arguments.val.2.2)
    (deck : CubePacket.WordPrepared X sa.id pub (visited).owned.val.2.2)
    (inputs : OpenSuffix.Inputs)
    (openFields : OpenSuffix.Ready inputs (pub 0).val (readings (visited).owned.val.2.2) w ∧
      OpenSuffix.Placement inputs sa.cube sa.before (pub 0).val (readings (visited).owned.val.2.2))
    (markBounds : ∀ c∈rc.cells t, ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (offsets ctl live ports query guesses gates : ℕ)
    (addresses : sa.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (report : let bank := readings (visited).reports.val.2.2
      (FragmentRows.Layout.fromFrame (pub 0).val bank).Fits w bank ∧ bank ((pub 0).val+92)=ctl ∧
      (∀ i : Fin 37, bank (ctl+i.val)=sa.controls i.val) ∧
      (FragmentRows.Layout.fromFrame (pub 0).val bank).host.count=sa.cube.cables ∧
      bank ((pub 0).val+9) ≤ sa.cube.maxRows ∧ bank ((pub 0).val+11)=sa.cube.cells)
    {Orig : Type} (placed : ℕ → CellPacket.Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac (visited).reports.val.2.1
      (visited).reports.val.2.2).symm (visited).arguments
      ∃ input : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2, ScheduleClock.ProducedRoster sa
        (sa.controlRows t.val (pub 0).val offsets ctl live ports) (readings parts.1.val.2.2) placed geom extra input)
    (codes : ∀ e,sa.id e=(id e).val) :
    PrefixFinishRun sa S pr control fieldWidth bodyCap id team a rc t
      (fun u => (reportAssignmentEquiv (rc.cells u)).symm (src u)) A p := by
  have placement : sa.SparsePlacement (pub 0).val ctl := sameFrame.symm ▸ addresses.place
  have count : (X).frame.count ≤ sa.p.report.vertices :=
    (CubeAllocation.team_count sa.cube (data).axis (Fin.val ∘ team) t.val).trans_eq addresses.vertices
  exact ⟨sa.cube.cellWriter (pub 0).val bankControl axis,description,cut.seed,cut.chosen,alloc,rfl,rfl,rfl,
    sameFrame,header,deck,
    inputs,openFields.2,openFields.1,addresses.wordPos,addresses.reportDim.le,addresses.reportWidth.le,
    markBounds,offsets,ctl,live,ports,placement.primary,addresses.sortedHi,placement.beforeControl,
    addresses.ctlHi,query,guesses,gates,placement,report.1,report.2.1,report.2.2.1,report.2.2.2.1,
    report.2.2.2.2.1,report.2.2.2.2.2,Orig,placed,geom,extra,production,codes,count,addresses.digitsFit.le,
    addresses.headerSize,addresses.position,addresses.endFit,addresses.teamsFit,addresses.widthFit⟩

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOwnedPrefixAssembly
section
/-! # Preserving the owned header through the selected report and sparse calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena RoutingISA.Evaluator FiniteEvaluator NativeAssignments
open scoped BigOperators Classical

open CompactMachine CellMacro.Generator

variable {D w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {gen : Fragment IO} {n : ℕ} (S : PositiveTeam sa.id gen n w) (pr : S.Prefix) (control fieldWidth bodyCap : ℕ)
set_option quotPrecheck false
set_option autoImplicit false
local notation "pub" => S.pub
local notation "mac" => install gen n S.routines
local notation "visited" => prefixVisits S pr
local notation "reportL" => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local notation "nteams" => sa.cube.teams
variable {cell : N.Site → Fin sa.cube.cells}
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (rc : ReceivedRows (fun _ : Fin sa.cube.teams => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (t : Fin sa.cube.teams)

local notation "cursor" => sa.after.reportCursor
local notation "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local notation "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local notation "raw" => rawAddress A reserve axes groups cap


set_option synthInstance.maxSize 4000
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

open SignedPrep

/-- Starting at the actual owned cube and header, execute the selected
control, report and sparse argument programs. Their protected-memory bounds
supply the header at the return where the signed tally consumes it. -/
noncomputable def PrefixFinishRun.ofOwnedCut
    (src : ∀ u : Fin nteams, ReportAssignments (rc.cells u)) {description : ℕ}
    (cut : ReportArgumentCut (visited).reports (src t) cursor description)
    (offsets ctl live ports bundles bits₀ : ℕ)
    (owner : Fin bundles → Fin sa.cube.cells) (headers : Fin bundles → Packing.BottomReports.BundleHeader)
    (axis : Fin (sa.cube.n+1))
    (alloc : ReportAllocation sa.before sa.after (sa.cube.cellWriter (pub 0).val ctl axis)
      reportL (rc.cells t) cursor)
    (sameFrame : (pub 0).val=A.frame)
    (header : HeaderSeed sa p pub raw t.val (visited).owned.val.2.2)
    (deck : CubePacket.WordPrepared X sa.id pub (visited).owned.val.2.2)
    (openFields : OpenSuffix.Ready (sa.openInputs t.val (pub 0).val offsets ctl live ports bundles bits₀ owner headers) (pub 0).val (readings (visited).owned.val.2.2) w ∧
      OpenSuffix.Placement (sa.openInputs t.val (pub 0).val offsets ctl live ports bundles bits₀ owner headers) sa.cube sa.before (pub 0).val (readings (visited).owned.val.2.2))
    (markBounds : ∀ c∈rc.cells t, ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : sa.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (report : let bank := readings (visited).reports.val.2.2
      (FragmentRows.Layout.fromFrame (pub 0).val bank).Fits w bank ∧ bank ((pub 0).val+92)=ctl ∧
      (∀ i : Fin 37, bank (ctl+i.val)=sa.controls i.val) ∧
      (FragmentRows.Layout.fromFrame (pub 0).val bank).host.count=sa.cube.cables ∧
      bank ((pub 0).val+9) ≤ sa.cube.maxRows ∧ bank ((pub 0).val+11)=sa.cube.cells)
    {Orig : Type} (placed : ℕ → CellPacket.Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac (visited).reports.val.2.1
      (visited).reports.val.2.2).symm (visited).arguments
      ∃ input : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2, ScheduleClock.ProducedRoster sa
        (sa.controlRows t.val (pub 0).val offsets ctl live ports) (readings parts.1.val.2.2) placed geom extra input)
    (codes : ∀ e,sa.id e=(id e).val) :
    PrefixFinishRun sa S pr control fieldWidth bodyCap id team a rc t
      (fun u => (reportAssignmentEquiv (rc.cells u)).symm (src u)) A p := by
  have placement : sa.SparsePlacement (pub 0).val ctl := sameFrame.symm ▸ addresses.place
  let input := production.choose
  have issued := production.choose_spec
  have kept := ScheduleClock.keptToCalls_on_visits owner headers A visited axis openFields.2 openFields.1
    cut.seed alloc placement report.1 report.2.1 report.2.2.1 report.2.2.2.1 report.2.2.2.2.1
    report.2.2.2.2.2 addresses.endFit addresses.position addresses.controlAbove addresses.geometryAbove
    placed geom extra input issued
  rw [SignedPrep.visitsEquiv_outState] at kept
  have copied := kept.headerSeed p sameFrame addresses.headerSize header
  exact ofReportCut sa S pr control fieldWidth bodyCap id team a rc t A p src cut ctl axis alloc sameFrame
    copied deck _ openFields markBounds offsets ctl live ports query guesses gates addresses report
    placed geom extra ⟨input,issued⟩ codes

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidatePrefixRun
section
/-! # Finishing the original positive prefix from a returned candidate’s frozen controls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena RoutingISA.Evaluator FiniteEvaluator NativeAssignments
open scoped BigOperators Classical

open CompactMachine CellMacro.Generator

variable {D w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {gen : Fragment IO} {n : ℕ} (S : PositiveTeam sa.id gen n w) (pr : S.Prefix) (control fieldWidth bodyCap : ℕ)
set_option quotPrecheck false
set_option autoImplicit false
local notation "pub" => S.pub
local notation "mac" => install gen n S.routines
local notation "visited" => prefixVisits S pr
local notation "reportL" => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local notation "nteams" => sa.cube.teams
variable {cell : N.Site → Fin sa.cube.cells}
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (rc : ReceivedRows (fun _ : Fin sa.cube.teams => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (t : Fin sa.cube.teams)

local notation "cursor" => sa.after.reportCursor
local notation "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local notation "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local notation "raw" => rawAddress A reserve axes groups cap


set_option synthInstance.maxSize 4000
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

open SignedPrep

/-- A frozen candidate already stores the actual selected controls and pointer
on the owned return. It therefore needs only the three original frame sizes
to continue its own emitted reports, cell arguments and tally. -/
noncomputable def PrefixFinishRun.ofCandidateOpen
    (src : ∀ u : Fin nteams, ReportAssignments (rc.cells u)) {description : ℕ}
    {sourceCursor : ReportCursor} (cut : ReportArgumentCut (visited).reports (src t) sourceCursor description)
    (offsets ctl live ports bundles bits₀ : ℕ)
    (owner : Fin bundles → Fin sa.cube.cells) (headers : Fin bundles → Packing.BottomReports.BundleHeader)
    (axis : Fin (sa.cube.n+1))
    (alloc : ReportAllocation sa.before sa.after (sa.cube.cellWriter (pub 0).val ctl axis)
      reportL (rc.cells t) cursor)
    (sameFrame : (pub 0).val=A.frame)
    (header : HeaderSeed sa p pub raw t.val (visited).owned.val.2.2)
    (deck : CubePacket.WordPrepared X sa.id pub (visited).owned.val.2.2)
    {base : ℕ} {supplied : Fin sa.cube.cells → ℕ} {initial : ℕ → ℕ}
    (frozen : TeamContraction.FrozenControlEntry sa (sa.openInputs t.val base offsets ctl live ports bundles bits₀ owner headers)
      base (pub 0).val ctl offsets w supplied initial (readings (visited).owned.val.2.2))
    (controlEnd : ctl+37 ≤ sa.cube.header.header) (controlAt : control=ctl)
    (markBounds : ∀ c∈rc.cells t, ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : sa.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (scalars : let m := readings (visited).owned.val.2.2
      m (base+7)=sa.cube.cables ∧ m (base+9) ≤ sa.cube.maxRows ∧ m (base+11)=sa.cube.cells)
    {Orig : Type} (placed : ℕ → CellPacket.Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac (visited).reports.val.2.1
      (visited).reports.val.2.2).symm (visited).arguments
      ∃ input : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2, ScheduleClock.ProducedRoster sa
        (sa.controlRows t.val (pub 0).val offsets ctl live ports) (readings parts.1.val.2.2) placed geom extra input)
    (codes : ∀ e,sa.id e=(id e).val) :
    PrefixFinishRun sa S pr control fieldWidth bodyCap id team a rc t
      (fun u => (reportAssignmentEquiv (rc.cells u)).symm (src u)) A p := by
  have baseEq := frozen.frame
  subst base
  have restored := cut.header_on_frozen_control sa owner headers (visited).controls (visited).reports
    header frozen controlEnd controlAt alloc rfl scalars.1 scalars.2.1 scalars.2.2
  exact ofOwnedCut sa S pr control fieldWidth bodyCap id team a rc t A p src restored.choose
    offsets ctl live ports bundles bits₀ owner headers axis alloc sameFrame header deck ⟨frozen.ready,frozen.placement⟩
    markBounds query guesses gates addresses restored.choose_spec.2 placed geom extra production codes

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointScheduledPost
section
/-! # The actual owned lookup, header and sampled scanner in a joint private return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP VPVNP.BurstRAM FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyRAM DiagonalTallyMaterialize BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Physical
open BorderVNP.Cube.Padding.Banks TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open TeamContraction.JointHeader.PositiveFields ScheduleClock Crossing TeamScales CellPacketGeometry
open RoutingISA.Transmission RoutingISA.CompactMachine CellMacro.Generator Diagonal.Layout
open Diagonal.ExternalSew.Fragments Routing Cube.Scatter Cube.TeamRows Cube.Scatter.Assignment
open DiagonalTallyPacketEmit SignedTaskArena
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

variable {w R n : ℕ} (a : SignedTaskArena.Layout) (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (active : JointPrefix a.id U) (teamCount : a.cube.teams=R+1) (teamSlot : Fin (R+1))
    (offsets ctl live ports : ℕ)
local notation3 (prettyPrint := false) "asTeam" => Fin.cast teamCount.symm teamSlot
local notation3 (prettyPrint := false) "pub" => (U teamSlot).pub
local notation3 (prettyPrint := false) "mac" => install SparseExterior.driver n (U teamSlot).routines
local notation3 (prettyPrint := false) "V" => visits a.id U (active teamSlot)

variable {r t pins link inner : ℕ} {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    {pin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {placeOwner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {hist : Fin (R+1) → TeamHistory w} {locations : Fin (R+1) → Pins.Layout}
    {f₀ : ReturnedDelivery G pin ext wire D pp lp placeOwner origin stride hist locations}
    {g : SharedRows.Layout} {beforeOwned : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {group : Fin a.cube.header.d → Fin (R+1)}
    {owners : (Packet a.cube.n a.cube.header.d a.cube.header.blocks → Selector a.cube.n a.cube.K a.cube.h) →
      Fin a.cube.header.d → Fin (R+1)} {template : DiagonalTallyPacketEmit.Frame} {rowCount : ℕ}
    (writers : SharedWriters f₀ g beforeOwned)
    (symbols : SymbolFrame g (beforeOwned anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f₀ g beforeOwned a.cube decl group template a.id rowCount (visitedOwnedScans (ar:=a.cube) (fun i => visits a.id U (active i))))
    {route : NativeAssignments.Routed (b := a.cube.b) (s := a.cube.s) owners}
    (receipt : ObservedOwned a.cube decl group (visitedOwnedScans (ar:=a.cube) (fun i => visits a.id U (active i))) owners (f₀.receivedRows g group) route)
    (demand : ℕ)
local notation3 (prettyPrint := false) "owner" => Fin.valEmbedding ∘ owners route.1
local notation3 (prettyPrint := false) "A" => bankData route.2 a.cube.header.packetBase a.cube.singleBank
local notation3 (prettyPrint := false) "X" => gadgetLookup a pub owner teamSlot.val demand A
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "ctrl" => a.controlRows teamSlot.val head offsets ctl live ports
local notation3 (prettyPrint := false) "parts" => (argumentVisitsEquiv pub mac (V).reports.val.2.1 (V).reports.val.2.2).symm (V).arguments
variable {Site E I Operand P : Type} [Fintype P] [Fintype Operand] {description p d B : ℕ}
    {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
    {recv : Operand → Fin a.cube.cells} {incoming : Operand → ℕ} {assigned : ℕ → ℕ}
    (src : SparseCallInput ((U teamSlot).pub) (sparseMemory a.id U (active teamSlot)))
    {f : FragmentRows.Layout} {routed : ℕ → ℕ}
    (S : SparseReportSources Site E I P a.cube decl label recv incoming assigned teamSlot.val description p d
      a.cube.teams a.p.parameters B src f routed (a.controlRows teamSlot.val ((U teamSlot).pub 0).val offsets ctl live ports)
      (readings ((argumentVisitsEquiv (U teamSlot).pub (install SparseExterior.driver n (U teamSlot).routines)
        (visits a.id U (active teamSlot)).reports.val.2.1 (visits a.id U (active teamSlot)).reports.val.2.2).symm
        (visits a.id U (active teamSlot)).arguments).1.val.2.2))
local notation3 (prettyPrint := false) "rs" => S.reportRows (team := teamSlot)
local notation3 (prettyPrint := false) "L" => S.layout
local notation3 (prettyPrint := false) "weights" => LocalRow.weightLayout a.cube head (A).axis.val
local notation3 (prettyPrint := false) "teams" => LocalRow.teamLayout a.cube R

variable {bundles b : ℕ} (bundleOwner : Fin bundles → Fin a.cube.cells)
    (bundleHeader : Fin bundles → Packing.BottomReports.BundleHeader)
local notation3 (prettyPrint := false) "H" => a.openInputs teamSlot.val head offsets ctl live ports bundles b bundleOwner bundleHeader

include teamCount writers symbols handoff receipt in
/-- The original public writer and owned scan supply the gadget words. The
same sampled-source allocation, protected header and real argument return
then give a bounded private finish for every later successful team return. -/
theorem post_on_received_joint_prefix {q : ReportCursor} (axis : Fin (a.cube.n+1)) {initialMem : ℕ → ℕ}
    (scheduled : GroupWeights.ScheduleResult weights teams initialMem assigned)
    (image : GroupWeights.PhysicalImage weights initialMem a.cube.header.blocks a.cube.b a.cube.K a.cube.h
      decl label recv incoming) (stored : ∀ i : Fin a.cube.header.d, owner i = assigned ((teams).owners+i.val))
    (X₀ : ℕ) (positive : 0<a.cube.h*a.cube.b) (alphabet : 0<a.cube.header.d)
    (pass : (TeamBudget.Layout.mk (R+1) X₀ (teams).totals).Passes assigned)
    (original : List (ReportCell L))
    (seed : PreparedReportInput pub (V).controls.val.2.2 original q description)
    (same : eraseReportBits original=eraseReportBits rs)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) (L) original q)
    (pointers : LookupPointers (a.lookupFrame (X).frame.count) a.after.ids head (beforeOwned teamSlot))
    (openPlace : OpenSuffix.Placement H a.cube a.before head (readings (V).owned.val.2.2))
    (openReady : OpenSuffix.Ready H head (readings (V).owned.val.2.2) w)
    (zero : (L).zeroAddr=a.cube.stop) (width : (L).countWidth≤w)
    (source : ∀ c∈original, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w)
    (fit : (FragmentRows.Layout.fromFrame head (readings (V).reports.val.2.2)).Fits w (readings (V).reports.val.2.2))
    (pointer : readings (V).reports.val.2.2 (head+92)=ctl)
    (controls : ∀ j : Fin 37, readings (V).reports.val.2.2 (ctl+j.val)=a.controls j.val)
    (nc : (FragmentRows.Layout.fromFrame head (readings (V).reports.val.2.2)).host.count=a.cube.cables)
    (nr : readings (V).reports.val.2.2 (head+9)≤a.cube.maxRows) (cc : readings (V).reports.val.2.2 (head+11)=a.cube.cells)
    (production : ProducedRoster a ctrl (readings (parts).1.val.2.2) S.places S.geometry S.extra src)
    {reserve axes groups hdrCap subt u v k : ℕ} (startup : StartupArena)
    (addresses : a.FinishAddresses startup ctl reserve axes groups hdrCap subt w u v k)
    (fields : PositiveFields reserve axes groups hdrCap a.cube.teams a.dim subt)
    (initial : HeaderSeed a fields pub (rawAddress startup reserve axes groups hdrCap) teamSlot.val (V).owned.val.2.2)
    (headEq : head=startup.frame) (layout : (L).parameters=a.p.parameters ∧ (L).gadgets=a.p.report.gadgets)
    {boot : Memory w} {entries indices : ℕ}
    (readerAtOwned : ReaderKept startup entries indices boot ((U teamSlot).pins (active teamSlot).1).val.2.2 (V).owned.val.2.2)
    (readerCopied : entries*w≤ startup.copied) (readerIndices : indices≤ startup.count)
    {batch length logPower readerTicks : ℕ} {α ξ : ℝ}
    (windows : a.FinishWindows batch w p d B X₀
      ⌈publicWork (a.cube.n+1) α batch length (R+1)⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length (R+1)⌉₊ readerTicks) :
    let P₀ := ⌈publicWork (a.cube.n+1) α batch length (R+1)⌉₊
    let L₀ := ⌈localWork (a.cube.n+1) logPower α ξ batch length (R+1)⌉₊
    let F := cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
      (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s)
    let H₀ := TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    ReaderKept startup entries indices boot ((U teamSlot).pins (active teamSlot).1).val.2.2 (active teamSlot).2.val.2.2 ∧
    ∀ (call : Returns callOwnedCells pub mac (active teamSlot).2.val.2.1 (active teamSlot).2.val.2.2)
      (z : Returns (finishExpansion signedOccurrences) pub mac call.val.2.1 call.val.2.2),
    Nonempty (PinStart.PhysicalPost (d:=a.dim) (width:=subt) teamSlot a P₀ L₀ F H₀
      pub mac call.val.2.1 call.val.2.2 z) := by
  intro P₀ L₀ F H₀
  have place : a.SparsePlacement head ctl := headEq.symm ▸ addresses.place
  have dim : (L).parameters+(L).gadgets≤2^w := by
    rw [layout.1,layout.2]
    exact addresses.reportDim.le
  have vertices : (X).frame.count ≤ a.p.report.vertices :=
    (CubeAllocation.team_count a.cube (A).axis owner teamSlot.val).trans_eq addresses.vertices
  have idsRoom : a.after.packed ≤ 2^w := by
    apply le_trans _ addresses.endFit.le
    dsimp only [Layout.endAddress,Layout.entry,DiagonalResidueRAM.gateBase,Layout.valuation,Layout.tallyBits,
      AfterTasks.localBase,AfterTasks.fresh,AfterTasks.descriptors,AfterTasks.refs]
    omega
  have captured := writers.returned_gadget_lookup a symbols handoff receipt teamSlot demand pointers idsRoom vertices addresses.digitsFit.le
  have prepared := seed.of_same same
  have allocated := alloc.of_same same
  have kept := keptToCalls_on_visits bundleOwner bundleHeader startup V axis openPlace openReady prepared allocated
    place fit pointer controls nc nr cc addresses.endFit addresses.position addresses.controlAbove addresses.geometryAbove S.places S.geometry S.extra src production
  rw [SignedPrep.visitsEquiv_outState] at kept
  have copied := kept.headerSeed fields headEq addresses.headerSize initial
  constructor
  · rw [visits_state a.id U (active teamSlot)]
    have atFrame : KeptToCalls startup startup.frame (V).owned.val.2.2 (V).arguments.val.2.2 := headEq ▸ kept
    exact atFrame.reader readerAtOwned readerCopied readerIndices
  intro call z
  let called := callAtArguments a.id U (active teamSlot) call
  have nativeWindows : a.FinishWindows batch w p d B X₀
      ⌈publicWork (a.cube.n+1) α batch length a.cube.teams⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length a.cube.teams⌉₊ readerTicks := by
    simpa only [teamCount] using windows
  have finish := physicalPost_on_scheduled_visits (logPower:=logPower) a teamCount asTeam offsets ctl live ports owner demand A V src S
    scheduled image stored X₀ positive alphabet pass prepared allocated captured H openPlace openReady rfl rfl rfl rfl
    zero addresses.wordPos dim width (report_positions_of_same same source) place.primary addresses.sortedHi place.beforeControl addresses.ctlHi place fit pointer controls nc nr cc addresses.endFit production
    startup fields copied headEq layout vertices addresses.digitsFit.le (fun i => (addresses.idFit _).trans_eq layout.2.symm) addresses.headerSize addresses.position
    addresses.teamsFit addresses.widthFit called z nativeWindows
  have actual : Nonempty (PhysicalPost (d:=a.dim) (width:=subt) teamSlot a
      ⌈publicWork (a.cube.n+1) α batch length a.cube.teams⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length a.cube.teams⌉₊ F H₀
      pub mac call.val.2.1 call.val.2.2 z) :=
    finish.map (fun record => record.reindex teamCount rfl rfl)
  simpa only [P₀,L₀,F,H₀,teamCount] using actual

include teamCount writers symbols handoff receipt in
/-- Join the actually submitted sparse source and original allocation to
the same elected team schedule. The native scanner may have returned any
tape at this prefix. Each team supplies its own physical source readback. -/
theorem post_on_launched_joint_prefix {q : ReportCursor} (axis : Fin (a.cube.n+1)) {initialMem : ℕ → ℕ}
    (scheduled : GroupWeights.ScheduleResult (LocalRow.weightLayout a.cube head decl.1.val) teams initialMem assigned)
    (image : GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube head decl.1.val) initialMem a.cube.header.blocks a.cube.b a.cube.K a.cube.h
      decl label recv incoming) (selected : owners route.1 =
        greedyOwner (blocks:=a.cube.header.blocks) (K:=a.cube.K) (h:=a.cube.h) R a.cube.b a.cube.s label recv incoming route.1)
    (X₀ : ℕ) (positive : 0<a.cube.h*a.cube.b) (alphabet : 0<a.cube.header.d)
    (pass : (TeamBudget.Layout.mk (R+1) X₀ (teams).totals).Passes assigned)
    {physicalLayout : ReportLayout} {atCell : Fin a.cube.cells → ReportCell physicalLayout}
    {original sampled : List (ReportCell physicalLayout)} {sites : ℕ → CellPacket.Placed Site}
    {geometry : ℕ → ℕ} {extra : ℕ → List CellSparse.Record} {submitted : ℕ → SparseExterior.Owned}
    (readback : S.LocalReadback (team:=teamSlot) geometry sites extra submitted atCell original sampled)
    (seeded : PreparedReportInput pub (V).controls.val.2.2 rs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) physicalLayout original q)
    (pointers : LookupPointers (a.lookupFrame (X).frame.count) a.after.ids head (beforeOwned teamSlot))
    (openPlace : OpenSuffix.Placement H a.cube a.before head (readings (V).owned.val.2.2))
    (openReady : OpenSuffix.Ready H head (readings (V).owned.val.2.2) w)
    (zero : physicalLayout.zeroAddr=a.cube.stop) (width : physicalLayout.countWidth≤w)
    (source : ∀ c∈original, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w)
    (reported : IssuedReportFrame a pub (V).reports.val.2.2 offsets ctl (D.directory pp lp).length)
    (directoryRoom : (D.directory pp lp).length ≤ a.cube.maxRows)
    (production : ProducedRoster a ctrl (readings (parts).1.val.2.2) sites geometry extra src)
    {reserve axes groups hdrCap subt u v k : ℕ} (startup : StartupArena)
    (addresses : a.FinishAddresses startup ctl reserve axes groups hdrCap subt w u v k)
    (fields : PositiveFields reserve axes groups hdrCap a.cube.teams a.dim subt)
    (initial : HeaderSeed a fields pub (rawAddress startup reserve axes groups hdrCap) teamSlot.val (V).owned.val.2.2)
    (headEq : head=startup.frame) (layout : physicalLayout.parameters=a.p.parameters ∧ physicalLayout.gadgets=a.p.report.gadgets)
    {boot : Memory w} {entries indices : ℕ}
    (readerAtOwned : ReaderKept startup entries indices boot ((U teamSlot).pins (active teamSlot).1).val.2.2 (V).owned.val.2.2)
    (readerCopied : entries*w≤ startup.copied) (readerIndices : indices≤ startup.count)
    {batch length logPower readerTicks : ℕ} {α ξ : ℝ}
    (windows : a.FinishWindows batch w p d B X₀
      ⌈publicWork (a.cube.n+1) α batch length (R+1)⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length (R+1)⌉₊ readerTicks) :
    let P₀ := ⌈publicWork (a.cube.n+1) α batch length (R+1)⌉₊
    let L₀ := ⌈localWork (a.cube.n+1) logPower α ξ batch length (R+1)⌉₊
    let F := cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
      (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s)
    let H₀ := TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    ReaderKept startup entries indices boot ((U teamSlot).pins (active teamSlot).1).val.2.2 (active teamSlot).2.val.2.2 ∧
    ∀ (call : Returns callOwnedCells pub mac (active teamSlot).2.val.2.1 (active teamSlot).2.val.2.2)
      (z : Returns (finishExpansion signedOccurrences) pub mac call.val.2.1 call.val.2.2),
    Nonempty (PinStart.PhysicalPost (d:=a.dim) (width:=subt) teamSlot a P₀ L₀ F H₀
      pub mac call.val.2.1 call.val.2.2 z) := by
  obtain ⟨fr,_,compacted,_,cells,cables,_,words,sparse⟩ := reported
  obtain ⟨fit,pointer,controls,nc,nr,cc⟩ := fr.postReportWords a compacted cells cables words sparse directoryRoom
  have layoutEq := readback.layoutEq
  subst physicalLayout
  have same : eraseReportBits original=eraseReportBits rs := eq_of_heq readback.same
  have originalSeed := seeded.of_same same.symm
  have production' : ProducedRoster a ctrl (readings (parts).1.val.2.2) S.places S.geometry S.extra src := by
    rw [readback.placedEq,readback.geometryEq,readback.extraEq]
    exact production
  have declaration : Routed.trueDeclaration a.cube.b a.cube.s route.1=decl := receipt.observed.1
  have valid : passesLengths a.cube.b a.cube.s route.1 decl :=
    (passesLengths_iff ..).mpr declaration.symm
  have localAxis : (A).axis=decl.1 := congrArg Prod.fst declaration
  have stored (i : Fin a.cube.header.d) : owner i=assigned ((teams).owners+i.val) := by
    change (owners route.1 i).val=_
    rw [selected]
    exact (greedyOwner_stored scheduled route.1 valid label recv incoming image i).symm
  have elected : GroupWeights.ScheduleResult weights teams initialMem assigned := by rw [localAxis]; exact scheduled
  have physical : GroupWeights.PhysicalImage weights initialMem a.cube.header.blocks a.cube.b a.cube.K a.cube.h
      decl label recv incoming := by rw [localAxis]; exact image
  exact post_on_received_joint_prefix a U active teamCount teamSlot offsets ctl live ports writers symbols handoff receipt
    demand src S bundleOwner bundleHeader axis elected physical stored X₀ positive alphabet pass original originalSeed same
    alloc pointers openPlace openReady zero width source fit pointer controls nc nr cc production' startup addresses fields
    initial headEq layout readerAtOwned readerCopied readerIndices windows

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEmittedReportFrame
section
/-! # The compact report frame recovered at the actual sparse emission -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Evaluator.ScheduleClock TeamContraction.ProcessorSlots

variable {w : ℕ} {task : SignedTaskArena.Layout} {pub : Arg → Word w} {m : Memory w}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "f" => Layout.fromFrame ((pub 0).val) (readings m)

/-- The real fragment return and the installed scalar controls recover the
complete report frame. The row count is measured on the original report RAM. -/
theorem SparseEmission.issuedFrame
    {fit : (Layout.fromFrame ((pub 0).val) (readings m)).Fits w (readings m)}
    {cells : task.fragments.cells=(Layout.fromFrame ((pub 0).val) (readings m)).cells}
    (e : SparseEmission task f m fit cells)
    (A : StartupArena) {ctl offsets reserve axes groups cap width query guesses gates rows : ℕ}
    (addresses : task.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (atFrame : head=A.frame)
    (geometry : SparseGeometry task f offsets ctl)
    (words : ∀ i : Fin 37, readings m (ctl+i.val)=task.controls i.val)
    (count : (f).count=rows) : IssuedReportFrame task pub m offsets ctl rows := by
  have low : head+112 ≤ ctl := by
    rw [atFrame]
    apply le_trans _ addresses.controlAbove
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase StartupArena.broadcastBase StartupArena.dense
    omega
  let actual := FragmentDirectoryInput.ofArena pub m task fit geometry.control words low
    (geometry.controller.trans (arena_order task).1) e.cables e.raw cells.symm addresses.endFit
  exact ⟨actual,fit,count,rfl,cells,e.cables,rfl,words,geometry⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedFeasiblePost
section
/-! # Numerical inputs of the native post on the selected frozen signed task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP BurstRAM TeamContraction.ProcessorSlots DiagonalTallyAllocation

/-- Static inputs common to all issued arguments on one deployed signed tape.
The bounds refer both to the original startup and to the frozen geometry. -/
structure Layout.DeployedFeasiblePost (task : Layout) (A : StartupArena) (dir : Packing.Directory.Layout)
    (ctl reserve axes groups cap w query guesses gates indices r wp wd digits outside publicCost localCost reader teams parameters scalars : ℕ) : Prop where
  addresses : task.FinishAddresses A ctl reserve axes groups cap w w query guesses gates
  windows : task.FinishWindows r w wp wd digits outside publicCost localCost reader
  teamCount : task.cube.teams=teams
  dimension : task.dim=parameters+scalars
  parametersAt : task.p.parameters=parameters
  scalarsAt : task.p.report.gadgets=scalars
  positive : 0<task.cube.h*task.cube.b
  alphabet : 0<task.cube.header.d
  directories : ∀ pp lp, (dir.directory pp lp).length+task.cube.header.d.choose 2 ≤ task.cube.maxRows
  readerCopied : (6+3*gates+query)*w≤A.copied
  readerIndices : indices≤A.count
  frameRoom : A.frame+30<2^w

namespace Layout.DeployedFeasiblePost

variable {task : Layout} {A : StartupArena} {D : Packing.Directory.Layout}
    {ctl reserve axes groups cap w query guesses gates indices r wp wd digits outside publicCost localCost reader teams parameters scalars : ℕ}
    (fit : task.DeployedFeasiblePost A D ctl reserve axes groups cap w query guesses gates indices r wp wd digits
      outside publicCost localCost reader teams parameters scalars)

include fit in
/-- The true scanner uses this task's two scratch banks, the cube sentinel
and one full physical word for each submitted counter. -/
theorem report (frame : ℕ) :
    let L := reportLayout task.before task.after frame ctl task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
    L.zeroAddr=task.cube.stop ∧ L.countWidth=w ∧ L.parameters=task.p.parameters ∧ L.gadgets=task.p.report.gadgets :=
  ⟨rfl,fit.addresses.reportWidth,rfl,rfl⟩

include fit in
/-- Reading ordinary operand zero of the deployed packet bank yields the
untruncated frame address of the retained startup. -/
theorem headOfOperands {bits off : ℕ} (u : Fin A.teams) (packet : ReferencePacket w bits)
    (ordinary bank : Arg → Word w) (issued : bank=(A.operands u off packet).bank ordinary) :
    (bank 0).val=A.frame := by
  rw [issued]
  change A.frame % (2^w)=A.frame
  exact Nat.mod_eq_of_lt ((Nat.le_add_right A.frame 30).trans_lt fit.frameRoom)

end Layout.DeployedFeasiblePost
end RoutingISA.SignedTaskArena

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP VPVNP.BurstRAM
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

open PackedHistoryCircuit PackedHistoryCircuit.TerminalCells CellPacketGeometry Packing.RoutingOutputs VPVNP.VerifierNetwork

/-- One physical chart and geometry receipt supply all scalar, directory and
startup bounds needed by the issued post, uniformly over the later returned
preparations, routing selectors and report words. -/
theorem JointSchedule.eventually_deployed_feasible_post (φ : K →+* F) (q : ℕ)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor U degree lg : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let W := b.physical.word n
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let reserve := SeedPlan.profileReserve r n
      let symbols := alphabet s.α n
      let X := (R+1)*exterior ((s.τ:ℝ)/5) r n
      let cap := declarationCap cube.pred symbols (blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1)))
        cube.b cube.h cube.width
      let lim := f (adviceScale b.σ b.ρ n)
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r W W W (lim+6)), reader.charge≤c*(lim+1)^k →
        let par := pairedTableParameters (l+1) size
        let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
        let len := PositiveFields.width reserve cube.pred symbols cap (R+1) (par+scalars) W
        let initial : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        let query := Fintype.card (Board.Physical par (lim+6) W (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
        let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
        ∀ (desc field live p d depth chunks : ℕ),
          let ceiling := geometryGateCeiling U degree r n
          let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
          let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
          let cables := (boundary S start T).edges+4*((R+1)*V)
          let ordinary := signedGridOutputCount cables cells entries live 37 (Total p d)
          let outputs := ordinary+(2^depth+2^depth)
          let dest := Allocation.dest (initial.next+7*dir.candidates) reserve ceiling outputs field
          let ctl := controlsBase dest cables cells entries live
          let startWords := Retained.packetBase dest cables cells entries live 37
          let dirs := GeometryDirectories.published startWords p d (cells+1) chunks ctl (Total p d) depth
          let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs
          ∀ {Input History Port : Type} [Fintype Input] [Fintype History] [Fintype Port] {active : ℕ}
            (hist : Frame (Input ⊕ History) (Port ⊕ Unit)) (order : History ≃ Fin active) (fit : active ≤ reserve)
            (emit : Frame ((Input ⊕ Fin reserve) ⊕ Port) (Fin outputs × Fin field)) (x : Input → Bool),
            1 ≤ field → NativeGeometryReceipt U degree n r W (R+1) V entries hist order fit emit x →
            task.DeployedFeasiblePost initial dir ctl reserve cube.pred symbols cap W query guesses reader.gates
              ((par+2)*(lim+6)) r p d (Nat.clog 2 (r*(2*l+1)+1)) (exterior ((s.τ:ℝ)/5) r n)
              ⌈RoutingISA.Evaluator.publicWork (cube.pred+1) s.α r n (R+1)⌉₊
              ⌈RoutingISA.Evaluator.localWork (cube.pred+1) lg s.α ((s.τ:ℝ)/5) r n (R+1)⌉₊
              reader.charge (R+1) par scalars := by
  filter_upwards [b.eventually_frozen_signed_post_windows cube φ q f hf c k headerFactor U degree lg,
    b.physical.eventually_nativePackets (G:=G) (aux:=φ ∘ cube.table) (q:=q) f hf c k 1,
    eventually_ge_atTop 1] with n selected packets hn
  intro l index r R W link lit start V T entries reserve symbols X cap lim seed size ord common chart _ _
    reader charged par scalars len initial query guesses desc field live p d depth chunks ceiling dir
    cells cables ordinary outputs dest ctl startWords dirs task Input History Port _ _ _ active
    hist order fit emit x fieldPos receipt
  obtain ⟨addr,windows⟩ := selected l index seed chart reader charged desc field live p d depth chunks
    hist order fit emit x fieldPos receipt
  have counted : reader.packetBitCount=W*(6+3*reader.gates+query+81)+(par+2)*(lim+6) := rfl
  let sample := reader.nativePacket 0 0 0 0 0 (fun _ => 0)
  have budget := packets chart reader charged 0 0 0 0 0 (fun _ => 0)
  change 1*(sample.bits.length+_+_+1+_) < r at budget
  let dummy : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have bitCount : sample.bits.length=reader.packetBitCount := reader.packetAt_length dummy
  have copied : reader.packetBitCount≤r := by omega
  have litPos : 1 ≤ lit := Nat.le_floor (by
    simpa using Real.one_le_rpow (by exact_mod_cast hn : 1≤(n:ℝ))
      (show 0 ≤ 1-(s.α:ℝ)/3 by linarith [s.alpha_small]))
  have readPins : (par+2)*(lim+6) ≤ initial.count := by
    change _ ≤ r*lit
    exact ((Nat.le_add_left _ _).trans (counted ▸ copied)).trans (Nat.le_mul_of_pos_right _ litPos)
  have readEntries : (6+3*reader.gates+query)*W ≤ initial.copied := by
    change _ ≤ reader.packetBitCount
    rw [counted,Nat.mul_comm (6+3*reader.gates+query)]
    exact (Nat.mul_le_mul_left W (Nat.le_add_right _ 81)).trans (Nat.le_add_right _ _)
  have groupPos : 0 < alphabet s.α n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn : 0<(n:ℝ)) _)
  refine ⟨addr,windows,rfl,rfl,rfl,rfl,cube.block_pos,groupPos,?_,readEntries,readPins,?_⟩
  · intro pp lp
    change (dir.directory pp lp).length+symbols.choose 2 ≤ dir.candidates+symbols.choose 2
    exact Nat.add_le_add_right (dir.directory_length_le pp lp) _
  · exact (task.reader_room initial addr.position readPins readEntries addr.endFit).1

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedWriterReportFrame
section
/-! # Compacted row count of the same returned writer and report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Evaluator ScheduleClock SignedTaskArena TeamContraction.ProcessorSlots
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

variable {w teams : ℕ} {task : SignedTaskArena.Layout} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {original reported later : Memory w}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "f" => Layout.fromFrame ((pub 0).val) (readings reported)

set_option maxHeartbeats 900000 in
/-- A report and its retained writer agree on the number of populated raw
rows in their common frame, including reports with arbitrary guessed bits. -/
theorem SparseEmission.issuedWriterFrame
    {fit : (Layout.fromFrame ((pub 0).val) (readings reported)).Fits w (readings reported)}
    {cells : task.fragments.cells=(Layout.fromFrame ((pub 0).val) (readings reported)).cells}
    (e : SparseEmission task f reported fit cells)
    (A : StartupArena) {ctl offsets reserve axes groups cap width query guesses gates : ℕ}
    (addresses : task.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (atFrame : head=A.frame)
    (geometry : SparseGeometry task f offsets ctl)
    (controls : ∀ i : Fin 37, readings reported (ctl+i.val)=task.controls i.val)
    {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {owner : ℕ → Fin (teams+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (teams+1)} {pinLayout : Pins.Layout}
    {r s : Bank w} {events : List (TeamRAM.Event w)}
    (W : WriterHistory task.cube.n (Tally.selectorWidth task.cube.n task.cube.K task.cube.h) pub mac r original events s later)
    (done : ReturnedWriters task.cube dir pp lp owner decl group pinLayout W)
    {before : ℕ → ℕ} (words : ReportWords task head (readings original) before (readings reported) true) :
    IssuedReportFrame task pub reported offsets ctl (dir.directory pp lp).length := by
  apply e.issuedFrame A addresses atFrame geometry controls
  have field := words.frame_word 9 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
  have same := done.low (head+9) (by have := words.primary; omega)
  exact field.trans ((congrArg Fin.val same).symm.trans done.emission.demand.count.symm)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalLocalReportAllocation
section
/-! # Allocating a returning team's own original report directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports DiagonalTallyAllocation RoutingISA
open SignedTaskArena FiniteEvaluator ReportDirectory Packing.BundleDirectory
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical BigOperators

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves copies : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    (slot base : Fin N → ℕ) (bank : Fin N → ℕ → Bool)
    (task : SignedTaskArena.Layout) (home : Fin N → Fin task.cube.cells)
    (teamNumbers : Fin leaves × Fin copies ↪ Fin task.cube.teams)
    (params : GrammarLabel (Fin n × Bool) (Fin g) n ↪ Fin task.p.parameters)
    {frame ctl team offsets live nports b w : ℕ}

local notation3 (prettyPrint := false) "src" => W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups slot base bank
local notation3 (prettyPrint := false) "prog" => task.openInputs team frame offsets ctl live nports N b home (ReportBundle.header ∘ src)
local notation3 (prettyPrint := false) "dir" => task.bundleLayout frame ctl N
local notation3 (prettyPrint := false) "ctrl" => task.controlRows team frame offsets ctl live nports
local notation3 (prettyPrint := false) "rep" => reportLayout task.before task.after frame ctl task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
local notation3 (prettyPrint := false) "reserve" => reportBounds task.cube (leaves*GridHosts.tileCount q depth)
  (seedSiteCapacity n r q depth) task.p.parameters (Nat.clog 2 (r*(2*d.val+1)+1)) task.p.report.gadgets w

include teamNumbers params in
/-- The scanner's original cell list is allocated on the memory of this team's
own opening. Each stable source row comes from its real wired seed. -/
theorem localDirectory_allocation (axis : Fin (task.cube.n+1)) (owned : ℕ → ℕ)
    (digits : ℕ → Fin task.p.report.gadgets → Fin task.p.report.countWidth → Bool)
    (room : task.OpenRoom frame offsets ctl live nports N (2^b) w)
    (place : OpenSuffix.Placement prog task.cube task.before frame owned)
    (layout : task.p.report=reserve)
    {wp wd X P L reader : ℕ}
    (windows : task.FinishWindows r w wp wd (Nat.clog 2 (r*(2*d.val+1)+1)) X P L reader)
    (rpos : 1≤r) (stride : 3*(r*n)^2+1 ≤ task.cube.cellStride)
    (supplied : ∀ c : Fin task.cube.cells, owned (offsets+2*task.cube.cables+c.val) ≤ TeamScales.width n (1/5)) :
    let initial := grouped dir home src (OpenSuffix.hostImage frame owned)
    let original := directoryCells dir ctrl rep home src initial digits
    ReportAllocation task.before task.after (task.cube.cellWriter frame ctl axis) rep original task.after.reportCursor := by
  have ranges := physicalReportRows_room (copies:=copies) (fun _ : Fin leaves => W) position origin code
    (fun _ => sites) (fun _ => edges) ports channels groups slot base bank task.cube teamNumbers params
    task.p.report.gadgets w home
  have expanded : (∑ j,(src j).useCount) ≤ task.p.report.uses := by
    rw [layout]
    exact ranges.2.2.1
  have word : task.p.report.countWidth=w := congrArg Bounds.countWidth layout
  have uses : task.p.report.uses=task.cube.teams*(task.p.parameters*Nat.clog 2 (r*(2*d.val+1)+1)) :=
    congrArg Bounds.uses layout
  have receive c := windows.reportSupplyStride rpos (Nat.zero_lt_of_lt d.isLt) word uses stride
    src home expanded owned offsets c (supplied c)
  apply task.signedDirectoryAllocation home src place room axis digits receive
  · rw [layout]
    exact ranges.2.2.2
  · rw [layout]
    exact ranges.2.1
  · rw [layout]
    exact ranges.2.2.1

end Packing.DeckGrid.WiredWitness

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator DiagonalTallyCellReports ReportDirectory Evaluator Packing RoutingOutputs DiagonalTallyAllocation

variable (task : Layout) {frame origin ports bundles R b w : ℕ} (u : Fin (R+1))
    (axis : Fin (task.cube.n+1)) (home : Fin bundles → Fin task.cube.cells)
    (payload : Fin bundles → ReportBundle)
local notation "table" => bases origin task.cube.cables task.cube.cells bundles
local notation "ctl" => controlsBase origin task.cube.cables task.cube.cells bundles ports
local notation "rows" => task.controlRows u.val frame (Bases.ends table) ctl (Bases.livePairs table) ports
local notation "file" => task.bundleLayout frame ctl bundles
local notation "rep" => reportLayout task.before task.after frame ctl task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
local notation3 (prettyPrint := false) "prog" => task.openInputs u.val frame (Bases.ends table) ctl (Bases.livePairs table) ports
  bundles b home (ReportBundle.header ∘ payload)

/-- The raw directory allocated on the owned return is precisely the
source-cell list submitted to the sparse report scanner on this prefix.
Each cell reads its bank, supplied width and private width from its
actual retained publication. -/
theorem Layout.localDirectory_sourceCells (prof initial written owned : ℕ → ℕ)
    (entry : NativeEntry task.cube frame ctl axis R prof initial written)
    (keep : CubeAllocation.HostRetention task.cube frame initial written owned)
    (place : OpenSuffix.Placement prog task.cube task.before frame owned)
    (room : task.OpenRoom frame (Bases.ends table) ctl (Bases.livePairs table) ports bundles (2^b) w)
    (after : ℕ → ℕ)
    (assignment : ∀ c : Fin task.cube.cells, (rows).owner after c.val=(task.cube.receivingOwner frame axis R prof c.val).val)
    (digits : ℕ → Fin task.p.report.gadgets → Fin task.p.report.countWidth → Bool) :
    let middle := grouped file home payload (OpenSuffix.hostImage frame owned)
    directoryCells file rows rep home payload middle digits =
      sourceCells rep home payload u.val ((rows).owner after)
        (fun c => task.cube.cellBank+c*task.cube.cellStride)
        (fun c => initial ((table).ends+2*task.cube.cables+c))
        (fun c => initial ((table).livePairs+2*ports+c)) digits := by
  intro middle
  apply directoryCells_sourceCells rep file rows home payload middle rfl
  intro c hc
  have words := task.signedReportColumns u axis home payload prof initial written owned entry keep place room ⟨c,hc⟩
  exact ⟨words.1.trans (assignment ⟨c,hc⟩).symm,words.2⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end
