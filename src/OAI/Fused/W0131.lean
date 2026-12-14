-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0117
import OAI.Fused.W0103
import OAI.Fused.W0076
import OAI.Fused.W0075
import OAI.Fused.W0120
import OAI.Fused.W0114
import OAI.Fused.W0098
import OAI.Fused.B0249x1
import OAI.Fused.W0073
import OAI.Fused.W0055
import OAI.Fused.B0358
import OAI.Fused.W0031

-- SOURCE OAI.Computability.BorderVNP.DiagonalCompletedColumnFiber
section
/-! # Actual ledger and lead-packet readback on the canonical inverse of the native fiber -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots TeamContraction.JointHeader
open RoutingISA RoutingISA.Evaluator CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {F : Type} [Field F] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity F D m}
    {aux : ι → F} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField G aux q k s ord} {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult w pin exp : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)

local notation "pdim" => pairedTableParameters (k+1) s
local notation "Idx" => Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin pdim) (chart.pinRadius (R+1) r)

variable {axes box lanes sel sym n width : ℕ} {id : TableEntry axes box lanes sel sym → ℕ} {gen : Fragment IO}
    {X Hist : Type} [Fintype X] [Fintype Hist] {Route : Hist → Type} {Bank : Hist → Type}
    {Report : (i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (J : ∀ x (p : (u : Fin (R+1)) → (S x u).Prefix),
      JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)
    (prep : JointBeforeCells S ≃ PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*width) → Bool) Route Report)
    (banks : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*width) → Bool) Route Report, (J (prep.symm f).1 (prep.symm f).2).Private ≃ Bank f.2.1)
    (rows : ∀ i z v, PreparedCellRows S J prep banks i z v)

variable {reserve groups cap : ℕ}
    (header : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (z : Hist) → Route z × Bank z → PositiveFields reserve axes groups cap (R+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) width)
    (guard : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (z : Hist) → Route z × Bank z → Prop)
    (sound : ∀ i z v rr c, let A := (rows i z v).candidate
      (A.joined rr c (A.candidate rr c).1).privateWeight (A.candidate rr c).2 ≠ 0 → guard i z v)
    (complete : ∀ i z v, guard i z v → ((rows i z v).candidate).Completion (header i z v))
    {Term : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Hist → Type}
    [∀ i z, Fintype (Term i z)]
    (decode : ∀ i z, {v : Route z × Bank z // guard i z v} ≃ Term i z)
    (assigned : ∀ i, (Σ z, Term i z) → Tally (Fin (R+1)) (Fin (pairedTableParameters (k+1) s)) (G.Entry ⊕ ι) exp)

variable {time link inner length : ℕ} {Edge : Type}
    (W : Wiring R r time ((pairedTableParameters (k+1) s+2)*pin) link inner length Edge)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4000
open scoped BigOperators Classical

/-- The canonical inverse inserts exactly the guarded source's private data.
Its forced report and claim words put the original numbered team and decoded
path tally in the returning native memory. -/
noncomputable def NativeColumnFiber.ofCompletedPackets (j : Idx)
    (packetAt : ∀ i z v (hv : guard i z v), reader.CompletedPacket W (rows i z v).candidate (complete i z v hv)
      i ((boxPinCodec pdim reader.rankFits reader.boxFits).encode j))
    (totals : ∀ i z v (hv : guard i z v) c,
      (∑ t,(complete i z v hv).rows t c) =
        ∑ t,DiagonalTallyRAM.tallyRow ((assigned i ⟨z,decode i z ⟨v,hv⟩⟩).numberScalars
          (Fintype.equivFin (G.Entry ⊕ ι))) t c) :
    NativeColumnFiber reader S J (fun i => Σ z, Term i z) assigned j := by
  apply NativeColumnFiber.ofPrepared reader S J prep banks rows header guard sound complete decode assigned j
  · intro i z v hv u
    let X := (rows i z v).candidate
    let H := complete i z v hv
    let rr := DiagonalTallyCellReports.canonicalReports X.assigned H.core
    let claim := PositiveFields.canonicalSubtotals width H.rows
    let input := packetAt i z v hv
    have pass := ((X.completed H).pass_iff rr claim).mpr ⟨rfl,rfl⟩
    exact UncheckedCandidate.Completion.teamAt X H rr claim pass u (input.layout u) (input.arena u) (input.protectedWords u)
  · intro i z v hv
    let X := (rows i z v).candidate
    let H := complete i z v hv
    let rr := DiagonalTallyCellReports.canonicalReports X.assigned H.core
    let claim := PositiveFields.canonicalSubtotals width H.rows
    let input := packetAt i z v hv
    let term := assigned i ⟨z,decode i z ⟨v,hv⟩⟩
    have pass := ((X.completed H).pass_iff rr claim).mpr ⟨rfl,rfl⟩
    exact readerAtCompletedCandidate reader (input.layout 0) (input.arena 0) W X H rr claim pass input.parameters
      input.gadgets input.teams i ((boxPinCodec pdim reader.rankFits reader.boxFits).encode j) term
      (input.protectedWords 0) input.leadPacket (totals i z v hv)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCanonicalSameRows
section
/-! # Reindexing the canonical reports of the addressed unchecked candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator
open DiagonalTallyCellReports

variable {T w n : ℕ} {l l' : Fin T → ReportLayout}
    {xs : ∀ u,List (AssignedCell (l u))} {ys : ∀ u,List (AssignedCell (l' u))}

/-- The actual roster equality identifies the unchecked candidate's finite
report vector with the physical vector of the received directory. -/
def reportsOfSameRows (layout : l=l') (cells : HEq xs ys) : NativeReports xs ≃ NativeReports ys := by
  subst l'
  obtain rfl := eq_of_heq cells
  exact Equiv.refl _

/-- In the original directory the dependent report transport acts as the
identity for any witnesses of its row and chart equalities. -/
theorem reportsOfSameRows_self (layout : l=l) (cells : HEq xs xs) (r : NativeReports xs) :
    reportsOfSameRows layout cells r=r := rfl

/-- Transporting the canonical report on a fixed roster gives the same
canonical report obtained from the corresponding per-cell passing guards. -/
theorem canonicalReports_sameRows (layout : l=l') (cells : HEq xs ys)
    (pass : ∀ u c,c ∈ xs u → c.Passing w n) :
    reportsOfSameRows layout cells (canonicalReports xs pass)=canonicalReports ys
      (passing_of_same_rows layout.symm cells.symm pass) := by
  subst l'
  obtain rfl := eq_of_heq cells
  rfl

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoom
section
/-! # The complete selected signed-task address space on the joint diagonal schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena BorderVNP.Cube
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {F : Type*} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ}

/-- A single cutoff precedes the choice of the actual chart, its reader
board, every owned cell, and every terminal history. It fits the complete
signed allocation selected from the physical seed and public geometry.
The input ceiling on the preceding geometry is its allocated high-water
address, as supplied by the selected cover workspace theorem. -/
theorem JointSchedule.eventually_signed_physical_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor : ℕ) :
    ∃ C power : ℕ, ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let W := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let bundles := (epochCopies S)^T*V
      let axes := Fintype.card (Epoch.Cube D)
      let marked := DeckGrid.seedSiteCapacity n r axes (start-1)
      let body := BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r axes (start-1) (Fintype.card (DeckGrid.Direction axes)))
      let lim := f (adviceScale b.σ b.ρ n)
      let pin := lim+6
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ (dir : Directory.Layout) (next profile program outputs codeWidth : ℕ),
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile program outputs codeWidth W
        base≤2*r*n →
        let p := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := p.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ (id : TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ) (geometry : GeometryDirectories)
          {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
          {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
          [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
          (reader : ChosenReader chart R r W W W pin),
          reader.charge≤c*(lim+1)^k →
          let par := pairedTableParameters (l+1) size
          let expBits := Nat.clog 2 (r*(2*l+1)+1)
          let labels := Fintype.card (G.Entry ⊕ ι)
          let query := Fintype.card (Board.Physical par pin W (G.Entry ⊕ ι))
          let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
          let params := physicalParameters arena geometry n bundles marked par expBits labels W
            (headerFactor*logWidth r n) body
          let task : SignedTaskArena.Layout := ⟨arena,id,params⟩
          let envelope := C*(r*n+1)^power
          p.Le envelope ∧ task.ScalarRoom W query guesses reader.gates envelope ∧
            task.endAddress W query guesses reader.gates < 2^W := by
  obtain ⟨C,power,parameters⟩ := parameters_polynomial cube.pred cube.b cube.h cube.copies cube.width
  refine ⟨C,power,?_⟩
  filter_upwards [b.eventually_signed_source_sizes cube,b.eventually_reader_physical_room (aux:=aux) (q:=q) f hf c k,
    eventually_signed_word cube.pred cube.b cube.h cube.copies cube.width C power E,eventually_ge_atTop 1]
    with n primitive readers word hn
  intro l eqn r R W X symbols start V T cells cables bundles axes marked body lim pin seed dir next profile
    program outputs codeWidth base baseFits p arena id geo size ord common chart prime alg reader charge
    par expBits labels query guesses params task envelope
  have hr := stretch_one b.ρ n
  have data := primitive dir next profile program outputs codeWidth baseFits
  have board := (readers l eqn chart reader charge).1
  have markedRoom := mark_room_of_seed s hn hr seed
  have nz : n+1≤r*n+1 := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hr) 1
  obtain ⟨cubeFit,allFit⟩ := parameters n (r*n+1) p (Nat.succ_pos _) nz data.1 id geo bundles marked par
    expBits labels W (headerFactor*logWidth r n) body query guesses reader.gates data.2 markedRoom
    board.powerSlots board.parameters board.gadgets board.word board.queryBits board.choiceBits board.gates
  have fitted := word r hr p task W query guesses reader.gates cubeFit rfl allFit
  have wordSize : W=logWidth r n^(E+2) := (b.sizes hn).2.2.1
  exact ⟨cubeFit,allFit,fitted.trans_eq (congrArg (fun k : ℕ => 2^k) wordSize.symm)⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomStartup
section
/-! # Fitting the signed arena from the actual startup fields and geometry packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena BorderVNP.Cube
open TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {F : Type*} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ}

/-- The real length-only startup, physical processor slots, and public
geometry packet bound give the signed allocation directly. The final
address bound and the common scalar ceiling precede every chart and
terminal execution. -/
theorem JointSchedule.eventually_signed_from_startup {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor : ℕ) :
    ∃ C power : ℕ, ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let W := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let bundles := (epochCopies S)^T*V
      let axes := Fintype.card (Epoch.Cube D)
      let marked := DeckGrid.seedSiteCapacity n r axes (start-1)
      let body := BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r axes (start-1) (Fintype.card (DeckGrid.Direction axes)))
      let lim := f (adviceScale b.σ b.ρ n)
      let pin := lim+6
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ (dir : Directory.Layout) (len copied slots profile program outputs codeWidth : ℕ),
        (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → copied ≤ r → 0<slots → r*literal s.α n ≤ slots →
        slots ≤ r*n → dir.teams=R → dir.processors=r → dir.entries=bundles → dir.fields≤2 →
        dir.block=blockWidth slots V → dir.literal=literal s.α n → 1≤codeWidth →
        GeometryAdviceRate.packetWords program profile outputs codeWidth*W ≤ r*width n (95/100:ℝ) →
        let initial : StartupArena := ⟨R,r,literal s.α n,b.physical.link n,len,copied⟩
        let base := GeometryAdvice.Allocation.stop (initial.next+7*dir.candidates) profile program outputs codeWidth W
        let p := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := p.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ (id : TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ) (geometry : GeometryDirectories)
          {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
          {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
          [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
          (reader : ChosenReader chart R r W W W pin),
          reader.charge≤c*(lim+1)^k →
          let par := pairedTableParameters (l+1) size
          let expBits := Nat.clog 2 (r*(2*l+1)+1)
          let labels := Fintype.card (G.Entry ⊕ ι)
          let query := Fintype.card (Board.Physical par pin W (G.Entry ⊕ ι))
          let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
          let params := physicalParameters arena geometry n bundles marked par expBits labels W
            (headerFactor*logWidth r n) body
          let task : SignedTaskArena.Layout := ⟨arena,id,params⟩
          let envelope := C*(r*n+1)^power
          p.Le envelope ∧ task.ScalarRoom W query guesses reader.gates envelope ∧
            task.endAddress W query guesses reader.gates < 2^W := by
  obtain ⟨C,power,physical⟩ := b.eventually_signed_physical_room (aux:=aux) (q:=q) cube f hf c k headerFactor
  refine ⟨C,power,?_⟩
  filter_upwards [physical,b.eventually_cube_startup_workspace cube] with n selected workspace
  intro l eqn r R W X symbols start V T cells cables bundles axes marked body lim pin seed
    dir len copied slots profile program outputs codeWidth lenFit copiedFit positive enough slotBound
    teams processors entries fields block literals widthFit packet initial base p arena id dirs size ord
    common chart prime alg reader charge
  have ready := workspace dir len copied slots profile program outputs codeWidth lenFit copiedFit positive
    enough slotBound teams processors entries fields block literals widthFit packet
  exact selected l eqn seed dir initial.next profile program outputs codeWidth ready.2.1 id dirs chart reader charge

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenSignedTask
section
/-! # The signed task on the frozen geometry and the chosen reader's actual banks -/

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

/-- Allocate the exact label sorter and cells above the reserved public gate
table, and lay out the signed task using the fixed paid/cube scalar numbering.
Only the table ceiling and dimensions enter. All pin and history values may
be supplied after this layout has been computed. -/
noncomputable def JointSchedule.frozenSignedTask (n l size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories) : SignedTaskArena.Layout :=
  let r := stretch b.ρ n
  let R := b.physical.teamsPred n+1
  let w := b.physical.word n
  let start := CoverScale.initialDepth (Epoch.Cube D) r n
  let T := epochs s.τ n
  let V := CoverScale.sites (Epoch.Cube D) start
  let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
  let cables := (boundary S start T).edges+4*(R*V)
  let bundles := (epochCopies S)^T*V
  let axes := Fintype.card (Epoch.Cube D)
  let marked := DeckGrid.seedSiteCapacity n r axes (start-1)
  let body := BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r axes (start-1) (Fintype.card (DeckGrid.Direction axes)))
  let base := Allocation.stop (initial.next+7*dir.candidates) profile ceiling outputs field w
  let traffic := R*exterior ((s.τ:ℝ)/5) r n
  let sizes := selectedSizes base (alphabet s.α n) traffic cells cables dir.candidates R r n profile
  let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
  let par := pairedTableParameters (l+1) size
  let expBits := Nat.clog 2 (r*(2*l+1)+1)
  let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
  ⟨arena,cube.cubeID G,physicalParameters arena dirs n bundles marked par expBits scalars w
    (headerFactor*logWidth r n) body⟩

/-- The counts, opaque-record envelope and two sort banks installed in the
signed report stage are computed from this same frozen schedule. The list of
cube scalar indices keeps the paid and cube entries in disjoint positions. -/
theorem JointSchedule.frozenSignedTask_reports (n l size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories) :
    let r := stretch b.ρ n
    let R := b.physical.teamsPred n+1
    let W := b.physical.word n
    let start := CoverScale.initialDepth (Epoch.Cube D) r n
    let T := epochs s.τ n
    let V := CoverScale.sites (Epoch.Cube D) start
    let bundles := (epochCopies S)^T*V
    let axes := Fintype.card (Epoch.Cube D)
    let marked := DeckGrid.seedSiteCapacity n r axes (start-1)
    let body := BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r axes (start-1) (Fintype.card (DeckGrid.Direction axes)))
    let par := pairedTableParameters (l+1) size
    let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    let task := b.frozenSignedTask cube n l size headerFactor initial dir profile ceiling outputs field dirs
    task.id = cube.cubeID G ∧ task.p.parameters = par ∧ task.dim = par+scalars ∧
    task.p.report = reportBounds task.cube bundles marked par (Nat.clog 2 (r*(2*l+1)+1)) scalars W ∧
    task.p.report.uses = R*(par*Nat.clog 2 (r*(2*l+1)+1)) ∧ task.p.report.countWidth = W ∧
    task.p.siteWidth = headerFactor*logWidth r n ∧ task.p.bodyCap = body ∧
    task.p.sorted = dirs.sorted ∧ task.p.padded = dirs.padded ∧ task.p.stops = dirs.stops ∧
    task.p.bundlePayload = dirs.bundlePayload ∧ task.p.bundleInverse = dirs.bundleInverse :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {ι : Type} [Fintype ι] {aux : ι → F} {q l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField G aux q l size ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r w pin : ℕ} (reader : ChosenReader chart (R+1) r w w w pin)

local notation "queryWords" => Fintype.card (Board.Physical (pairedTableParameters (l+1) size) pin w (G.Entry ⊕ ι))
local notation "guessWords" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) size)) reader.gridRank
  (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))

omit [NeZero D] in
/-- The physical reader packet has precisely the literal width, header, and
copy count used to reserve the frozen task. The scalar addresses placed
inside that packet play no role in its length. -/
theorem ChosenReader.frozenTask_startupArena {physical : UniversalMachine.Program} {pc n ec : ℕ} {α ξ : ℝ}
    (geo : FieldProcessor.Scale physical pc 64 32 α ξ r n R w ec) (link header : ℕ) :
    reader.startupArenaWith (n:=n) (reg:=64) physical (FieldProcessor.freeWidth physical α 32 64 r w n)
      link header = (⟨R+1,r,literal α n,link,header,reader.packetBitCount⟩ : StartupArena) := by
  unfold ChosenReader.startupArenaWith
  rw [geo.literalSize]

/-- The reader's valuation, six-word gate program, and serialized totals share
the actual task's memory. Its extended frame names this team and uses the full
hardware word for each subtotal in the common header. -/
noncomputable def ChosenReader.frozenTaskPlacement (task : SignedTaskArena.Layout) (initial : StartupArena)
    (team : Fin (R+1)) (old : Fin 81 → Word w) : ReaderPlacement w :=
  task.readerPlacement initial queryWords guessWords reader.gates
    (rawAddress initial task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap)
    team.val w old

omit [NeZero D] in
/-- Actual startup addresses and report-extension words before any geometry
overlay. The third signed-frame argument is the bit width of a subtotal. -/
theorem ChosenReader.frozenTaskPlacement_fields (task : SignedTaskArena.Layout) (initial : StartupArena)
    (team : Fin (R+1)) (old : Fin 81 → Word w) :
    let place := reader.frozenTaskPlacement task initial team old
    place.valuation = task.valuation w ∧ place.entry = task.entry w queryWords guessWords reader.gates ∧
    place.totals = task.tallyBits ∧ place.row = initial.ibase ∧ place.column = initial.hbase ∧
    place.extension = task.extension
      (rawAddress initial task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap)
      team.val w old := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩



omit [NeZero D] in
/-- The extended frame assigns words 33, 34, 36, 38, 39, 40 and 95 to the
dimension, local accumulator, raw claims, team count, team ordinal, subtotal
width and parameter count. -/
theorem ChosenReader.frozenTaskPlacement_reportWords (task : SignedTaskArena.Layout) (initial : StartupArena)
    (team : Fin (R+1)) (old : Fin 81 → Word w) :
    let x := (reader.frozenTaskPlacement task initial team old).extension
    let raw := rawAddress initial task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
    x 2 = TeamTapeInputEmit.word w task.dim ∧ x 3 = TeamTapeInputEmit.word w task.after.localBase ∧
    x 5 = TeamTapeInputEmit.word w raw ∧ x 7 = TeamTapeInputEmit.word w task.cube.teams ∧
    x 8 = TeamTapeInputEmit.word w team.val ∧ x 9 = TeamTapeInputEmit.word w w ∧
    x 64 = TeamTapeInputEmit.word w task.p.parameters := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

omit [NeZero D] in
/-- The actual geometry and cube-header overlays preserve the signed count
and report operands in the final packet, including the physical team ordinal
and the width of its subtotal words. -/
theorem ChosenReader.frozenTaskPlacement_jointWords (task : SignedTaskArena.Layout) (initial : StartupArena)
    (team : Fin (R+1)) (old : Fin 81 → Word w) (fresh gates outputs field off stripe : ℕ) :
    let base := (reader.frozenTaskPlacement task initial team old).extension
    let a := task.cube.header
    let x := CubeHeaderInstall.jointFields base fresh a.profile gates outputs field off stripe
      a.d task.cube.n a.blocks task.cube.b task.cube.h task.cube.s
    let raw := rawAddress initial a.profile task.cube.n a.d a.cap
    x 2 = TeamTapeInputEmit.word w task.dim ∧ x 3 = TeamTapeInputEmit.word w task.after.localBase ∧
    x 5 = TeamTapeInputEmit.word w raw ∧ x 7 = TeamTapeInputEmit.word w task.cube.teams ∧
    x 8 = TeamTapeInputEmit.word w team.val ∧ x 9 = TeamTapeInputEmit.word w w ∧
    x 64 = TeamTapeInputEmit.word w task.p.parameters :=
  reader.frozenTaskPlacement_reportWords task initial team old

omit [NeZero D] in
/-- The physical addresses used by the signed reference packet are word
addresses of the admitted task, before any pin contents are known. -/
theorem ChosenReader.frozenTaskPlacement_fits (task : SignedTaskArena.Layout) (initial : StartupArena)
    (team : Fin (R+1)) (old : Fin 81 → Word w)
    (endFit : task.endAddress w queryWords guessWords reader.gates < 2^w) :
    let place := reader.frozenTaskPlacement task initial team old
    place.valuation < 2^w ∧ place.entry < 2^w ∧ place.totals < 2^w := by
  change task.valuation w < _ ∧ task.entry w queryWords guessWords reader.gates < _ ∧ task.tallyBits < _
  unfold SignedTaskArena.Layout.endAddress SignedTaskArena.Layout.entry DiagonalResidueRAM.gateBase
    SignedTaskArena.Layout.valuation at *
  omega

/-- A bound on the number of output fields suffices to reserve the signed
task after the length-only gate ceiling, even if later instructions refer
to addresses inside that task. No emitter or accepted history is involved. -/
theorem JointSchedule.eventually_frozen_ceiling_ticks (U degree : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let reserve := SeedPlan.profileReserve r n
      ∀ outputs field : ℕ, 1≤field → reserve+outputs*field ≤ geometryGateBudget U degree r n →
        GeometryAdviceRate.ticks (geometryGateCeiling U degree r n) reserve outputs field (b.physical.word n)+
          GeometryAdviceRate.packetWords (geometryGateCeiling U degree r n) reserve outputs field*b.physical.word n ≤
          r*width n (95/100:ℝ) := by
  filter_upwards [b.eventually_numeric_geometry_charge degree power (2*((U:ℝ)+8)) (by positivity)] with n clock
  intro r reserve outputs field fieldPos fit
  let g := geometryGateBudget U degree r n
  let mass := ((U:ℝ)+8)*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree
  have floor : (g:ℝ) ≤ mass := Nat.floor_le (by positivity)
  have small : (g+reserve+outputs*field:ℕ) ≤ g+g := by omega
  have counted : ((g+reserve+outputs*field:ℕ):ℝ) ≤ (2*((U:ℝ)+8))*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree := by
    calc
      _ ≤ (g:ℝ)+g := by exact_mod_cast small
      _ ≤ mass+mass := add_le_add floor floor
      _ = _ := by dsimp only [mass]; ring
  exact (clock fieldPos (show geometryGateCeiling U degree r n≤4*g by rfl) counted).2

/-- The serialized packet of the reserved gate table fits at the same lengths. -/
theorem JointSchedule.eventually_frozen_ceiling_packet (U degree : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let reserve := SeedPlan.profileReserve r n
      ∀ outputs field : ℕ, 1≤field → reserve+outputs*field ≤ geometryGateBudget U degree r n →
        GeometryAdviceRate.packetWords (geometryGateCeiling U degree r n) reserve outputs field*b.physical.word n ≤
          r*width n (95/100:ℝ) := by
  filter_upwards [b.eventually_frozen_ceiling_ticks cube U degree power] with n room
  intro r reserve outputs field pos fit
  exact (Nat.le_add_left _ _).trans (room outputs field pos fit)

/-- The selected positive header fits this fixed task. Its aligned raw claims
end at the first input pin. Every tally digit and reader address is below the
native cutoff, with the threshold uniform over all admitted readers. -/
theorem JointSchedule.eventually_frozen_signed_task (φ : K →+* F) (q : ℕ)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor : ℕ) :
    ∃ C power : ℕ, ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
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
        ∀ (desc ceiling outputs field : ℕ) (dirs : GeometryDirectories), 1≤field →
          GeometryAdviceRate.packetWords ceiling reserve outputs field*W ≤ r*width n (95/100:ℝ) →
          let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
          let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs
          let raw := rawAddress initial reserve cube.pred symbols cap
          task.ScalarRoom W query guesses reader.gates (C*(r*n+1)^power) ∧
            task.endAddress W query guesses reader.gates < 2^W ∧
            initial.next ≤ task.cube.header.header ∧ raw+(R+1)*(par+scalars)*W = initial.ibase ∧
            initial.frame+30 < 2^W ∧ initial.ibase+(par+2)*(lim+6) ≤ task.tallyBits ∧
            initial.hbase+(par+2)*(lim+6) ≤ task.tallyBits ∧
            initial.dense+(6+3*reader.gates+query)*W ≤ task.tallyBits := by
  obtain ⟨C,power,room⟩ := b.eventually_signed_from_startup (aux := φ ∘ cube.table) (q := q) cube f hf c k headerFactor
  refine ⟨C,power,?_⟩
  filter_upwards [room,b.eventually_common_route_header (aux := φ ∘ cube.table) (q := q) cube f hf c k,
    b.physical.eventually_nativePackets (G := G) (aux := φ ∘ cube.table) (q := q) f hf c k 1,
    eventually_ge_atTop 1] with n before header packets hn
  intro l eqn r R W link lit start V T entries reserve symbols X cap lim seed size ord common chart _ _ reader cost
    par scalars len initial query guesses desc ceiling outputs field dirs fieldPos packetLimit dir task raw
  let sample := reader.nativePacket 0 0 0 0 0 (fun _ => 0)
  have budget := packets chart reader cost 0 0 0 0 0 (fun _ => 0)
  change 1*(sample.bits.length+_+_+1+_) < r at budget
  let dummy : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have counted : sample.bits.length = reader.packetBitCount := reader.packetAt_length dummy
  have copied : reader.packetBitCount ≤ r := by omega
  have hr := stretch_one b.ρ n
  have α : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have litLe : lit ≤ n := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ))
      (show 1-(s.α:ℝ)/3 ≤ 1 by linarith))
  have litPos : 1 ≤ lit := Nat.le_floor (by
    simpa using Real.one_le_rpow (by exact_mod_cast hn : 1≤(n:ℝ))
      (show 0 ≤ 1-(s.α:ℝ)/3 by linarith [s.alpha_small]))
  have charged := before l eqn seed dir len reader.packetBitCount (r*n) reserve ceiling outputs field
    (header.2 chart reader cost).2.1 copied (Nat.mul_pos hr hn) (Nat.mul_le_mul_left r litLe) le_rfl
    rfl rfl rfl (le_refl 2) rfl rfl fieldPos packetLimit (cube.cubeID G) dirs chart reader cost
  have valid : task.endAddress W query guesses reader.gates < 2^W := charged.2.2
  have layout : initial.next ≤ task.cube.header.header := by
    change initial.next ≤ Allocation.stop (initial.next+7*dir.candidates) reserve ceiling outputs field W
    unfold Allocation.stop Allocation.packed Allocation.dense Allocation.dest Allocation.temp
    omega
  have countedWidth : reader.packetBitCount = W*(6+3*reader.gates+query+81)+(par+2)*(lim+6) := rfl
  have pins : (par+2)*(lim+6) ≤ initial.count := by
    change _ ≤ r*lit
    exact ((Nat.le_add_left _ _).trans (countedWidth ▸ copied)).trans (Nat.le_mul_of_pos_right _ litPos)
  have entryBits : (6+3*reader.gates+query)*W ≤ initial.copied := by
    change _ ≤ reader.packetBitCount
    rw [countedWidth,Nat.mul_comm (6+3*reader.gates+query)]
    exact (Nat.mul_le_mul_left W (Nat.le_add_right _ 81)).trans (Nat.le_add_right _ _)
  have addr := (rawAddress_room task initial (reserve:=reserve) (axes:=cube.pred) (groups:=symbols)
    (cap:=cap) (width:=W) rfl).2.1
  exact ⟨charged.2.1,valid,layout,addr,task.reader_room initial layout pins entryBits valid⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenSignedScalarNumbers
section
/-! # Exact scalar numbers in the selected signed task's physical report bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule TeamScales
open TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.SignedTaskArena _root_.OAI.Computability.BorderVNP.Cube
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} (G : PaidIdentity F D m)
    (cube : FixedCube K)
local notation "entries" => TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "gadgets" => Fintype.card (G.Entry ⊕ entries)

/-- Even when the paid-entry dictionary is empty, the chosen cube has a real
selector and a zero wire label in each basis, hence a real scalar coordinate. -/
theorem FixedCube.scalarDictionary_positive : 0 < gadgets := by
  let selector : Selector cube.pred cube.copies cube.h := (⟨0,cube.copies_pos⟩,fun _ => default)
  let vertex : Vertex (cube.pred+1) := default
  let scalar : entries := ⟨selector,vertex,⟨fun _ _ => 0,fun _ _ => 0⟩,⟨fun _ _ => 0,fun _ _ => 0⟩⟩
  exact Fintype.card_pos_iff.mpr ⟨Sum.inr scalar⟩

/-- The two injections into this shared paid/cube scalar directory use the
same numbering as the emitted task, including its highest legal coordinate. -/
theorem FixedCube.scalarNumber_le_last (z : G.Entry ⊕ entries) : cube.scalarNumber G z ≤ gadgets-1 :=
  Nat.le_pred_of_lt ((Fintype.equivFin _ z).isLt)

variable [NeZero D] {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} {s : EpochScales S (cube.pred+1) extra}

/-- The actual frozen task, for every candidate and all packet allocations, has
a fixed positive report-gadget arity. Its largest legal identifier has constant
bit width on the joint schedule (polynomial logarithmic exponent zero). -/
theorem JointSchedule.frozenSignedTask_scalarNumbers (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (n l size headerFactor : ℕ) (initial : StartupArena) (dir : Directory.Layout)
    (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories) :
    let task := b.frozenSignedTask cube n l size headerFactor initial dir profile ceiling outputs field dirs
    let breadth := (gadgets-1).size+1
    task.p.report.gadgets=gadgets ∧ 0 < task.p.report.gadgets ∧
      (∀ z : G.Entry, cube.scalarNumber G (.inl z) ≤ task.p.report.gadgets-1) ∧
      (∀ i : entries, cube.cubeID G i ≤ task.p.report.gadgets-1) ∧
      (task.p.report.gadgets-1).size+1 ≤ breadth*(logWidth (stretch b.ρ n) n+1)^0 := by
  exact ⟨rfl,cube.scalarDictionary_positive G,fun z => cube.scalarNumber_le_last G (.inl z),
    fun i => cube.scalarNumber_le_last G (.inr i),by simp only [pow_zero,Nat.mul_one]; rfl⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedFrozenTask
section
/-! # The scheduled and deployed signed evaluator have the same task layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {paid : PaidIdentity F D m}
    {schedule : SiteSchedule paid} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {scales : EpochScales schedule (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) dlog Q A B j)

/-- At the selected batch size, depth and epoch count, the length-only task
is the physical layout above the reserved geometry table. Its marked sites
and description size come from the actual initial seed. Its two scalar blocks
are the paid entries followed by the cube entries. -/
theorem JointSchedule.frozenSignedTask_eq_selected {k r R rw d T cells : ℕ} {α ξ : ℝ}
    (size headerFactor : ℕ) (initial : StartupArena) (dir : Directory.Layout)
    (reserve ceiling outputs field : ℕ) (dirs : GeometryDirectories)
    (batch : r = stretch b.ρ (k+1)) (groups : R = b.physical.teamsPred (k+1))
    (wordSize : rw = b.physical.word (k+1)) (depthEq : d+1 = CoverScale.initialDepth (Epoch.Cube D) r (k+1))
    (time : T = epochs scales.τ (k+1)) (alpha : α = (scales.α : ℝ)) (rate : ξ = (scales.τ : ℝ)/5)
    (number : (Epoch.Cube D → Deck (EnrichedOuter.depth schedule (d+1) T+1)) ≃ Fin cells) :
    b.frozenSignedTask cube (k+1) k size headerFactor initial dir reserve ceiling outputs field dirs =
      let V := CoverScale.sites (Epoch.Cube D) (d+1)
      let axes := Fintype.card (Epoch.Cube D)
      let arenaBase := Allocation.stop (initial.next+7*dir.candidates) reserve ceiling outputs field rw
      let cubeArena := (CubeArena.selectedSizes arenaBase (_root_.OAI.Computability.BorderVNP.Cube.alphabet α (k+1))
          ((R+1)*exterior ξ r (k+1)) cells ((boundary schedule (d+1) T).edges+4*((R+1)*V))
          dir.candidates (R+1) r (k+1) reserve).selected cube.pred cube.b cube.h cube.copies cube.width
      let parameters := physicalParameters cubeArena dirs (k+1) ((EnrichedOuter.fan schedule)^T*V)
          (DeckGrid.seedSiteCapacity (k+1) r axes d) (pairedTableParameters (k+1) size) (Nat.clog 2 (r*(2*k+1)+1))
          (Fintype.card (paid.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)) rw
          (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget
            (DeckGrid.seedBoxCapacity (k+1) r axes d (Fintype.card (DeckGrid.Direction axes))))
      SignedTaskArena.Layout.mk cubeArena (cube.cubeID paid) parameters := by
  have count : CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth schedule (d+1) T) = cells := by
    simpa only [CoverScale.sites,Fintype.card_fin] using Fintype.card_congr number
  subst r R rw T α ξ cells
  dsimp only [JointSchedule.frozenSignedTask]
  rw [←depthEq]
  rfl

/-- The gap before the opaque private descriptions has the same quadratic
length on the scheduled signed task as on the deployed one. -/
theorem JointSchedule.frozenSignedTask_privateGap (n l size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (reserve ceiling outputs field : ℕ) (dirs : GeometryDirectories) :
    (b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs).p.privateGap = n^2 := rfl

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenSourceParameters
section
/-! # Scalar and directory parameters of the original selected source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

/-- The five geometry directories that were serialized into the physical
signed-task parameters. -/
def Parameters.sourceDirectories (p : Parameters) : GeometryDirectories :=
  ⟨p.sorted,p.padded,p.stops,p.bundlePayload,p.bundleInverse⟩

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

/-- Recovering the directory and counts from the deployed layout yields
the very physical parameters used by the canonical report source. -/
theorem JointSchedule.frozenSignedTask_sourceParameters (l size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories) :
    let sa := b.frozenSignedTask cube (l+1) l size headerFactor initial dir profile ceiling outputs field dirs
    physicalParameters sa.cube sa.p.sourceDirectories (l+1) sa.p.report.bundles sa.p.report.marked
      (pairedTableParameters (l+1) size) (Nat.clog 2 (stretch b.ρ (l+1)*(2*l+1)+1))
      (Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (b.physical.word (l+1)) sa.p.siteWidth sa.p.bodyCap = sa.p := rfl

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenReportArena
section
/-! # Identifying the issued signed report arena with the frozen task's cube -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Cover Crossing Epoch PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Packing RoutingISA TeamScales _root_.OAI.Computability.BorderVNP.Cube GeometryAdvice TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m} {S : SiteSchedule G}
    {extra E dlog Q A B j : ℕ} (cube : FixedCube K) {s : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} s (E+1) dlog Q A B j)

/-- The finite numbering of the attained geometry and the frozen physical
lengths define the same routed packet, vertex and receiving-cell banks. -/
theorem JointSchedule.frozenSignedTask_reportCube (k size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (reserve ceiling outputs field : ℕ) (dirs : SignedTaskArena.GeometryDirectories)
    {r R d T cells : ℕ} (length : r=stretch b.ρ (k+1))
    (level : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=d+1)
    (epochsEq : T=epochs s.τ (k+1)) (teams : R=b.physical.teamsPred (k+1))
    (number : (Epoch.Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells) :
    let base := Allocation.stop (initial.next+7*dir.candidates) reserve ceiling outputs field (b.physical.word (k+1))
    (b.frozenSignedTask cube (k+1) k size headerFactor initial dir reserve ceiling outputs field dirs).cube =
      (CubeArena.selectedSizes base (alphabet s.α (k+1)) ((R+1)*exterior ((s.τ:ℝ)/5) r (k+1))
        cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Epoch.Cube D) (d+1)))
        dir.candidates (R+1) r (k+1) reserve).selected cube.pred cube.b cube.h cube.copies cube.width := by
  have count : cells=CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S (d+1) T) := by
    simpa only [CoverScale.sites,Fintype.card_fin] using (Fintype.card_congr number).symm
  dsimp only [frozenSignedTask]
  rw [←length,level,←epochsEq,←teams,count]

/-- The complete signed task also agrees. Both forms use the very same
finite scalar numbering and length-only report reservation. -/
theorem JointSchedule.frozenSignedTask_reportLayout (k size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (reserve ceiling outputs field : ℕ) (dirs : SignedTaskArena.GeometryDirectories)
    {r R d T cells : ℕ} (length : r=stretch b.ρ (k+1))
    (level : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=d+1)
    (epochsEq : T=epochs s.τ (k+1)) (teams : R=b.physical.teamsPred (k+1))
    (number : (Epoch.Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells) :
    let base := Allocation.stop (initial.next+7*dir.candidates) reserve ceiling outputs field (b.physical.word (k+1))
    let frozen := b.frozenSignedTask cube (k+1) k size headerFactor initial dir reserve ceiling outputs field dirs
    let reported := (CubeArena.selectedSizes base (alphabet s.α (k+1)) ((R+1)*exterior ((s.τ:ℝ)/5) r (k+1))
        cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Epoch.Cube D) (d+1)))
        dir.candidates (R+1) r (k+1) reserve).selected cube.pred cube.b cube.h cube.copies cube.width
    frozen=⟨reported,cube.cubeID G,frozen.p⟩ := by
  have count : cells=CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S (d+1) T) := by
    simpa only [CoverScale.sites,Fintype.card_fin] using (Fintype.card_congr number).symm
  dsimp only [frozenSignedTask]
  rw [←length,level,←epochsEq,←teams,count]

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenSignedDeployment
section
/-! # One installed signed site table for all exterior assignments and pins -/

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

/-- Word zero of the previous extended header carries the exterior traffic limit
that each team's integral scheduling guard actually tests. -/
def signedBudgetWords (w X : ℕ) (j : Fin 81) : Word w :=
  if j=0 then TeamTapeInputEmit.word w X else 0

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

/-- Install the actual original verifier, reserved gate table and seven-word demand stream.
The task's own scalar, valuation and result banks determine every reader address.
One copy of this site table serves every pin and every public profile at this length. -/
noncomputable def ChosenReader.deployedFrozenSites : SiteData R r 64 32 rw a :=
  reader.frozenSignedData physical P ordinary fit W pos sites edges ports copies bundles headerFactor
    (fun u => (places u).valuation) (fun u => (places u).entry) (fun u => (places u).totals)
    (fun u => pinned u) L t (signedBootStripe first) (fun _ => []) gap

/-- A different per-history route layout with the same fixed broadcast length gives
the same deployed site table, ordinary operands, reference positions and program. -/
theorem ChosenReader.deployedFrozenSites_header (later : Routing.WireLayout (R+1) r link) (same : L.header=later.header) :
    reader.deployedFrozenSites physical P S fit W pos sites edges ports copies bundles headerFactor L t task exteriorBudget =
    reader.deployedFrozenSites physical P S fit W pos sites edges ports copies bundles headerFactor later t task exteriorBudget := by
  unfold ChosenReader.deployedFrozenSites
  cases L
  cases later
  cases same
  rfl

/-- With all three real overlays the transmitted extended frame is the signed
routing publisher's own full array, including the descriptor, count and cube fields. -/
theorem ChosenReader.deployedFrozenSites_fields (u : Fin (R+1)) :
    let off := (A₀).literal/4
    let ell := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
    let raw := SignedTaskArena.rawAddress A₀ task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
    Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell =
      signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin task.cube.cables task.cube.cells raw u.val rw
        fresh reserve (Table.size t) o field off ell := by
  intro off ell raw
  exact signed_geometry_packet task (signedBudgetWords rw exteriorBudget) dir origin task.cube.cables task.cube.cells raw u.val rw
    fresh reserve (Table.size t) o field off ell

/-- The scheduling guard reads the chosen limit through both the signed and
routing overlays. The processor can represent the entire exterior budget. -/
theorem signedBudgetWords_routed {w : ℕ} (task : SignedTaskArena.Layout) (directory : Directory.Layout)
    (raw team subtotal src cables cells X : ℕ) (fit : X<2^w) :
    (routingExtension (task.extension raw team subtotal (signedBudgetWords w X)) directory src cables cells 0).val = X := by
  change X % 2^w % 2^w = X
  rw [Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt fit]

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenBootMeter
section
/-! # The signed processor's actual startup cost before selecting any site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite
open FieldProcessor (Scale freeWidth)
open scoped Classical

variable {Q Γ : Type} [Fintype Q] {μ g r n R w ec pins : ℕ} {α ξ : ℝ}
    {eval : Code} {lib : Fin 8 → Macro Q Γ μ g} {mark : Fin 8 → Γ}
local notation "prog" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine prog lib mark
local notation "width₀" => freeWidth physical α 32 64 r w n
local notation "ell" => link ξ (R+1) n
variable {geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1)
    64 32 α ξ r n R w ec} {header copied : ℕ} {pack : Fin (R+1) → ReferencePacket w pins}

/-- The timed initialization bound also applies after replacing the literal
advice, since neither physical frame size counts the contents of its bits. -/
theorem AllocatedPacketReady.installedTicks (ready : AllocatedPacketReady eval lib mark geo header copied pack)
    (site : SiteData R r 64 32 w width₀) (u : Fin (R+1)) :
    let ad := (programArena physical R r w n width₀ ell header copied).unitAddresses
      (adviceOffsetWith physical r 32 64 w n) (pack u)
    let wire := wiringWith physical prog site pins ell n ec geo.fits
    packetUnitBudget ad.advice.count w (wire.transferFrame u ad.header ad.dst)
      (wire.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ ticks ξ r n := by
  intro ad wire
  let patched := wiringWith physical prog (site.withPacket pack) pins ell n ec geo.fits
  have cost : packetUnitBudget ad.advice.count w (patched.transferFrame u ad.header ad.dst)
      (patched.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ ticks ξ r n :=
    (ready site (fun _ _ => 0) u).2
  have len : patched.program.length=wire.program.length := rfl
  simpa only [Wiring.transferFrame,Wiring.pinLayout,len] using cost

end TeamContraction.ProcessorSlots

namespace Diagonal

open Crossing Branch PackedHistoryCircuit.Normalized VPVNP BurstRAM
open TeamContraction TeamContraction.ProcessorSlots TeamSite TeamScales Filter
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine
open FieldProcessor (Scale freeWidth)
open scoped Classical

section Reader

variable {F K : Type} [Field F] [Field K] {D m : ℕ} {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q k size : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {common : CommonField G aux q k size ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r w pin ec : ℕ} {α ξ : ℝ} (cube : FixedCube K)
    (reader : ChosenReader chart (R+1) r w w w pin)

local notation3 (prettyPrint := false) "physical" => cube.signedSiteProgram G
local notation3 (prettyPrint := false) "eval" => signedBody (cube.cubeID G)
local notation3 (prettyPrint := false) "P" => (signedProgram (cube.cubeID G)).program
local notation3 (prettyPrint := false) "ell" => link ξ (R+1) (k+1)
local notation3 (prettyPrint := false) "a" => freeWidth physical α 32 64 r w (k+1)
local notation3 (prettyPrint := false) "pins" => (pairedTableParameters (k+1) size+2)*pin

variable (geo : Scale (cube.signedSiteProgram G) ((withStartup (signedBody (cube.cubeID G))).slots+1)
    64 32 α ξ r (k+1) R w ec) (L : Routing.WireLayout (R+1) r (link ξ (R+1) (k+1)))
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a ell L.header
local notation3 (prettyPrint := false) "base" => adviceOffsetWith physical r 32 64 w (k+1)

/-- The measured gather, common-header copy and native pin startup on each
site at this length. The operand placement and literal table may vary
after the absolute simulation cutoff has been chosen. -/
def ChosenReader.FrozenBootMeter : Prop :=
  ∀ (valuation entry total : Fin (R+1) → ℕ) (ext : Fin (R+1) → Fin 81 → Word w)
    (site : SiteData R r 64 32 w a) (u : Fin (R+1)),
    let packet := reader.packetAt (ReaderPlacement.inArena arena (valuation u) (entry u) (total u) (ext u))
    let ad := (arena).unitAddresses base packet
    let wire := wiringWith physical P site pins ell (k+1) ec geo.fits
    packetUnitBudget ad.advice.count w (wire.transferFrame u ad.header ad.dst)
      (wire.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ ticks ξ r (k+1)

end Reader

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
/-- The deadline is met simultaneously for the installed signed program on
the stretched sequence. The choice of scale precedes every field chart,
charged reader, site literal and operand bank. -/
theorem JointSchedule.eventually_frozen_boot_meter (φ : K →+* F) (q : ℕ)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c power : ℕ) :
    ∀ᶠ k : ℕ in atTop, let n := k+1
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let ec := Wires.sortExponent (block ξ n)
      let T := f (adviceScale b.σ b.ρ n)
      ∃ geo : Scale (cube.signedSiteProgram G) ((withStartup (signedBody (cube.cubeID G))).slots+1)
        64 32 s.α ξ r n R w ec,
      ∀ {size : ℕ} {ord : Fin n × Bool ≃ Fin (2*n)}
        {common : CommonField G (φ ∘ cube.table) q k size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r w w w (T+6)), reader.charge ≤ c*(T+1)^power →
        ∀ L : Routing.WireLayout (R+1) r (link ξ (R+1) n), 0<L.header → reader.FrozenBootMeter cube geo L := by
  filter_upwards [b.eventually_fixed_signed_sites G cube φ q f hf c power] with k offered
  intro n r R w ξ ec T
  obtain ⟨geo,checks⟩ := offered
  refine ⟨geo,?_⟩
  intro size ord common chart prime alg reader small L positive valuation entry total ext site u
  have sameLink : b.physical.link n = link ξ (R+1) n := by
    dsimp only [R,ξ]
    rw [(b.sizes (Nat.succ_pos k)).1]
    rfl
  let L' : Routing.WireLayout (R+1) r (b.physical.link n) :=
    ⟨L.three,L.width,L.header,fun e => by rw [sameLink]; exact L.fits e⟩
  have ready := (checks chart reader small L' positive valuation entry total ext).2.1
  exact ready.installedTicks site u

end Diagonal

end BorderVNP
end Computability
end OAI
end
