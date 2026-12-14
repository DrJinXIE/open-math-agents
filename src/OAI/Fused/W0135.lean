-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0128
import OAI.Fused.W0103
import OAI.Fused.W0129
import OAI.Fused.W0123
import OAI.Fused.W0120
import OAI.Fused.W0125
import OAI.Fused.W0059
import OAI.Fused.W0112
import OAI.Fused.W0126
import OAI.Fused.W0075
import OAI.Fused.B0374x0
import OAI.Fused.B0381x1
import OAI.Fused.B0345

-- SOURCE OAI.Computability.BorderVNP.DiagonalPreparedCompletedPacket
section
/-! # The actual accepted route supplies the lead packet of its own completion -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 3000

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
local notation "dim" => par+Fintype.card J

variable {axes box lanes selectors symbols n sites time link inner length : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena)
    (W : Wiring T sites time ((pairedTableParameters (k+1) s+2)*pin) link inner length Edge)

variable {X Hist : Type} {Route : Hist → Type} {Private : Hist → Type}
  {Report : (i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (q : Hist) → Route q → Type}
  {digits reserve groups cap : ℕ}
  (S : X → Fin (T+1) → PositiveTeam id gen n w)
  (joined : ∀ x (p : (u : Fin (T+1)) → (S x u).Prefix),
    JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)

variable (prep : JointBeforeCells S ≃ PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
    (Fin ((T+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report)
  (banks : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
    (Fin ((T+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report, (joined (prep.symm f).1 (prep.symm f).2).Private ≃ Private f.2.1)
  {i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool} {hist : Hist} {v : Route hist × Private hist}
  (rows : PreparedCellRows S joined prep banks i hist v)
  (fields : PositiveFields reserve axes groups cap (T+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits)
  (H : rows.candidate.Completion fields)

/-- The canonical report and subtotal of this completion select a unique
original pre-call prefix. Its physical pinned Fourier packet yields the
post-call packet required for the column proof on that same candidate. -/
noncomputable def ChosenReader.completedPacketAtPrepared
    (col : Fin bits → Bool) (ib hb sb : Fin (T+1) → ℕ)
    (pdim : l.p.parameters=par) (gdim : Fintype.card J=l.p.report.gadgets) (teamCount : l.cube.teams=T+1)
    (protectedWords : ∀ u, H.Protected rows.candidate (PositiveFields.canonicalSubtotals digits H.rows) u l A)
    (lead : ∀ z : JointBeforeCells S, (row : Fin bits → Bool) ×
      reader.LeadPacketAt l A W (S z.1 0) (z.2 0) row col)
    (guessed : ∀ z : JointBeforeCells S, List.ofFn (lead z).1=List.ofFn (z.2 0).1)
    (decoded : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
    (Fin ((T+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report, let z := prep.symm f
      List.ofFn (z.2 0).1=List.ofFn ((W.jointGuess ib hb sb).symm f.1 0)) :
    reader.CompletedPacket W rows.candidate H i col := by
  let claim := PositiveFields.canonicalSubtotals digits H.rows
  let reported := canonicalReports rows.candidate.assigned H.core
  let f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
    (Fin ((T+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report := ⟨i,hist,v.1,claim,rows.order.symm reported⟩
  let z := prep.symm f
  have packet := ChosenReader.LeadPacketAt.decodedRow reader (lead z).2 ib hb sb ((guessed z).trans (decoded f))
  exact ⟨fun _ => l,fun _ => A,protectedWords,pdim,gdim,teamCount,packet⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenPreparedLeaf
section
/-! # Complete named read at every actually subdivided leaf

The public geometry and two width columns come from the selected width
preparation. The chronological tape is read at the very same installed
program. The named run uses the original port capacity throughout.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.PhysicalEpochs Inherited WorkWords FrozenTape EnrichedOuter SourcePath.NamedRun VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : Format) (t : ℕ) (ht : t<T)
variable (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)
    (B : ℕ)

local notation3 (prettyPrint := false) "A" => C.atLevel t ht
local notation3 (prettyPrint := false) "port" => privatePorts S leaf t
local notation3 (prettyPrint := false) "p" => header.outer S start t
local notation3 (prettyPrint := false) "rows" => C.privateSiteRows leaf seeds t ht
local notation3 (prettyPrint := false) "fit" => wr.initial t ht
local notation3 (prettyPrint := false) "pre" => C.tapePre base t ht (prepHeader t header) fit
local notation3 (prettyPrint := false) "oldY" => fun i j => x (i,Sum.inl j)
local notation3 (prettyPrint := false) "flat" => ((A).epoch.run c).flat
local notation3 (prettyPrint := false) "pr" => (A).epoch.installedPrivatePrograms rows c old

private theorem pre_header_cast {np nq : ℕ} (eqn : np=nq) (a : WorkWords.Ports np) :
    (A).widthPre rfl (castHeader eqn a) fit = (A).widthPre rfl a fit := by
  subst nq
  rfl

/-- At inner depth zero both width columns, all physical geometry and the
full frozen tape are evaluated at each real selected child. -/
theorem tapePre_leafRead
    (child : ∀ i, Boundary.WidthReads (c i).val (old i) (fun j => x (i,.inl j)))
    (previous : ∀ i, (ProgramSchemas.epoch S start w base t).schema.Image (fun z => x (i,.inr z))
      ((c i).val.rows.site.trans Fin.valEmbedding) (fun v => (old i v).program))
    (portOK : ∀ i, (p).Reads (c i).val.pack.layout (c i).val.rows.site port)
    (small : (PortTable.mk _ leaf header).Widths bits w)
    (childCap : ∀ i, SiteCap (c i).val.route (old i).bankFields true B)
    (leafFit : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*B < 2^w) (one : 1 < 2^w) (i : Fin (fan S)) :
    NativeTape.Read p port (widthBudget S B) 0 (ProgramSchemas.stage S start w base t 0)
      (flat i) (pr i) (fun j => (pre).eval x (i,j)) := by
  let initial := (A).widthPre rfl p fit
  have same : (A).widthPre rfl (prepHeader t header) fit = initial :=
    pre_header_cast C t ht wr (input_port_count t) p
  have word : (fun j => (pre).eval x (i,.inl j)) = fun j => initial.eval (Function.uncurry oldY) (i,j) := by
    funext j
    exact (C.tapePre_width base t ht (prepHeader t header) fit x i j).trans
      (congrArg (fun f => Frame.eval f (Function.uncurry oldY) (i,j)) same)
  refine ⟨?_,C.tapePre_native_image base t ht header leaf seeds fit c old x i child (previous i) (portOK i)
    small childCap leafFit one⟩
  change WidthRead p port (widthBudget S B) 0 (flat i) (pr i) (fun j => (pre).eval x (i,.inl j))
  rw [word]
  refine ⟨(A).widthPre_assigned rfl p fit oldY c (fun j => (child j).geometry) i,?_,?_,?_⟩
  · exact fun b => (A).widthPre_covers rfl fit oldY rows c old p (fun j => (child j).geometry)
      (fun j => (child j).covers true) portOK (header.outer_widths leaf S start small t).fit
      ((A).widthPre_room rows c old childCap leafFit) i b
  · exact (A).widthPre_ports rows c p portOK i
  · have capacity := (A).epoch.installedPrivatePrograms_bank_within rows c old true B childCap i
    exact fun tile => (capacity tile).trans (by simp only [widthBudget,pow_zero,one_mul]; rfl)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenPacketInputs
section
/-! # Inputs of the signed packet at its selected physical degree and team count -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Cover.AddressCircuit Epoch Packing DeckGrid PackedHistoryCircuit
open Packing.Inherited FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords CellSparse.Packet Shortening.PublicCapacity
open ExternalSew ExternalSew.RowTrace TeamContraction PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
local notation "axes" => Fintype.card (Cube D)

/-- The width and volume facts used by the literal signed packet for its own
starting format and original descriptor directory. The parameters permit a
proof transport when the selected level or volume is rewritten. -/
def SignedPacketInputBounds (S : SiteSchedule e) (start T cells live short native H E A hooks : ℕ)
    (seed : Format) (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ) : Prop :=
  let shape := boundaryShape S start T
  let rows := routingRows shape cells dir.entries live
  let cap := ProgramSchemas.signedTagCapacity (e:=e)
  let history := ProgramSchemas.epoch S start short seed T
  let source := history.schema.append (Sewn.schema (2*shape.edges+6*live) short)
  let lastTape := FinalTies.tieSchema (shape.edges+4*live) live native
  ∀ positive : 0<shape.sites,
    let boxes := scheduledBoxes dir count number positive
    let report := FinalReports.Spare.reports (C:=cells) (g:=hooks) (digits:=native) (E:=Fin dir.entries)
    let priv := FinalReports.Spare.priv (C:=cells) (g:=hooks) (digits:=native) (E:=Fin dir.entries)
    let volume := sourceVolume source lastTape boxes report
    volume ≤ A*rows*H^(max 2 (E+2)) ∧
    (256*volume+2*rows+1 < 2^native ∧ keyWidth axes (EnrichedOuter.depth S start T+1) ≤ native ∧
      Nat.clog 2 rows ≤ native ∧ short ≤ native ∧ cells+1 < 2^short ∧ shape.sites ≤ 2^short) ∧
    (∀ j, source.width j ≤ native) ∧ (∀ j, lastTape.width j ≤ native) ∧
    ∃ sh : ∀ j, (source.tags j).length ≤ cap, ∃ th : ∀ j, (lastTape.tags j).length ≤ cap,
    let tpl := template source lastTape boxes sh th priv report
    let len := (roster shape.sites source lastTape).length
    shape.sites < 2^native ∧ cells < 2^native ∧ len < 2^native ∧
    tpl.publicDepth ≤ native ∧ tpl.chunkDepth ≤ native ∧ tpl.recordDepth ≤ native ∧
    Nat.clog 2 (len+(cells+1)) ≤ native ∧ Nat.clog 2 ((shape.sites+1)+len) ≤ native

/-- One constant chosen before the processor exponents applies to all input
wiring choices and original pointer directories. The proof uses the scheduled
number of teams, the actual source format with zero additional holes and the
true RAM word; there is no premise bounding the emitted source volume. -/
theorem EpochScales.exists_frozen_packet_bounds {a extra : ℕ} (scales : EpochScales S a extra) (g E : ℕ) :
    ∃ A : ℕ, ∀ {deg Q a₀ b₀ j : ℕ} (b : JointSchedule scales (E+1) deg Q a₀ b₀ j),
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let tiles := GridHosts.tileCount axes d
      let T := epochs scales.τ n
      let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
      let copies := TeamScales.width n scales.α
      let R := b.physical.teamsPred n
      ∀ {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
        (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
        (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (dir : Directory.Layout) (number : e.Entry → ℕ),
        let physical := {dir with sites := tiles, entries := (fan S)^T*tiles}
        SignedPacketInputBounds S (d+1) T cells ((R+1)*tiles) (60*logWidth r n) (b.physical.word n)
          (logWidth r n) E A g (Boundary.seedFormat G order position copies) physical rfl number := by
  obtain ⟨A,range⟩ := ProgramSchemas.eventually_signed_directory_bounds S scales 0 g E
  refine ⟨A,?_⟩
  intro deg Q a₀ b₀ j b
  filter_upwards [range,eventually_ge_atTop 1] with n inputs hn
  intro r d tiles T cells copies R teams time pins link inner Edge G order position dir number physical
  let start := CoverScale.initialDepth (Cube D) r n
  have level : d+1=start := by
    change start-1+1=start
    exact Nat.sub_add_cancel (Nat.succ_pos _)
  have card : tiles = CoverScale.sites (Cube D) start := (seedPortCount (D:=D) d).trans (congrArg _ level)
  have team : R+1 = TeamScales.teams scales.α scales.τ (fan S) n := (b.sizes hn).1
  have size : b.physical.word n = (logWidth r n)^(E+2) := rfl
  let orig := (groupedGridRows G axes d order position copies).edge
  let group := (Equiv.refl (Fin tiles)).toEmbedding
  have source := inputs r (stretch_one ..) order position orig group copies 0 (Nat.zero_le _) physical
    (show physical.sites=CoverScale.sites (Cube D) start from card) rfl number
  change SignedPacketInputBounds S (d+1) T (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
    ((R+1)*tiles) _ _ _ _ _ _ _ _ _ _
  rw [level,team,card,size]
  exact source

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalibratedSignedOutput
section
/-! # A single choice of public table ceiling and signed directory bounds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Cover.AddressCircuit Epoch Packing DeckGrid PackedHistoryCircuit
open Packing.Inherited FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords CellSparse.Packet Shortening.PublicCapacity
open ExternalSew ExternalSew.RowTrace TeamContraction PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
local notation "axes" => Fintype.card (Cube D)

/-- Choose the size constant of the actual public geometry table before the
two stretch exponents or any later field data. At every sufficiently large
degree both the native interpretation window and the slot/word certificates
for the same real signed output are available together. -/
theorem EpochScales.exists_signed_output_calibration {a extra : ℕ} (scales : EpochScales S a extra) (g E controlsCap : ℕ) :
    ∃ A : ℕ, ∀ {deg Q a₀ b₀ j : ℕ} (b : JointSchedule scales (E+1) deg Q a₀ b₀ j), 5*(E+2) ≤ deg →
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let tiles := GridHosts.tileCount axes d
      let T := epochs scales.τ n
      let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
      let copies := TeamScales.width n scales.α
      let R := b.physical.teamsPred n
      NativeGeometryWindow (8*(11920000+1500000+16008100*A+controlsCap)) (4*(E+2)) n r
        (b.physical.word n) (R+1) tiles ((fan S)^T*tiles)
        (routingRows (boundaryShape S (d+1) T) cells ((fan S)^T*tiles) ((R+1)*tiles)) ∧
      ∀ {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
        (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
        (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (dir : Directory.Layout) (number : e.Entry → ℕ),
        let physical := {dir with sites := tiles, entries := (fan S)^T*tiles}
        SignedPacketInputBounds S (d+1) T cells ((R+1)*tiles) (60*logWidth r n) (b.physical.word n)
          (logWidth r n) E A g (Boundary.seedFormat G order position copies) physical rfl number := by
  obtain ⟨A,selected⟩ := scales.exists_frozen_packet_bounds g E
  refine ⟨A,?_⟩
  intro deg Q a₀ b₀ j b power
  let U := 8*(11920000+1500000+16008100*A+controlsCap)
  have measured := b.eventually_native_geometry_window U (4*(E+2)) (by omega)
  filter_upwards [measured,selected b] with n window inputs
  exact ⟨window,inputs⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalChargedFrozenOutput
section
/-! # The actual signed geometry table, input literal and paid reader on one schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Epoch Packing DeckGrid PackedHistoryCircuit Packing.Inherited FrozenTape
open ExternalSew TeamContraction PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales Filter
open _root_.OAI.Computability.BorderVNP.Cube VPVNP TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m} {S : SiteSchedule e}
local notation "axes" => Fintype.card (Cube D)

/-- The public descriptor directory of the selected signed startup. Its site
and entry counts are the original grid size and full replicated bundle count. -/
noncomputable def JointSchedule.signedStartupDirectory {a x e₀ deg Q a₀ b₀ j : ℕ} {scale : EpochScales S a x}
    (b : JointSchedule scale e₀ deg Q a₀ b₀ j) (n desc : ℕ) : Directory.Layout :=
  let r := stretch b.ρ n
  let sites := CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n)
  freeDirectory (b.physical.teamsPred n) r (literal scale.α n) (b.physical.link n)
    sites (blockWidth (r*n) sites) ((epochCopies S)^epochs scale.τ n*sites) desc

/-- Select the geometry ceiling once, before the field reader or the candidate
word. The resulting receipt installs the actual lowered table of the frozen
signed program at its designated free literal and computes the native stop
and branch-clock share on that same startup arena and free directory. -/
theorem EpochScales.exists_charged_signed_output {extra : ℕ} (cube : FixedCube K)
    (scales : EpochScales S (cube.pred+1) extra) (φ : K →+* F) (q E : ℕ) :
    let g := Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    ∃ A : ℕ, ∀ {deg Q a₀ b₀ j : ℕ} (b : JointSchedule.{0} scales (E+1) deg Q a₀ b₀ j), 5*(E+2) ≤ deg →
    ∀ adv : ℕ → ℕ, PolynomiallyBounded adv → ∀ c k factor : ℕ, ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let tiles := GridHosts.tileCount axes d
      let T := epochs scales.τ n
      let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
      let copies := TeamScales.width n scales.α
      let R := b.physical.teamsPred n
      NativeGeometryWindow (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) n r
        (b.physical.word n) (R+1) tiles ((fan S)^T*tiles)
        (routingRows (boundaryShape S (d+1) T) cells ((fan S)^T*tiles) ((R+1)*tiles)) ∧
      SignedReaderInstallAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram e) adv c k factor
        (4*(E+2)) (8*(11920000+1500000+16008100*A+37)) n ∧
      ∀ {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
        (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
        (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (desc : ℕ) (number : e.Entry → ℕ),
        let dir := b.signedStartupDirectory n desc
        let physical : Directory.Layout := {dir with sites := tiles, entries := (fan S)^T*tiles}
        physical = dir ∧ SignedPacketInputBounds S (d+1) T cells ((R+1)*tiles) (60*logWidth r n) (b.physical.word n)
          (logWidth r n) E A g (Boundary.seedFormat G order position copies) physical rfl number := by
  intro g
  obtain ⟨A,selected⟩ := scales.exists_signed_output_calibration g E 37
  refine ⟨A,?_⟩
  intro deg Q a₀ b₀ j b power adv poly c k factor
  let U := 8*(11920000+1500000+16008100*A+37)
  have installed := b.eventually_install_signed_receipts (aux:=φ ∘ cube.table) (q:=q) cube
    (cube.signedSiteProgram e) adv poly c k factor (4*(E+2)) U (by omega)
  filter_upwards [selected b power,installed] with n checked deploy
  refine ⟨checked.1,deploy,?_⟩
  intro teams time pins link inner Edge G order position desc number dir physical
  let start := CoverScale.initialDepth (Cube D) (stretch b.ρ n) n
  let d := start-1
  have positive : 1 ≤ start := Nat.succ_pos _
  have depth : d+1=start := by dsimp only [d]; omega
  have grid : GridHosts.tileCount axes d=CoverScale.sites (Cube D) start := by
    rw [←depth]
    simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  refine ⟨?_,checked.2 G order position dir number⟩
  dsimp only [physical,dir,JointSchedule.signedStartupDirectory,freeDirectory]
  rw [show GridHosts.tileCount axes (CoverScale.initialDepth (Cube D) (stretch b.ρ n) n-1) =
    CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) (stretch b.ρ n) n) from grid]
  rfl

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveUncheckedCores
section
/-! # Passing private native weights force all original cell guards -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs CellSparse
open RoutingISA.Evaluator RoutingISA.CompactMachine DiagonalTallyCellReports VPVNP.BurstRAM
open scoped Classical BigOperators

variable {D C ns ne np n d blocks b h K s T w order : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (reports : Fin C → List (List ℕ))
    (q : Routed (b:=b) (s:=s) owners)
local notation3 "size" => placedSize N state
variable (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    {layout : Fin T → ReportLayout} (ss : ∀ u,List (AssignedCell (layout u)))

/-- Identify every original finite cell with the actual received owned row
at its native team. The table and the bank include its guessed internal
wires, retained-site staging and addressed path supply. -/
structure OriginalRows where
  /-- Actual local report ordinal at the native owner. -/
  atRow : Fin C → Σ u : Fin T,Fin (ss u).length
  directory : ∀ c, ((ss (atRow c).1).get (atRow c).2).initial=
    FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID (fun v => (state v).program) c.val (reports c)
  coreBank : ∀ c, ((ss (atRow c).1).get (atRow c).2).pre=
    bank N cell c size (privateWires N cell size c (raw c)) (privateStaging N cell size c (raw c))
      (pathSupply N cell edgeID portID owners slot ports q c)
  unsigned : ∀ c,((ss (atRow c).1).get (atRow c).2).initial.SignFree

variable (image : OriginalRows N cell siteID edgeID portID state owners slot ports owner reports q raw ss)
    (ho : ∀ v,owner (siteID v)=(cell v).val) (hin : ∀ v,(state v).program.incoming=incoming N v)
    (schema : ∀ v,(state v).program.Schema) (locality : ∀ v,(state v).program.Local)
    (relative : ∀ v,(state v).program.RelativeBoxes)

local notation3 "guard" => GuardedCores N cell siteID edgeID portID state owners slot ports owner reports
local notation3 "dir" c => FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID (fun v => (state v).program) (Fin.val c) (reports c)
local notation3 (prettyPrint := false) "before" c => bank N cell c size (privateWires N cell size c (raw c)) (privateStaging N cell size c (raw c))
  (pathSupply N cell edgeID portID owners slot ports q c)

include ho hin schema locality relative in
/-- Failure is preserved on every possible byte suffix at the actual ordinal. -/
theorem OriginalRows.absent_tail (c : Fin C) (bad : (dir c).guardedObservations (lookup (before c))=none) :
    let j := image.atRow c
    let A := (ss j.1).get j.2
    ∀ tail,A.initial.guardedObservations (lookup (A.pre++tail))=none := by
  intro j A tail
  change ((ss (image.atRow c).1).get (image.atRow c).2).initial.guardedObservations
    (lookup (((ss (image.atRow c).1).get (image.atRow c).2).pre++tail))=none
  rw [image.directory c,image.coreBank c]
  exact (FinalCell.finite_guarded_tail N cell c siteID edgeID portID owner state (reports c) ho hin schema
    locality relative _ _ _ tail).trans bad

include ho hin schema locality relative in
/-- At a failed original cell no actual clocked validator can return, for
either sign and for any received report digits. -/
theorem OriginalRows.no_return (c : Fin C) (bad : (dir c).guardedObservations (lookup (before c))=none) :
    let j := image.atRow c
    let A := (ss j.1).get j.2
    0<w → A.initial.ProfileWidths →
    (∀ x : Fin A.report.tailWidth → Bool,FiniteDiagonal.CellTrace.Copied.FitsClock A.augmented w order A.privateWires
      (A.boundary++List.ofFn x)) →
    ∀ (r : ReportCell (layout j.1)), r.bits.length=A.report.tailWidth → ∀ ret,¬ A.Returns w order r ret := by
  intro j A hw profile clock r len ret
  exact A.no_return (image.unsigned c) (OriginalRows.absent_tail N cell siteID edgeID portID state owners slot ports owner reports q raw ss image ho hin schema locality relative c bad) hw profile clock r len ret

variable {gen : CellMacro.Generator.Fragment CellMacro.Generator.IO} {Prefix : Fin T → Type}
    {pub : Fin T → RoutingISA.Arg → Word w} {mem : ∀ u,Prefix u → Memory w}
    {cells : ∀ u a,GeneratedCells gen order (pub u) (mem u a)} {pre : ∀ u, Prefix u}
    (J : JoinedCells pub mem cells pre) (z : J.Private)
    (r : NativeReports ss) (physical : J.ReportImage z ss r)

include image physical ho hin schema locality relative in
/-- Recover all original compact guards from the true positive product.
The supplied pin condition is checked by the native control visits before
the report-stage state exists. Failed original cells have zero local weight
on every proposed report, including otherwise valid subtotal headers. -/
theorem OriginalRows.guarded_of_nonzero (pins : Path.Pins N cell slot (rawPath N cell edgeID state owners q raw))
    (weight : J.privateWeight z ≠ 0) : guard q raw := by
  refine ⟨pins,?_⟩
  intro c
  let j := image.atRow c
  let A := (ss j.1).get j.2
  let row := (r j.1).val.get (Fin.cast (assignedRows_length (r j.1)).symm j.2)
  cases obs : (dir c).guardedObservations (lookup (before c)) with
  | some os => exact ⟨os,rfl⟩
  | none =>
    have zero : A.reportWeight row=0 := A.reportWeight_zero (image.unsigned c)
      (OriginalRows.absent_tail N cell siteID edgeID portID state owners slot ports owner reports q raw ss image ho hin schema locality relative c obs) row
    have nonzero := (Finset.prod_ne_zero_iff.mp weight) (physical.number ⟨j.1,j.2⟩) (Finset.mem_univ _)
    rw [physical.directory,physical.privateBits,physical.external,← List.append_assoc] at nonzero
    exact (nonzero zero).elim

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveCoreReceived
section
/-! # Original private banks at their physical report ordinals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs CellSparse
open DiagonalTallyCellReports
open scoped Classical

/-- The owned rows in native visitation order, with their published global cell
numbers. Empty teams and cells with empty bundle inventories are included. -/
structure ReceivedRows {T : ℕ} (layout : Fin T → ReportLayout) (C : ℕ) where
  /-- The physically published compact report rows of each team. -/
  cells : ∀ u, List (ReportCell (layout u))
  /-- The global numeral for every compact team-local ordinal. -/
  order : (Σ u : Fin T, Fin (cells u).length) ≃ Fin C
  number : ∀ u i, ((cells u).get i).number=(order ⟨u,i⟩).val

variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle)
    (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 "key" => (fun v => (cell v).val)
local notation3 "progs" => (fun v => (state v).program)
local notation3 "size" => placedSize N state
local notation3 "guessed" c => privateWires N cell size c (raw c)
local notation3 "staged" c => privateStaging N cell size c (raw c)
local notation3 "supplied" c => pathSupply N cell edgeID portID owners slot ports q c
local notation3 "originalBank" c => bank N cell c size (guessed c) (staged c) (supplied c)

/-- Native addresses of all report count bits at the team which visits the cell. -/
noncomputable def ReceivedRows.countReports (c : Fin C) : List (List ℕ) :=
  let l := layout (R.order.symm c).1
  countFields (FinalCell.countBase N key progs c.val) l.gadgets l.countWidth

local notation3 "fields" => R.countReports N cell state
local notation3 "initial" c => FinalCell.directory owner N key siteID edgeID portID progs (Fin.val c) (fields c)

/-- Attach the routed supply and the original private bank to the physical row.
The observation payload uses the actual guard result even before acceptance
has been checked. -/
noncomputable def ReceivedRows.assignedAt (u : Fin T) (i : Fin (R.cells u).length) : AssignedCell (layout u) :=
  let c := R.order ⟨u,i⟩
  let widths := Packing.FinalReports.bank_sizes N cell progs c
  FinalCell.assignedReport N key c.val siteID edgeID portID owner progs ((R.cells u).get i)
    ((guessed c) ∘ Fin.cast widths.1) ((staged c) ∘ Fin.cast widths.2.1)
    ((supplied c) ∘ Fin.cast widths.2.2) (bottom c)
    (((initial c).guardedObservations (lookup (originalBank c))).getD [])

local notation3 "row" => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw

/-- The directory is assembled at the published global number of this very row. -/
theorem ReceivedRows.assignedAt_directory (u : Fin T) (i : Fin (R.cells u).length) :
    (row u i).initial=initial (R.order ⟨u,i⟩) := by
  simp only [assignedAt,FinalCell.assignedReport,countReports,Equiv.symm_apply_apply]

/-- The compact validator receives the original guessed, staged and supplied
bits consecutively, with precisely the same ordering under the native numeral. -/
theorem ReceivedRows.assignedAt_pre (u : Fin T) (i : Fin (R.cells u).length) :
    (row u i).pre=originalBank (R.order ⟨u,i⟩) := by
  let c := R.order ⟨u,i⟩
  let widths := Packing.FinalReports.bank_sizes N cell progs c
  let g := (guessed c) ∘ Fin.cast widths.1
  let a := (staged c) ∘ Fin.cast widths.2.1
  let x := (supplied c) ∘ Fin.cast widths.2.2
  change List.ofFn (Fin.append g a) ++ List.ofFn x=originalBank c
  rw [List.ofFn_fin_append,List.append_assoc]
  exact FinalTies.bank_nat N cell c progs (guessed c) (staged c) (supplied c)

/-- A successful original guard supplies the actual observation list in the
received cell, including the case of a successful empty observation list. -/
theorem ReceivedRows.assignedAt_observed (u : Fin T) (i : Fin (R.cells u).length)
    (passed : ∃ os, (initial (R.order ⟨u,i⟩)).guardedObservations
      (lookup (originalBank (R.order ⟨u,i⟩)))=some os) :
    (row u i).initial.guardedObservations (lookup (row u i).pre)=some (row u i).observations := by
  obtain ⟨os,ok⟩ := passed
  rw [R.assignedAt_directory,R.assignedAt_pre,ok]
  change some os=some (((initial (R.order ⟨u,i⟩)).guardedObservations
    (lookup (originalBank (R.order ⟨u,i⟩)))).getD [])
  rw [ok]
  rfl

/-- All physical private assignments on one team, in the visit order of
its frozen report rows. -/
noncomputable def ReceivedRows.assigned (u : Fin T) : List (AssignedCell (layout u)) :=
  List.ofFn (row u)

local notation3 "allRows" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw

/-- The native report-stage input is exactly the immutable row list on which
the assignment was constructed. -/
theorem ReceivedRows.assigned_report (u : Fin T) :
    (allRows u).map AssignedCell.report=R.cells u := by
  simp [assigned,assignedAt,FinalCell.assignedReport,List.map_ofFn,Function.comp_def]

/-- Every original cell occurs once at its actual local ordinal. This
receipt is defined on arbitrary original banks, including failed guards. -/
noncomputable def OriginalRows.ofReceived (unsigned : ∀ v,(state v).program.SignFree) :
    OriginalRows N cell siteID edgeID portID state owners slot ports owner fields q raw allRows := by
  let ordinal (c : Fin C) : Σ u : Fin T, Fin (allRows u).length :=
    let j := R.order.symm c
    ⟨j.1,Fin.cast (List.length_ofFn (f:=row j.1)).symm j.2⟩
  have dir (c : Fin C) : ((allRows (ordinal c).1).get (ordinal c).2).initial=initial c := by
    let j := R.order.symm c
    have h := R.assignedAt_directory N cell siteID edgeID portID state owners slot ports owner bottom q raw j.1 j.2
    change (row j.1 j.2).initial=initial (R.order j) at h
    rw [show R.order j=c from R.order.apply_symm_apply c] at h
    simpa [ordinal,ReceivedRows.assigned,j] using h
  refine ⟨ordinal,dir,?_,?_⟩
  · intro c
    let j := R.order.symm c
    have h := R.assignedAt_pre N cell siteID edgeID portID state owners slot ports owner bottom q raw j.1 j.2
    change (row j.1 j.2).pre=originalBank (R.order j) at h
    rw [show R.order j=c from R.order.apply_symm_apply c] at h
    simpa [ordinal,ReceivedRows.assigned,j] using h
  · intro c
    rw [dir c]
    exact sortedDirectory_signFree N key siteID edgeID portID owner progs c.val (fields c) unsigned

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveCoreDirectories
section
/-! # Enumerating the original cell banks from the compact native report directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open RoutingISA TypedTaskBuilder DiagonalTallyCellReports ReportDirectory Packing.BundleDirectory
open Packing.BottomReports CellSparse
open scoped Classical

variable {T C : ℕ} (layout : Fin T → ReportLayout)
    (d : Fin T → Packing.BundleDirectory.Layout) (rows : Fin T → CellControlRows.Layout)
    (host : ∀ u, Fin (d u).bundles → Fin (d u).cells) (source : ∀ u, Fin (d u).bundles → ReportBundle)
    (prior : Fin T → ℕ → ℕ) (digits : ∀ u, ℕ → Fin (layout u).gadgets → Fin (layout u).countWidth → Bool)
    (team : Fin C → Fin T)
    (size : ∀ u,(rows u).cells=C) (nativeTeam : ∀ u,(rows u).team=u.val)
    (stored : ∀ u (c : Fin C),(rows u).owner (grouped (d u) (host u) (source u) (prior u)) c.val=(team c).val)

local notation3 "middle" u => grouped (d u) (host u) (source u) (prior u)
local notation3 "directory" u => directoryCells (d u) (rows u) (layout u) (host u) (source u) (middle u) (digits u)

private theorem atDirectory (u : Fin T) (i : Fin (directory u).length) :
    (directory u).get i = directoryCell (d u) (rows u) (layout u) (host u) (source u)
      (middle u) (digits u) (globalCell (rows u).toLayout (middle u) i.val) :=
  List.get_ofFn _ i

private noncomputable def localOrder (u : Fin T) :
    Fin (directory u).length ≃ {c : Fin C // team c=u} := by
  refine (finCongr (List.length_ofFn)).trans ((ownedOrder (rows u).toLayout (middle u)).symm.trans
    (Equiv.subtypeEquiv (finCongr (size u)) ?_))
  intro j
  change (rows u).owner (middle u) j.val=(rows u).team ↔ team (Fin.cast (size u) j)=u
  rw [nativeTeam u,← Fin.val_inj,← stored u (Fin.cast (size u) j)]
  rfl

/-- The actual marker-free grouped directory and compact native owner scan
enumerate every original cell exactly once, using their global cell numbers.
Only the stored owner words and team frame numbers enter this proof. -/
noncomputable def ofDirectories : ReceivedRows layout C where
  cells := fun u => directory u
  order := (Equiv.sigmaCongrRight (localOrder layout d rows host source prior digits team size nativeTeam stored)).trans
    (Equiv.sigmaFiberEquiv team)
  number := by
    intro u i
    have lim : i.val < (rows u).before (middle u) (rows u).cells := by
      simpa only [directoryCells,List.length_ofFn] using i.isLt
    change ((directory u).get i).number=(localOrder layout d rows host source prior digits team size nativeTeam stored u i).val.val
    rw [atDirectory layout d rows host source prior digits u i]
    change globalCell (rows u).toLayout (middle u) i.val=_
    rw [globalCell,dite_eq_left lim]
    rfl

local notation3 "received" => ofDirectories layout d rows host source prior digits team size nativeTeam stored

/-- The grouped native directory presents this cell on its actual owning team. -/
theorem ofDirectories_owner (u : Fin T) (i : Fin ((received).cells u).length) :
    team ((received).order ⟨u,i⟩)=u :=
  (localOrder layout d rows host source prior digits team size nativeTeam stored u i).property

/-- At its global numeral the emitted row has precisely the stable filter of
all original bundle source ordinals, even if the filter is empty. -/
theorem ofDirectories_bundles (u : Fin T) (i : Fin ((received).cells u).length) :
    (((received).cells u).get i).bundles =
      (sourceRows (host u) ((received).order ⟨u,i⟩).val).map (source u) := by
  rw [← (received).number u i]
  change ((directory u).get i).bundles=(sourceRows (host u) ((directory u).get i).number).map (source u)
  rw [atDirectory layout d rows host source prior digits u i]
  rfl

/-- On the actual one-copy physical payload, the stable group has exactly the
marked copy count required by the native private validator. Its uses may be
resampled on any candidate report tape. -/
theorem ofDirectories_useCount (u : Fin T) (i : Fin ((received).cells u).length)
    (bundle : Fin (d u).bundles → Bundle) (body : Fin (d u).bundles → List Factor)
    (bank : Fin (d u).bundles → ℕ → Bool)
    (payload : ∀ j,source u j=physicalBundle (bundle j).header (body j) (bundle j).factors (bank j))
    (tape : ℕ → Bool) (offset : ℕ) :
    ((tapeBundles tape offset (((received).cells u).get i).bundles).map ReportBundle.useCount).sum=
      (((sourceRows (host u) ((received).order ⟨u,i⟩).val).map bundle).map Bundle.useBits).sum := by
  rw [ofDirectories_bundles]
  simp only [tapeBundles_useCount,List.map_map,Function.comp_def,payload,physicalBundle,ReportBundle.useCount,
    positions_length,Bundle.useBits]

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEmittedReceivedNumber
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The original global number of every received compact ordinal -/

namespace Cube.Physical.NativeAssignments

open DiagonalTallyCellReports

/-- Reindexing an emitted array by its true length recovers the received row number at the
same natural ordinal. -/
theorem ReceivedRows.emittedNumber {T C n : ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (u : Fin T) (size : n=(R.cells u).length) (number : Fin n → Fin C) (global : ℕ → ℕ)
    (read : ∀ j, (number j).val=global j.val)
    (scheduled : ∀ j, number j=R.order ⟨u,Fin.cast size j⟩) :
    ∀ i : Fin (R.cells u).length, (R.cells u)[i].number=global i.val := by
  intro i
  let j := Fin.cast size.symm i
  have ij : Fin.cast size j=i := Fin.ext rfl
  have row := scheduled j
  rw [ij] at row
  exact (R.number u i).trans ((congrArg Fin.val row).symm.trans (read j))

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalReceivedLedgerOrder
section
/-! # The signed operand order on the actual compact native report table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open DiagonalTallyCellReports

variable {T C : ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (owner : Fin C → Fin T) (stored : ∀ j, owner (R.order j) = j.1)

/-- Restrict the joint physical cell enumeration to the records visited by
one processor, in their actual memory order. -/
noncomputable def compactOrder (t : Fin T) :
    Fin (R.cells t).length ≃ {c : Fin C // owner c=t} := Equiv.ofBijective
  (fun i => ⟨R.order ⟨t,i⟩,stored ⟨t,i⟩⟩) (by
    constructor
    · intro i j eqn
      exact heq_iff_eq.mp ((Sigma.mk.inj_iff.mp (R.order.injective (congrArg Subtype.val eqn))).2)
    · rintro ⟨c,owned⟩
      obtain ⟨⟨v,i⟩,sameCell⟩ := R.order.surjective c
      have same : v=t := (stored ⟨v,i⟩).symm.trans ((congrArg owner sameCell).trans owned)
      subst v
      exact ⟨i,Subtype.ext sameCell⟩)

open Crossing Diagonal.CellEntries NativeLedger FiniteEvaluator BorderVNP.Cube.Tally
open scoped Classical

variable {D n d blocks b h K s B H U : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {cell : N.Site → Fin C}
    (tags : N.Tables (Entry (Fin H) (Fin U))) (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
    (label : Fin C → Label (n+1) d) (team : Fin d → Fin T) (path : Path N cell n d blocks b h K s)
    (owners : ∀ j, pathCellOwner label team path (R.order j)=j.1)

/-- An order on the sources of a signed team. Cell ordinals come from
its real compact report table and cube ordinals from the signed vertex
scanner on this path. Unary slots have their complete finite enumeration. -/
noncomputable def ledgerOrder (t : Fin T) : Orders tags words label team path t where
  nUse := Fintype.card {i // routedPowerOwner tags words label team path i=t}
  uses := (Fintype.equivFin _).symm
  nCell := (R.cells t).length
  cells := R.compactOrder (pathCellOwner label team path) owners t
  nVertex := (CubeVisits.teamList (chosen b s path.2.2.2.1) blocks (Fin.val ∘ team) t.val).length
  vertices := nativeVertexOrder label team path t

variable {l : ReportLayout} (rc : ReceivedRows (fun _ : Fin T => l) C)

/-- Obtain the descriptor of a global cell at its actual publishing processor and
compact ordinal, including cells that have no private rows. -/
def nativeReport (c : Fin C) : ReportCell l :=
  let j := rc.order.symm c
  (rc.cells j.1).get j.2

variable (numTags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets)))
    (numWords : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N numTags)
    (hosts : ∀ j, pathCellOwner label team path (rc.order j) = j.1)

/-- The report cells passed to the signed subtotal routine are exactly the
list returned by this processor. The physical vertex ordering operation preserves
this equality. -/
theorem teamReports_native (t : Fin T) :
    let o := rc.ledgerOrder numTags numWords label team path hosts t
    teamReports numTags numWords label team path t (Orders.withNativeVertices numTags numWords label team path t o)
      rc.nativeReport = rc.cells t := by
  intro o
  change (List.ofFn fun j => rc.nativeReport (rc.order ⟨t,j⟩))=_
  let get (j : (t : Fin T) × Fin (rc.cells t).length) := (rc.cells j.1).get j.2
  exact (congrArg List.ofFn (funext fun i => congrArg get (rc.order.symm_apply_apply ⟨t,i⟩))).trans
    (List.ofFn_get (rc.cells t))

/-- The row for a global cell after the native count and use choices were
written onto its owner's actual compact report bank. -/
def reportedWithTape (stream : Fin T → ℕ → Bool) (start : Fin T → ℕ) (c : Fin C) : ReportCell l :=
  let j := rc.order.symm c
  let updated := tapeCells (stream j.1) (start j.1) (rc.cells j.1)
  updated.get (Fin.cast (tapeCells_length ..).symm j.2)

/-- A single source array works on every reported word of every team, at the
same report cursor and in the same native cell order as the signed suffix. -/
theorem teamReports_withTape (stream : Fin T → ℕ → Bool) (start : Fin T → ℕ) (t : Fin T) :
    let o := rc.ledgerOrder numTags numWords label team path hosts t
    teamReports numTags numWords label team path t (Orders.withNativeVertices numTags numWords label team path t o)
      (rc.reportedWithTape stream start) = tapeCells (stream t) (start t) (rc.cells t) := by
  intro o
  change (List.ofFn fun j => rc.reportedWithTape stream start (rc.order ⟨t,j⟩))=_
  let rows := fun t => tapeCells (stream t) (start t) (rc.cells t)
  let get (j : (t : Fin T) × Fin (rc.cells t).length) := (rows j.1).get (Fin.cast (tapeCells_length ..).symm j.2)
  refine (congrArg List.ofFn (funext fun i => congrArg get (rc.order.symm_apply_apply ⟨t,i⟩))).trans ?_
  apply List.ext_getElem
  · exact List.length_ofFn.trans (tapeCells_length ..).symm
  · intro i h h'
    simp only [List.getElem_ofFn]
    rfl

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalReportReaders
section
/-! # The native count and use readers that identify a physical path subtotal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open Crossing Diagonal.CellEntries DiagonalTallyCellReports DiagonalTallyMaterialize
open scoped Classical

variable {D C n d blocks b h K s T B : ℕ} {P : Type} {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {l : ReportLayout}
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets))) (x : Ports bits)
    (words : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N tags)
    (label : Fin C → Label (n+1) d) (team : Fin d → Fin T) (a : Path N cell n d blocks b h K s)
    (t : Fin T) (o : Orders tags words label team a t) (reports : Fin C → ReportCell l)
local notation3 (prettyPrint := false) "cs" => teamReports tags words label team a t o reports

/-- The actual passing sparse call of each cell supplies its complete checked
scalar rows in the native numbering and its observed report addresses. -/
structure ReportCellReaders (reports : Fin C → ReportCell l) where
  /-- The ordered count reader at each physically assigned cell. -/
  cells : ∀ c, CellRead {v : N.Site // cell v=c} l.gadgets
  siteID : ∀ c (v : {v : N.Site // cell v=c}) g, (((cells c).observed v).filterMap Prod.snd).count g.val =
    (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g
  fields : ∀ c,(cells c).directory.reportedCounts=countFields ((reports c).privateWires+(reports c).supplied)
    l.gadgets l.countWidth
  digits : ∀ c g j,(reports c).counts g j=(cells c).bank
    ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val)

/-- All operands read from a real signed report table: physical selected-bit
addresses, per-cell scalar counts, and the chronological ownership bijection. -/
structure ReportReaders where
  /-- Pointers of the native unary occurrence at its owning report cursor. -/
  use : PowerSlot (Fin T) (Fin l.parameters) B → UseRead
  /-- The ordered count reader at each physically assigned cell. -/
  cells : ∀ c, CellRead {v : N.Site // cell v=c} l.gadgets
  /-- Native report occurrences in bijection with this team's original numbered powers. -/
  source : UseOccurrence cs ≃ {i // routedPowerOwner tags words label team a i=t}
  useBit : ∀ i, (use i).bit=words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2
  align : ∀ row, let i := (source row).val
    occurrencePair cs row=(i.2.1.val,if (use i).bit then 2^i.2.2.val else 0)
  siteID : ∀ c (v : {v : N.Site // cell v=c}) g,(((cells c).observed v).filterMap Prod.snd).count g.val =
    (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g
  fields : ∀ c,(cells c).directory.reportedCounts=countFields ((reports c).privateWires+(reports c).supplied)
    l.gadgets l.countWidth
  digits : ∀ c g j,(reports c).counts g j=(cells c).bank
    ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val)

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end
