-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0123
import OAI.Fused.W0122
import OAI.Fused.W0088
import OAI.Fused.W0120
import OAI.Fused.W0072a
import OAI.Fused.W0102
import OAI.Fused.W0112
import OAI.Fused.W0113
import OAI.Fused.W0050
import OAI.Fused.W0099
import OAI.Fused.W0083
import OAI.Fused.B0338
import OAI.Fused.W0109p1
import OAI.Computability.BorderVNP.PackedFrozenRowCapacity
import OAI.Fused.B0314a

-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkSelectedPreCost
section
/-! # Charging the actual grouped exterior directories and inherited subdivision gates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity Packing Packing.Inherited
open Packing.Inherited.WorkWords EnrichedOuter TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m np : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
variable {start : ℕ}

/-- The extra subdivision gates beyond the shared geometric compiler, as a polynomial
of its address length times the original epoch rectangle. -/
noncomputable def widthPreFactor := 1+fan S*32000*66^3*(2*interiors S+1)

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {T n r : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (C : Compiled bits deep budget cap (60*logWidth r n))

/-- A single copy of the original geometric pre-frame and the additional physical gates
of all of its children's work and extent directories, on the real selected rectangles. -/
theorem Compiled.widthPre_rowWork (p : WorkWords.Ports np) (base : np ≤ CoverScale.sites (Cube D) start)
    {t : ℕ} (ht : t<T) {den cut : Fin S.rounds → ℕ}
    (ranges : ∀ i : Fin S.rounds, Ranges S r n start t i (den i) (cut i)) (hL : 1 ≤ logWidth r n) :
    let A := C.atLevel t ht
    let shape := boundaryShape S start t
    (A.widthPre rfl (p.outer S start t) (boundary_fits S ranges).1).size ≤
      A.pre.size + rowWork (widthPreFactor S) (CoverScale.sites (Cube D) start) (logWidth r n) 3 shape := by
  intro A shape
  let next := before S start t 0
  let V := CoverScale.sites (Cube D) start
  let L := logWidth r n
  let w := 60*L
  let first : Fin S.rounds := ⟨0,S.rounds_pos⟩
  have fitE : next.edges ≤ 2^w :=
    (Nat.le_mul_of_pos_left _ S.positiveFanIn).trans (ranges first).words.2.2.2.2.1
  have ports : portCapacity S np t ≤ next.sites := widthPorts_le S base t 0
  have cost := widthCharge_cubic next.edges ports (boundary_fits S ranges).1 fitE rfl hL
  have raw := A.widthPre_size rfl (p.outer S start t) (boundary_fits S ranges).1
  rw [Nat.add_assoc] at raw
  have rows : next.sites+next.edges+1 ≤ (2*interiors S+1)*shape.volume V := by
    apply LE.le.trans (b := next.volume V)
    · dsimp only [Shape.volume]; omega
    · exact shape.subdivide_volume (interiors S) V
  have bump : 1 ≤ shape.volume V * L^3 := by
    have volume : 1 ≤ shape.volume V := by dsimp only [Shape.volume]; omega
    exact Nat.mul_pos volume (Nat.pow_pos hL)
  apply raw.trans
  apply Nat.add_le_add_left
  apply (Nat.add_le_add bump (Nat.mul_le_mul_left (fan S) cost)).trans
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left (fan S) (Nat.mul_le_mul_right (L^3)
    (Nat.mul_le_mul_right (66^3) (Nat.mul_le_mul_left 32000 rows)))) _).trans_eq
  unfold rowWork widthPreFactor
  dsimp only [V,L]
  ring

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkSelectedNodeCost
section
/-! # Sparse width-gate charge at the real selected node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity Packing Packing.Inherited
open Packing.Inherited.WorkWords EnrichedOuter TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1200000

variable {D m np : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Coefficient of the scan and birth-word operations for each row of the joined children. -/
noncomputable def widthNodeFactor : ℕ := (4100+100*(2*e.count+1+birthNodes e))*widthScanFactor S*65^3

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {n r start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (C : Compiled bits deep budget cap (60*logWidth r n))

/-- The additional width gates of the actual selected inner step cost one cubic word
polynomial per row of its input rectangle, including every exterior port and birth guess. -/
theorem Compiled.widthSteps_rowWork (p : WorkWords.Ports np) (base : np ≤ CoverScale.sites (Cube D) start)
    {t : ℕ} (ht : t<T) (wr : WidthRanges S start T (60*logWidth r n)) (i : Fin S.rounds) {den cut : ℕ}
    (range : Ranges S r n start t i den cut) (hL : 1 ≤ logWidth r n)
    (hseeds : seedCount S start t i ≤ CoverScale.sites (Cube D) start*bins S) :
    let A := C.atLevel t ht
    let step := A.program.widthSteps (p.outer S start t) (width_rectangle S deep ht) (wr.successor t ht)
    (step i.val i.isLt).size ≤ (C.nodes t ht i).size + rowWork (widthNodeFactor S) (CoverScale.sites (Cube D) start)
      (logWidth r n) 3 ((before S start t i).parallel S.fanIn) := by
  intro A step
  let N := S.fanIn*Parallel.nestedCapacity S.fanIn (portCapacity S np t) i.val
  let L := logWidth r n
  let R := widthScanRows S start t i N
  let V := CoverScale.sites (Cube D) start
  let next := before S start t (i.val+1)
  let sub := (before S start t i).parallel S.fanIn
  have ports : N ≤ sub.sites := Nat.mul_le_mul_left S.fanIn (widthPorts_le S base t i.val)
  have rows : 1+CellAddressCircuit.count next.sites next.edges N next.sites ≤ R := Nat.le_add_right _ _
  have seeds : S.source.stageSeeds S.last (S.high (offset S start t)) i ≤ R := by
    rw [stageSeeds_offset S deep ht i]
    exact Nat.le_add_left _ _
  have raw := A.program.widthSteps_cubic (p.outer S start t) (width_rectangle S deep ht) (wr.successor t ht) i
    rows seeds (show 60*L ≤ 64*L by omega) (widthScanRows_log S range hL ports)
  exact raw.trans (Nat.add_le_add_left (widthScanRows_cubic S _ hL hseeds ports) _)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkInner
section
/-! # Executing the complete inner work-width compiler on its actual outer history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.StaticRows Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank
open SourcePath.NamedRun Packing.PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2100000
set_option maxRecDepth 3000

variable {D m np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

local notation3 (prettyPrint := false) "child" => OuterWidthPins S start shape w t
local notation3 (prettyPrint := false) "slots" => 1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius))
variable (header : WorkWords.Ports np) (port : Port (fan S) P t ↪ Fin np)
variable (seedNum : ∀ i : Fin S.rounds, ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
variable (number : e.Entry → ℕ)
variable (hv : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites) (fit0 : V 0 ≤ 2^w)
variable (rect : ∀ i : Fin S.rounds, V (i.val+1) = siteCapacity e (S.fanIn*V i.val)
    (Fintype.card (Shortening.PublicDenseReceipt.Seed (S.source.pattern i).bins (S.level (offset S start t) (i.val+1)))))
variable (fits : ∀ i : Fin S.rounds, V (i.val+1) ≤ 2^w)
variable (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
variable (old : ∀ i, Site.Programs (c i).val.pack.layout)
variable (y : Fin (fan S) → OuterWidthPins S start shape w t → Bool)
variable (bound : ℕ → ℕ) (B : ℕ)

local notation3 (prettyPrint := false) "rows" => A.program.privateSiteRows port seedNum
local notation3 (prettyPrint := false) "pre" => A.widthPre hv header fit0
local notation3 (prettyPrint := false) "steps" => A.program.widthSteps header rect fits
local notation3 (prettyPrint := false) "run" => A.epoch.run c
local notation3 (prettyPrint := false) "inputBits" => Function.uncurry y

/-- The subdivision and every selected arithmetic node compute the complete named root
state, both permanent site words and the port directory of the same private history. -/
theorem widthInner_read
    (baseWidths : (PortTable.mk np port header).Widths (width bits (fan S) t) w)
    (childRead : ∀ i, WidthReads (c i).val (old i) (y i))
    (portReads : ∀ i, header.Reads (c i).val.pack.layout (c i).val.rows.site port)
    (childCap : ∀ i, SiteCap (c i).val.route (old i).bankFields true B)
    (baseBound : 1040*(slots)*B ≤ bound 0) (leafFit : 1040*(slots)*B < 2^w)
    (positive : ∀ i : Fin S.rounds, 0 < bound i.val)
    (growth : ∀ i : Fin S.rounds, loadMultiplier e*(S.source.pattern i).record*S.fanIn*bound i.val ≤ bound (i.val+1))
    (word : ∀ i : Fin S.rounds, 2*bound (i.val+1) < 2^w)
    (q : A.epoch.F.Hist (run).flat) :
    WidthRead header port bound S.rounds ((A.returned c).run.root q) (A.rootPrivate rows c old number q)
      (A.widthRoot pre steps c q inputBits) := by
  let pr := A.epoch.installedPrivatePrograms rows c old
  let read := WidthRead (k := S.fanIn) (bits := width bits (fan S) t) (src := S.source) (keep := fun _ _ => True) (last := S.last)
    (high := S.high (offset S start t)) (cap := cap) (V := V) (E := E) (w := w) (Extra := fun _ => Unit)
    header port bound
  have hl (i : Fin (fan S)) : read 0 ((run).flat i) (pr i) (fun j => (pre).eval inputBits (i,j)) := by
    constructor
    · exact A.widthPre_assigned hv header fit0 y c (fun a => (childRead a).geometry) i
    · exact fun b => A.widthPre_covers hv fit0 y rows c old header (fun a => (childRead a).geometry)
        (fun a => (childRead a).covers true) portReads baseWidths.fit
        (A.widthPre_room rows c old childCap leafFit) i b
    · exact A.widthPre_ports rows c header portReads i
    · have hcap := A.epoch.installedPrivatePrograms_bank_within rows c old true B childCap i
      exact fun tile => (hcap tile).trans baseBound
  exact A.epoch.F.private_flat_output A.program.saveNames rows number (A.program.program.codec A.program.fits)
    steps read (fun i states hist prior assigned previous => A.program.widthSteps_read header port rect fits
      seedNum number bound baseWidths positive growth word i states hist prior assigned previous)
    (run).flat pr ((pre).eval inputBits) hl q

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkSelectedFrames
section
/-! # The actual width-bearing gate families at every selected processor level -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.PhysicalEpochs EnrichedOuter
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

variable {D m np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
variable (C : Compiled bits deep budget cap w) (p : WorkWords.Ports np) (port : P ↪ Fin np)
variable (ranges : WidthRanges S start T w)
/-- The single sequence of gates used by every history. The site rectangles and static
exterior-port columns depend on the schedule, before any histogram is supplied. -/
noncomputable def widthFrames : WidthFrames C where
  pre t ht := (C.atLevel t ht).widthPre rfl (p.outer S start t) (ranges.initial t ht)
  innerStep t ht := (C.atLevel t ht).program.widthSteps (p.outer S start t)
    (width_rectangle S deep ht) (ranges.successor t ht)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkSelected
section
/-! # The physical width compiler for the entire selected processor schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.PhysicalEpochs EnrichedOuter
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

variable {D m np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
variable (C : Compiled bits deep budget cap w) (p : WorkWords.Ports np) (port : P ↪ Fin np)
variable (ranges : WidthRanges S start T w)
variable (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
variable (number : e.Entry → ℕ) (B : ℕ)

/-- The static exterior header and the true expanded budget on a state reached by the
outer recursion. -/
def WidthInvariant (t : ℕ)
    (a : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t) (pr : Site.Programs a.val.pack.layout) : Prop :=
  (p.outer S start t).Reads a.val.pack.layout a.val.rows.site (privatePorts S port t) ∧
    SiteCap a.val.route pr.bankFields true (S.publicProgramFactor^t*B)

/-- Every wrapped selected node has the required root readback and propagates the outer
invariant. A single word bound at the full horizon pays for all internal depth budgets. -/
theorem widthFrames_innerReads (small : (PortTable.mk np port p).Widths bits w)
    (room : 2*(S.publicProgramFactor^T*B) < 2^w) :
    (C.widthFrames p ranges).InnerReads (C.privateSiteRows port seeds) number
      (WidthInvariant (S := S) (bits := bits) (budget := budget) (start := start) (w := w) p port B) := by
  intro t ht c old y child q
  let A := C.atLevel t ht
  let childB := S.publicProgramFactor^t*B
  let stageB := widthBudget S childB
  have childCaps (i) : SiteCap (c i).val.route (old i).bankFields true childB := (child i).1.2
  have childPort (i) : (p.outer S start t).Reads (c i).val.pack.layout (c i).val.rows.site
      (privatePorts S port t) := (child i).1.1
  have hB : 0 < childB :=
    (Nat.add_pos_left (by decide : 0<1) _).trans_le (childCaps ⟨0,pow_pos S.positiveFanIn _⟩ 1)
  have fits (j) (hj : j ≤ S.rounds) : 2*stageB j < 2^w :=
    (Nat.mul_le_mul_left 2 (widthBudget_horizon S B ht hj)).trans_lt room
  have leafFits : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*childB < 2^w := by
    have h := fits 0 (Nat.zero_le _)
    simp only [stageB,widthBudget,pow_zero,one_mul] at h
    omega
  have leafBound : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*childB ≤ stageB 0 := by
    simp only [stageB,widthBudget,pow_zero,one_mul,le_refl]
  have read := A.widthInner_read (header := p.outer S start t) (port := privatePorts S port t)
    (seedNum := seeds t) (number := number) (hv := rfl) (fit0 := ranges.initial t ht)
    (rect := width_rectangle S deep ht) (fits := ranges.successor t ht) (c := c) (old := old) (y := y)
    (bound := stageB) (B := childB) (p.outer_widths port S start small t) (fun i => (child i).2)
    childPort childCaps leafBound leafFits (fun i => widthBudget_pos S hB i.val)
    (widthBudget_step S childB) (fun i => fits _ i.isLt) q
  refine ⟨⟨?_,?_⟩,⟨read.geometry,read.widths⟩⟩
  · exact A.widthReturn_ports c q _ _ read.ports
  · have bound := A.epoch.privatePrograms_bankCap (C.privateSiteRows port seeds t ht)
      number c old true childB childCaps q
    simpa only [childB,pow_succ',Nat.mul_assoc] using bound

variable {σ : Type} [Fintype σ]
    (base : Frame σ (Boundary.OuterWidthPins S start (boundaryShape S start) w 0)) (x : σ → Bool)
    (seed : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) 0) (old : Site.Programs seed.val.pack.layout)

/-- Evaluating the literal width-bearing selected tree computes the geometry and the
work or complete extent of every actual terminal site program, with zero in every hole. -/
theorem terminal_widths (small : (PortTable.mk np port p).Widths bits w)
    (room : 2*(S.publicProgramFactor^T*B) < 2^w)
    (basePorts : p.Reads seed.val.pack.layout seed.val.rows.site port)
    (baseCap : SiteCap seed.val.route old.bankFields true B)
    (baseRead : Boundary.WidthReads seed.val old (base.eval x))
    (q : (packHistory seed C.machine.epoch T).Index) :
    let a := ((packHistory seed C.machine.epoch T).term q).val
    let y := output (C.widthFrames p ranges).steps T le_rfl (repeatLeaf (fan S) base T) x
      (C.machine.packBits seed T le_rfl q)
    y ∘ Sum.inl = a.words ∧ ∀ b, WorkWords.Covers a.rows.flatten.site
      (fun v => let pr := (C.machine.terminalPrivatePrograms (C.privateSiteRows port seeds) number seed old q v).program
                if b then pr.size else pr.work) (assignedColumn b) y := by
  let inv := WidthInvariant (S := S) (bits := bits) (budget := budget) (start := start) (w := w) p port B
  have first : inv 0 seed old ∧ Boundary.WidthReads seed.val old (base.eval x) :=
    ⟨⟨basePorts,by simpa only [pow_zero,one_mul] using baseCap⟩,baseRead⟩
  exact (C.widthFrames p ranges).terminal_read (C.privateSiteRows port seeds) number inv base x seed old first
    (C.widthFrames_innerReads p port ranges seeds number B small room) q

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSelectedWidth
section
/-! # Auxiliary address widths of every selected native history

The exporter obtains work and full extents from one fixed width-augmented
selected schedule. Both are those of the recursively installed terminal
site programs of the history encoded in the input broadcast.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.PhysicalEpochs EnrichedOuter TerminalCells
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (C : Compiled bits deep budget cap w)
    (p : WorkWords.Ports np) (ranges : WidthRanges S start T w) {X : Type} [Fintype X] {reserve : ℕ}
    (widthBase : Frame X (Boundary.OuterWidthPins S start (boundaryShape S start) w 0))
    (widths : ℕ → ℕ) (ord : ∀ j, Machine.Guess S start (fun _ _ => w) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation "widthHist" => compile (WidthFrames.steps (widthFrames C p ranges)) T le_rfl (repeatLeaf (fan S) widthBase T)
local notation "sh" => boundaryShape S start T
local notation "geo" => Boundary.Pins S start (boundaryShape S start) w T

/-- The history-independent projection used as the route exporter's actual
auxiliary width source. -/
noncomputable def nativeWidthColumn (extent : Bool) :
    Frame ((X ⊕ Fin reserve) ⊕ geo) (Fin (sh).sites × Fin w) :=
  broadcastColumn widthHist (broadcastOrder (fan S) widths ord T) fit extent

/-- Connecting the augmented history to the native word costs only its
own gates, with no gate charge per copied input or output. -/
theorem nativeWidthColumn_size (extent : Bool) :
    (C.nativeWidthColumn p ranges widthBase widths ord fit extent).size = (widthHist).size := by
  exact broadcastColumn_size ..

variable (port : P ↪ Fin np)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ) (B : ℕ) (x : X → Bool)
    (leaf : Admissible (Boundary.Good (S:=S) (start:=start) (bits:=bits) (shape:=boundaryShape S start) (w:=w) budget) 0)
    (old : Site.Programs leaf.val.pack.layout)
    (base : Frame X (Boundary.Pins S start (boundaryShape S start) w 0)) (initial : base.eval x = leaf.val.words)

set_option maxHeartbeats 1500000 in
/-- For the same broadcast and any terminal route-word view, the actual fixed
auxiliary frame names exactly the work or total size of each surviving site
program. It emits zero in every unoccupied slot of the scheduled rectangle. -/
theorem terminal_native_widths (small : (PortTable.mk np port p).Widths bits w)
    (room : 2*(S.publicProgramFactor^T*B)<2^w) (basePorts : p.Reads leaf.val.pack.layout leaf.val.rows.site port)
    (baseCap : SiteCap leaf.val.route old.bankFields true B) (baseRead : Boundary.WidthReads leaf.val old (widthBase.eval x))
    (q : (packHistory leaf C.machine.epoch T).Index) (extent : Bool) (route : geo → Bool) :
    let word := (C.machine.nativeCode leaf base x initial widths ord fit q).val
    WorkWords.Covers ((packHistory leaf C.machine.epoch T).term q).val.rows.flatten.site
      (fun v => let prog := (C.machine.terminalPrivatePrograms (C.privateSiteRows port seeds) number leaf old q v).program
                if extent then prog.size else prog.work)
      (C.nativeWidthColumn p ranges widthBase widths ord fit extent) (Sum.elim (Sum.elim x word) route) := by
  intro word
  apply broadcastColumn_covers widthHist (broadcastOrder (fan S) widths ord T) fit _ _ extent x word route
    (C.machine.nativeCode_readProfile leaf base x initial widths ord fit q)
  exact (C.terminal_widths p port ranges seeds number B widthBase x leaf old small room basePorts baseCap baseRead q).2 extent

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSignedRows
section
/-! # Canonical signed terminal rows on the selected native profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicCapacity Shortening.PreparedBins
open BorderVNP.Epoch BorderVNP.Epoch.Round Packing TeamContraction ParseBatch
open Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts Diagonal.ExternalSew.RowTrace
open EnrichedOuter EnrichedOuter.Boundary TerminalCells Inherited.WorkWords
open VPVNP VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n copies w T start : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes d : ℕ) (order : Fin (tileCount axes d) ≃ (Fin axes → Deck (d+2)))
    (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    (C : Compiled (fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) deep budget cap w)

local notation "tiles" => tileCount axes d
local notation "block" => inputBlockWidth r n axes d
local notation "sh" => boundaryShape S start T
local notation "offs" => flatOffset (compiledOffset S start) T

variable (leaf : Admissible (Good (S := S) (start := start) (shape := boundaryShape S start) (w := w)
    (bits := fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) budget) 0)
    (installed : leaf.val.pack.layout = (DeckGrid.wiredGrid G axes d order position).groupedRepeat
      (fun _ : Fin (tileCount axes d) => inputBlockWidth r n axes d) order copies)
    (leafRows : ∀ a : Fin (tileCount axes d), (leaf.val.rows.site (leaf.val.pack.layout.attach a)).val = a.val)
    {X : Type} [Fintype X] (base : VerifierNetwork.Frame X (Pins S start (boundaryShape S start) w 0)) (x : X → Bool)
    (initial : base.eval x = leaf.val.words) {b cells reserve : ℕ}
    (widths : ℕ → ℕ) (ord : ∀ j, Machine.Guess S start (fun _ _ => w) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation "Γ" => (X ⊕ Fin reserve) ⊕ Pins S start (boundaryShape S start) w T

variable {np : ℕ} (header : Inherited.WorkWords.Ports np) (port : Fin (tileCount axes d) ↪ Fin np)
    (ranges : WidthRanges S start T w)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (entry : e.Entry → ℕ) (B₀ : ℕ)
    (widthBase : VerifierNetwork.Frame X (OuterWidthPins S start (boundaryShape S start) w 0))
    (old : Inherited.Site.Programs leaf.val.pack.layout)
    (small : (PortTable.mk np port header).Widths (fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) w)
    (room : 2*(S.publicProgramFactor^T*B₀)<2^w) (basePorts : header.Reads leaf.val.pack.layout leaf.val.rows.site port)
    (baseCap : PhysicalEpochs.SiteCap leaf.val.route old.bankFields true B₀)
    (baseRead : WidthReads leaf.val old (widthBase.eval x))

include leafRows small room basePorts baseCap baseRead in
set_option maxHeartbeats 1600000 in
/-- The signed terminal's true sewn endpoints, cell owners, cable widths,
and retained pre-sew program extents are read on the same
native profile word. The surviving site row numbers are those in the
physical original-grid directory. These extents are the work inputs to
the final incidence scan that prepares the sewn site programs. -/
theorem compiledSigned_retained_fields (count : (fan S)^T*copies = R+1)
    (number : (Cube D → Deck (EnrichedOuter.depth S start T+1)) ≃ Fin cells)
    (vf : (sh).sites ≤ 2^w) (cf : cells ≤ 2^b) (blockPos : 0 < block) (blockSmall : block ≤ link)
    (wordFit : copies*block < 2^w)
    (q : (packHistory leaf C.machine.epoch T).Index) :
    let s := ((packHistory leaf C.machine.epoch T).term q).val
    let p : FieldExport.Params := ⟨R,r,G.program.length+t,link,block,tiles⟩
    let hp : p.Valid := ⟨blockPos,blockSmall,gridRoom G Fintype.card_pos⟩
    let word := (C.machine.nativeCode leaf base x initial widths ord fit q).val
    let hist := compile C.machine.steps T le_rfl (repeatLeaf (fan S) base T)
    let y := Sum.elim (Sum.elim x word) (fun j => hist.eval
      (Sum.elim x (readProfile (broadcastOrder (fan S) widths ord T) fit word)) (.inl j))
    let F := TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := Fintype.card (Cube D))
      (d := EnrichedOuter.depth S start T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*block)
    let aux := C.nativeWidthColumn header ranges widthBase widths ord fit true
    let size := fun v => (C.machine.terminalPrivatePrograms (C.privateSiteRows port seeds) entry leaf old q v).program.size
    let source := boundFrame (factorEnum D) number cf (VerifierNetwork.Frame.initial Sum.inr) aux
    CellAddressPhysical.Represents (enrichedSewnLayout G axes d order position count C.machine leaf installed q)
        (fun v => number (reduceMove (EnrichedOuter.depth S start T) (s.route.origin v))) size s.rows.site
        (FieldExport.mergedEdges p hp s.rows.edge) finProdFinEquiv.toEmbedding (FieldExport.fields F p (attachedName offs copies))
        ((FieldExport.withSewnFields source).eval y) := by
  intro s p hp word hist y F aux size source
  let N := flattenPack T s.pack
  have cover : Covers s.rows.site size aux y := C.terminal_native_widths header ranges widthBase widths ord fit port seeds
    entry B₀ x leaf old base initial small room basePorts baseCap baseRead q true _
  let routePins := VerifierNetwork.Frame.initial (Sum.inr : Pins S start (boundaryShape S start) w T → Γ)
  have read : routePins.eval y = s.words := by
    have projected : routePins.eval y = output C.machine.steps T le_rfl (repeatLeaf (fan S) base T) x
        (readProfile (broadcastOrder (fan S) widths ord T) fit word) := by funext j; simp [routePins,y,hist,output]
    exact projected.trans (C.machine.nativeCode_state leaf base x initial widths ord fit q)
  have names (z : Fin ((fan S)^T) × Fin tiles) : (s.rows.site (N.layout.attach z)).val = offs z.1+z.2.val :=
    compiledPack_gridRow C leaf leafRows T le_rfl q z
  have old := route_represents (factorEnum D) number N s.route.flatten s.rows.flatten s.dummy
    finProdFinEquiv.toEmbedding vf cf (groupRow offs) (fun _ => copies*block)
    (fun z => (groupRow_pair offs z).trans (names z).symm) (fun _ => rfl) (fun _ => wordFit)
    (fun i hi => (hi ⟨finProdFinEquiv.symm i,finProdFinEquiv.apply_symm_apply i⟩).elim)
    routePins aux y (read.symm ▸ ((packHistory leaf C.machine.epoch T).term q).property.ready.flatten)
    size cover.live cover.hole
  let hosts := enrichedBlockHosts G axes d order position count C.machine leaf installed q
  have named (u : Fin (R+1)) (i : ℕ) (hi : i < tiles) :
      attachedName offs copies u.val i = (F.sites (s.rows.site (hosts.host (u,i)))).val := by
    have h := attached_name G Fintype.card_pos count N.layout s.rows.site offs names u i hi
    rw [enrichedBlockHosts_attached G axes d order position count C.machine leaf installed q] at h
    exact h
  have copiesPos : 0 < copies := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at count; omega)
  exact FieldExport.frame_represents p hp N.layout (groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count)
    hosts _ size s.rows.site s.rows.edge finProdFinEquiv.toEmbedding F source y old (attachedName offs copies) named
    ((Nat.le_mul_of_pos_left _ copiesPos).trans_lt wordFit)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentSelectedFields
section
/-! # Native fields of both terminal fragment directories

The grouped port directory determines the original block host on either initial grid.
Each canonical profile broadcast drives both endpoint scans and the public sparse
cable rows, with all numerical fit conditions derived from the original bank cap.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicCapacity Shortening.PreparedBins
open BorderVNP.Epoch BorderVNP.Epoch.Round Packing TeamContraction ParseBatch
open Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts Diagonal.ExternalSew.RowTrace
open EnrichedOuter EnrichedOuter.Boundary TerminalCells Inherited.WorkWords Packing.Inherited Packing.SewnField FieldExport
open VPVNP VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM
open private localRecords_mono from OAI.Fused.B0242
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n copies w T start : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes d : ℕ) (order : Fin (tileCount axes d) ≃ (Fin axes → Deck (d+2)))
    (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    (C : Compiled (fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) deep budget cap w)

local notation "tiles" => tileCount axes d
local notation "block" => inputBlockWidth r n axes d
local notation "sh" => boundaryShape S start T
local notation "offs" => flatOffset (compiledOffset S start) T

variable (leaf : Admissible (Good (S := S) (start := start) (shape := boundaryShape S start) (w := w)
    (bits := fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) budget) 0)
    (leafRows : ∀ a : Fin (tileCount axes d), (leaf.val.rows.site (leaf.val.pack.layout.attach a)).val = a.val)
    {X : Type} [Fintype X] (base : VerifierNetwork.Frame X (Pins S start (boundaryShape S start) w 0)) (x : X → Bool)
    (initial : base.eval x = leaf.val.words) {b cells reserve : ℕ}
    (widths : ℕ → ℕ) (ord : ∀ j, Machine.Guess S start (fun _ _ => w) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation "Γ" => (X ⊕ Fin reserve) ⊕ Pins S start (boundaryShape S start) w T

variable {np : ℕ} (header : Inherited.WorkWords.Ports np) (port : Fin (tileCount axes d) ↪ Fin np)
    (ranges : WidthRanges S start T w)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (entry : e.Entry → ℕ) (B₀ : ℕ)
    (widthBase : VerifierNetwork.Frame X (OuterWidthPins S start (boundaryShape S start) w 0))
    (old : Inherited.Site.Programs leaf.val.pack.layout)
    (small : (PortTable.mk np port header).Widths (fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) w)
    (room : 15*(S.publicProgramFactor^T*B₀)<2^w) (basePorts : header.Reads leaf.val.pack.layout leaf.val.rows.site port)
    (baseCap : PhysicalEpochs.SiteCap leaf.val.route old.bankFields true B₀)
    (baseRead : WidthReads leaf.val old (widthBase.eval x))


include leafRows room baseCap seeds entry in
set_option maxHeartbeats 2200000 in
/-- Any saved terminal returning the actual route and old program extent computes
the complete signed sewing fields, including vacant rows and endpoint validity. -/
theorem compiled_terminalFieldReads (count : (fan S)^T*copies=R+1)
    (number : (Cube D → Deck (EnrichedOuter.depth S start T+1)) ≃ Fin cells)
    (vf : (sh).sites ≤ 2^w) (cf : cells ≤ 2^b) (blockPos : 0<block) (blockSmall : block≤link)
    (wordFit : copies*block < 2^w) (q : (packHistory leaf C.machine.epoch T).Index)
    {Words : Type} [Fintype Words]
    (route : VerifierNetwork.Frame Words (Pins S start (boundaryShape S start) w T))
    (aux : VerifierNetwork.Frame Words (Fin (boundaryShape S start T).sites × Fin w))
    (y : Words → Bool) :
    let s := ((packHistory leaf C.machine.epoch T).term q).val
    let L := flattenPack T s.pack
    let p : FieldExport.Params := ⟨R,r,G.program.length+t,link,block,tiles⟩
    let hp : p.Valid := ⟨blockPos,blockSmall,gridRoom G Fintype.card_pos⟩
    let F := TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := Fintype.card (Cube D))
      (d := EnrichedOuter.depth S start T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*block)
    let src := boundFrame (factorEnum D) number cf route aux
    let lane := groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count
    let hosts := attachedHosts G Fintype.card_pos count L.layout
    let amount := fun u => ((C.machine.terminalPrivatePrograms (C.privateSiteRows port seeds) entry leaf old q) u).program.size
    route.eval y = s.words → WorkWords.Covers s.rows.site amount aux y →
    CellAddressPhysical.Represents (finalLayout p hosts)
      (fun v => number (reduceMove (EnrichedOuter.depth S start T) (s.route.origin v))) amount
      s.rows.site (mergedEdges p hp s.rows.edge) finProdFinEquiv.toEmbedding (FieldExport.fields F p (attachedName offs copies))
      ((withSewnFields src).eval y) ∧
    Fragment.FieldReads L.layout p hp lane hosts s.rows.site s.rows.edge finProdFinEquiv.toEmbedding
      F (attachedName offs copies) FinalTies.routePresent ((withSewnFields src).eval y)
      (fun u => ((C.machine.terminalPrivatePrograms (C.privateSiteRows port seeds) entry leaf old q) u).program.size) := by
  intro s L p hp F src lane hosts amount geo cover
  let rows := C.privateSiteRows port seeds
  let prior := C.machine.terminalPrivatePrograms rows entry leaf old q
  have names (z : Fin ((fan S)^T) × Fin tiles) : (s.rows.site (L.layout.attach z)).val = offs z.1+z.2.val :=
    compiledPack_gridRow C leaf leafRows T le_rfl q z
  have copiesPos : 0 < copies := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at count; omega)
  have oldFit (u : L.layout.Site) : incoming L.layout u < 2^w := by
    have covered := (cover.live u).symm.trans_lt (ParseBatchSort.value_lt _)
    exact (prior u).size.symm.le.trans_lt ((Nat.le_add_left _ _ : (prior u).program.incoming ≤ amount u).trans_lt covered)
  have owner (a : FreeBlock R tiles) : hosts.groupOwner a = L.layout.attach ((teamBlocks _ _ count a.1).1,a.2) := by
    simp only [hosts,attachedHosts,BlockHosts.groupOwner,dite_eq_left a.2.isLt]
    exact congrArg L.layout.attach (Prod.ext rfl (Fin.ext rfl))
  have stagedFit (u : L.layout.Site) : amount u + incoming (finalLayout p hosts) u < 2^w := by
    let data := prior.bankFields
    let tile := reduceMove (EnrichedOuter.depth S start T) (s.route.origin u)
    let test := fun z : L.layout.Site => reduceMove (EnrichedOuter.depth S start T) (s.route.origin z) = tile
    have grouped := grouped_records_of_owner G axes d ((fan S)^T) copies count L.layout hosts owner blockPos blockSmall true
      data.prior data.payload test
    have oldCap := C.machine.terminalPrivatePrograms_bankCap rows entry leaf old true B₀ baseCap q tile
    have single := CellAddresses.wireCapacity_le (finalLayout p hosts) id u data.prior data.payload
    have mono := localRecords_mono (finalLayout p hosts) true data.prior data.payload
      (fun a (ha : id a=u) => congrArg (fun z => reduceMove (EnrichedOuter.depth S start T) (s.route.origin z)) ha)
    have amountCap : amount u ≤ localRecords L.layout true data.prior data.payload test := by
      have h := InheritedBank.payload_incoming_le L.layout data.prior data.payload u test rfl
      exact (Nat.add_le_add (Nat.le_add_right _ _) (prior u).size.le).trans h
    have newBound := single.trans (mono.trans grouped)
    have budgetBound := (Nat.le_add_left _ 1).trans oldCap
    exact (Nat.add_le_add (amountCap.trans budgetBound) (newBound.trans (Nat.mul_le_mul_left 7 budgetBound))).trans_lt (by omega)
  have newFit (u : L.layout.Site) : incoming (finalLayout p hosts) u < 2^w :=
    (Nat.le_add_left _ _).trans_lt (stagedFit u)
  have ready : RouteRows.Ready (factorEnum D) L s.route.flatten s.rows.flatten s.dummy (route.eval y) :=
    geo.symm ▸ ((packHistory leaf C.machine.epoch T).term q).property.ready.flatten
  have checked := TerminalCells.route_represents (factorEnum D) number L s.route.flatten s.rows.flatten s.dummy
    finProdFinEquiv.toEmbedding vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*block)
    (fun z => (groupRow_pair offs z).trans (names z).symm) (fun _ => rfl) (fun _ => wordFit)
    (fun i hi => (hi ⟨finProdFinEquiv.symm i,finProdFinEquiv.apply_symm_apply i⟩).elim)
    route aux y ready amount cover.live cover.hole
  have post := frame_represents p hp L.layout lane hosts _ amount s.rows.site s.rows.edge finProdFinEquiv.toEmbedding F src y
    checked (attachedName offs copies) (attached_name G Fintype.card_pos count L.layout s.rows.site offs names)
    ((Nat.le_mul_of_pos_left _ copiesPos).trans_lt wordFit)
  have previous : (withSewnFields src).eval y ∘ Sum.inl = src.eval y := by
    funext z
    simp only [withSewnFields,VerifierNetwork.Frame.subst_eval,constants_eval,Function.comp_apply,Sum.elim_inl]
  refine ⟨post,?_,?_,Views.EndpointData.of_rep _ _ _ _ _ post,oldFit,newFit,?_,stagedFit,?_⟩
  · simp only [withSewnFields,VerifierNetwork.Frame.subst_eval,constants_eval,Sum.elim_inr]
    rfl
  · rw [previous]
    exact Views.EndpointData.of_rep _ _ _ _ _ checked
  · intro u
    rw [previous]
    exact checked.stage u
  · intro i
    have eq := congrFun previous (FinalTies.routePresent i)
    change (withSewnFields src).eval y (.inl (FinalTies.routePresent i)) = src.eval y (FinalTies.routePresent i) at eq
    rw [eq]
    exact FinalTies.route_present (factorEnum D) number cf L s.route.flatten s.rows.flatten s.dummy route aux y ready i

include leafRows small room basePorts baseCap baseRead seeds entry in
set_option maxHeartbeats 2200000 in
/-- Both raw fragment circuits read the true old and sewn pointers on the selected
history broadcast. Their word bounds follow from the cumulative private program cap. -/
theorem compiled_fragmentFields (count : (fan S)^T*copies=R+1)
    (number : (Cube D → Deck (EnrichedOuter.depth S start T+1)) ≃ Fin cells)
    (vf : (sh).sites ≤ 2^w) (cf : cells ≤ 2^b) (blockPos : 0<block) (blockSmall : block≤link)
    (wordFit : copies*block < 2^w) (q : (packHistory leaf C.machine.epoch T).Index) :
    let s := ((packHistory leaf C.machine.epoch T).term q).val
    let L := flattenPack T s.pack
    let p : FieldExport.Params := ⟨R,r,G.program.length+t,link,block,tiles⟩
    let hp : p.Valid := ⟨blockPos,blockSmall,gridRoom G Fintype.card_pos⟩
    let word := (C.machine.nativeCode leaf base x initial widths ord fit q).val
    let hist := compile C.machine.steps T le_rfl (repeatLeaf (fan S) base T)
    let y := Sum.elim (Sum.elim x word) (fun j => hist.eval
      (Sum.elim x (readProfile (broadcastOrder (fan S) widths ord T) fit word)) (.inl j))
    let F := TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := Fintype.card (Cube D))
      (d := EnrichedOuter.depth S start T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*block)
    let aux := C.nativeWidthColumn header ranges widthBase widths ord fit true
    let src := boundFrame (factorEnum D) number cf (VerifierNetwork.Frame.initial Sum.inr) aux
    let lane := groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count
    let hosts := attachedHosts G Fintype.card_pos count L.layout
    Fragment.FieldReads L.layout p hp lane hosts s.rows.site s.rows.edge finProdFinEquiv.toEmbedding
      F (attachedName offs copies) FinalTies.routePresent ((withSewnFields src).eval y)
      (fun u => ((C.machine.terminalPrivatePrograms (C.privateSiteRows port seeds) entry leaf old q) u).program.size) := by
  intro s L p hp word hist y F aux src lane hosts
  let rows := C.privateSiteRows port seeds
  let prior := C.machine.terminalPrivatePrograms rows entry leaf old q
  let amount := fun u => (prior u).program.size
  have bound : 2*(S.publicProgramFactor^T*B₀)<2^w := by omega
  have cover : WorkWords.Covers s.rows.site amount aux y := C.terminal_native_widths header ranges widthBase widths ord fit port seeds
    entry B₀ x leaf old base initial small bound basePorts baseCap baseRead q true _
  let route := VerifierNetwork.Frame.initial (Sum.inr : Pins S start (boundaryShape S start) w T → Γ)
  have geo : route.eval y = s.words := by
    have projected : route.eval y = output C.machine.steps T le_rfl (repeatLeaf (fan S) base T) x
        (readProfile (broadcastOrder (fan S) widths ord T) fit word) := by funext j; simp [route,y,hist,output]
    exact projected.trans (C.machine.nativeCode_state leaf base x initial widths ord fit q)
  exact (compiled_terminalFieldReads G axes d C leaf leafRows port seeds entry B₀ old room baseCap
    count number vf cf blockPos blockSmall wordFit q route aux y geo cover).2

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSeedFormatSize
section
/-! # The size of the initial immutable row directory

A grouped tile has one box, one port and at most two incidence rows for each
direction. The bottom rectangle counts one site and one cable for each
tile and direction respectively. Thus twice its physical row count suffices,
including when a directed edge loops back to its starting tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid Packing.Inherited
open Packing.Inherited.FrozenTape Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D n r d teams time pins link inner : ℕ} {Edge : Type}
    (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (copies : ℕ)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "P₀" => physicalRows (SelectedSchedule.bottom (D := D) (d+1))
local notation3 "fmt" => seedFormat G order position copies
local notation3 "channels" => (groupedGridRows G axes d order position copies).edge
local notation3 "groups" => (Equiv.refl (Fin tiles)).toEmbedding
local notation3 "rs₀" => Seed.rows n r order position channels groups copies

private theorem bottom_count :
    tiles*(2+2*Fintype.card (Direction axes)) = 2*P₀ := by
  simp only [physicalRows, SelectedSchedule.bottom, Shortening.PublicCapacity.gridShape,
    GridHosts.tileCount, CoverScale.sites, Fintype.card_fun, Fintype.card_fin]
  ring

/-- Two physical rectangles hold every reserved public row of the actual birth format. -/
theorem seedFormat_rows : Fintype.card (fmt).Rows ≤ 2*P₀ := by
  have h : Fintype.card (fmt).Rows = Fintype.card (Bottom.Row rs₀ 0) := Fintype.card_congr (Equiv.refl _)
  rw [h]
  simpa only [Nat.add_zero, bottom_count] using
    Seed.row_slots n r order position channels groups copies 0

/-- Every real row contributes at most nine scalar words of the common width. -/
theorem seedFormat_payload : Fintype.card (fmt).Payload ≤ 2*P₀*9*w := by
  have h : Fintype.card (fmt).Payload = Fintype.card (Bottom.Payload rs₀ 0 w) := Fintype.card_congr (Equiv.refl _)
  rw [h]
  simpa only [bottom_count] using
    Seed.payload_slots n r order position channels groups copies 0 w

/-- Full pin count at any chosen owner width, including active flags and all scalar bits. -/
theorem seedFormat_pins (ownerWidth : ℕ) :
    Fintype.card (FrozenTape.Pins (fmt).Rows (fmt).Payload ownerWidth) ≤ 2*P₀*(1+ownerWidth+9*w) := by
  have h : Fintype.card (FrozenTape.Pins (fmt).Rows (fmt).Payload ownerWidth) =
      Fintype.card (FrozenTape.Pins (Bottom.Row rs₀ 0) (Bottom.Payload rs₀ 0 w) ownerWidth) :=
    Fintype.card_congr (Equiv.refl _)
  rw [h]
  have count := Seed.pin_count n r order position channels groups copies 0 w ownerWidth
  simp only [Nat.add_zero, bottom_count] at count
  exact count.trans_eq (by ring)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenBoundaryProjection
section
/-! # All-word geometry of the initial, prepared and returned frozen frames -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
    (base : Format) (t : ℕ) (ht : t<T)

local notation3 "geo" j => S.source.StatePins S.last (S.high (offset S start t))
  (fun z => (before S start t z).sites) (fun z => (before S start t z).edges) w j
local notation3 "outer" j => Boundary.Pins S start (boundaryShape S start) w j
local notation3 "full" j => outerPins S start w base j

/-- Every geometry bit entering the inner history is the original subdivision
bit, for arbitrary child words including all padding and tape payloads. -/
theorem tapePre_geometry (ports : WorkWords.Ports (portSlots S start t 0)) (fit : (before S start t 0).sites ≤ 2^w)
    (x : Fin (fan S) × (full t) → Bool) (i : Fin (fan S)) (j : geo 0) :
    (R.tapePre base t ht ports fit).eval x (i,.inl (.inl j)) =
      (R.machine t ht).pre.eval (fun z => x (z.1,.inl (.inl z.2))) (i,j) :=
  (R.tapePre_width base t ht ports fit x i (.inl j)).trans
    ((R.atLevel t ht).widthPre_geo rfl ports fit (fun i z => x (i,.inl z)) i j)

/-- The final placement uses exactly the original child and root geometry
for every input, including roots produced by rejected histogram words. -/
theorem tapePost_geometry (x : Fin (fan S) × (full t) → Bool) (y : stagePins S start w base t S.rounds → Bool)
    (j : outer (t+1)) :
    (R.tapePost base t ht).eval (Sum.elim x y) (.inl (.inl j)) =
      (R.machine t ht).post.eval (Sum.elim (fun z => x (z.1,.inl (.inl z.2))) (fun z => y (.inl (.inl z)))) j :=
  (forwardRoot_post (R.atLevel t ht).widthPost x y (.inl j)).trans
    ((R.atLevel t ht).widthPost_geo (fun z => x (z.1,.inl z.2)) (y ∘ Sum.inl) j)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch Shortening Packing Packing.Inherited Packing.Inherited.FrozenTape
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire
open SelectedSchedule TeamScales VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable {σ : Type} [Fintype σ] (f : Frame σ (Pins S (d+1) (boundary S (d+1)) (60*logWidth r n) 0))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
/-- The actual initialized tape and width fields project to the geometric
bottom frame on every public input assignment. -/
theorem seedTapeFrame_geometry (x : σ → Bool) :
    (seedTapeFrame S plan G order position f).eval x ∘ (fun j => .inl (.inl j)) = f.eval x := by
  have first : (seedTapeFrame S plan G order position f).eval x ∘ Sum.inl =
      (seedWidthFrame S plan f).eval x := funext fun j => parallelFrame_eval_inl ..
  have second : (seedWidthFrame S plan f).eval x ∘ Sum.inl = f.eval x := by
    unfold seedWidthFrame
    exact WorkWords.BottomPrep.frame_geometry ..
  exact (congrArg (· ∘ Sum.inl) first).trans second

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenOuterProjection
section
/-! # Projecting the real subdivision and return around all inner histogram words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
    (base : Format) (t : ℕ) (ht : t<T) (header : WorkWords.Ports (portSlots S start t 0))
    (fits : (before S start t 0).sites ≤ 2^w)
local notation3 "geo" j => Boundary.Pins S start (boundaryShape S start) w j
local notation3 "full" j => outerPins S start w base j

/-- The actual prepared and returned tape frame projects on all words whenever
the inner combining nodes project on all words. The original outer child geometry
and every selected root pin are passed to the same public placement procedure. -/
theorem tapeStep_project
    (nodes : Steps S.fanIn S.rounds (stagePins S start w base t) (Count S start t (fun _ => w)))
    (correct : StepsProject (fun _ z => .inl (.inl z)) nodes (R.machine t ht).step)
    (xg : LocalPins (fan S) (full t) (Machine.Guess S start (fun _ _ => w) t) → Bool) (r : Result (geo (t+1))) :
    (R.tapeStep base t ht (R.tapePre base t ht header fits) nodes).eval xg (Sum.map (fun z => .inl (.inl z)) id r) =
      (R.machine.steps t ht).eval (xg ∘ Sum.map (Prod.map id (fun z => .inl (.inl z))) id) r := by
  let before (z : Fin (fan S) × (geo t)) : Fin (fan S) × (full t) := (z.1,.inl (.inl z.2))
  let after (z : geo (t+1)) : full (t+1) := .inl (.inl z)
  exact correct.wrappedEpoch before after (R.tapePre base t ht header fits) (R.machine t ht).pre
    (R.tapePost base t ht) (R.machine t ht).post (R.tapePre_geometry base t ht header fits)
    (R.tapePost_geometry base t ht) xg r

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end
