-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0107x0
import OAI.Fused.B0242
import OAI.Computability.BorderVNP.CoverDeckTower
import OAI.Fused.B0102x1
import OAI.Fused.B0153x2
import OAI.Fused.B0212
import OAI.Fused.B0223
import OAI.Fused.B0192x0
import OAI.Fused.B0176

-- SOURCE OAI.Computability.BorderVNP.ShortenPhysicalTree
section
/-!
# Physical adaptive trees and their measured predecessor coordinates

The program at each finite stage acts on the actual K child packs. Its
state can also carry the public relative catalogs, layouts and capacity
proofs needed by the next stage. Reindexing a physical output is allowed
when it preserves its tensor, charged length and midpoint counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Epoch Packing PlacedStep
open scoped Classical

universe u

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin b → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ}

variable (e : PaidIdentity K D m)
variable (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))

/-- Actual histogram type above an indexed tuple of child states. Specifying
the finite bin instance here also fixes the template used in all saved rows. -/
def StepIndex (i : Fin b) (c : Fin k → A i.val)
    (s : PlacedStep m (B i) (depth (i.val+1)) (fun a => view i.val (c a))) :=
  PlacedStep.Index (B := B i) (P := Port k P i.val) (bits := width bits k i.val)
    (child := fun a => view i.val (c a)) s e

set_option maxHeartbeats 2000000 in
/-- The geometry and public state of an actual combining node. -/
structure Program where
  /-- The chosen physical step at each realized child tuple. -/
  step : ∀ (i : Fin b) (c : Fin k → A i.val), PlacedStep m (B i) (depth (i.val+1)) (fun a => view i.val (c a))
  /-- Save the new physical pack and its public relative information for the next step. -/
  advance : ∀ (i : Fin b) (c : Fin k → A i.val), StepIndex (B := B) e view i c (step i c) → A (i.val+1)
  /-- Storage, including any reindexing, preserves the actual tensor. -/
  tensor : ∀ (i : Fin b) (c : Fin k → A i.val) (q : StepIndex (B := B) e view i c (step i c)) (x : Ports (width bits k (i.val+1))),
    (view (i.val+1) (advance i c q)).pack.tensor x = (PlacedStep.result (child := fun a => view i.val (c a)) (B := B i) (step i c) e q).pack.tensor x
  /-- Storage preserves the charged length. -/
  length : ∀ (i : Fin b) (c : Fin k → A i.val) (q : StepIndex (B := B) e view i c (step i c)), (view (i.val+1) (advance i c q)).length = (PlacedStep.result (child := fun a => view i.val (c a)) (B := B i) (step i c) e q).length
  /-- Storage preserves the concentration of positive-length cable widths by tile. -/
  concentration : ∀ (i : Fin b) (c : Fin k → A i.val) (q : StepIndex (B := B) e view i c (step i c)), (view (i.val+1) (advance i c q)).concentration =
    (PlacedStep.result (child := fun a => view i.val (c a)) (B := B i) (step i c) e q).concentration

namespace Program

variable {e view} (F : Program (B := B) e view)

/-- The actual joint histogram is the index of each chosen successor. -/
noncomputable def system : System k b A where
  choose n hn c := ⟨(F.step ⟨n,hn⟩ c).Index e,inferInstance,F.advance ⟨n,hn⟩ c⟩

/-- Every node in the physical program computes the exact pointwise tensor
identity obtained by sorting intervals and applying the paid crossing. -/
theorem exact : F.system.Exact (fun n a => (view n a).pack) := by
  intro n hn c x
  let i : Fin b := ⟨n,hn⟩
  refine ((F.step i c).tensor_sum e x).trans ?_
  apply Finset.sum_congr _ (fun q _ => (F.tensor i c q x).symm)
  ext q
  constructor <;> intro _ <;> exact Finset.mem_univ _

/-- Every particular input tuple and its adaptive node histories satisfy the
pointwise expansion with all leaf ports retained. -/
theorem tensor_histories (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n) (x : Ports (width bits k n)) :
    (parallelLeaves (fun a => (view 0 a).pack) n a).tensor x =
      ∑ q, (view n ((F.system.layer n).state ((F.system.histories n hn a).term q))).pack.tensor x :=
  F.system.tensor_histories _ F.exact n hn a x

/-- Use the actual state coordinates and predecessor projections of the same
node histories that occur in the exact tensor expansion. -/
noncomputable def batch : Batch k := F.system.batch (fun n a => (view n a).length)
  (fun n a => (view n a).concentration)

/-- Both finite-stage inequalities propagate to the batch of the concrete
node histories. Here the input condition is precisely the measured physical
pair for each public histogram above the listed child states. -/
theorem stageBounds {hk : 0 < k} {r V : ℝ} {C : Fin b → ℝ}
    (rows : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
      let W := (∑ j, (view i.val (c j)).length) / k
      let X := childMaximum (fun j => view i.val (c j)) hk
      ((F.step i c).result e q).length / k ≤ r*W + C i * (Real.sqrt k)⁻¹ * X + C i * V ∧
      ((F.step i c).result e q).concentration / k ≤ C i * (W + (Real.sqrt k)⁻¹ * X)) :
    F.batch.StageBounds hk r V C := by
  intro i z
  let c := fun j => (F.system.layer i.val).state (z.1 j)
  let q : (F.step i c).Index e := z.2.2
  change (view (i.val+1) (F.advance i c q)).length / k ≤ _ ∧
    (view (i.val+1) (F.advance i c q)).concentration / k ≤ _
  rw [F.length i c q,F.concentration i c q]
  exact rows i c q

end Program
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPhysicalClosed
section
/-!
# Direct physical storage of every prepared histogram

When a finite pattern is preserved by every measured output, the placed
pack itself is the successor state. Its full layout and every local table
are retained definitionally. This supplies the direct program used when
replaying the public interval choices on arbitrary coefficient tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive.Program

open Crossing

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}

/-- Subtype state of actual placed packs whose relative and resource
invariants have been established at this stage. -/
abbrev Prepared (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (n : ℕ) := {p // good n p}

/-- Build the physical program from the closure of the chosen stage
preparations under actual histogram successors. There is no reindexing
in this constructor. -/
noncomputable def ofClosed (e : PaidIdentity K D m)
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (step : ∀ (i : Fin b) (c : Fin k → Prepared good i.val),
      PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val))
    (closed : ∀ (i : Fin b) (c : Fin k → Prepared good i.val) (q : (step i c).Index e),
      good (i.val+1) ((step i c).result e q)) :
    Program (B := B) e (fun n (p : Prepared good n) => p.val) where
  step := step
  advance i c q := ⟨(step i c).result e q,closed i c q⟩
  tensor _ _ _ _ := rfl
  length _ _ _ := rfl
  concentration _ _ _ := rfl

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPhysicalEpoch
section
/-!
# Quantitative contraction on the actual physical histories of one epoch

The fixed crossing determines the saving and wire scale. The number of
rounds is chosen next. Each round may use its own relative bins, minimum
length and motion list. Only after these data are fixed are the site weight
and the fan-in chosen. Every attained public histogram over a given tuple
of original leaves satisfies the bound with the maximum cost of that tuple.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Filter Topology PlacedStep
open scoped Classical

universe u

variable {I P : Type} [Fintype I] {D m : ℕ} [NeZero D] {K : Type*} [Field K]

/-- The normalized length and concentration of every actual adaptive history.
The initial coefficients L and A are independent of the number of rounds.
The measurements are on the chosen input motions, before any matching or
profile expansion, and the bound is on the installed output networks. -/
theorem exists_physical_epoch (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ (L A : ℝ), 0 ≤ L → 0 ≤ A → ∃ b : ℕ, 0 < b ∧
    ∀ (B : Fin b → Type) [∀ i, Fintype (B i)] (u v : Fin b → ℝ) (Cin Cout : ℝ),
    (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → 0 ≤ Cin → 0 ≤ Cout →
    ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧ ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k,
    ∀ {P : Type} {bits : P → ℕ} {states : ℕ → Type u} (depth : ℕ → ℕ)
      (view : ∀ n, states n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))
      (F : Program (B := B) e view) (M V : ℝ), 0 ≤ M → 0 ≤ V →
      (∀ i : Fin b, (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ V) →
      (∀ i c, Nonempty (Measurements (F.step i c) hk h ν (u i) (v i))) →
      ∀ a : Leaves k (states 0) b,
      allLeaves (fun z => (view 0 z).length ≤ M * L ∧ (view 0 z).concentration ≤ M * (Cin/weight)) b a →
      ∀ q : (F.system.histories b le_rfl a).Index,
        let p := view b ((F.system.layer b).state ((F.system.histories b le_rfl a).term q))
        (A*p.length + weight*Cout*p.concentration) / (k : ℝ)^b ≤ M/2 + E*V := by
  obtain ⟨ν,hν,h,hh,calibrate⟩ := measured_rows (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro L A hL hA
  obtain ⟨b,hb,bound⟩ := exists_epoch_of_stage_bounds hν hL hA
  refine ⟨b,hb,?_⟩
  intro B _ u v Cin Cout hu hv hin hout
  choose C hC rows using fun i : Fin b => calibrate (B i) (u i) (v i) (hu i) (hv i)
  obtain ⟨weight,hw,E,hE,late⟩ := bound C Cin Cout hC hin hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [late] with k atK
  obtain ⟨hk,atK⟩ := atK
  refine ⟨hk,?_⟩
  intro P bits states depth view F M V hM hV htiles measure a ha q
  let W := fun n x => (view n x).length
  let X := fun n x => (view n x).concentration
  let test := fun z : states 0 => W 0 z ≤ M*L ∧ X 0 z ≤ M*(Cin/weight)
  let T := F.system.batchFrom W X test
  have stage := F.stageBounds (hk := hk) (C := C) (V := V)
    (r := max 0 (1-(ν/2)/2)) (fun i c q => rows i hk (fun j => view i.val (c j))
      (F.step i c) (measure i c).some V (htiles i) q)
  have restricted := F.system.stageBounds_batchFrom W X test stage
  let t := (F.system.histories b le_rfl a).term q
  let node : T.Packs b := ⟨t,F.system.fromInputs_histories test b le_rfl a ha q⟩
  exact atK T M V hM hV (fun j _ z => (view j ((F.system.layer j).state z.val)).nonneg)
    restricted (fun z => z.property) node

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenStageSchedule
section
/-!
# Preparing a finite chain of catalogs and choosing all quotient levels

The data of the next stage may depend on the current finite relative
catalog. The entire chain is fixed before the fan-in and initial packs.
Each chosen Hecke word length causes a drop of twice that length, including
the final motion back to sites. A single lower threshold on the initial
level guarantees every individual stage threshold and bounds all intermediate
product tile counts by the original count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Cover Finset
open scoped Classical

universe u v

/-- Successive relative catalogs and the fixed preparation selected at
each of the finitely many rounds. -/
structure PreparedPath (b : ℕ) {S : Type u} (Step : S → Type v) (advance : ∀ s, Step s → S) where
  /-- The catalog at the input of each stage and at the final output. -/
  catalog : ℕ → S
  /-- The single fixed preparation for every attained branch at this stage. -/
  pattern : ∀ i : Fin b, Step (catalog i.val)
  /-- The successor catalog is exactly the one prepared by this step. -/
  next : ∀ i : Fin b, catalog (i.val+1) = advance (catalog i.val) (pattern i)

/-- Independent per-catalog existence selects a whole finite path before
any of the actual packs, levels, or profile choices are supplied. -/
theorem exists_prepared_path {S : Type u} (Step : S → Type v) (advance : ∀ s, Step s → S)
    (prepare : ∀ s, Nonempty (Step s)) (b : ℕ) (initial : S) :
    ∃ path : PreparedPath b Step advance, path.catalog 0 = initial := by
  let select := fun s => (prepare s).some
  let catalog (n : ℕ) : S := Nat.rec initial (fun _ s => advance s (select s)) n
  exact ⟨⟨catalog,fun i => select (catalog i.val),fun _ => rfl⟩,rfl⟩

namespace Levels

variable {b : ℕ} (word : Fin b → ℕ)

/-- Remaining intermediate cover drop at the input of stage j. -/
def remaining (j : ℕ) : ℕ := ∑ i : Fin b, if j ≤ i.val then 2*word i else 0

/-- Passing one prepared stage removes exactly its chosen twice-word-length drop. -/
theorem remaining_step (i : Fin b) : remaining word i.val = remaining word (i.val+1) + 2*word i := by
  unfold remaining
  calc
    _ = ∑ j : Fin b, ((if i.val+1 ≤ j.val then 2*word j else 0) + (if i = j then 2*word i else 0)) := by
      apply sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst j; simp
      · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
        by_cases h : i.val ≤ j.val
        · simp [h,hij,show i.val+1 ≤ j.val by omega]
        · simp [h,hij,show ¬ i.val+1 ≤ j.val by omega]
    _ = _ := by rw [sum_add_distrib]; simp

/-- Intermediate depth indexed by the final rounded depth and the last
motion's word length. Surface packs use the quotient at one plus this depth. -/
def level (terminal last j : ℕ) : ℕ := terminal + 2*last + remaining word j

/-- Exact depth difference in the index used by PlacedPack. -/
theorem step_depth (terminal last : ℕ) (i : Fin b) :
    level word terminal last i.val = level word terminal last (i.val+1) + 2*word i := by
  unfold level
  rw [remaining_step]
  omega

/-- The exact input-output quotient equation for each finite stage. -/
theorem step (terminal last : ℕ) (i : Fin b) :
    level word terminal last i.val + 1 = (level word terminal last (i.val+1) + 1) + 2*word i := by
  unfold level
  rw [remaining_step]
  omega

/-- After all intermediate stages, precisely the final rounding drop remains. -/
theorem finish (terminal last : ℕ) : level word terminal last b = terminal + 2*last := by
  simp [level,remaining,show ∀ i : Fin b, ¬ b ≤ i.val from fun i => Nat.not_le.mpr i.isLt]

/-- Total drop, fixed by the preparation and including the final site motion. -/
def totalDrop (last : ℕ) : ℕ := 2*last + ∑ i, 2*word i

/-- At the initial pack the scheduled depth is the final depth plus the entire drop. -/
theorem start (terminal last : ℕ) : level word terminal last 0 = terminal + totalDrop word last := by
  simp [level,totalDrop,remaining,Nat.add_assoc]

/-- Every output level is at least the final rounded level. -/
theorem terminal_le (terminal last j : ℕ) : terminal ≤ level word terminal last j := by
  unfold level; omega

/-- Every intermediate level is at most the starting level. -/
theorem le_start (terminal last j : ℕ) : level word terminal last j ≤ level word terminal last 0 := by
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i _
  simp only [Nat.zero_le,ite_true]
  split_ifs <;> omega

/-- The product quotient at each output level is a surjective image of the
starting one, so the same V controls the additive tile loss everywhere. -/
theorem tiles_le_start (I : Type*) [Fintype I] (terminal last j : ℕ) :
    Fintype.card (I → Deck (level word terminal last j + 1)) ≤
      Fintype.card (I → Deck (level word terminal last 0 + 1)) := by
  let hl := Nat.succ_le_succ (le_start word terminal last j)
  let f := fun (x : I → Deck (level word terminal last 0 + 1)) i => deckReduction hl (x i)
  exact Fintype.card_le_of_surjective f (Function.Surjective.piMap (fun _ => deckReduction_surjective hl))

/-- Given the starting level, one explicit threshold enforces all the chosen
output-depth floors and the final rounding floor at once. -/
theorem of_start (last lastFloor : ℕ) (floor : Fin b → ℕ) {high : ℕ}
    (hhigh : totalDrop word last + (lastFloor + ∑ i, floor i) ≤ high) :
    let terminal := high - totalDrop word last
    level word terminal last 0 = high ∧ lastFloor ≤ terminal ∧
    ∀ i : Fin b, floor i ≤ level word terminal last (i.val+1) := by
  intro terminal
  have hl : lastFloor + ∑ i, floor i ≤ terminal := by dsimp [terminal]; omega
  refine ⟨by rw [start]; dsimp [terminal]; omega,by omega,?_⟩
  intro i
  have hi : floor i ≤ ∑ i, floor i := single_le_sum (f := floor) (fun i _ => Nat.zero_le _) (mem_univ _)
  exact (show floor i ≤ terminal by omega).trans (terminal_le word _ _ _)

end Levels
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicScheduleLevels
section
/-!
# Congruence levels for every executed public histogram

An epoch's input depth is the preceding epoch's terminal depth. Within that
epoch the prepared word lengths determine each intermediate level, including
the two-word descent used by the executable segment and seed lookup.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Adaptive Cover Packing TeamScales Filter
open scoped Classical

variable {rounds : ℕ} (word : Fin rounds → ℕ) (last : ℕ)

/-- Depth of the rounded site table after the indicated epoch. -/
def terminalDepth (start epoch : ℕ) :=
  start - Levels.totalDrop word last * (epoch+1)

/-- Congruence level of the seed directory at one combining node. -/
def seedDepth (start epoch : ℕ) (j : Fin rounds) :=
  Levels.level word (terminalDepth word last start epoch) last (j.val+1)+1

/-- At the actual rounded initial depth, all seed levels fit the initial
quotient. Every executed node has a positive auxiliary depth, satisfies its
fixed decoding cutoff, and uses the high input prescribed by the stage path. -/
theorem eventually_schedule_levels (I : Type*) [Fintype I] [Nonempty I] (cut : ℕ)
    {τ α : ℝ} (hτ : 0 ≤ τ)
    (hg : τ*Real.logb 2 ((CoverScale.factor I : ℝ)^Levels.totalDrop word last) ≤ α/10)
    (hα : α/10 < 9/10) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := CoverScale.initialDepth I r n
      (∀ t j, seedDepth word last start t j ≤ start+1) ∧
      ∀ t < epochs τ n, ∀ j : Fin rounds,
        ∃ d : ℕ, 1 ≤ d ∧ d+2*word j = seedDepth word last start t j ∧
          cut ≤ d+2*word j+2*word j ∧
          d+2*word j+2*word j = Levels.level word (terminalDepth word last start t) last j.val+1 := by
  let loss := Levels.totalDrop word last
  let bound := max loss (cut+2*Finset.univ.sup word)
  filter_upwards [CoverScale.eventually_depths I loss bound hτ hg hα] with n depth
  intro r hr start
  obtain ⟨hfloor,hstart,_,_,_⟩ := depth r hr
  change bound+1 ≤ start-loss*epochs τ n at hfloor
  change (start-loss*epochs τ n)+loss*epochs τ n = start at hstart
  have hls : loss ≤ start := (le_max_left _ _ : loss ≤ bound).trans (by omega)
  constructor
  · intro t j
    have once : loss ≤ loss*(t+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
    have boundHigh : terminalDepth word last start t+loss ≤ start := by
      change start-loss*(t+1)+loss ≤ start
      omega
    have atStart := Levels.le_start word (terminalDepth word last start t) last (j.val+1)
    rw [Levels.start] at atStart
    exact Nat.succ_le_succ (atStart.trans boundHigh)
  · intro t ht j
    have used := Nat.mul_le_mul_left loss (show t+1 ≤ epochs τ n by omega)
    have terminal : bound+1 ≤ terminalDepth word last start t := by
      change bound+1 ≤ start-loss*(t+1)
      omega
    have wordCap := Finset.le_sup (f := word) (Finset.mem_univ j)
    have floorCap : cut+2*word j ≤ bound :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 wordCap) cut).trans (le_max_right _ _)
    have low := Levels.terminal_le word (terminalDepth word last start t) last (j.val+1)
    have step := Levels.step word (terminalDepth word last start t) last j
    let s := seedDepth word last start t j
    change _ = s+2*word j at step
    have good : cut+2*word j+1 ≤ s := by
      change _ ≤ Levels.level word (terminalDepth word last start t) last (j.val+1)+1
      omega
    exact ⟨s-2*word j,by omega,by omega,by omega,by omega⟩

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTaggedHistoryStorage
section
/-! # Saving tagged tables at adaptive shortening nodes

The public placement can renumber the occupied cable rows before the next
round reads them. The map on assignments records the actual bits at those
rows. It therefore transports arbitrary local tables, including both the
gadget counters and the selected unary power bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Packing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- An actual renumbering of a layout. Vacant slots may be present in the
saved array, provided a word assignment on the saved rows is uniquely
determined by its bits on the occupied rows. -/
structure Storage (N M : Network D P bits) where
  /-- The physical host address of every original site. -/
  site : N.Site ≃ M.Site
  /-- The occupied saved row for every original cable. -/
  edge : N.Edge ↪ M.Edge
  src : ∀ e, M.src (edge e) = site (N.src e)
  dst : ∀ e, M.dst (edge e) = site (N.dst e)
  width : ∀ e, M.width (edge e) = N.width e
  attach : ∀ p, M.attach p = site (N.attach p)
  position : ∀ v, M.position (site v) = N.position v
  /-- The complete original cable words determined by the saved rows. -/
  assignment : M.Assignment ≃ N.Assignment
  bit : ∀ (a : M.Assignment) e j, assignment a e j = a (edge e) (Fin.cast (width e).symm j)

namespace Storage

variable {N M L : Network D P bits}

/-- A node that retains the just-computed pack at its original addresses. -/
def id (N : Network D P bits) : Storage N N where
  site := Equiv.refl _
  edge := Function.Embedding.refl _
  src _ := rfl
  dst _ := rfl
  width _ := rfl
  attach _ := rfl
  position _ := rfl
  assignment := Equiv.refl _
  bit _ _ _ := rfl

/-- A bijective renumbering of the physical vertices and edges. The
assignment equivalence is derived from the cable permutation and widths. -/
def renumber (vertices : N.Site ≃ M.Site) (cables : N.Edge ≃ M.Edge)
    (source : ∀ e, M.src (cables e) = vertices (N.src e))
    (target : ∀ e, M.dst (cables e) = vertices (N.dst e))
    (width : ∀ e, M.width (cables e) = N.width e)
    (ports : ∀ p, M.attach p = vertices (N.attach p))
    (placed : ∀ v, M.position (vertices v) = N.position v) : Storage N M where
  site := vertices
  edge := cables.toEmbedding
  src := source
  dst := target
  width := width
  attach := ports
  position := placed
  assignment := (Equiv.piCongrLeft (fun e => Fin (M.width e) → Bool) cables).symm.trans
    (Equiv.piCongrRight fun e => (finCongr (width e)).arrowCongr (Equiv.refl Bool))
  bit _ _ _ := rfl

/-- Two successive renumberings compose on sites, physical cable addresses,
and the binary words read there. -/
def trans (s : Storage N M) (t : Storage M L) : Storage N L where
  site := s.site.trans t.site
  edge := s.edge.trans t.edge
  src e := (t.src _).trans (congrArg t.site (s.src e))
  dst e := (t.dst _).trans (congrArg t.site (s.dst e))
  width e := (t.width _).trans (s.width e)
  attach p := (t.attach p).trans (congrArg t.site (s.attach p))
  position v := (t.position _).trans (s.position v)
  assignment := t.assignment.trans s.assignment
  bit a e j := (s.bit _ e j).trans (t.bit a _ _)

/-- Save real cables in designated public rows, with zero-width dummy loops
in any remaining slots. -/
noncomputable def rows (N : Network D P bits) {r : ℕ}
    (number : N.Edge ↪ Fin r) (dummy : Fin r → N.Site) :
    Storage N (Names.layout N number dummy) where
  site := Equiv.refl _
  edge := ⟨Names.slot N number, fun {e f} h => number.injective (Fin.ext <|
    (Names.cableName_slot N number dummy e).symm.trans <|
      (congrArg (SeedIntervals.cableName (Names.layout N number dummy)) h).trans
        (Names.cableName_slot N number dummy f))⟩
  src := Names.src_slot N number dummy
  dst := Names.dst_slot N number dummy
  width := Names.width_slot N number dummy
  attach _ := rfl
  position _ := rfl
  assignment := Names.assignmentEquiv N number dummy
  bit _ _ _ := rfl

/-- The actual dense presentation ordered by its stable public row numbers. -/
noncomputable def dense (N : Network D P bits) {r : ℕ} (number : N.Edge ↪ Fin r) :
    Storage N (Names.denseLayout N number) :=
  rows N (Names.denseRank N number).toEmbedding (fun i => N.src ((Names.denseRank N number).symm i))

/-- A dense save uses exactly the allocator's occupied edge address. -/
theorem dense_edge (N : Network D P bits) {r : ℕ} (number : N.Edge ↪ Fin r) (e : N.Edge) :
    (dense N number).edge e = Names.denseSlot N number e := rfl

variable (s : Storage N M)

/-- Relabel each local incidence by the actual stored edge. Both endpoints
continue to read the same bit position. -/
def tables {R : Type*} (T : N.Tables R) : M.Tables R := fun v z x =>
  T (s.site.symm v)
    (fun e j => z ⟨s.edge e.val, e.property.imp
      (fun h => (s.src e.val).trans ((congrArg s.site h).trans (s.site.apply_symm_apply v)))
      (fun h => (s.dst e.val).trans ((congrArg s.site h).trans (s.site.apply_symm_apply v)))⟩
      (Fin.cast (s.width e.val).symm j))
    (fun p => x ⟨p.val, (s.attach p.val).trans
      ((congrArg s.site p.property).trans (s.site.apply_symm_apply v))⟩)

/-- The generic local transport is the packed row reader used by the
physical layout. -/
theorem tables_rows {R : Type*} (N : Network D P bits) {r : ℕ}
    (number : N.Edge ↪ Fin r) (dummy : Fin r → N.Site) (T : N.Tables R) :
    (rows N number dummy).tables T = Names.tables N number dummy T := rfl

/-- Pointwise interpretation commutes with renumbering, for arbitrary local
entries and any interpretation function. -/
theorem tables_map {R S : Type*} (f : R → S) (T : N.Tables R) :
    s.tables (fun v z x => f (T v z x)) = fun v z x => f (s.tables T v z x) := rfl

/-- Restricting a complete stored assignment reads the original site on
the corresponding old assignment. -/
theorem read {R : Type*} (T : N.Tables R) (a : M.Assignment) (x : Ports bits) (v : M.Site) :
    M.read (s.tables T) a x v = N.read T (s.assignment a) x (s.site.symm v) := by
  unfold Network.read tables
  congr 1
  funext e j
  exact (s.bit a e.val j).symm

/-- Tensor preservation for *every* family of local tables, with the same
external ports and the exact finite sum over cable words. -/
theorem value {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports bits) :
    M.value (s.tables T) x = N.value T x := by
  unfold Network.value
  refine Fintype.sum_equiv s.assignment _ _ fun a => ?_
  exact Fintype.prod_equiv s.site.symm _ _ fun v => s.read T a x v

/-- Reading a stored power bit uses the renumbered host of that same
original unary factor. -/
def words {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}
    {tags : N.Tables (Entry Param Gadget)} (w : PowerWords Team Param Gadget b N tags) :
    PowerWords Team Param Gadget b M (s.tables tags) where
  site i := s.site (w.site i)
  selected := s.tables w.selected
  located v _ _ i h := (congrArg s.site (w.located (s.site.symm v) _ _ i h)).trans
    (s.site.apply_symm_apply v)
  exact v _ _ := w.exact (s.site.symm v) _ _

/-- Renumbering the stored integer tags commutes with polynomial contraction
for all gadget values, including vanishing values. -/
theorem interpret_tensor {Param Gadget E : Type*} [Field E]
    (values : Gadget → E) (tags : N.Tables (Entry Param Gadget)) (x : Ports bits) :
    (interpretPack values ⟨M,s.tables tags⟩).tensor x = (interpretPack values ⟨N,tags⟩).tensor x :=
  s.value (fun v z p => interpret values (tags v z p)) x

section TrackedStorage

variable {P : Type} {bits : P → ℕ} {N M : Network D P bits} (s : Storage N M)
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

/-- Store the conditioned factors and the original unary positions together
on precisely the same saved layout. -/
def tracked (t : Tracked Team Param Gadget b N) : Tracked Team Param Gadget b M :=
  ⟨s.tables t.tags, s.words t.words⟩

/-- Every interpretation of a stored conditioned pack gives the original
contraction for each exterior bit assignment. -/
theorem tracked_tensor {E : Type*} [CommSemiring E] (t : Tracked Team Param Gadget b N)
    (values : Gadget → E) (x : Ports bits) :
    ((s.tracked t).valued values).tensor x = (t.valued values).tensor x :=
  s.value (fun v z p => interpret values (t.tags v z p)) x

end TrackedStorage
end Storage

universe u

open Shortening.Adaptive

variable {m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}

/-- The explicit saved layout at every attained step of this adaptive program. -/
abbrev ProgramStorage (F : Adaptive.Program (B := B) e view) :=
  ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
    Storage ((F.step i c).result e q).pack.layout (view (i.val+1) (F.advance i c q)).pack.layout

/-- Storing the direct result of every step needs only equality of the
physical layouts. All table and word preservation then follows from the
identity address map. -/
noncomputable def ProgramStorage.ofLayoutEq (F : Adaptive.Program (B := B) e view)
    (direct : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
      ((F.step i c).result e q).pack.layout = (view (i.val+1) (F.advance i c q)).pack.layout) :
    ProgramStorage F :=
  fun i c q => (direct i c q) ▸ Storage.id _

/-- The concrete closed geometric recursion stores each newly sewn pack
itself, hence transports every tag and every power bit by the identity. -/
noncomputable def ProgramStorage.ofClosed (e : PaidIdentity K D m)
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (step : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val),
      PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val))
    (closed : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val)
      (q : (step i c).Index e), good (i.val+1) ((step i c).result e q)) :
    ProgramStorage (Adaptive.Program.ofClosed e good step closed) :=
  fun _ _ _ => Storage.id _

/-- Store a node by its dense live row order. The witness uses the actual
sparse cable numbers chosen at that node and only requires identifying the
resulting layout with the successor's physical layout. -/
noncomputable def ProgramStorage.ofDense (F : Adaptive.Program (B := B) e view)
    (size : ∀ (i : Fin b) (c : Fin k → A i.val), (F.step i c).Index e → ℕ)
    (number : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
      ((F.step i c).result e q).pack.layout.Edge ↪ Fin (size i c q))
    (saved : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
      Names.denseLayout ((F.step i c).result e q).pack.layout (number i c q) =
        (view (i.val+1) (F.advance i c q)).pack.layout) : ProgramStorage F :=
  fun i c q => (saved i c q) ▸ Storage.dense _ (number i c q)

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTaggedHistory
section
/-!
# Replaying a fixed physical adaptive history on independently conditioned leaves

The public system selects a joint profile from the child layouts. The private
leaf assignments and the power-word data change the table at each node only.
All sums below use the very same dependent histogram indices as the physical
program, including branches whose interpreted contribution happens to vanish.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Replay

open Crossing Shortening Adaptive Packing PlacedStep
open scoped BigOperators Classical

universe u

variable {k steps exp D m : ℕ} [NeZero D] {I P Team Param Gadget E : Type}
    [Fintype I] [Fintype Team] [Fintype Param] [Field E]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin steps → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {e : PaidIdentity E D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) E I (depth n)}

/-- The batch type of a node consists of the child index followed by its
previous batch type. Its enumeration matches the real parallel composition. -/
@[instance_reducible] def batchFinite (k : ℕ) (T : Type) [Fintype T] : (n : ℕ) → Fintype (Port k T n)
  | 0 => inferInstanceAs (Fintype T)
  | n+1 =>
    letI : Fintype (Port k T n) := batchFinite k T n
    inferInstanceAs (Fintype (Fin k × Port k T n))

/-- Row-major enumeration of the original batches after these packing stages. -/
local instance {n : ℕ} : Fintype (Port k Team n) := batchFinite k Team n

/-- Give each physical leaf its own fine private table, even when its public
layout and scalar field state coincide with those of another leaf. -/
def Inputs (leaf : A 0 → Network D P bits) (Team Param Gadget : Type)
    [Fintype Team] [Fintype Param] (exp : ℕ) :
    (n : ℕ) → Leaves k (A 0) n → Type
  | 0, a => Tracked Team Param Gadget exp (leaf a)
  | n+1, a => (i : Fin k) → Inputs leaf Team Param Gadget exp n (a i)

/-- Product of all conditioned original leaf tensors. -/
noncomputable def inputValue (leaf : A 0 → Network D P bits) (values : Gadget → E) :
    (n : ℕ) → (a : Leaves k (A 0) n) → Inputs leaf Team Param Gadget exp n a →
      Ports (width bits k n) → MvPolynomial Param E
  | 0, _, t, x => (t.valued values).tensor x
  | n+1, a, t, x => ∏ i, inputValue leaf values n (a i) (t i) (fun p => x (i,p))

variable (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F) (pos : e.Entry → Gadget)

/-- Public state at the end of the given attained profile history. -/
noncomputable def state (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (q : (F.system.histories n hn a).Index) : A n :=
  (F.system.layer n).state ((F.system.histories n hn a).term q)

set_option maxHeartbeats 1500000 in
/-- The tagged tables on the actual stored layout at the end of that history. -/
noncomputable def replay :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
      Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a →
      (q : (F.system.histories n hn a).Index) →
      Tracked (Port k Team n) Param Gadget exp (view n (state F n hn a q)).pack.layout
  | 0, _, _, t, _ => t
  | n+1, hn, a, t, q => by
    let hj : n < steps := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => state F n hj.le (a j) (q.1 j)
    let input := fun j : Fin k => replay n hj.le (a j) (t j) (q.1 j)
    exact (save i c q.2).tracked (Tracked.output e pos (F.step i c) input q.2)

set_option maxHeartbeats 1800000 in
/-- The original product is the sum over the very same attained public
histories. Private fine assignments on different leaves remain distinct. -/
theorem sum_replay (values : Gadget → E) (lookup : ∀ i, values (pos i) = e.entry i)
    (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (t : Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a)
    (x : Ports (width bits k n)) :
    inputValue (fun a => (view 0 a).pack.layout) values n a t x =
      ∑ q, ((replay F save pos n hn a t q).valued values).tensor x := by
  induction n with
  | zero =>
    exact (Fintype.sum_unique (fun _ : PUnit => (t.valued values).tensor x)).symm
  | succ n ih =>
    let hj : n < steps := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let H := fun j : Fin k => F.system.histories n hj.le (a j)
    let childState := fun j (q : (H j).Index) => state F n hj.le (a j) q
    let childTag := fun j (q : (H j).Index) => replay F save pos n hj.le (a j) (t j) q
    change (∏ j, inputValue _ values n (a j) (t j) (fun p => x (j,p))) = _
    trans ∏ j : Fin k, ∑ h : (H j).Index, ((childTag j h).valued values).tensor (fun p => x (j,p))
    · apply Finset.prod_congr rfl
      intro j _
      exact ih hj.le (a j) (t j) (fun p => x (j,p))
    rw [Fintype.prod_sum]
    change _ = ∑ y : Σ c : ∀ j, (H j).Index, (F.step i (fun j => childState j (c j))).Index e,
      ((replay F save pos (n+1) hn a t y).valued values).tensor x
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    let child := fun j : Fin k => childState j (c j)
    let tags := fun j : Fin k => childTag j (c j)
    refine (Tracked.sum_output e pos (F.step i child) tags values lookup x).trans ?_
    apply Finset.sum_congr _ (fun q _ => (Storage.tracked_tensor (save i child q)
      (Tracked.output e pos (F.step i child) tags q) values x).symm)
    exact congrArg (@Fintype.elems ((F.step i child).Index e)) (Subsingleton.elim _ _)

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPayloadBound
section
/-! # Scalar occurrence counts carried by the physical box records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Packing
open scoped BigOperators Classical

variable {D : ℕ} {P Param Gadget : Type*} {bits : P → ℕ} {N M : Network D P bits}

/-- The physical expanded payload at this box accounts for every scalar
occurrence at any assignment of its local wires and external inputs. -/
def PayloadBound (tags : N.Tables (Entry Param Gadget)) (payload : N.Site → ℕ) : Prop :=
  ∀ v z x g, (counters (tags v z x)).2 g ≤ payload v

/-- Moving a box and its payload through the same actual storage bijection
preserves the occurrence bound for all local choices. -/
theorem PayloadBound.stored {tags : N.Tables (Entry Param Gadget)} {payload : N.Site → ℕ}
    (h : PayloadBound tags payload) (save : Storage N M) :
    PayloadBound (save.tables tags) (payload ∘ save.site.symm) := fun v _ _ g => h (save.site.symm v) _ _ g

/-- A tag table with no scalar entries fits the zero initial scalar payload. -/
theorem PayloadBound.of_zero (tags : N.Tables (Entry Param Gadget))
    (h : ∀ v z x, (counters (tags v z x)).2 = 0) : PayloadBound tags (fun _ => 0) := by
  intro v z x g
  rw [h]
  rfl

namespace PowerWords

variable {b : ℕ} {Team Extra : Type*} [Fintype Team] [Fintype Param] [Fintype Extra]
    {tags : N.Tables (Entry Param Gadget)} (words : PowerWords Team Param Gadget b N tags)
    (edges : PowerSites.LocalEdges N) (ports : PowerSites.LocalPorts N) (extra : Extra → Entry Param Gadget)
    (owner : N.Site ⊕ Extra → Team)

/-- Summing the owners' scalar subtotals counts every host box and each
additional cube site once, for any selector-dependent assignment of owners. -/
theorem counts_le_payload {payload : N.Site → ℕ} (h : PayloadBound tags payload)
    (single : ∀ i g, (counters (extra i)).2 g ≤ 1) (g : Gadget) :
    (∑ t, (words.localTally edges ports extra owner).counts t g) ≤
      (∑ v, payload v) + Fintype.card Extra := by
  let val := fun i : N.Site ⊕ Extra =>
    (counters (i.elim (fun v => tags v (edges v) (ports v)) extra)).2 g
  change (∑ t, ∑ i : {i : N.Site ⊕ Extra // owner i = t}, val i.val) ≤ _
  rw [Fintype.sum_fiberwise owner val,Fintype.sum_sum_type]
  apply Nat.add_le_add
  · exact Finset.sum_le_sum fun v _ => h v _ _ g
  · change (∑ i : Extra, (counters (extra i)).2 g) ≤ Fintype.card Extra
    calc
      _ ≤ ∑ _ : Extra, (1 : ℕ) := Finset.sum_le_sum fun i _ => single i g
      _ = _ := by simp

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublicReplay
section
/-! # Tagged replay of a prescribed public history

A tagged transition uses the profile index already chosen by the public
system. Its sum may be evaluated over a different field from the one that
was used to choose the layout. In particular, dense ordering of the incoming
cables can be incorporated into the transition itself.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Replay

open Crossing Shortening Adaptive Packing
open scoped BigOperators Classical

universe u

variable {k steps exp D : ℕ} {P Team Param Gadget E : Type}
    [Fintype Team] [Fintype Param] [Field E] {bits : P → ℕ}
    {A : ℕ → Type u} (S : System k steps A)
    (net : ∀ n, A n → Network D (Port k P n) (width bits k n))

/-- Enumerate the ordered batch of original team positions at this stage. -/
local instance publicReplayPortFinite {n : ℕ} : Fintype (Port k Team n) := batchFinite k Team n

/-- A transition on conditioned entries and power words over the chosen
public system. The result is stored on its actual successor layout. -/
def PublicTransition (Team Param Gadget : Type) [Fintype Team] [Fintype Param] (exp : ℕ) :=
  ∀ (n : ℕ) (hn : n < steps) (c : Fin k → A n),
    (∀ i, Tracked (Port k Team n) Param Gadget exp (net n (c i))) →
    (q : (S.choose n hn c).Index) →
      Tracked (Port k Team (n+1)) Param Gadget exp (net (n+1) ((S.choose n hn c).term q))

variable (move : PublicTransition S net Team Param Gadget exp)

/-- Tag the stored output using the original dependent sequence of public
profiles. Each leaf can have independently chosen private entries. -/
noncomputable def publicReplay :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
      Inputs (net 0) Team Param Gadget exp n a →
      (q : (S.histories n hn a).Index) →
        Tracked (Port k Team n) Param Gadget exp (net n ((S.layer n).state ((S.histories n hn a).term q)))
  | 0, _, _, t, _ => t
  | n+1, hn, a, t, q =>
    let hj : n < steps := Nat.lt_of_succ_le hn
    let c := fun i : Fin k => (S.layer n).state ((S.histories n hj.le (a i)).term (q.1 i))
    move n hj c (fun i => publicReplay n hj.le (a i) (t i) (q.1 i)) q.2

/-- Exactness of the physical local transition after the scalar tables
have been interpreted in the chosen coefficient field. -/
def PublicTransition.Exact (values : Gadget → E) : Prop :=
  ∀ (n : ℕ) (hn : n < steps) (c : Fin k → A n)
    (tags : ∀ i, Tracked (Port k Team n) Param Gadget exp (net n (c i)))
    (x : Ports (width bits k (n+1))),
    (∏ i, ((tags i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : (S.choose n hn c).Index, ((move n hn c tags q).valued values).tensor x

set_option maxHeartbeats 1800000 in
/-- The sum on the fixed public histories is the complete product of the
interpreted leaf tensors. All histories, including zero-weight terms, occur. -/
theorem sum_publicReplay (values : Gadget → E)
    (hmove : PublicTransition.Exact S net move values) (n : ℕ) (hn : n ≤ steps)
    (a : Leaves k (A 0) n) (t : Inputs (net 0) Team Param Gadget exp n a)
    (x : Ports (width bits k n)) :
    inputValue (net 0) values n a t x =
      ∑ q, ((publicReplay S net move n hn a t q).valued values).tensor x := by
  induction n with
  | zero => exact (Fintype.sum_unique (fun _ : PUnit => (t.valued values).tensor x)).symm
  | succ n ih =>
    let hj := Nat.lt_of_succ_le hn
    let H := fun j : Fin k => S.histories n hj.le (a j)
    let st := fun j (q : (H j).Index) => (S.layer n).state ((H j).term q)
    let tag := fun j (q : (H j).Index) => publicReplay S net move n hj.le (a j) (t j) q
    change (∏ j, inputValue _ values n (a j) (t j) (fun p => x (j,p))) = _
    trans ∏ j : Fin k, ∑ q : (H j).Index, ((tag j q).valued values).tensor (fun p => x (j,p))
    · apply Finset.prod_congr rfl
      intro j _
      exact ih hj.le (a j) (t j) (fun p => x (j,p))
    rw [Fintype.prod_sum]
    change _ = ∑ q : Σ c : ∀ j, (H j).Index, (S.choose n hj (fun j => st j (c j))).Index,
      ((publicReplay S net move (n+1) hn a t q).valued values).tensor x
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    exact hmove n hj (fun j => st j (c j)) (fun j => tag j (c j)) x

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSpecializedStep
section
/-! # Tagged tables after specialization on fixed reference-field geometry

The selected bin, seed orientations, interval order and profile indices are
those already chosen by the geometric step over the reference field. The
finite-field entries are then read at their true positions in the joint
gadget table. This lets the geometric constants precede the prime used by
the diagonal argument in characteristic zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing Shortening Packing PlacedStep
open scoped BigOperators Classical

set_option maxHeartbeats 2000000

variable {D m k l next exp : ℕ} [NeZero D] {P I B : Type} [Fintype I] [Fintype B]
    {bits : P → ℕ} {Team Param Gadget K E : Type*} [Fintype Team] [Fintype Param]
    [Field K] [Field E] (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) {child : Fin k → PlacedPack D P bits K I l}
    (step : PlacedStep m B next child) (input : ∀ i, Tracked Team Param Gadget exp (child i).pack.layout)

/-- Apply the specialized profile identity at exactly the chosen public move.
The temporary scalar tables only fix the type of the geometry. The actual
private tags and original power words are supplied by `input`. -/
noncomputable def specializedOutput (q : step.Index e) :
    Tracked (Fin k × Team) Param Gadget exp (step.result e q).pack.layout :=
  output (e.specialize y hy) pos (step.retable fun _ _ _ _ => (0:E)) input q

/-- Over the selected scalar field, the reference-field histograms expand
the product exactly, including all choices whose weight specializes to zero. -/
theorem sum_specializedOutput (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports fun z : Fin k × P => bits z.2) :
    (∏ i, ((input i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : step.Index e, ((specializedOutput e y hy pos step input q).valued values).tensor x :=
  sum_output (e.specialize y hy) pos (step.retable fun _ _ _ _ => (0:E)) input values lookup x

end Diagonal.CellEntries.Tracked

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSpecializedHistory
section
/-! # Exact finite-field expansion over fixed reference-field histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Replay

open Crossing Shortening Adaptive Packing PlacedStep
open scoped BigOperators Classical

set_option maxHeartbeats 2000000

universe u

variable {k steps exp D m : ℕ} [NeZero D] {I P Team Param Gadget K E : Type}
    [Fintype I] [Fintype Team] [Fintype Param] [Field K] [Field E]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin steps → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}

/-- Enumerate the ordered batch of original team positions at this stage. -/
local instance specializedReplayPortFinite {n : ℕ} : Fintype (Port k Team n) := batchFinite k Team n

variable (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- Reuse the actual successor storage bijection from the reference program
after applying its joint profile with the specialized crossing tables. -/
noncomputable def specializedMove :
    PublicTransition F.system (fun n a => (view n a).pack.layout) Team Param Gadget exp :=
  fun n hn c tags q =>
    (save ⟨n,hn⟩ c q).tracked (Tracked.specializedOutput e y hy pos (F.step ⟨n,hn⟩ c) tags q)

/-- All local sums are exact on the very same saved layouts and histograms. -/
theorem specializedMove_exact (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i) :
    PublicTransition.Exact F.system (fun n a => (view n a).pack.layout)
      (specializedMove (Team := Team) (Param := Param) (exp := exp) F save y hy pos) values := by
  intro n hn c tags x
  let i : Fin steps := ⟨n,hn⟩
  refine (Tracked.sum_specializedOutput e y hy pos (F.step i c) tags values lookup x).trans ?_
  apply Finset.sum_congr _ (fun q _ => (Storage.tracked_tensor (save i c q)
    (Tracked.specializedOutput e y hy pos (F.step i c) tags q) values x).symm)
  exact congrArg (@Fintype.elems ((F.step i c).Index e)) (Subsingleton.elim _ _)

/-- The tagged table for a complete history selected over the reference field. -/
noncomputable def specializedReplay (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (t : Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a)
    (q : (F.system.histories n hn a).Index) :
    Tracked (Port k Team n) Param Gadget exp (view n (state F n hn a q)).pack.layout :=
  publicReplay F.system _ (specializedMove F save y hy pos) n hn a t q

/-- Specialization may be chosen after the public program. The reference-field
geometric estimates and the finite-field tensor identity have identical
indices and preserve every private assignment and original power word. -/
theorem sum_specializedReplay (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (t : Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a)
    (x : Ports (width bits k n)) :
    inputValue (fun a => (view 0 a).pack.layout) values n a t x =
      ∑ q, ((specializedReplay F save y hy pos n hn a t q).valued values).tensor x :=
  sum_publicReplay F.system _ _ values (specializedMove_exact F save y hy pos values lookup) n hn a t x

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFineView
section
/-! # Reading the real public bits of a stored grouped network

Each real public bit names one lane of an attached word. The local table reads
that bit at the word's host and assigns false to every unnamed lane. All internal
cable assignments and all unary power owners remain at their original sites.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FineView

open Crossing CellEntries
open scoped Classical BigOperators

variable {D : ℕ} {A P : Type} {width : A → ℕ} (N : Network D A width)
    (lane : P ↪ Σ a, Fin (width a))

/-- Give each real lane a width-one port at the host of the containing word. -/
def layout : Network D P (fun _ => 1) where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width := N.width
  attach p := N.attach (lane p).1
  position := N.position
  in_ball := N.in_ball

/-- Read a real bit with evidence of its location, clamping an unused lane to zero. -/
private noncomputable def fill (s : Σ a, Fin (width a))
    (get : ∀ p : P, lane p = s → Bool) : Bool :=
  if h : ∃ p, lane p = s then get h.choose h.choose_spec else false

/-- Extend a fine input to all grouped words using the specified zero padding. -/
noncomputable def extend (x : Ports (fun _ : P => 1)) : Ports width :=
  fun a i => fill lane ⟨a,i⟩ (fun p _ => x p 0)

/-- Every real lane reads precisely the width-one bit assigned to its named port. -/
theorem extend_lane (x : Ports (fun _ : P => 1)) (p : P) :
    extend lane x (lane p).1 (lane p).2 = x p 0 := by
  have h : ∃ q, lane q = lane p := ⟨p,rfl⟩
  unfold extend fill
  rw [dite_eq_left h]
  exact congrArg (fun q => x q 0) (lane.injective h.choose_spec)

/-- A lane outside the embedding is clamped to the fixed padding bit. -/
theorem extend_unused (x : Ports (fun _ : P => 1)) (a : A) (i : Fin (width a))
    (h : ¬ ∃ p, lane p = ⟨a,i⟩) : extend lane x a i = false := by
  simp only [extend,fill,dite_eq_right h]

/-- Each old grouped table reads only the real slots owned by its host and the
fixed false values of the unnamed lanes of its words. -/
noncomputable def tables {K : Type*} (T : N.Tables K) : (layout N lane).Tables K :=
  fun v z x => T v z fun a i => fill lane ⟨a.val,i⟩ fun p hp =>
    x ⟨p,(congrArg (fun s : Σ a, Fin (width a) => N.attach s.1) hp).trans a.property⟩ 0

/-- Pointwise agreement for any internal cable assignment and every real input. -/
theorem read {K : Type*} (T : N.Tables K) (a : N.Assignment)
    (x : Ports (fun _ : P => 1)) (v : N.Site) :
    (layout N lane).read (tables N lane T) a x v = N.read T a (extend lane x) v := rfl

/-- The resulting tensor equals the grouped tensor at the actual zero extension. -/
theorem value {K : Type*} [CommSemiring K] (T : N.Tables K) (x : Ports (fun _ : P => 1)) :
    (layout N lane).value (tables N lane T) x = N.value T (extend lane x) := rfl

variable {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

/-- Every original unary power occurrence reads its local use bit through the
same port restriction as the interpreted entry at its owner. -/
noncomputable def words {tags : N.Tables (Entry Param Gadget)}
    (w : PowerWords Team Param Gadget b N tags) :
    PowerWords Team Param Gadget b (layout N lane) (tables N lane tags) where
  site := w.site
  selected := tables N lane w.selected
  located v _ _ i h := w.located v _ _ i h
  exact v _ _ := w.exact v _ _

/-- The fine-slot presentation of a stored tagged network and all its power words. -/
noncomputable def tracked (t : Tracked Team Param Gadget b N) :
    Tracked Team Param Gadget b (layout N lane) :=
  ⟨tables N lane t.tags, words N lane t.words⟩

/-- The polynomial tensor agrees for all gadget interpretations and arbitrary
literal, pin and exterior settings of the fine inputs. -/
theorem tracked_tensor {K : Type*} [CommSemiring K] (t : Tracked Team Param Gadget b N)
    (values : Gadget → K) (x : Ports (fun _ : P => 1)) :
    ((tracked N lane t).valued values).tensor x =
      (t.valued values).tensor (extend lane x) := rfl

end Diagonal.ExternalSew.FineView

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalAssignments
section
/-!
# Actual fully assigned terms of the packed substituted row

A passing path fixes the public pack history, one private assignment per
bottom copy, and the surviving cell, singleton and cube bits. The final
subtype only checks zero-one factors and padding. A chosen scalar table
position with field value zero is retained.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial BorderVNP.Cube BorderVNP.Cube.Physical
open scoped BigOperators Classical

set_option synthInstance.maxSize 900

variable {D n d b h K s exp : ℕ} {Team Param Gadget E : Type}
    [Fintype Team] [Fintype Param] [Fintype Gadget] [Field E]
    {P : Type} {bits : P → ℕ}

/-- Public layout for the cube packets of one attained history. -/
structure PacketPlacement (Team : Type) (n d b h K : ℕ) (N : Network D P bits) where
  /-- Cell names on the final site cover. -/
  Cell : Type
  [finiteCell : Fintype Cell]
  [decCell : DecidableEq Cell]
  /-- Assignment of every true host vertex to its cell. -/
  cell : N.Site → Cell
  /-- Number of padded cube blocks per label pair. -/
  blocks : ℕ
  /-- The occupied crossing-bit positions. -/
  slot : LiveBit N cell ↪ Slot n d blocks (h*b)
  /-- Actual cell labels from the chosen public scan. -/
  label : Cell → Label (n+1) d
  /-- Team assigned to each symbol after the declared selector and crossing
  lengths fix the group weights. -/
  team : (Packet n d blocks → Selector n K h) → Fin d → Team

attribute [instance] PacketPlacement.finiteCell PacketPlacement.decCell

namespace PacketPlacement

/-- Select the true packed intervals using the deterministic conditional
mean label algorithm executed by the native public scan. -/
noncomputable def ofMean {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
    (N : Network D P bits) (cell : N.Site → Cell)
    (recv : A → Cell) (dataWidth : A → ℕ) {m : ℕ} (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (hn : cs.Nodup) (hc : cs.toFinset = Finset.univ)
    (hd : 0 < d) (hb : 0 < h*b) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (team : (Packet n d (blocksFor W (h*b) (d^(n+1))) → Selector n K h) → Fin d → Team) :
    PacketPlacement Team n d b h K N :=
  ⟨Cell,cell,blocksFor W (h*b) (d^(n+1)),
    meanPackedEmbedding N cell recv dataWidth ord cs hn hc n d hd hb budget,
    meanPackedLabel N cell recv dataWidth cs n d hd,team⟩

variable {N : Network D P bits} (packet : PacketPlacement Team n d b h K N)
    (t : Tracked Team Param Gadget exp N) (x : Ports bits)
    (pos : TableEntry n b h K s → Gadget)

/-- A complete assignment with its actual zero-one and padding checks. -/
abbrev Passing := {a : Physical.Path N packet.cell n d packet.blocks b h K s //
  pathTag N packet.cell packet.slot t.tags x (fun _ => pos) a ≠ 0}

/-- Enumerate the exact subset of assigned bits that pass the local tests. -/
@[instance_reducible] noncomputable def passingFintype : Fintype (packet.Passing t x pos) := by
  unfold Passing
  infer_instance

/-- Exactly the exponents and selected table multiplicities read on this path. -/
noncomputable def tally (a : packet.Passing t x pos) : Tally Team Param Gadget exp :=
  pathTally packet.slot t.tags x (fun _ => pos) t.words packet.label (packet.team a.val.2.2.2.1) a.val

/-- Conditional on the public history and private bottom choices, the final
network value is the sum of the monomials read on its passing cube paths. -/
theorem value_eq_passing (values : Gadget → E) (valid : ValidTables (values ∘ pos)) :
    (t.valued values).tensor x =
      ∑ a : packet.Passing t x pos, monomial (packet.tally t x pos a).exponents
        ((packet.tally t x pos a).coefficient values) := by
  let tag := pathTag N packet.cell packet.slot t.tags x (fun _ => pos)
  refine (value_eq_physical_paths N packet.cell packet.slot t.tags x (fun _ => pos) values
    (fun _ => valid)).trans ?_
  trans ∑ a ∈ Finset.univ.filter (fun a => tag a ≠ 0), interpret values (tag a)
  · apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro a _ ha
    have hz : tag a = 0 := by
      by_contra hn
      exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    change interpret values (tag a) = 0
    rw [hz, map_zero]
  rw [Finset.sum_subtype (p := fun a => tag a ≠ 0) (Finset.univ.filter (fun a => tag a ≠ 0))
    (fun a => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
  exact Finset.sum_congr rfl fun a _ => interpret_path_tally packet.slot t.tags x (fun _ => pos)
    t.words packet.label (packet.team a.val.2.2.2.1) values a.val a.property

end PacketPlacement

namespace Assigned

variable {History Hidden Pin : Type} [Fintype History] [Fintype Hidden]
    {Port : History → Type} {width : (q : History) → Port q → ℕ}
    (N : (q : History) → Network D (Port q) (width q))
    (packet : ∀ q, PacketPlacement Team n d b h K (N q))
    (tags : ∀ q, Hidden → Tracked Team Param Gadget exp (N q))
    (pin : Pin → ∀ q, Ports (width q)) (pos : TableEntry n b h K s → Gadget)

/-- The index of one monomial occurrence in a complete substituted row.
Distinct paths remain distinct even when their gadget values coincide. -/
abbrev Path (i : Pin) := Σ q : History, Σ z : Hidden, (packet q).Passing (tags q z) (pin i q) pos

noncomputable instance pathFintype (i : Pin) : Fintype (Path N packet tags pin pos i) := by
  letI (q : History) (z : Hidden) : Fintype ((packet q).Passing (tags q z) (pin i q) pos) :=
    (packet q).passingFintype (tags q z) (pin i q) pos
  unfold Path
  infer_instance

/-- Read this actual row's term, still on the original parameter names. -/
noncomputable def term (i : Pin) (a : Path N packet tags pin pos i) : Tally Team Param Gadget exp :=
  (packet a.1).tally (tags a.1 a.2.1) (pin i a.1) pos a.2.2

/-- Actual terminal layouts, hidden choices and all passing bits form the
single finite path sum needed by the coefficient reader. -/
theorem sum_terms (values : Gadget → E) (valid : ValidTables (values ∘ pos)) (i : Pin) :
    (∑ q, ∑ z, ((tags q z).valued values).tensor (pin i q)) =
      ∑ a : Path N packet tags pin pos i, monomial (term N packet tags pin pos i a).exponents
        ((term N packet tags pin pos i a).coefficient values) := by
  let (q : History) (z : Hidden) : Fintype ((packet q).Passing (tags q z) (pin i q) pos) :=
    (packet q).passingFintype (tags q z) (pin i q) pos
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro q _
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun z _ => (packet q).value_eq_passing (tags q z) (pin i q) pos values valid

end Assigned
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAssignedRows
section
/-! # Numbered rows read from the fully assigned compression terms -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Assigned

open Crossing MvPolynomial ParseTable BorderVNP.Cube
open scoped Classical BigOperators

variable {D n d b h K s exp k size : ℕ}
    {Team Team' Gadget E History Hidden Pin PhysicalPin Wire Proc : Type}
    [Fintype Team] [Fintype Team'] [Fintype Gadget] [Field E]
    [Fintype History] [Fintype Hidden] [Fintype Wire] [Fintype Proc]
    {Port : History → Type} {width : (q : History) → Port q → ℕ}
    (N : (q : History) → Network D (Port q) (width q))
    (packet : ∀ q, PacketPlacement Team n d b h K (N q))
    (tags : ∀ q, Hidden → Tracked Team (PairedParameters k size) Gadget exp (N q))
    (pin : Pin → ∀ q, Ports (width q)) (pos : TableEntry n b h K s → Gadget)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (teams : Team ≃ Team')

/-- The exponent and scalar multiplicity arrays of the numbered arithmetic
branch for this particular passing physical assignment. -/
noncomputable def numbered (i : Pin) (a : Path N packet tags pin pos i) :=
  (term N packet tags pin pos i a).renumber teams (numberedLabelEquiv ord k size)

/-- Substitute the exterior-sewn compression expansion into the numbered
parse row. The summation uses the actual accepting bit assignments, with
independent private bottom choices and all packet coordinates. -/
theorem numbered_row (layout : Proc → Fin (k+1) → InputSlot PhysicalPin Wire)
    (encode : Pin → PhysicalPin → Bool) (values : Gadget → E) (valid : ValidTables (values ∘ pos))
    (i : Pin) (sewn : substituted E k size layout (encode i) =
      ∑ q, ∑ z, ((tags q z).valued values).tensor (pin i q)) :
    numberedSubstituted E k size ord layout (encode i) =
      ∑ a : Path N packet tags pin pos i, monomial
        (numbered N packet tags pin pos ord teams i a).exponents
        ((numbered N packet tags pin pos ord teams i a).coefficient values) :=
  numbered_tally_expansion k size ord teams layout (encode i) values (term N packet tags pin pos i)
    (sewn.trans (sum_terms N packet tags pin pos values valid i))

end Diagonal.CellEntries.Assigned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalInputCongr
section
/-! # Changing unused inputs on an assigned physical cube path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries
open scoped Classical

set_option synthInstance.maxSize 900

variable {D B n d b h K s : ℕ} {A Team Param Gadget : Type} {width : A → ℕ}
    [Fintype Team] [Fintype Param] [Fintype Gadget]
    {N : Network D A width} (t : Tracked Team Param Gadget B N)
    (packet : PacketPlacement Team n d b h K N) (pos : TableEntry n b h K s → Gadget)
    (x y : Ports width)
    (tags : ∀ v a, t.tags v a (fun p => x p.val) = t.tags v a (fun p => y p.val))
    (words : ∀ v a, t.words.selected v a (fun p => x p.val) = t.words.selected v a (fun p => y p.val))

omit [Fintype Gadget] in
include tags in
/-- Agreement at each actual local table preserves the complete path check. -/
theorem input_tag_congr (a : Path N packet.cell n d packet.blocks b h K s) :
    pathTag N packet.cell packet.slot t.tags x (fun _ => pos) a =
      pathTag N packet.cell packet.slot t.tags y (fun _ => pos) a := by
  have hh : host N packet.cell packet.slot t.tags x a.1 = host N packet.cell packet.slot t.tags y a.1 := by
    funext single ends
    simp only [host,cellTag,tags]
  simp only [pathTag,hh]

omit [Fintype Gadget] in
include tags words in
/-- Agreement on tagged local reads and their use words preserves the tally. -/
theorem input_tally_congr (a : Path N packet.cell n d packet.blocks b h K s) :
    pathTally packet.slot t.tags x (fun _ => pos) t.words packet.label (packet.team a.2.2.2.1) a =
      pathTally packet.slot t.tags y (fun _ => pos) t.words packet.label (packet.team a.2.2.2.1) a := by
  have hh : t.words.localUse (pathEdges packet.slot a) (fun _ p => x p.val) =
      t.words.localUse (pathEdges packet.slot a) (fun _ p => y p.val) := by
    funext team p j
    simp only [PowerWords.localUse,words]
  simp only [pathTally,PowerWords.localTally,tags,hh]

include tags in
/-- The equivalence on passing paths acts as the identity on their bits. -/
def inputPassingEquiv : packet.Passing t x pos ≃ packet.Passing t y pos :=
  Equiv.subtypeEquivRight fun a => by rw [input_tag_congr t packet pos x y tags a]

omit [Fintype Gadget] in
include words in
/-- Replacing the input leaves all reported counts of the passing path intact. -/
theorem inputPassingEquiv_tally (a : packet.Passing t x pos) :
    packet.tally t y pos (inputPassingEquiv t packet pos x y tags a) = packet.tally t x pos a :=
  (input_tally_congr t packet pos x y tags words a.val).symm

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridExternal
section
/-! # Public external port intervals for the bottom bundle

Fine external bits are injected into named lanes of a few public bundle ports. Unused
external lanes may be supplied arbitrarily. The topology, private tensor contraction
and selected unary use bits of the original network are all preserved on the live lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical
variable {D : ℕ} {P A : Type} (N : Network D P (fun _ => 1)) (width : A → ℕ)
variable (lane : P ↪ (a : A) × Fin (width a)) (owner : A → N.Site)

/-- Public interval ports attached to their owning sites. The internal cables and boxes
of the physical network retain their actual indices. -/
abbrev packExternal : Network D A width where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width := N.width
  attach := owner
  position := N.position
  in_ball := N.in_ball

/-- Recover the original fine bit assignments from their specified group and lane. -/
def readExternal (x : Ports width) : Ports (fun _ : P => 1) := fun p _ => x (lane p).1 (lane p).2

/-- A site may read each of its old external bits at its numbered location in a
public word owned by that same site. -/
def externalTables (aligned : ∀ p, owner (lane p).1 = N.attach p) {R : Type*} (t : N.Tables R) :
    (N.packExternal width owner).Tables R := fun v a x =>
  t v a (fun p _ => x ⟨(lane p.val).1,(aligned p.val).trans p.property⟩ (lane p.val).2)

/-- Exact value on all grouped external inputs. In particular, irrelevant positions
never contribute a multiplicity to the contraction. -/
theorem value_packExternal (aligned : ∀ p, owner (lane p).1 = N.attach p)
    {R : Type*} [CommSemiring R] (table : N.Tables R) (x : Ports width) :
    (N.packExternal width owner).value (N.externalTables width lane owner aligned table) x =
      N.value table (readExternal width lane x) := rfl

/-- Put copy-number slices side by side in each physical group word. -/
def externalCopyEquiv (b : ℕ) : Fin b × ((a : A) × Fin (width a)) ≃
    ((a : A) × Fin (b*width a)) where
  toFun p := ⟨p.2.1,finProdFinEquiv (p.1,p.2.2)⟩
  invFun p := ((finProdFinEquiv.symm p.2).1,⟨p.1,(finProdFinEquiv.symm p.2).2⟩)
  left_inv := by rintro ⟨i,a,k⟩; simp
  right_inv := by rintro ⟨a,k⟩; exact congrArg (Sigma.mk a) (finProdFinEquiv.apply_symm_apply k)

/-- Live fine ports in all copies are still injected, even with partially empty groups. -/
def repeatLane (b : ℕ) : Fin b × P ↪ ((a : A) × Fin (b*width a)) :=
  ((Function.Embedding.refl _).prodMap lane).trans (externalCopyEquiv width b).toEmbedding

/-- Grouping every copy into the same interval port yields one public external
descriptor of width `b*width a`, exactly like the `b` slices of each internal cable. -/
abbrev groupedRepeat (b : ℕ) : Network D A (fun a => b*width a) :=
  (N.repeatGrid b).packExternal (fun a => b*width a) owner

/-- The actual external descriptor charge at each site, with a single charge for each
interval rather than a charge per live bit. -/
theorem groupedRepeat_records [Fintype A] (b : ℕ) (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    Shortening.localRecords (N.groupedRepeat width owner b) expanded prior payload test =
      Shortening.testedWidth (fun v => Shortening.boxCost expanded (prior v) (payload v)) test +
      Shortening.testedWidth (fun e => Shortening.recordCost expanded (b*N.width e)) (fun e => test (N.src e)) +
      Shortening.testedWidth (fun e => Shortening.recordCost expanded (b*N.width e)) (fun e => test (N.dst e)) +
      Shortening.testedWidth (fun a => Shortening.recordCost expanded (b*width a)) (fun a => test (owner a)) := rfl

/-- The bottom bundle computes independent tensor copies after their external lanes
are concatenated. Unused positions in any group word can have any values. -/
theorem value_groupedRepeat (aligned : ∀ p, owner (lane p).1 = N.attach p) (b : ℕ)
    {R : Type*} [CommSemiring R] (table : N.Tables R) (x : Ports (fun a => b*width a)) :
    (N.groupedRepeat width owner b).value
      ((N.repeatGrid b).externalTables _ (repeatLane width lane b) owner
        (fun p => aligned p.2) (N.repeatTables b table)) x =
      ∏ i : Fin b, N.value table (fun p _ => x (lane p).1 (finProdFinEquiv (i,(lane p).2))) :=
  N.value_repeatGrid b table (readExternal _ (repeatLane width lane b) x)

end Crossing.Network

namespace Diagonal.CellEntries

open Crossing
variable {D b : ℕ} {P A : Type} {N : Network D P (fun _ => 1)}
variable {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
variable (width : A → ℕ) (lane : P ↪ (a : A) × Fin (width a)) (owner : A → N.Site)
variable (aligned : ∀ p, owner (lane p).1 = N.attach p)

/-- External interval grouping only changes the argument reader of the same local
tables. Every selected power retains its original host site and fine bit value. -/
def PowerWords.packExternal {tags : N.Tables (Entry Param Gadget)}
    (words : PowerWords Team Param Gadget b N tags) :
    PowerWords Team Param Gadget b (N.packExternal width owner)
      (N.externalTables width lane owner aligned tags) where
  site := words.site
  selected := N.externalTables width lane owner aligned words.selected
  located := fun v a _ w hw => words.located v a _ w hw
  exact := fun v a _ => words.exact v a _

/-- Transport the tagged physical term with its original named uses to the interval
port layout. -/
def Tracked.packExternal (t : Tracked Team Param Gadget b N) :
    Tracked Team Param Gadget b (N.packExternal width owner) :=
  ⟨N.externalTables width lane owner aligned t.tags,t.words.packExternal width lane owner aligned⟩

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end
