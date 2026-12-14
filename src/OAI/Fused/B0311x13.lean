-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.ShortenEpochRoundReplay
import OAI.Fused.B0300x5
import OAI.Fused.B0287x2

-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundRecordEquiv
section
/-!
# Exact agreement of physical and record-carrying histograms

The original and decorated programs have one-to-one public histograms.
At each node the child correspondence merely transports the selector index
through equality of the actual child tuple. Consequently the original and
decorated physical layouts agree on the corresponding history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Packing BorderVNP.Epoch.Round
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view) (direct : F.Direct)

/-- Original and record-carrying histories with the exact same underlying state. -/
structure RecordMatch (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → states 0)
    (tracked : Fin (k^n) → Tracked view 0) where
  /-- A bijection of the attained joint profile choices. -/
  index : (F.system.histories n hn (leavesEquiv k _ n flat)).Index ≃
    ((F.withRecords direct).system.histories n hn (leavesEquiv k _ n tracked)).Index
  /-- Forgetting the carried records recovers the same physical state. -/
  stored : ∀ i, (((F.withRecords direct).system.layer n).state
    (((F.withRecords direct).system.histories n hn (leavesEquiv k _ n tracked)).term (index i))).1 =
    (F.system.layer n).state ((F.system.histories n hn (leavesEquiv k _ n flat)).term i)

private theorem advance_cast (i : Fin b) {c u : Fin k → states i.val} (h : c = u)
    (q : (F.step i c).Index e) :
    F.advance i u ((Equiv.cast (congrArg (fun a => (F.step i a).Index e) h)) q) = F.advance i c q := by
  cases h; rfl

set_option maxHeartbeats 2500000 in
/-- Bijection from the given flat input tuple's actual histogram tree to the same histogram
tree with record fields carried separately at each input occurrence. -/
noncomputable def matchRecords : ∀ (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → states 0)
    (tracked : Fin (k^n) → Tracked view 0), (∀ i, (tracked i).1 = flat i) → F.RecordMatch direct n hn flat tracked
  | 0, _, flat, tracked, h => ⟨Equiv.refl _,fun _ => h 0⟩
  | n+1, hn, flat, tracked, h => by
    let j : Fin b := ⟨n,by omega⟩
    let G := F.withRecords direct
    let old (i : Fin k) := F.system.histories n (by omega)
      (leavesEquiv k _ n (fun x => flat (copyIndex k n (i,x))))
    let fresh (i : Fin k) := G.system.histories n (by omega)
      (leavesEquiv k _ n (fun x => tracked (copyIndex k n (i,x))))
    let sub (i : Fin k) := matchRecords n (by omega) (fun x => flat (copyIndex k n (i,x)))
      (fun x => tracked (copyIndex k n (i,x))) (fun x => h _)
    let tuple : (∀ i, (old i).Index) ≃ (∀ i, (fresh i).Index) := Equiv.piCongrRight (fun i => (sub i).index)
    let c (x : ∀ i, (old i).Index) (i : Fin k) := (F.system.layer n).state ((old i).term (x i))
    let u (y : ∀ i, (fresh i).Index) (i : Fin k) := ((G.system.layer n).state ((fresh i).term (y i))).1
    have ha (x : ∀ i, (old i).Index) : c x = u (tuple x) := funext (fun i => ((sub i).stored (x i)).symm)
    let fiber (x : ∀ i, (old i).Index) : (F.step j (c x)).Index e ≃ (F.step j (u (tuple x))).Index e :=
      Equiv.cast (congrArg (fun a => (F.step j a).Index e) (ha x))
    let whole : (Σ x : ∀ i, (old i).Index, (F.step j (c x)).Index e) ≃
        (Σ y : ∀ i, (fresh i).Index, (F.step j (u y)).Index e) := Equiv.sigmaCongr tuple fiber
    refine ⟨whole,?_⟩
    rintro ⟨x,q⟩
    exact F.advance_cast j (ha x) q

/-- The actual executed network is equal on corresponding histograms at every stage. -/
theorem executed_match {n : ℕ} {hn : n ≤ b} {flat : Fin (k^n) → states 0} {tracked : Fin (k^n) → Tracked view 0}
    (matchR : F.RecordMatch direct n hn flat tracked)
    (i : (F.system.histories n hn (leavesEquiv k _ n flat)).Index) :
    (F.withRecords direct).executed n (((F.withRecords direct).system.histories n hn
      (leavesEquiv k _ n tracked)).term (matchR.index i)) =
      F.executed n ((F.system.histories n hn (leavesEquiv k _ n flat)).term i) := by
  rw [(F.withRecords direct).executed_eq_state (F.withRecords_direct direct),F.executed_eq_state direct]
  exact congrArg (view n) (matchR.stored i)

/-- At the final depth, corresponding original and decorated histogram outputs are the
same physical pack, including all site and tensor data. -/
theorem terminal_match {flat : Fin (k^b) → states 0} {tracked : Fin (k^b) → Tracked view 0}
    (matchR : F.RecordMatch direct b le_rfl flat tracked) (i : F.Hist flat) :
    (F.withRecords direct).terminal tracked (matchR.index i) = F.terminal flat i := by
  exact F.executed_match direct matchR i

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundExecutionRecords
section
/-!
# Record fields on the original enumeration of a site execution

Run the actual inherited record maps through the same selected physical
program and transport them back along the bijection of attained histograms.
Each ordinal of the ordinary flat tensor expansion receives its own retained
prior and payload maps, with one factor uniform over the cover level and all
input fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SiteExecution

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round Adaptive
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {h H ν : ℝ} {path : StagePath b e (Cube D) h H ν} {C : Fin b → ℕ}
  {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
  {low : ℕ} {L weight E A Cout : ℝ} {hh : 0 < h} {cap : ℕ}
  {input : Fin (k^b) → Pack D P bits K} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
  (run : SiteExecution (low := low) machine hh input route weight E A Cout cap)

/-- Input records on the actual site pack supplied to subdivision. -/
def originalData (fields : ∀ i, RecordData (input i).layout) (i : Fin (k^b)) :
    RecordData (run.initialSites i).pack.layout :=
  cast (congrArg (fun p : Pack D P bits K => RecordData p.layout) (run.originalPack i).symm) (fields i)

/-- Record-carrying leaves corresponding to the actual original input occurrences. -/
noncomputable def recordLeaves (fields : ∀ i, RecordData (input i).layout) :=
  Program.trackedLeaves (view := fun j (p : path.State P bits k last high j) => p.val) run.flat run.initialSites (run.originalData fields)

/-- The exact original-to-decorated ordinal correspondence for this input execution. -/
noncomputable def recordMatch (fields : ∀ i, RecordData (input i).layout) :=
  machine.F.matchRecords machine.stored b le_rfl run.flat (run.recordLeaves fields) (fun _ => rfl)

/-- Retained fields on the original, unflattened network at a specified true terminal profile. -/
noncomputable def terminalRecords (fields : ∀ i, RecordData (input i).layout) (i : machine.F.Hist run.flat) :
    RecordData (machine.F.terminal run.flat i).pack.layout :=
  let G := machine.F.withRecords machine.stored
  let leaf := run.recordLeaves fields
  let r := run.recordMatch fields
  let z := (G.system.histories b le_rfl (leavesEquiv k _ b leaf)).term (r.index i)
  transferData (machine.F.terminal_match machine.stored r i) (machine.F.historyRecords machine.stored b z)

/-- Concrete inherited histories and payloads on the original flat summand indexed by `j`. -/
noncomputable def expansionRecords (fields : ∀ i, RecordData (input i).layout) (j : Fin run.expansion.terms) :
    RecordData (run.expansion.pack j).layout :=
  ⟨(run.terminalRecords fields (run.enum j)).prior,(run.terminalRecords fields (run.enum j)).payload⟩

/-- The exact input metadata meet the same cap on the realized leaf sites. -/
theorem originalData_bound (hdepth : path.depths last high 0 = high)
    (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove high ((route i).origin v) = t) ≤ M) :
    ∀ i t, @localRecords D (Port k P 0) (portFintype (P := P)) (width bits k 0) (run.initialSites i).pack.layout
      ex (run.originalData fields i).prior (run.originalData fields i).payload
      (fun v => reduceMove (path.depths last high 0) ((run.initialSites i).routes.origin v) = t) ≤ M := by
  intro i
  exact RecordData.transfer_site_cap hdepth (run.originalPack i) (run.originalRoutes i) (fields i) ex M
    (fun t => by
      have heq : (portFintype (P := P) (k := k) (b := 0) : Fintype P) = ‹Fintype P› := Subsingleton.elim _ _
      change @localRecords D P (portFintype (P := P) (k := k) (b := 0)) bits (input i).layout ex
        (fields i).prior (fields i).payload (fun v => reduceMove high ((route i).origin v) = t) ≤ M
      rw [heq]; exact hm i t)

set_option maxHeartbeats 2500000 in
/-- The actual retained records of every original expansion summand obey the single
schedule-dependent cap, for each counting mode and for arbitrary input metadata. -/
theorem expansionRecords_bound (hdepth : path.depths last high 0 = high)
    (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove high ((route i).origin v) = t) ≤ M) :
    ∀ (j : Fin run.expansion.terms) t,
      1+localRecords (run.expansion.pack j).layout ex (run.expansionRecords fields j).prior
        (run.expansionRecords fields j).payload (fun v => reduceMove low ((run.expansion.routes j).origin v) = t) ≤
        epochRecordFactor (Cube D) L h (fun u => C u*k) cap*(1+M) := by
  let G := machine.F.withRecords machine.stored
  let leaf := run.recordLeaves fields
  let data := machine.F.historyRecords machine.stored
  let R := run.recordMatch fields
  have start (i : Fin (k^b)) : data 0 (leaf i) = (run.initialSites i).installedData (run.originalData fields i) := rfl
  have initial := run.originalData_bound hdepth fields ex M hm
  have step := machine.F.historyRecords_step machine.stored hk C machine.records ex
  have all := record_tree G leaf run.initialSites (run.originalData fields) data start ex M initial (fun u => C u*k) step
  let B := 1+∑ u, C u*k
  let init := (1+3*Fintype.card (Option (allowedMoves (Cube D) L) × Fin (hopCount L h)))*(1+M)
  have hT : 0 < B^b*init := by dsimp only [B,init]; positivity
  intro j t
  let i := run.enum j
  let z := (G.system.histories b le_rfl (leavesEquiv k _ b leaf)).term (R.index i)
  have hz := G.system.fromInputs_histories (fun a => a ∈ Set.range leaf) b le_rfl
    (leavesEquiv k _ b leaf) (allLeaves_of_flat _ b leaf (fun u => ⟨u,rfl⟩)) (R.index i)
  have hc : RecordsWithin (machine.F.terminal run.flat i) (run.terminalRecords fields i) ex (B^b*init) :=
    (recordsWithin_transfer (machine.F.terminal_match machine.stored R i) (data b z) ex (B^b*init)).mpr
      (all b le_rfl z hz)
  have bound := flat_output_record_bound (machine.F.terminal run.flat i) (run.out i)
    (run.terminalRecords fields i) ex hT hc t
  apply bound.trans_eq
  unfold epochRecordFactor
  dsimp only [B,init]
  ring

end Shortening.SiteExecution

namespace Shortening.SiteSchedule

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round Adaptive
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The per-tile multiplier of the fixed site schedule, independent of the execution,
the cover depth, the external slots and the original pack fields. -/
noncomputable def recordFactor : ℕ := epochRecordFactor (Cube D) S.budget S.radius
  (fun i => S.factors i*S.fanIn) S.finalCap

/-- The level of the first physical stage is the prescribed input level of this schedule. -/
theorem depths_inputLevel (d : ℕ) : S.path.depths S.last (S.inputLevel d) 0 = S.inputLevel d := by
  unfold Adaptive.StagePath.depths
  rw [Levels.start]
  unfold inputLevel drop
  omega

/-- The actual schedule's record certificate on its original enumeration of all the flat
site summands. Both descriptor and expanded bounds use the identical input field maps,
record factor and histogram-to-layout assignment. -/
theorem recordCertificate {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Mch : S.Machine d P bits}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget} (run : S.Execution Mch input route)
    (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.inputLevel d) ((route i).origin v) = t) ≤ M) :
    ∀ (j : Fin run.expansion.terms) t, 1+localRecords (run.expansion.pack j).layout ex
      (run.expansionRecords fields j).prior (run.expansionRecords fields j).payload
      (fun v => reduceMove (d+1) ((run.expansion.routes j).origin v) = t) ≤ S.recordFactor*(1+M) := by
  exact run.expansionRecords_bound (S.depths_inputLevel d) fields ex M hm

end Shortening.SiteSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSpecializedSiteEpoch
section
/-! # Cross-field replay at the site epoch boundary

The reference execution supplies the geodesic equality subdivisions, the
chosen histories, and their final integral site routes. The specialized
crossing entries and independent leaf tags determine the tensors on those
very layouts. In particular the field of interpretation may be selected
after the geometric constants and program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open Shortening Crossing

/-- Install arbitrary tables of another scalar type on a site pack. All integral
site labels, active cables, allowed moves and endpoint alignments are preserved. -/
def withTables {D d : ℕ} {I P R S : Type*} [Fintype I] {bits : P → ℕ}
    {p : Pack D P bits R} {L : ℝ} (r : SiteRoutes p I d L) (t : p.layout.Tables S) :
    SiteRoutes (⟨p.layout,t⟩ : Pack D P bits S) I d L where
  origin := r.origin
  active := r.active
  step := r.step
  aligned := r.aligned

end Cover.SiteRoutes

namespace Diagonal.CellEntries.CrossSiteReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing Catalog
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m rounds k : ℕ} [NeZero D] {K E Team Param Gadget P : Type} [Field K] [Field E]
    [Fintype Team] [Fintype Param] [Fintype P] {exp : ℕ} {bits : P → ℕ} {e : PaidIdentity K D m}
    {h H ν : ℝ} {path : StagePath rounds e (Cube D) h H ν} {C : Fin rounds → ℕ}
    {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
    {low : ℕ} {L weight error A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
    {input : Fin (k^rounds) → Pack D P bits K} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
    (run : SiteExecution (low := low) machine hh input route weight error A Cout cap)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)

/-- The complete specialized tagged summand on the exact chosen site histogram,
including the given input subdivision and row-major flattening of external bits. -/
noncomputable def term (j : Fin run.expansion.terms) :
    Tracked (Fin (k^rounds) × Team) Param Gadget exp (run.expansion.pack j).layout :=
  Replay.specializedTerminal machine.F (SiteReplay.storage machine) y hy pos run.flat
    (fun i => SiteReplay.installed run i (t i)) (run.enum j)

/-- Each supplied tuple of external bits gives the same formal parameter polynomial
after summing all reference histograms, in the field of the chosen specialization. -/
theorem sum_terms (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun p : Fin (k^rounds) × P => bits p.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((term run y hy pos t j).valued values).tensor x := by
  let leaf := fun i => SiteReplay.installed run i (t i)
  refine Eq.trans (Finset.prod_congr rfl fun i _ =>
    (SiteReplay.installed_tensor run i (t i) values (fun p => x (i,p))).symm) ?_
  refine (Replay.specializedTerminal_sum machine.F (SiteReplay.storage machine) y hy pos values
    lookup run.flat leaf x).trans ?_
  exact (run.enum.sum_comp (fun q => ((Replay.specializedTerminal machine.F (SiteReplay.storage machine)
    y hy pos run.flat leaf q).valued values).tensor x)).symm

variable (values : Gadget → E)

/-- The true original site routing on the interpreted independent leaf entries. -/
noncomputable def inputRoutes (i : Fin (k ^ rounds)) :
    SiteRoutes ((t i).valued values) (Cube D) high L :=
  (route i).withTables ((t i).valued values).table

/-- The same final flattening and site rounding on the specialized summand. -/
noncomputable def outputRoutes (j : Fin run.expansion.terms) :
    SiteRoutes ((term run y hy pos t j).valued values) (Cube D) low L :=
  (run.expansion.routes j).withTables ((term run y hy pos t j).valued values).table

/-- Both final geometric measurements apply on the exact same public histories.
The transported routes give the reference rounding's charged width and incidence
concentration, with its original individual upper bounds. -/
theorem output_measurements (j : Fin run.expansion.terms) :
    let r := outputRoutes run y hy pos t values j
    let shadow := machine.F.terminal run.flat (run.enum j)
    r.nonlocalWidth = (run.expansion.routes j).nonlocalWidth ∧
      r.incidenceConcentration = (run.expansion.routes j).incidenceConcentration ∧
      r.nonlocalWidth ≤ A * shadow.length ∧ r.incidenceConcentration ≤ Cout * shadow.concentration :=
  ⟨rfl,rfl,(run.out (run.enum j)).width_le,(run.out (run.enum j)).concentration_le⟩

/-- Equation (6.1) on the actual reference routing and the actual tagged output,
without changing the selected depth, threshold, histograms or constants. -/
theorem potential_bound (j : Fin run.expansion.terms) :
    (outputRoutes run y hy pos t values j).potential weight / (k : ℝ)^rounds ≤
      maximumLeaf hk id (fun i => (inputRoutes (route := route) t values i).potential weight) / 2 +
        error * Fintype.card (Cube D → Deck (high+1)) := run.expansion.bound j

/-- Every specified input record follows the original true histogram into the
specialized flat output. Both descriptor and expanded counting modes retain
the same uniform per-tile bound, for arbitrary input metadata. -/
theorem records_bound (hdepth : path.depths last high 0 = high)
    (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i u, localRecords ((t i).valued values).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove high ((inputRoutes (route := route) t values i).origin v) = u) ≤ M) :
    ∀ (j : Fin run.expansion.terms) u,
      1 + localRecords ((term run y hy pos t j).valued values).layout ex
        (run.expansionRecords fields j).prior (run.expansionRecords fields j).payload
        (fun v => reduceMove low ((outputRoutes run y hy pos t values j).origin v) = u) ≤
        epochRecordFactor (Cube D) L h (fun i => C i*k) cap * (1+M) :=
  run.expansionRecords_bound hdepth fields ex M hm

end Diagonal.CellEntries.CrossSiteReplay

end BorderVNP
end Computability
end OAI
end
