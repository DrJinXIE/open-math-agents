-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0270x6
import OAI.Fused.B0271x0

-- SOURCE OAI.Computability.BorderVNP.ShortenSiteProgram
section
/-!
# Initial states and the terminal catalog of a prepared site epoch

Site inputs enter the actual K-ary program by geodesic equality subdivision.
The output at each attained history is the same placed pack stored in the
prepared program. Its relative sites and short charged lengths consequently
supply the final finite segment catalog needed for the rounding motion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Epoch Round Catalog Packing
open scoped Classical

variable {I P : Type} [Fintype I] {D m b k : ℕ} [NeZero D] {K : Type*} [Field K]
    {bits : P → ℕ} {e : PaidIdentity K D m} {h H ν L : ℝ}
    (path : StagePath b e I h H ν)

/-- Transporting the depth index retains the same site and move record. -/
def reindexRoutes {a z : ℕ} (he : a = z) {p : Pack D P bits K} (routes : SiteRoutes p I a L) : SiteRoutes p I z L :=
  he ▸ routes

omit [NeZero D] [Field K] in
/-- Reindexing does not alter the underlying actual routes or sites. -/
theorem reindexRoutes_heq {a z : ℕ} (he : a = z) {p : Pack D P bits K} (routes : SiteRoutes p I a L) :
    HEq (reindexRoutes he routes) routes := by cases he; rfl

omit [NeZero D] [Field K] in
/-- The initial site potential is invariant under this relabeling of the integer depth. -/
theorem reindexRoutes_potential {a z : ℕ} (he : a = z) {p : Pack D P bits K} (routes : SiteRoutes p I a L) (w : ℝ) :
    (reindexRoutes he routes).potential w = routes.potential w := by cases he; rfl

/-- Realize the zero stage by subdividing each input's actual valued pack.
The sites and their original costs are retained on this same leaf tuple. -/
theorem StagePath.initial_leaves (hh : 0 < h) :
    ∃ floor : ℕ, ∀ {k : ℕ} {P : Type} {bits : P → ℕ} (w : ℝ) last high, path.depths last high 0 = high → floor ≤ high+1 →
    path.catalog 0 = SiteRoutes.startingSites I L h →
    ∀ (input : Fin (k^b) → Pack D P bits K) (routes : ∀ i, SiteRoutes (input i) I high L),
      ∃ flat : Fin (k^b) → path.State P bits k last high 0,
      ∃ initial : ∀ i, InitialSites (flat i).val L hh,
        (∀ i, (initial i).pack = input i) ∧ (∀ i, (initial i).routes.potential w = (routes i).potential w) ∧
        (∀ i, HEq (initial i).routes (routes i)) := by
  obtain ⟨floor,init⟩ := SiteRoutes.initial_placedAt (L := L) I hh
  refine ⟨floor,?_⟩
  intro k P bits w last high hstart hfloor hc input routes
  let before := path.depths last high 0
  let r (i) : SiteRoutes (input i) I before L := reindexRoutes hstart.symm (routes i)
  let f (i) : path.State P bits k last high 0 := ⟨(r i).initialPlacedPack hh, by
    rw [hc]
    exact init before (hfloor.trans_eq (congrArg (·+1) hstart.symm)) (r i)⟩
  exact ⟨f,fun i => ⟨input i,r i,rfl⟩,fun _ => rfl,fun i => reindexRoutes_potential _ _ w,fun i => reindexRoutes_heq _ _⟩

/-- On a directly stored program the executed network is exactly the stored
network, including its site positions and charged midpoints. -/
theorem Program.executed_eq_state {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view)
    (stored : ∀ i c q, view (i.val+1) (F.advance i c q) = (F.step i c).result e q)
    (n : ℕ) (z : (F.system.layer n).Name) : F.executed n z = view n ((F.system.layer n).state z) := by
  cases n with
  | zero => rfl
  | succ j => exact (stored ⟨j,z.2.1.down⟩ (fun i => (F.system.layer j).state (z.1 i)) z.2.2).symm

/-- The terminal relative catalog is selected before the fan-in, the absolute
levels, all leaf packs, and all their public histograms. -/
theorem StagePath.terminal_catalog (hh : 2*h ≤ 1/4) :
    ∃ V : Set (SegmentType I), V.Finite ∧
    ∀ {k : ℕ} {P : Type} {bits : P → ℕ} (last high : ℕ)
      (F : Program (B := fun i => (path.pattern i).Bin) e
        (fun n (p : path.State P bits k last high n) => p.val)),
      (∀ i c q, (F.advance i c q).val = (F.step i c).result e q) →
      ∀ (flat : Fin (k^b) → path.State P bits k last high 0) (i : F.Hist flat), FitsCatalog (F.terminal flat i) V (1/4) := by
  obtain ⟨V,hV,h⟩ := finite_segments (path.catalog b).finite_toSet (2*h)
  refine ⟨V,hV,?_⟩
  intro k P bits last high F stored flat i
  let z := (F.system.histories b le_rfl (leavesEquiv k (path.State P bits k last high 0) b flat)).term i
  let state := (F.system.layer b).state z
  have he : F.terminal flat i = state.val := F.executed_eq_state stored b z
  rw [he]
  have hs := state.property
  intro c
  obtain ⟨act,distinct⟩ := (state.val.active_iff c.val).mp c.property
  have short := hs.short _ act
  exact ⟨short.trans hh,h _ _ _ (hs.sites _) (hs.sites _) distinct short⟩

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundFlatSites
section
/-!
# Flattening the external ports of an actual output at sites

The row-major port equivalence gives the ordinary site pack for the next
epoch. Its entire integral site routing, width and endpoint populations
are transported exactly. In the record count the only relabelled summands
are the external port descriptors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Crossing BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

variable {I P : Type} [Fintype I] {D k b d : ℕ} {L : ℝ} {bits : P → ℕ} {R : Type*}
variable {p : Pack D (Port k P b) (width bits k b) R} (s : SiteRoutes p I d L)

/-- Integral routes on the ordinary flat external port list of this site pack. -/
noncomputable def flatten : SiteRoutes (flattenPack b p) I d L where
  origin := s.origin
  active := s.active
  step := s.step
  aligned := s.aligned

/-- Source and destination addresses and incident widths are the original ones. -/
theorem flatten_width_incidence :
    s.flatten.nonlocalWidth = s.nonlocalWidth ∧ s.flatten.incidence = s.incidence ∧
    s.flatten.incidenceConcentration = s.incidenceConcentration := ⟨rfl,rfl,rfl⟩

/-- Flattening the external labels preserves the exact site potential. -/
theorem flatten_potential (weight : ℝ) : s.flatten.potential weight = s.potential weight := rfl

/-- A free port labelled by its flat row-major index still attaches to the same site. -/
theorem flatten_port_site (z : Port k P b) :
    s.flatten.site ((flattenPack b p).layout.attach (portEquiv k P b z)) = s.site (p.layout.attach z) := by
  change s.site (p.layout.attach ((portEquiv k P b).symm ((portEquiv k P b) z))) = _
  rw [Equiv.symm_apply_apply]

/-- All descriptor and expanded record counts agree, even for an arbitrary set of sites. -/
theorem flatten_records [Fintype P] [Fintype (Port k P b)] (p : Pack D (Port k P b) (width bits k b) R)
    (ex : Bool) (prior payload : p.layout.Site → ℕ) (test : p.layout.Site → Prop) :
    localRecords (flattenPack b p).layout ex prior payload test = localRecords p.layout ex prior payload test := by
  classical
  unfold localRecords testedWidth
  apply congrArg₂ Nat.add rfl
  rw [← Equiv.sum_comp (portEquiv k P b) (fun z => if test ((flattenPack b p).layout.attach z)
    then recordCost ex (bits z.2) else 0)]
  apply sum_congr rfl
  intro z _
  change (if test (p.layout.attach ((portEquiv k P b).symm ((portEquiv k P b) z))) then
      recordCost ex (bits ((portEquiv k P b z).2)) else 0) = _
  rw [Equiv.symm_apply_apply,← width_portEquiv bits k b z]

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundRecordTree
section
/-!
# Per-tile public and expanded record bounds on an actual epoch

The same physical histories used for the tensor and site-potential estimate
carry the actual prior and payload records at each vertex. The fixed
subdivision factor, each of the finitely many measured-step factors, and the
final bounded motion give a uniform per-tile bound through the entire tree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

/-- Retained descriptor histories and extra expanded data associated with each physical box. -/
structure RecordData {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) where
  /-- Number of earlier public descriptor records at this box. -/
  prior : N.Site → ℕ
  /-- Extra expanded data carried by this box. -/
  payload : N.Site → ℕ

/-- Reindexing the input level and the underlying pack transports a site-cap hypothesis
through the exact heterogeneous equality of the original integral route records. -/
theorem RecordData.transfer_site_cap {D d₁ d₂ : ℕ} {P I : Type} [Fintype P] [Fintype I]
    {K : Type*} {bits : P → ℕ} {L : ℝ} {p y : Pack D P bits K} {r₁ : SiteRoutes p I d₁ L}
    {r₂ : SiteRoutes y I d₂ L} (hd : d₁ = d₂) (hp : p = y) (hr : HEq r₁ r₂)
    (data : RecordData y.layout) (ex : Bool) (M : ℕ)
    (hm : ∀ t, localRecords y.layout ex data.prior data.payload (fun v => reduceMove d₂ (r₂.origin v) = t) ≤ M) :
    let stored := cast (congrArg (fun z : Pack D P bits K => RecordData z.layout) hp.symm) data
    ∀ t, localRecords p.layout ex stored.prior stored.payload (fun v => reduceMove d₁ (r₁.origin v) = t) ≤ M := by
  subst d₂; subst y
  obtain rfl := eq_of_heq hr
  exact hm

/-- The per-tile bound on one physical placed pack, including the additive unit. -/
def RecordsWithin {D d : ℕ} {P I : Type} [Fintype P] [Fintype I] {bits : P → ℕ} {R : Type*}
    (p : PlacedPack D P bits R I d) (data : RecordData p.pack.layout) (ex : Bool) (cap : ℕ) : Prop :=
  ∀ t, 1+localRecords p.pack.layout ex data.prior data.payload (fun v => productAddress d (p.site v) = t) ≤ cap

namespace InitialSites

variable {D d : ℕ} {P I : Type} [Fintype I] {R : Type*} [CommSemiring R] {bits : P → ℕ}
  {p : PlacedPack D P bits R I d} {L δ : ℝ} {hδ : 0 < δ}

/-- Subdivision retains the original vertex records and places zero extra records on each new equality box. -/
def installedData (s : InitialSites p L hδ) (data : RecordData s.pack.layout) : RecordData p.pack.layout :=
  cast (congrArg (fun z : PlacedPack D P bits R I d => RecordData z.pack.layout) s.realizes.symm)
    ⟨Sum.elim data.prior (fun _ => 0),Sum.elim data.payload (fun _ => 0)⟩

/-- Every retained input record remains controlled after the actual site subdivision. -/
theorem installedData_within [Fintype P] (s : InitialSites p L hδ) (data : RecordData s.pack.layout) (ex : Bool)
    (M : ℕ) (hM : ∀ t, localRecords s.pack.layout ex data.prior data.payload
      (fun v => reduceMove d (s.routes.origin v) = t) ≤ M) :
    RecordsWithin p (s.installedData data) ex
      ((1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)) := by
  rcases s with ⟨input,r,rfl⟩
  exact (r.initial_tensor_records (h := δ) data.prior data.payload).2 ex M hM

end InitialSites

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view)

/-- The full record-bound induction, with the actual additive input unit, uniform over every
depth and every physical profile history above the specified original tuple. -/
theorem record_tree {L δ : ℝ} {hδ : 0 < δ} (flat : Fin (k^b) → states 0)
    (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (input : ∀ i, RecordData (sites i).pack.layout)
    (data : ∀ j (z : (F.system.layer j).Name), RecordData (F.executed j z).pack.layout)
    (initial : ∀ i, data 0 (flat i) = (sites i).installedData (input i))
    (ex : Bool) (M : ℕ) (hM : ∀ i t, localRecords (sites i).pack.layout ex (input i).prior (input i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M)
    (C : Fin b → ℕ)
    (step : ∀ (j : Fin b) (z : (F.system.layer (j.val+1)).Name) (T : ℕ),
      (∀ i, RecordsWithin (F.executed j.val (z.1 i)) (data j.val (z.1 i)) ex T) →
      RecordsWithin (F.executed (j.val+1) z) (data (j.val+1) z) ex (C j*T)) :
    let A := 1+∑ i, C i
    let init := (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)
    ∀ j ≤ b, ∀ z : (F.system.layer j).Name, F.system.fromInputs (fun a => a ∈ Set.range flat) j z →
      RecordsWithin (F.executed j z) (data j z) ex (A^j*init) := by
  intro A init j
  induction j with
  | zero =>
    intro _ z hz
    obtain ⟨i,rfl⟩ := hz
    rw [initial i,pow_zero,one_mul]
    exact (sites i).installedData_within (input i) ex M (hM i)
  | succ j ih =>
    intro hj z hz t
    let i : Fin b := ⟨j,by omega⟩
    have cap := step i z (A^j*init) (fun u => ih (by omega) (z.1 u) (hz u)) t
    have hci : C i ≤ A := (single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_add_left _ _)
    exact cap.trans ((Nat.mul_le_mul_right (A^j*init) hci).trans_eq (by ring))

omit [NeZero D] [Field K] in
/-- The same physical output, flattened to ordinary row-major free ports, satisfies the
per-tile bound after the final motion. This estimate works for every public or expanded
record field carried by the terminal tree. -/
theorem flat_output_record_bound {l d : ℕ} {L A Cout : ℝ} {H T : ℕ}
    (p : PlacedPack D (Port k P b) (width bits k b) K I l)
    (out : SiteOutput p d L A Cout H) (data : RecordData p.pack.layout) (ex : Bool)
    (hT : 0 < T) (cap : RecordsWithin p data ex T) :
    ∀ t, 1+localRecords (flattenPack b p.pack).layout ex data.prior data.payload
      (fun v => reduceMove d (out.routes.flatten.origin v) = t) ≤ (1+H)*T := by
  intro t
  have hflat := SiteRoutes.flatten_records p.pack ex data.prior data.payload
    (fun v => reduceMove d (out.routes.origin v) = t)
  have hb := out.records_le ex data.prior data.payload T (fun u => (Nat.le_add_left _ _).trans (cap u)) t
  calc
    _ = 1+localRecords p.pack.layout ex data.prior data.payload
        (fun v => reduceMove d (out.routes.origin v) = t) := by
      convert! congrArg (1+·) hflat using 1
    _ ≤ (1+H)*T := (Nat.add_le_add (show 1 ≤ T from hT) hb).trans_eq (by ring)

/-- The fixed factor for the entire site-to-site tree, for either mode of counting. -/
noncomputable def epochRecordFactor (I : Type) [Fintype I] (L δ : ℝ) {b : ℕ} (C : Fin b → ℕ) (H : ℕ) :=
  (1+H)*(1+∑ i, C i)^b*(1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))

/-- A single factor bounds the actual intermediate records and the actual records of every
flattened terminal site pack. It is independent of the original record cap and of the
input leaf tuple. -/
theorem epoch_record_bounds {d : ℕ} {L δ A Cout : ℝ} {H : ℕ} {hδ : 0 < δ} (flat : Fin (k^b) → states 0)
    (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (input : ∀ i, RecordData (sites i).pack.layout)
    (data : ∀ j (z : (F.system.layer j).Name), RecordData (F.executed j z).pack.layout)
    (initial : ∀ i, data 0 (flat i) = (sites i).installedData (input i))
    (ex : Bool) (M : ℕ) (hM : ∀ i t, localRecords (sites i).pack.layout ex (input i).prior (input i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M)
    (C : Fin b → ℕ)
    (step : ∀ (j : Fin b) (z : (F.system.layer (j.val+1)).Name) (T : ℕ),
      (∀ i, RecordsWithin (F.executed j.val (z.1 i)) (data j.val (z.1 i)) ex T) →
      RecordsWithin (F.executed (j.val+1) z) (data (j.val+1) z) ex (C j*T))
    (out : ∀ i : F.Hist flat, SiteOutput (F.terminal flat i) d L A Cout H) :
    (∀ j ≤ b, ∀ z : (F.system.layer j).Name, F.system.fromInputs (fun a => a ∈ Set.range flat) j z →
      RecordsWithin (F.executed j z) (data j z) ex (epochRecordFactor I L δ C H*(1+M))) ∧
    ∀ i : F.Hist flat,
      let z := (F.system.histories b le_rfl (leavesEquiv k (states 0) b flat)).term i
      let r := data b z
      ∀ t, 1+localRecords (flattenPack b (F.terminal flat i).pack).layout ex r.prior r.payload
        (fun v => reduceMove d ((out i).routes.flatten.origin v) = t) ≤ epochRecordFactor I L δ C H*(1+M) := by
  let S := 1+∑ i, C i
  let init := (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)
  have hall := record_tree F flat sites input data initial ex M hM C step
  have hS : 0 < S := Nat.add_pos_left (by decide) _
  constructor
  · intro j hj z hz t
    apply (hall j hj z hz t).trans
    calc
      S^j*init ≤ S^b*init := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hS hj)
      _ ≤ (1+H)*(S^b*init) := Nat.le_mul_of_pos_left _ (by omega)
      _ = _ := by unfold epochRecordFactor; dsimp only [S,init]; ring
  · intro i z r t
    have hz := F.system.fromInputs_histories (fun a => a ∈ Set.range flat) b le_rfl
      (leavesEquiv k (states 0) b flat) (allLeaves_of_flat _ b flat (fun j => ⟨j,rfl⟩)) i
    have hb := hall b le_rfl z hz
    have hT : 0 < S^b*init := Nat.mul_pos (pow_pos hS _) (by dsimp [init]; positivity)
    exact (flat_output_record_bound (F.terminal flat i) (out i) r ex hT hb t).trans_eq
      (by unfold epochRecordFactor; dsimp only [S,init]; ring)

end Epoch.Round

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSiteExecution
section
/-!
# The execution underlying the physical site epoch

Keep the actual adaptive program, its measured steps and local record
bounds, the tensor-preserving input subdivisions, and the rounded terminal
histograms together. A single program at a given depth and external port
list acts on every possible tuple of input networks and site placements.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Cover Epoch Epoch.Round Adaptive Packing Catalog Filter
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ}

/-- The actual flat summands and site routes returned by a whole epoch on the
specified family of arbitrary valued input packs. -/
structure SiteExpansion {I P : Type} [Fintype I] {bits : P → ℕ} {k b inputDepth outputDepth : ℕ}
    (hk : 0 < k) (input : Fin (k^b) → Pack D P bits K) {L : ℝ}
    (route : ∀ i, SiteRoutes (input i) I inputDepth L) (weight E : ℝ) where
  /-- Number of attained complete joint histograms. -/
  terms : ℕ
  /-- The physical site packs indexed by the attained histograms. -/
  pack : Fin terms → Pack D (Fin (k^b) × P) (fun z => bits z.2) K
  /-- The actual surviving site moves at the lower level. -/
  routes : ∀ j, SiteRoutes (pack j) I outputDepth L
  /-- All entries of the original formal tensor are preserved. -/
  tensor : ∀ x, (parallelPacks input).tensor x = ∑ j, (pack j).tensor x
  /-- The width and incidence of every individual returned network obey (6.1). -/
  bound : ∀ j, (routes j).potential weight / (k:ℝ)^b ≤
    maximumLeaf (b := b) hk id (fun i => (route i).potential weight)/2 +
      E * Fintype.card (I → Deck (inputDepth+1))

/-- The physically selected program for this cover level and external slot list.
It is fixed before the tuple of input circuits and their field entries. -/
structure SiteMachine (path : StagePath b e (Cube D) h H ν) (C : Fin b → ℕ)
    (last high : ℕ) (hk : 0 < k) (P : Type) (bits : P → ℕ) where
  /-- Actual public histogram tree with the prepared site predicate at every node. -/
  F : Program (B := fun i => (path.pattern i).Bin) e (fun j (p : path.State P bits k last high j) => p.val)
  /-- Each chosen physical motion has its geometric and variance measurements. -/
  measured : ∀ i c, Nonempty (PlacedStep.Measurements (F.step i c) hk H ν
    (path.pattern i).meanFactor (path.pattern i).motionFactor)
  /-- The record factor applies to this same motion and all its actual profile outputs. -/
  records : ∀ i c, (F.step i c).RecordFactor e (C i)
  /-- A stored output is literally the sewn network on the selected branch. -/
  stored : ∀ i c q, (F.advance i c q).val = (F.step i c).result e q

variable {path : StagePath b e (Cube D) h H ν} {C : Fin b → ℕ} {last high : ℕ} {hk : 0 < k}
variable (machine : SiteMachine path C last high hk P bits)

/-- One actual input tuple, its equality subdivision, every true joint histogram,
and the final physical site move on that histogram. -/
structure SiteExecution [Fintype P] {low : ℕ} {L : ℝ}
    (hh : 0 < h) (input : Fin (k^b) → Pack D P bits K) (route : ∀ i, SiteRoutes (input i) (Cube D) high L)
    (weight E A Cout : ℝ) (cap : ℕ) where
  /-- The actual leaf states installed on the recursively nested external labels. -/
  flat : Fin (k^b) → path.State P bits k last high 0
  /-- Each stored leaf is the true geodesic equality subdivision of this routed network. -/
  initialSites : ∀ i, InitialSites (flat i).val L hh
  /-- Underlying algebraic input networks match the given tuple entry by entry. -/
  originalPack : ∀ i, (initialSites i).pack = input i
  /-- Reindexing the depth of the given sites preserves even their actual integral routing data. -/
  originalRoutes : ∀ i, HEq (initialSites i).routes (route i)
  /-- The selected site motion on each true terminal histogram before flattening. -/
  out : ∀ i : machine.F.Hist flat, SiteOutput (machine.F.terminal flat i) low L A Cout cap
  /-- Equation (6.1) for these very motions and terminal branches. -/
  bound : ∀ i, (out i).routes.potential weight / (k:ℝ)^b ≤
    maximumLeaf hk id (fun j => (route j).potential weight)/2 + E*Fintype.card (Cube D → Deck (high+1))
  /-- Equality on the original external port tuple, for the same histograms. -/
  tensor : ∀ x, (parallelPacks input).tensor x =
    ∑ i : machine.F.Hist flat, (flattenPack b (machine.F.terminal flat i).pack).tensor x

namespace SiteExecution

variable [Fintype P] {low : ℕ} {L weight E A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
variable {input : Fin (k^b) → Pack D P bits K} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
variable {machine} (run : SiteExecution (low := low) machine hh input route weight E A Cout cap)

/-- Row-major finite enumeration of the actual adaptive histograms. -/
noncomputable def enum := (Fintype.equivFin (machine.F.Hist run.flat)).symm

/-- Forget the internal profiles while retaining the exact flat output packs and routes. -/
noncomputable def expansion : SiteExpansion (outputDepth := low) hk input route weight E where
  terms := Fintype.card (machine.F.Hist run.flat)
  pack j := flattenPack b (machine.F.terminal run.flat (run.enum j)).pack
  routes j := (run.out (run.enum j)).routes.flatten
  tensor x := (run.tensor x).trans (run.enum.sum_comp (fun i => (flattenPack b (machine.F.terminal run.flat i).pack).tensor x)).symm
  bound j := run.bound (run.enum j)

end SiteExecution

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundTrackedRecords
section
/-!
# Installing actual records at every chosen histogram

Carry each box's inherited descriptor history and extra payload as part of
the physical state. Distinct occurrences of the same starting tensor may
carry different input records. The choice of physical step ignores these
extra fields and keeps the same measurement and record factor. Its successor
uses exactly the sewn record maps of that selected histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Shortening BorderVNP.Shortening.Adaptive BorderVNP.Cover BorderVNP.Crossing Finset
open scoped Classical

attribute [local instance] portFintype

variable {I P : Type} [Fintype I] {D d : ℕ} {K : Type*} {bits : P → ℕ}

/-- Transfer record fields when the physical pack is stored with an equal representation. -/
def transferData {p y : PlacedPack D P bits K I d} (h : p = y) (data : RecordData p.pack.layout) :
    RecordData y.pack.layout := h ▸ data

/-- A relabelling by pack equality preserves every record-cap test. -/
theorem recordsWithin_transfer [Fintype P] {p y : PlacedPack D P bits K I d} (h : p = y)
    (data : RecordData p.pack.layout) (ex : Bool) (T : ℕ) :
    RecordsWithin y (transferData h data) ex T ↔ RecordsWithin p data ex T := by cases h; rfl

end Epoch.Round

namespace Shortening.Adaptive.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view)

/-- Literal storage of the computed physical result by the stage path. -/
def Direct : Prop := ∀ i c q, view (i.val+1) (F.advance i c q) = (F.step i c).result e q

/-- Refine each physical state by its actual retained public and expanded fields. -/
abbrev Tracked (view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j))
    (j : ℕ) := Σ a : states j, RecordData (view j a).pack.layout

/-- The geometric view of a record-carrying state. -/
def trackedView (view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j))
    (j : ℕ) (z : Tracked view j) := view j z.1

/-- For each chosen histogram, the new records are exactly the sewn prior and payload maps. -/
noncomputable def sewData (i : Fin b) (c : Fin k → Tracked view i.val) (q : (F.step i (fun j => (c j).1)).Index e) :
    RecordData ((F.step i (fun j => (c j).1)).result e q).pack.layout where
  prior := (F.step i (fun j => (c j).1)).resultPrior e q (fun j => (c j).2.prior)
  payload := (F.step i (fun j => (c j).1)).resultPayload e q (fun j => (c j).2.payload)

set_option maxHeartbeats 2000000 in
/-- The program that executes the very same measured steps and installs their sewn records. -/
noncomputable def withRecords (direct : F.Direct) : Program (B := B) e (trackedView view) where
  step i c := F.step i (fun j => (c j).1)
  advance i c q := ⟨F.advance i (fun j => (c j).1) q,
    transferData (direct i (fun j => (c j).1) q).symm (F.sewData i c q)⟩
  tensor i c q x := F.tensor i (fun j => (c j).1) q x
  length i c q := F.length i (fun j => (c j).1) q
  concentration i c q := F.concentration i (fun j => (c j).1) q

omit [Fintype P] in
/-- The additional data have no effect on the stored physical layout or local tensor. -/
theorem withRecords_direct (direct : F.Direct) : (F.withRecords direct).Direct :=
  fun i c q => direct i (fun j => (c j).1) q

/-- The actual record fields on the executed network at each reached history. -/
noncomputable def historyRecords (direct : F.Direct) (j : ℕ) (z : ((F.withRecords direct).system.layer j).Name) :
    RecordData ((F.withRecords direct).executed j z).pack.layout :=
  transferData ((F.withRecords direct).executed_eq_state (F.withRecords_direct direct) j z).symm
    (((F.withRecords direct).system.layer j).state z).2

set_option maxHeartbeats 2000000 in
/-- Each certified physical step gives the exact induction step on the installed records.
This applies to every initial record assignment and to both counting modes. -/
theorem historyRecords_step (direct : F.Direct) (hk : 0 < k) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.step i c).RecordFactor e (C i)) (ex : Bool) (i : Fin b)
    (z : ((F.withRecords direct).system.layer (i.val+1)).Name) (T : ℕ)
    (hT : ∀ j, RecordsWithin ((F.withRecords direct).executed i.val (z.1 j))
      (F.historyRecords direct i.val (z.1 j)) ex T) :
    RecordsWithin ((F.withRecords direct).executed (i.val+1) z)
      (F.historyRecords direct (i.val+1) z) ex (C i*k*T) := by
  let G := F.withRecords direct
  let c (j : Fin k) := (G.system.layer i.val).state (z.1 j)
  let q : (F.step i (fun j => (c j).1)).Index e := z.2.2
  have hchild (j : Fin k) : RecordsWithin (view i.val (c j).1) (c j).2 ex T :=
    (recordsWithin_transfer _ _ _ _).mp (hT j)
  have hpos : 0 < T := (Nat.add_pos_left (by decide : 0 < 1) _).trans_le (hchild ⟨0,hk⟩ 1)
  have cap := cert i (fun j => (c j).1) q ex (fun j => (c j).2.prior) (fun j => (c j).2.payload) (T-1)
    (fun j t => by
      have ht := hchild j t
      have he : localRecords (view i.val (c j).1).pack.layout ex (c j).2.prior (c j).2.payload
          (fun v => productAddress (depth i.val) ((view i.val (c j).1).site v) = t) ≤ T-1 := by omega
      convert! he using 1)
  rw [show 1+(T-1) = T by omega] at cap
  apply (recordsWithin_transfer _ _ _ _).mpr
  change RecordsWithin (view (i.val+1) (F.advance i (fun j => (c j).1) q))
    (transferData (direct i (fun j => (c j).1) q).symm (F.sewData i c q)) ex _
  apply (recordsWithin_transfer _ _ _ _).mpr
  intro t
  have ht := cap t
  unfold PlacedStep.resultLocalRecords at ht
  dsimp only [sewData]
  let output := (F.step i (fun j => (c j).1)).result e q
  let counts (f : Fintype (Fin k × Port k P i.val)) := 1+@localRecords D _ f _ output.pack.layout ex
    (F.sewData i c q).prior (F.sewData i c q).payload (fun v => productTileName _ (output.site v) = t)
  have same := congrArg counts (Subsingleton.elim (portFintype (k := k) (P := P) (b := i.val+1))
    (instFintypeProd (Fin k) (Port k P i.val)))
  exact same.le.trans ht

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenTotalPayload
section
/-! # Total scalar payload from the measured local record counts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped BigOperators Classical

variable {D : ℕ} {P T : Type*} [Fintype P] [Fintype T] {bits : P → ℕ}
    {N : Network D P bits}

/-- Each box's scalar payload is charged by the expanded records in its
actual host tile. The sum over the physical sites is at most the number of
tiles times the measured per-tile record ceiling. -/
theorem payload_sum_le_tiles (prior payload : N.Site → ℕ) (address : N.Site → T) (cap : ℕ)
    (measured : ∀ t, localRecords N true prior payload (fun v => address v = t) ≤ cap) :
    ∑ v, payload v ≤ Fintype.card T * cap := by
  classical
  have tile (t : T) : (∑ v : {v : N.Site // address v = t}, payload v.val) ≤ cap := by
    have boxes : testedWidth payload (fun v => address v = t) ≤
        testedWidth (fun v => boxCost true (prior v) (payload v)) (fun v => address v = t) := by
      unfold testedWidth
      apply Finset.sum_le_sum
      intro v _
      split
      · simp [boxCost, recordCost]
        omega
      · simp
    have loc := measured t
    unfold localRecords at loc
    have ht : testedWidth payload (fun v => address v = t) ≤ cap := by omega
    unfold testedWidth at ht
    rw [←Finset.sum_filter] at ht
    have eq := Finset.sum_subtype (F := inferInstance) (p := fun v : N.Site => address v = t)
      (Finset.univ.filter (fun v => address v = t)) (fun v => by simp) payload
    exact eq ▸ ht
  rw [←Fintype.sum_fiberwise address payload]
  calc
    _ ≤ ∑ _ : T, cap := Finset.sum_le_sum fun t _ => tile t
    _ = _ := by simp

end Shortening

end BorderVNP
end Computability
end OAI
end
