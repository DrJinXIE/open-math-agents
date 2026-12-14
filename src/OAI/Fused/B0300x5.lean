-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0286x10
import OAI.Fused.B0176
import OAI.Fused.B0107x0
import OAI.Fused.B0102x1
import OAI.Fused.B0245
import OAI.Fused.B0076x4
import OAI.Fused.B0270x6
import OAI.Fused.B0287x2
import OAI.Fused.B0257x0

-- SOURCE OAI.Computability.BorderVNP.ShortenExecutedEpoch
section
/-!
# Uniform parameters and actual histories of the site-to-site epoch

One prepared schedule includes the number of rounds, the fan-in, all
relative site catalogs, the word cutoffs and the local record factors.
After fixing a deep level and an external port list, one selected program
serves all inputs. The numeric and tensor conclusions also hold for any
other program on that same schedule carrying the specified measurements,
record bounds and literal storage equalities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Cover Epoch Epoch.Round Adaptive Packing Catalog Filter
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The finite geometric and quantitative constants of one whole epoch. -/
structure SiteSchedule where
  /-- Public site move budget. -/
  budget : ℝ
  positiveBudget : 0 < budget
  /-- This budget includes the fixed routing generators in each factor. -/
  generators : ∀ s : Cube D → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
    s ∈ allowedMoves (Cube D) budget
  /-- Geodesic subdivision scale used throughout the epoch. -/
  radius : ℝ
  positiveRadius : 0 < radius
  smallRadius : radius ≤ 1/8
  /-- The chosen scale and tolerance in the crossing saving. -/
  savingScale : ℝ
  /-- Relative endpoint tolerance in the prepared charts. -/
  tolerance : ℝ
  /-- Number of K-way rounds and the common fan-in. -/
  rounds : ℕ
  positiveRounds : 0 < rounds
  /-- Number of child packs combined at each internal node. -/
  fanIn : ℕ
  atLeastTwo : 2 ≤ fanIn
  /-- The actual prepared relative catalog and motion table in each round. -/
  path : StagePath rounds e (Cube D) radius savingScale tolerance
  /-- Uniform per-child descriptor and expanded-load multipliers. -/
  factors : Fin rounds → ℕ
  /-- Word length reserved for final site rounding. -/
  last : ℕ
  /-- Final local record multiplier under that site motion. -/
  finalCap : ℕ
  /-- Multipliers for the final width and incidence concentration. -/
  finalWidth : ℝ
  /-- Factor for the final rounded incidence norm. -/
  finalConcentration : ℝ
  /-- Lower bound on the level at which the epoch may return its output. -/
  floor : ℕ
  /-- Potential weight and additive error per input tile. -/
  weight : ℝ
  positiveWeight : 0 < weight
  /-- Additive coefficient multiplying the number of input tiles. -/
  error : ℝ
  positiveError : 0 < error

namespace SiteSchedule

variable {e} (S : SiteSchedule e)

/-- A positive input count in each combining round. -/
theorem positiveFanIn : 0 < S.fanIn := Nat.lt_of_lt_of_le (by decide) S.atLeastTwo

/-- Total number of congruence levels used by this epoch. -/
def drop : ℕ := Levels.totalDrop (fun i => (S.path.pattern i).word) S.last

/-- The higher input level, given the lower output offset. -/
def inputLevel (d : ℕ) := d+1+S.drop

/-- The program type, fixed before specifying an actual input tuple. -/
abbrev Machine (d : ℕ) (P : Type) (bits : P → ℕ) :=
  SiteMachine S.path S.factors S.last (S.inputLevel d) S.positiveFanIn P bits

/-- The execution for the actual input tuple and this program, with its original and final site moves. -/
abbrev Execution {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (M : S.Machine d P bits)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget) :=
  SiteExecution (low := d+1) M S.positiveRadius input route S.weight S.error
    S.finalWidth S.finalConcentration S.finalCap

end SiteSchedule

/-- Uniform existence of the actual site programs and complete executions.
The arbitrary-program clause lets public reconstruction use its particular
admissible chosen motions and record-bearing program on this schedule. -/
theorem exists_site_executions (hm : 0 < m) :
    ∃ S : SiteSchedule e, ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ),
      Nonempty (S.Machine d P bits) ∧ ∀ (M : S.Machine d P bits)
      (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
      (route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget),
        Nonempty (S.Execution M input route) := by
  let I := Cube D
  obtain ⟨L,hL,hgen,ν,hν,H,hH,b,hb,close⟩ := actual_site_epoch (I := I) e hm
  obtain ⟨h,hh,hshort,prepare⟩ := exists_record_path e hm hH hν
  let initial := SiteRoutes.startingSites I L h
  obtain ⟨path,hpath,C,hC⟩ := prepare b initial
  obtain ⟨V,hV,fits⟩ := path.terminal_catalog (by linarith)
  obtain ⟨a,R,A,Cout,calibrate⟩ := close hh V hV
  obtain ⟨weight,hw,E,hE,k0⟩ := calibrate (fun i => (path.pattern i).Bin)
    (fun i => (path.pattern i).meanFactor) (fun i => (path.pattern i).motionFactor)
    (fun i => (path.pattern i).nonneg.1) (fun i => (path.pattern i).nonneg.2)
  obtain ⟨k,⟨hk,round⟩,hk2⟩ := (k0.and (eventually_ge_atTop 2)).exists
  obtain ⟨startFloor,leaves⟩ := path.initial_leaves (L := L) hh
  let word := fun i => (path.pattern i).word
  let drop := Levels.totalDrop word a
  let floor := max startFloor (∑ i, (path.pattern i).floor)
  let S : SiteSchedule e := ⟨L,hL,hgen,h,hh,hshort,H,ν,b,hb,k,hk2,path,C,a,R,A,Cout,floor,weight,hw,E,hE⟩
  refine ⟨S,?_⟩
  intro d hd P inst bits
  let high := d+1+drop
  have hhigh : path.threshold a 1 ≤ high := by
    change drop + (1 + ∑ i, (path.pattern i).floor) ≤ d+1+drop
    have hf : (∑ i, (path.pattern i).floor) ≤ d := (le_max_right ..).trans hd
    omega
  obtain ⟨F,measured,records,stored⟩ :=
    path.program_at_start_records (P := P) (bits := bits) C hC a 1 high hhigh hk
  refine ⟨⟨⟨F,measured,records,stored⟩⟩,?_⟩
  intro M input route
  obtain ⟨hs,_,hfloor⟩ := Levels.of_start word a 1 (fun i => (path.pattern i).floor) hhigh
  obtain ⟨flat,initialSites,orig,oldCost,oldRoutes⟩ := leaves (k := k) (bits := bits) weight a high hs
    (by dsimp [high]; have := (le_max_left startFloor _).trans hd; omega) hpath input route
  have hfinal : path.depths a high b + 1 = d+2+2*a := by
    change Levels.level word (high-drop) a b + 1 = _
    rw [Levels.finish]; dsimp [high]; omega
  let depth := path.depths a high
  let view := fun n (p : path.State P bits k a high n) => p.val
  have vol (i : Fin b) : (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ Fintype.card (I → Deck (high+1)) := by
    have hn := Levels.tiles_le_start word I (high-drop) a (i.val+1)
    rw [hs] at hn
    exact_mod_cast hn
  obtain ⟨out,pot,expand⟩ := round depth view M.F (Fintype.card (I → Deck (high+1))) (Nat.cast_nonneg _)
    vol M.measured d hfinal flat initialSites (fits a high M.F M.stored flat)
  refine ⟨{
    flat := flat
    initialSites := initialSites
    originalPack := orig
    originalRoutes := oldRoutes
    out := out
    bound := ?_
    tensor := ?_
  }⟩
  · intro i
    have he := pot i
    rw [funext oldCost] at he
    exact he
  · intro x
    have he := expand x
    rw [funext orig] at he
    exact he

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSiteEpochs
section
/-!
# Repeated physical shortening at decreasing cover depths

Each outer node applies the same physical site-epoch construction to the
networks selected at its children. Its local choice is a valid histogram
of that particular run. The bottom pack may use the repeated-width public
grid and its exact private table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Finset
open scoped Classical
attribute [local instance] portFintype

variable {D : ℕ} {K : Type*} [Field K]

/-- The tile count is independent of which finite enumeration of the product
deck was used by the physical epoch. -/
theorem card_eq_sites (I : Type*) [Fintype I] (d : ℕ) (f : Fintype (I → Deck (d+1))) :
    @Fintype.card _ f = CoverScale.sites I d := by
  unfold CoverScale.sites
  simp only [← Nat.card_eq_fintype_card]

/-- Fixed data of a physical shortening epoch, including the chosen joint
histogram expansion for every actual input on every sufficiently deep cover. -/
structure Factory (D : ℕ) (K : Type*) [Field K] where
  /-- Maximum length of an integral site move. -/
  L : ℝ
  /-- The site length bound is positive. -/
  hL : 0 < L
  /-- Single-coordinate public routing letters are allowed site moves. -/
  generators : ∀ s : Cube D → gamma 1, s ≠ 1 →
    (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) → s ∈ allowedMoves (Cube D) L
  /-- Inner stages in one epoch. -/
  stages : ℕ
  /-- The epoch contains a positive number of stages. -/
  stages_pos : 0 < stages
  /-- Number of packs entering each inner combining step. -/
  k : ℕ
  /-- Each inner step combines at least two packs. -/
  k_two : 2 ≤ k
  /-- Congruence levels consumed by an entire epoch. -/
  drop : ℕ
  /-- Lower threshold for the output depth less one. -/
  floor : ℕ
  /-- Coefficient of site incidence in the potential. -/
  weight : ℝ
  /-- The coefficient of incidence is positive. -/
  weight_pos : 0 < weight
  /-- Additive loss per tile in (6.1). -/
  E : ℝ
  /-- The additive coefficient is positive. -/
  E_pos : 0 < E
  /-- The concrete physical summands on the flattened ports of this input. -/
  choose : ∀ d ≥ floor, ∀ {P : Type} [Fintype P] {bits : P → ℕ}
    (input : Fin (k^stages) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (d+1+drop) L),
    SiteExpansion (outputDepth := d+1) (show 0 < k by omega) input route weight E

namespace Factory

/-- Use the specified machines, fixed independently of their child tuples,
and the actual executions of those machines. Every output and its enumeration
are definitionally the projection of this same execution. -/
noncomputable def ofSchedule [NeZero D] {m : ℕ} {e : PaidIdentity K D m} (S : SiteSchedule e)
    (machine : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ), S.Machine d P bits)
    (run : ∀ d (hd : d ≥ S.floor) (P : Type) [Fintype P] (bits : P → ℕ)
      (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
      (route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget),
      S.Execution (machine d hd P bits) input route) : Factory D K where
  L := S.budget
  hL := S.positiveBudget
  generators := S.generators
  stages := S.rounds
  stages_pos := S.positiveRounds
  k := S.fanIn
  k_two := S.atLeastTwo
  drop := S.drop
  floor := S.floor
  weight := S.weight
  weight_pos := S.positiveWeight
  E := S.error
  E_pos := S.positiveError
  choose d hd _ _ _ input route := (run d hd _ _ input route).expansion

variable (F : Factory D K)

/-- Outer fan-in, fixed before the first pack. -/
abbrev fan := F.k ^ F.stages

/-- Physical depth after exactly this many completed epochs. -/
def depth (start t : ℕ) := start - F.drop*t

/-- An actual valued network and its integral site routes at this depth. -/
structure State {P : Type} (bits : P → ℕ) (start t : ℕ) where
  /-- A pack on all its original copy-indexed free slots. -/
  pack : Pack D (Port F.fan P t) (width bits F.fan t) K
  /-- Physical origin of every vertex and allowed move of every charged cable. -/
  route : SiteRoutes pack (Cube D) (F.depth start t) F.L

variable {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ}
variable (deep : F.floor + 1 + F.drop*T ≤ start)

include deep in
/-- Consecutive routed levels agree with the exact level loss in the epoch. -/
theorem levels {t : ℕ} (ht : t < T) :
    let low := F.depth start (t+1) - 1
    F.floor ≤ low ∧ low + 1 = F.depth start (t+1) ∧
      low + 1 + F.drop = F.depth start t := by
  have ht' := Nat.mul_le_mul_left F.drop (Nat.succ_le_of_lt ht)
  dsimp [depth]
  rw [Nat.mul_succ] at ht' ⊢
  omega

/-- The expansion of this tuple, on the level required by the one-epoch theorem. -/
noncomputable def output {t : ℕ} (ht : t < T) (c : Fin F.fan → F.State bits start t) :=
  F.choose (F.depth start (t+1)-1) (F.levels deep ht).1 (fun i => (c i).pack)
    (fun i => reindexRoutes (F.levels deep ht).2.2.symm (c i).route)

/-- One node of the outer tree on its real histograms. Beyond the last level
there are no further choices. -/
noncomputable def epoch (t : ℕ) (c : Fin F.fan → F.State bits start t) :
    ProfileSum (F.State bits start (t+1)) :=
  if ht : t < T then
    let H := F.output deep ht c
    ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
  else ⟨Empty,inferInstance,Empty.elim⟩

/-- The complete dependent history retains all physical routes of the final branch. -/
noncomputable def histories (bottom : F.State bits start 0) (t : ℕ) :=
  packHistory bottom (F.epoch deep) t

private theorem epoch_tensor {t : ℕ} (ht : t < T) (c : Fin F.fan → F.State bits start t)
    (x : Ports (width bits F.fan (t+1))) :
    (parallelPacks fun i => (c i).pack).tensor x = ∑ j, ((F.epoch deep t c).term j).pack.tensor x := by
  let H := F.output deep ht c
  let Z : ProfileSum (F.State bits start (t+1)) :=
    ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
  have he : F.epoch deep t c = Z := dite_eq_left ht
  exact (H.tensor x).trans (congrArg (fun (s : ProfileSum (F.State bits start (t+1))) =>
    ∑ j : s.Index, (s.term j).pack.tensor x) he.symm)

/-- Independent copies of the bottom tensor on the nested free slots. The
bottom slots may each encode a whole interval shared across its copies. -/
def copies (original : Pack D P bits K) : (t : ℕ) → Pack D (Port F.fan P t) (width bits F.fan t) K
  | 0 => original
  | t+1 => parallelPacks (fun _ : Fin F.fan => copies original t)

/-- Summing the physically selected outputs gives the original product tensor
on every exterior bit assignment. The bottom tensor may be represented by a
single grid of repeated-width channels. -/
theorem histories_tensor (original : Pack D P bits K) (bottom : F.State bits start 0)
    (base : bottom.pack.tensor = original.tensor)
    (t : ℕ) (ht : t ≤ T) (x : Ports (width bits F.fan t)) :
    (F.copies original t).tensor x =
      ∑ j, ((F.histories deep bottom t).term j).pack.tensor x := by
  classical
  induction t with
  | zero =>
    change original.tensor x = ∑ _ : PUnit, bottom.pack.tensor x
    rw [Fintype.sum_unique, base]
  | succ t ih =>
    let H := F.histories deep bottom t
    let source := F.copies original t
    change (parallelPacks fun _ : Fin F.fan => source).tensor x = _
    rw [show (parallelPacks fun _ : Fin F.fan => source).tensor x =
      ∏ i : Fin F.fan, source.tensor (fun p => x (i,p)) from
      Network.parallel_value (fun _ : Fin F.fan => source.layout) (fun _ => source.table) x]
    trans ∏ i : Fin F.fan, ∑ j : H.Index, (H.term j).pack.tensor (fun p => x (i,p))
    · exact prod_congr rfl fun i _ => ih (by omega) (fun p => x (i,p))
    rw [Fintype.prod_sum]
    change _ = ∑ j : Σ c : Fin F.fan → H.Index, (F.epoch deep t fun i => H.term (c i)).Index, _
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro c _
    exact (Network.parallel_value (fun i => (H.term (c i)).pack.layout)
      (fun i => (H.term (c i)).pack.table) x).symm.trans
        (F.epoch_tensor deep (Nat.lt_of_succ_le ht) (fun i => H.term (c i)) x)

/-- The same sum holds after reconnecting the physical links, external pins
or any other exterior tensor. -/
theorem histories_sewn (original : Pack D P bits K) (bottom : F.State bits start 0)
    (base : bottom.pack.tensor = original.tensor)
    (t : ℕ) (ht : t ≤ T) {Q : Type*} {free : Q → ℕ}
    (outside : Network D (Q ⊕ Port F.fan P t) (Sum.elim free (width bits F.fan t)))
    (outer : outside.Tables K) (x : Ports free) :
    let source := F.copies original t
    let H := F.histories deep bottom t
    (outside.sew source.layout).value (outside.sewTables source.layout outer source.table) x =
      ∑ j, (outside.sew (H.term j).pack.layout).value
        (outside.sewTables (H.term j).pack.layout outer (H.term j).pack.table) x :=
  Network.value_sew_sum outside outer _ _ _ _ (F.histories_tensor deep original bottom base t ht) x

end Factory

/-- The paid crossing identity supplies one schedule and genuine physical
executions for every level, slot list and field-valued input tuple. -/
theorem nonempty_factory [NeZero D] {m : ℕ} (e : PaidIdentity K D m) (hm : 0 < m) :
    Nonempty (Factory D K) := by
  obtain ⟨S,h⟩ := exists_site_executions e hm
  let M (d : ℕ) (hd : d ≥ S.floor) (P : Type) [Fintype P] (bits : P → ℕ) :=
    (h d hd P bits).1.some
  exact ⟨Factory.ofSchedule S M (fun d hd P _ bits input route =>
    ((h d hd P bits).2 (M d hd P bits) input route).some)⟩

end Packing.PhysicalEpochs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSiteGrid
section
/-! # Integral site routes and potential of the initial public neighbor grid

Only the grid channels crossing between distinct physical sites are charged.
The repeated-width grid is regular, so its endpoint concentration is bounded
by twice its total possible cable width. The construction uses the integral
routing generators present in the epoch schedule.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Shortening Cover Epoch Finset
open scoped Classical

variable {D q d : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}

/-- The vertex and channel numbering of a public directed Cayley grid. This
description applies also after grouping its exterior slots into intervals. -/
structure GridShape (N : Network D P bits) (q d : ℕ) where
  /-- All physical vertices, indexed by the product deck. -/
  vertex : N.Site ≃ (Fin q → Deck (d+1))
  /-- One physical cable for every site and every direction. -/
  channel : N.Edge ≃ ((Fin q → Deck (d+1)) × DeckGrid.Direction q)
  /-- The site component of the channel is its source. -/
  source : ∀ e, vertex (N.src e) = (channel e).1
  /-- The target is the source translated by the public direction letter. -/
  target : ∀ e, vertex (N.dst e) = (channel e).1 * DeckGrid.step q (d+1) (channel e).2

namespace GridShape

/-- Reindexing the deck coordinates from the finite numbered grid to the cube. -/
def coordinate (ord : Cube D ≃ Fin q) : (Fin q → Deck (d+1)) ≃ (Cube D → Deck (d+1)) :=
  ord.symm.arrowCongr (Equiv.refl _)

private noncomputable def representative (d : ℕ) (g : Deck (d+1)) : gamma 1 :=
  (QuotientGroup.mk'_surjective ((gamma (d+1)).subgroupOf (gamma 1)) g).choose

private theorem representative_eq (g : Deck (d+1)) : (representative d g : Deck (d+1)) = g :=
  (QuotientGroup.mk'_surjective ((gamma (d+1)).subgroupOf (gamma 1)) g).choose_spec

private def letter (ord : Cube D ≃ Fin q) (j : DeckGrid.Direction q) : Cube D → gamma 1 :=
  fun i => if ord i = j.1 then ⟨j.2.val,routingGenerators_mem _ j.2.property⟩ else 1

private theorem reduce_letter (ord : Cube D ≃ Fin q) (j : DeckGrid.Direction q) :
    reduceMove d (letter ord j) = coordinate ord (DeckGrid.step q (d+1) j) := by
  funext i
  by_cases hi : ord i = j.1 <;> simp [coordinate,reduceMove,letter,DeckGrid.step,productStep,hi]

variable {N : Network D P bits} (S : GridShape N q d) (ord : Cube D ≃ Fin q)
variable [Field K] (F : Factory D K) (table : N.Tables K)

/-- Integral lifts of every public grid vertex. Their reductions are the
numbered grid sites in the cube coordinate convention. -/
noncomputable def origin (v : N.Site) : Cube D → gamma 1 :=
  fun i => representative d (S.vertex v (ord i))

/-- Reducing a vertex lift recovers its exact public physical site. -/
theorem origin_reduction (v : N.Site) :
    reduceMove d (S.origin ord v) = coordinate ord (S.vertex v) :=
  funext fun i => representative_eq (S.vertex v (ord i))

/-- The actual bottom site pack for the public grid. Every nonlocal directed
cable is registered, including the padded ones with zero endpoint factors. -/
noncomputable def routesWith {L : ℝ} (allow : ∀ a : Cube D → gamma 1, a ≠ 1 →
    (∀ i, a i = 1 ∨ (a i).val ∈ routingGenerators) → a ∈ allowedMoves (Cube D) L) :
    SiteRoutes (Pack.mk N table) (Cube D) d L where
  origin := S.origin ord
  active e := decide (S.vertex (N.src e) ≠ S.vertex (N.dst e))
  step e he := by
    let j := (S.channel e).2
    refine ⟨letter ord j,allow _ ?_ ?_⟩
    · intro eq
      have red := reduce_letter (d := d) ord j
      rw [eq] at red
      have hj : DeckGrid.step q (d+1) j = 1 := by
        apply (coordinate ord).injective
        exact red.symm
      have h := of_decide_eq_true he
      apply h
      rw [S.source,S.target,show DeckGrid.step q (d+1) (S.channel e).2 = 1 from hj,mul_one]
    · intro i
      by_cases hi : ord i = j.1
      · exact Or.inr (by simp [letter,hi])
      · exact Or.inl (by simp [letter,hi])
  aligned e _ := by
    change reduceMove d (S.origin ord (N.dst e)) =
      reduceMove d (S.origin ord (N.src e)) * reduceMove d (letter ord (S.channel e).2)
    rw [S.origin_reduction,S.origin_reduction,S.source,S.target,reduce_letter]
    rfl

/-- Initial physical routes at the generator budget of this outer factory. -/
noncomputable def routes : SiteRoutes (Pack.mk N table) (Cube D) d F.L :=
  S.routesWith ord table F.generators

/-- In the actual routed grid a cable is charged precisely when it connects
distinct sites. -/
theorem active_iff (e : N.Edge) : (S.routes ord F table).active e ↔ N.src e ≠ N.dst e := by
  change decide (S.vertex (N.src e) ≠ S.vertex (N.dst e)) = true ↔ _
  simp

private theorem sum_active_le {V : Type*} [Fintype V] (act : V → Bool) (f : V → ℝ)
    (hf : ∀ e, 0 ≤ f e) : (∑ e : {e : V // act e}, f e) ≤ ∑ e : V, f e := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun e => act e = true) f]
  exact le_add_of_nonneg_right (sum_nonneg fun e _ => hf e)

omit [Field K] in
/-- With uniform width bound W, all sites have at most two ends of width W
per direction, counting both source and destination separately. -/
theorem incidence_le_of_reduction {L : ℝ} (s : SiteRoutes (Pack.mk N table) (Cube D) d L)
    (horigin : ∀ v, reduceMove d (s.origin v) = coordinate ord (S.vertex v)) {W : ℕ} (hwidth : ∀ e, N.width e ≤ W) (tile : Cube D → Deck (d+1)) :
    s.incidence tile ≤ 2 * Fintype.card (DeckGrid.Direction q) * (W : ℝ) := by
  let G := Fin q → Deck (d+1)
  let J := DeckGrid.Direction q
  let g := (coordinate ord).symm tile
  have end_le (endp : N.Edge → N.Site) (shift : J → Equiv.Perm G)
      (he : ∀ e, S.vertex (endp e) = shift (S.channel e).2 (S.channel e).1) :
      (∑ e : s.Active, if reduceMove d (s.origin (endp e.val)) = tile then (N.width e : ℝ) else 0) ≤
        Fintype.card J * (W : ℝ) := by
    let f (e : N.Edge) := if reduceMove d (s.origin (endp e)) = tile then (N.width e : ℝ) else 0
    have loc (e : N.Edge) : reduceMove d (s.origin (endp e)) = tile ↔
        shift (S.channel e).2 (S.channel e).1 = g := by
      rw [show reduceMove d (s.origin (endp e)) = coordinate ord (S.vertex (endp e)) from
        horigin _,he,← (coordinate ord).eq_symm_apply]
    calc
      _ ≤ ∑ e : N.Edge, f e := sum_active_le s.active f (fun e => by dsimp [f]; split <;> positivity)
      _ ≤ ∑ e : N.Edge, if shift (S.channel e).2 (S.channel e).1 = g then (W : ℝ) else 0 := by
        apply sum_le_sum
        intro e _
        dsimp only [f]
        by_cases h : shift (S.channel e).2 (S.channel e).1 = g
        · rw [ite_eq_left ((loc e).mpr h),ite_eq_left h]
          exact_mod_cast hwidth e
        · rw [ite_eq_right (fun eq => h ((loc e).mp eq)),ite_eq_right h]
      _ = ∑ e : G × J, if shift e.2 e.1 = g then (W : ℝ) else 0 :=
        S.channel.sum_comp (fun e => if shift e.2 e.1 = g then (W : ℝ) else 0)
      _ = _ := by
        rw [Fintype.sum_prod_type_right]
        have leg (j : J) : (∑ z : G, if shift j z = g then (W : ℝ) else 0) = W := by
          calc
            _ = ∑ z : G, if z = g then (W : ℝ) else 0 :=
              Equiv.sum_comp (shift j) (fun z => if z = g then (W : ℝ) else 0)
            _ = _ := by
              rw [sum_eq_single g]
              · exact ite_eq_left rfl
              · intro z _ hz; exact ite_eq_right hz
              · intro hg; exact False.elim (hg (mem_univ _))
        simp [leg]
  have hl := end_le N.src (fun _ => Equiv.refl G) S.source
  have hr := end_le N.dst (fun j => Equiv.mulRight (DeckGrid.step q (d+1) j)) S.target
  apply (add_le_add hl hr).trans_eq
  dsimp [J]
  ring

/-- Incidence of the grid using the schedule's chosen integral lifts. -/
theorem incidence_le {W : ℕ} (hwidth : ∀ e, N.width e ≤ W) (tile : Cube D → Deck (d+1)) :
    (S.routes ord F table).incidence tile ≤ 2 * Fintype.card (DeckGrid.Direction q) * (W : ℝ) := by
  exact S.incidence_le_of_reduction ord table _ (S.origin_reduction ord) hwidth tile

omit [Field K] in
set_option maxHeartbeats 1000000 in
/-- Nonlocal cable bits and weighted site concentration of the physical grid.
The bound includes all padded and repeated channels, independently of the
private equality/box factors installed at the vertices. -/
theorem potential_le_of_reduction {L weight : ℝ} (s : SiteRoutes (Pack.mk N table) (Cube D) d L)
    (horigin : ∀ v, reduceMove d (s.origin v) = coordinate ord (S.vertex v)) (hwgt : 0 ≤ weight)
    {W : ℕ} (hwidth : ∀ e, N.width e ≤ W) :
    s.potential weight ≤
      (1+2*weight) * CoverScale.sites (Cube D) d * Fintype.card (DeckGrid.Direction q) * (W : ℝ) := by
  let V := CoverScale.sites (Cube D) d
  let J := Fintype.card (DeckGrid.Direction q)
  let A := 2 * (J : ℝ) * W
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hbits : s.nonlocalWidth ≤ (V : ℝ)*J*W := by
    have hcard : Fintype.card N.Edge = V * J := by
      rw [Fintype.card_congr S.channel,Fintype.card_prod,Fintype.card_congr (coordinate (d := d) ord)]
      exact congrArg (· * J) (card_eq_sites (Cube D) d _)
    calc
      _ ≤ ∑ _ : N.Edge, (W : ℝ) := by
        apply sum_le_sum
        intro e _
        split
        · exact_mod_cast hwidth e
        · positivity
      _ = _ := by simp [hcard,mul_assoc]
  have hinc : s.incidenceConcentration ≤ V * A := by
    have bound (tiles : Fintype (Cube D → Deck (d+1))) :
        @tileConcentration _ tiles s.incidence ≤ (V : ℝ)*A := by
      let _ := tiles
      have he : @binEnergy _ tiles s.incidence ≤ (V : ℝ)*A^2 := by
        calc
          _ ≤ ∑ _ : Cube D → Deck (d+1), A^2 := by
            apply sum_le_sum
            intro tile _
            have h0 : 0 ≤ s.incidence tile := by
              unfold SiteRoutes.incidence
              apply add_nonneg <;> apply sum_nonneg <;> intro e _ <;> split <;> positivity
            exact pow_le_pow_left₀ h0 (S.incidence_le_of_reduction ord table s horigin hwidth tile) 2
          _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,card_eq_sites (Cube D) d tiles]; rfl
      unfold tileConcentration
      rw [card_eq_sites (Cube D) d tiles]
      calc
        _ ≤ Real.sqrt V * Real.sqrt (V * A^2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _)
        _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hA,← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)]
    exact bound _
  have hw := mul_le_mul_of_nonneg_left hinc hwgt
  change s.nonlocalWidth + weight * s.incidenceConcentration ≤ _
  dsimp only [A] at hw
  change _ ≤ (1+2*weight) * V * J * W
  linarith only [hbits,hw]


/-- Potential of the public grid in the outer epoch factory. -/
theorem potential_le {W : ℕ} (hwidth : ∀ e, N.width e ≤ W) :
    (S.routes ord F table).potential F.weight ≤
      (1+2*F.weight) * CoverScale.sites (Cube D) d * Fintype.card (DeckGrid.Direction q) * (W : ℝ) := by
  exact S.potential_le_of_reduction ord table _ (S.origin_reduction ord) F.weight_pos.le hwidth

end GridShape
end Packing.PhysicalEpochs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSiteDecay
section
/-!
# Physical cable width at the last epoch

The potential of a site-routed pack counts its actual nonlocal bits together
with its weighted endpoint concentration. Applying the recurrence to each
dependent selected history gives the uniform exterior budget at the depth
chosen from the team size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs.Factory

open Shortening Shortening.Adaptive Cover Epoch Filter TeamScales Finset
open scoped Classical
attribute [local instance] Epoch.Round.portFintype

variable {D : ℕ} {K : Type*} [Field K] (F : Factory D K)
variable {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ}
variable (deep : F.floor + 1 + F.drop*T ≤ start)

include deep in
private theorem volume_le {t : ℕ} (ht : t ≤ T) :
    CoverScale.sites (Cube D) (F.depth start t) ≤ CoverScale.sites (Cube D) start := by
  have hmul := Nat.mul_le_mul_left F.drop ht
  have hs : 1 ≤ F.depth start t := by
    unfold depth
    omega
  let d := F.depth start t
  have hadd : d + F.drop*t = start := by dsimp [d,depth]; omega
  conv_rhs => rw [← hadd,CoverScale.sites_add _ hs]
  apply Nat.le_mul_of_pos_left
  exact pow_pos (zero_lt_one.trans (CoverScale.one_lt_factor _)) _

set_option maxHeartbeats 1200000 in
/-- Dividing by the number of original copies allows the same scalar
recurrence to dominate every physical branch, including the incidence
contribution to its potential. The copy count at the bottom is independent
of the representation of the bottom external slots. -/
theorem normalized_bound {b : ℕ} (hb : 0 < b) (bottom : F.State bits start 0)
    (I : ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hbase : bottom.route.potential F.weight / b ≤ I 0)
    (hvol : F.E * CoverScale.sites (Cube D) start ≤ A)
    (hstep : ∀ t < T, I t / 2 + A ≤ I (t+1)) (t : ℕ)
    (q : (F.histories deep bottom t).Index) :
    ((F.histories deep bottom t).term q).route.potential F.weight / ((b : ℝ) * F.fan^t) ≤ I t := by
  let count (t : ℕ) : ℝ := b * (F.fan : ℝ)^t
  have hk : 0 < F.k := by have := F.k_two; omega
  have hfan : 0 < F.fan := pow_pos hk _
  have hc t : 1 ≤ count t :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hb)
      (one_le_pow₀ (by exact_mod_cast hfan))
  apply (div_le_iff₀ (zero_lt_one.trans_le (hc t))).mpr
  refine history_induction bottom (F.epoch deep) (fun n p => p.route.potential F.weight ≤ I n * count n) ?_ ?_ t q
  · simpa [count] using (div_le_iff₀ (show 0 < (b : ℝ) by exact_mod_cast hb)).mp hbase
  intro n child hchild
  by_cases ht : n < T
  · let H := F.output deep ht child
    let Z : ProfileSum (F.State bits start (n+1)) :=
      ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
    rw [show F.epoch deep n child = Z from dite_eq_left ht]
    intro j
    change (reindexRoutes _ (H.routes j)).potential F.weight ≤ _
    rw [reindexRoutes_potential]
    have he := H.bound j
    have hmax : maximumLeaf hk id
        (fun i => (reindexRoutes (F.levels deep ht).2.2.symm (child i).route).potential F.weight) ≤ I n * count n := by
      apply sup'_le
      intro i _
      exact (reindexRoutes_potential _ _ _).le.trans (hchild i)
    have hv (tiles : Fintype (Cube D → Deck (F.depth start (n+1)-1+1+F.drop+1))) :
        F.E * (@Fintype.card _ tiles : ℝ) ≤ A := by
      rw [card_eq_sites (Cube D) _ tiles]
      rw [(F.levels deep ht).2.2]
      apply le_trans _ hvol
      apply mul_le_mul_of_nonneg_left _ F.E_pos.le
      exact_mod_cast F.volume_le deep ht.le
    have hden : (F.k : ℝ)^F.stages = (F.fan : ℝ) := (Nat.cast_pow F.k F.stages).symm
    have hcst := le_mul_of_one_le_right hA (hc n)
    have hn := mul_le_mul_of_nonneg_right (hstep n ht) (zero_lt_one.trans_le (hc n)).le
    have hy : (H.routes j).potential F.weight / (F.fan : ℝ) ≤ I (n+1)*count n := by
      rw [← hden]
      apply he.trans
      apply (add_le_add (div_le_div_of_nonneg_right hmax (by norm_num : (0:ℝ) ≤ 2)) (hv _)).trans
      apply (add_le_add_right hcst _).trans
      convert hn using 1; ring
    calc
      _ ≤ (I (n+1)*count n) * (F.fan : ℝ) :=
        (div_le_iff₀ (by exact_mod_cast hfan)).mp hy
      _ = _ := by dsimp [count]; rw [pow_succ]; ring
  · let Z : ProfileSum (F.State bits start (n+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show F.epoch deep n child = Z from dite_eq_right ht]
    exact fun q => Empty.elim q

private noncomputable def envelope (x A : ℝ) : ℕ → ℝ
  | 0 => x
  | t+1 => envelope x A t / 2 + A

/-- Little-o of the rounded exterior budget, simultaneously for all physical
histories and all positive batch sizes up to the prescribed stretched
exponential. The initial cost is measured on the very bottom bundle fed to
the first epoch. -/
theorem eventually_nonlocal_width {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1/2) (u : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ (C ε : ℝ), 0 ≤ C → 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
    ∀ {P : Type} [Fintype P] {bits : P → ℕ} {b start : ℕ} (_hb : 0 < b)
      (deep : F.floor + 1 + F.drop * epochs τ n ≤ start)
      (_hv : (CoverScale.sites (Cube D) start : ℝ) ≤ r * (n : ℝ) ^ (9/10 : ℝ))
      (bottom : F.State bits start 0),
      bottom.route.potential F.weight / b ≤ C * volume τ r n * (logWidth r n : ℝ)^u →
      ∀ q : (F.histories deep bottom (epochs τ n)).Index,
        ((F.histories deep bottom (epochs τ n)).term q).route.nonlocalWidth /
          ((b : ℝ) * F.fan ^ epochs τ n) ≤ ε * exterior (τ/5) r n := by
  obtain ⟨ω,hω,h⟩ := eventually_charged_width hτ hτ' u
  refine ⟨ω,hω,?_⟩
  intro C ε hC hε
  filter_upwards [h C F.E ε hC F.E_pos.le hε] with n hn
  intro r hr hr' P _ bits b start hb deep hv bottom hbot q
  let a := F.E * r * (n : ℝ)^(9/10 : ℝ)
  let f := envelope (bottom.route.potential F.weight / b) a
  have hv' : F.E * CoverScale.sites (Cube D) start ≤ a := by
    simpa only [a,mul_assoc] using mul_le_mul_of_nonneg_left hv F.E_pos.le
  have hh := F.normalized_bound deep hb bottom f (show 0 ≤ a by dsimp [a]; exact mul_nonneg (mul_nonneg F.E_pos.le (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (le_refl _) hv' (fun _ _ => le_refl _) _ q
  have hcost := hn r hr hr' f hbot (fun _ _ => le_refl _)
  apply le_trans _ (hh.trans hcost)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact le_add_of_nonneg_right (mul_nonneg F.weight_pos.le
    ((F.histories deep bottom (epochs τ n)).term q).route.nonneg_width_concentration.2)

end Packing.PhysicalEpochs.Factory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewFactoryRetention
section
/-! # Iterating the site map of an actual packing factory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Adaptive Packing Packing.PhysicalEpochs

variable {D : ℕ} {P K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (F : Factory D K) {start T : ℕ} (deep : F.floor+1+F.drop*T ≤ start)

/-- Each actual local epoch retains the child boxes at the vertices of its
own chosen profile. Both a direct and an input-sorted crossing can supply
this address map. -/
abbrev FactoryStepHosts := ∀ (n : ℕ) (_ : n < T) (c : Fin F.fan → F.State bits start n)
    (q : (F.epoch deep n c).Index), Retains (parallelPacks fun i => (c i).pack).layout
      ((F.epoch deep n c).term q).pack.layout

variable (step : FactoryStepHosts (bits := bits) F deep) (bottom : F.State bits start 0)

/-- Compose the true per-epoch site maps on the nested history, prefixing
each branch by its own child number. -/
noncomputable def factoryNestedHosts :
    (n : ℕ) → (hn : n ≤ T) → (q : (F.histories deep bottom n).Index) →
    Retains (parallelLeaves (fun _ : Unit => bottom.pack) n (leavesEquiv F.fan Unit n fun _ => ())).layout
      ((F.histories deep bottom n).term q).pack.layout
  | 0, _, _ => Retains.id _
  | n+1, hn, q => by
    let H := F.histories deep bottom n
    let c := fun i : Fin F.fan => H.term (q.1 i)
    exact (Retains.parallel fun i => factoryNestedHosts n (Nat.le_of_succ_le hn) (q.1 i)).trans
      (step n (Nat.lt_of_succ_le hn) c q.2)

/-- Original vertex addresses for the true flattened outputs of the whole
factory, with the leaf number in the outer row-major order. -/
noncomputable def factoryOuterHosts (q : (F.histories deep bottom T).Index) :
    Retains (parallelPacks (fun _ : Fin (F.fan^T) => bottom.pack)).layout
      (flattenPack T ((F.histories deep bottom T).term q).pack).layout :=
  (flatOriginal (fun _ : Unit => bottom.pack) T (fun _ => ())).trans
    (factoryNestedHosts F deep step bottom T le_rfl q).flat

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSiteExecution
section
/-! # Actual site-to-site epochs acting on conditioned parameter polynomials -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing Catalog
open scoped Classical BigOperators BorderVNP.Epoch.Cube

private def sameStorage {D : ℕ} {P : Type*} {bits : P → ℕ} {N M : Network D P bits}
    (eqn : N = M) : Storage N M := eqn ▸ Storage.id N

variable {D m rounds k : ℕ} [NeZero D] {E Team Param Gadget P : Type} [Field E]
    [Fintype Team] [Fintype Param] [Fintype P] {exp : ℕ} {bits : P → ℕ} {e : PaidIdentity E D m}
    {h H ν : ℝ} {path : StagePath rounds e (Cube D) h H ν} {C : Fin rounds → ℕ}
    {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
    {low : ℕ} {L weight error A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
    {input : Fin (k^rounds) → Pack D P bits E} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
    (run : SiteExecution (low := low) machine hh input route weight error A Cout cap)

namespace SiteReplay

/-- The leaf tags travel from the actual input pack, through its precise
subdivision, onto the prepared state selected by this site execution. -/
noncomputable def installed (i : Fin (k^rounds)) (t : Tracked Team Param Gadget exp (input i).layout) :
    Tracked Team Param Gadget exp (run.flat i).val.pack.layout := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let stored := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact stored.tracked ((original.tracked t).subdivide (data.routes.routes h))

/-- The genuine equality factors add one assignment per carried wire word. -/
theorem installed_tensor {R : Type*} [CommSemiring R] (i : Fin (k^rounds)) (t : Tracked Team Param Gadget exp (input i).layout)
    (values : Gadget → R) (x : Ports bits) :
    ((installed run i t).valued values).tensor x = (t.valued values).tensor x := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let stored := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact (stored.tracked_tensor _ values x).trans
    (((original.tracked t).subdivide_tensor (data.routes.routes h) values x).trans
      (original.tracked_tensor t values x))

/-- Direct storage in the site machine leaves all wire labels intact. -/
noncomputable def storage (machine : SiteMachine path C last high hk P bits) : ProgramStorage machine.F :=
  ProgramStorage.ofLayoutEq machine.F fun i c q =>
    congrArg (fun p => p.pack.layout) (machine.stored i c q).symm

variable (pos : e.Entry → Gadget) (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)

/-- The actual flat output and its unary readback at the profile chosen by
the geometric execution's own enumeration. -/
noncomputable def term (j : Fin run.expansion.terms) :
    Tracked (Fin (k^rounds) × Team) Param Gadget exp (run.expansion.pack j).layout :=
  Replay.terminal machine.F (storage machine) pos run.flat
    (fun i => installed run i (t i)) (run.enum j)

/-- Every attained site epoch, including its equality subdivisions and
final rounding, acts on arbitrary conditioned source entries and preserves
their polynomial sum on the exact same physical networks as (6.1). -/
theorem sum_terms (values : Gadget → E) (lookup : ∀ i, values (pos i) = e.entry i)
    (x : Ports (fun p : Fin (k^rounds) × P => bits p.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((term run pos t j).valued values).tensor x := by
  let leaf := fun i => installed run i (t i)
  refine Eq.trans (Finset.prod_congr rfl fun i _ => (installed_tensor run i (t i) values (fun p => x (i,p))).symm) ?_
  refine (Replay.terminal_sum machine.F (storage machine) pos values lookup run.flat leaf x).trans ?_
  exact (run.enum.sum_comp (fun q => ((Replay.terminal machine.F (storage machine) pos run.flat leaf q).valued values).tensor x)).symm

end SiteReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewEpoch
section
/-! # Actual site-to-site execution retains every external attachment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing Catalog CellEntries
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ} {P : Type} {bits : P → ℕ}

/-- Identify two recorded presentations of the same physical layout. -/
def Retains.ofEq {N M : Network D P bits} (h : N = M) : Retains N M :=
  h ▸ Retains.id N

variable {m rounds k : ℕ} [NeZero D] {E : Type} [Field E] [Fintype P] {e : PaidIdentity E D m}
    {h H ν : ℝ} {path : StagePath rounds e (Cube D) h H ν} {C : Fin rounds → ℕ}
    {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
    {low : ℕ} {L weight error A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
    {input : Fin (k^rounds) → Pack D P bits E} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
    (run : SiteExecution (low := low) machine hh input route weight error A Cout cap)

/-- At installation each original host remains as the old endpoint of
the actual geodesic subdivision used by this site execution. -/
noncomputable def installedHosts (i : Fin (k^rounds)) :
    Retains (input i).layout (run.flat i).val.pack.layout := by
  let data := run.initialSites i
  let original := Retains.ofEq (congrArg Pack.layout (run.originalPack i).symm)
  let stored := Retains.ofEq (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact original.trans ((Retains.subdivide data.pack.layout (data.routes.routes h)).trans stored)

/-- Every output of the actual site epoch retains the original input
attachment at the row-major leaf number of the site machine. -/
noncomputable def epochHosts (j : Fin run.expansion.terms) :
    Retains (parallelPacks input).layout (run.expansion.pack j).layout :=
  (Retains.parallel (installedHosts run)).trans
    (terminalHosts machine.F (SiteReplay.storage machine) run.flat (run.enum j))

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewCellBudget
section
/-! # Records charged at the true final cells after exterior sewing

Different teams in one bottom bundle retain the same physical site. The
bounds below sum by the original team and block, allowing all their
images to coincide in the final cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Finset
open scoped BigOperators Classical

variable {D R r w link g V : ℕ} {P : Type} {N : Network D P (fun _ => 1)}
    {physical : PublicPort R r w link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (small : g ≤ link) (room : r*(2*w+R*link) ≤ V*g)

private def originKey (c : Bool × Cables R r w link g) : FreeBlock R V :=
  let a := fieldBlock w (2*w+R*link) link g c.2 c.1
  (a.1,⟨a.2,fieldBlock_lt _ _ _ _ V hg (by omega) room c.2 c.1⟩)

private theorem originKey_iff (c : Bool × Cables R r w link g) (a : FreeBlock R V) :
    originKey hg room c = a ↔ fieldBlock w (2*w+R*link) link g c.2 c.1 = (a.1,a.2.val) := by
  constructor
  · rintro rfl
    rfl
  · intro he
    have ht : (fieldBlock w (2*w+R*link) link g c.2 c.1).1 = a.1 := congrArg Prod.fst he
    have hs : (fieldBlock w (2*w+R*link) link g c.2 c.1).2 = a.2.val := congrArg Prod.snd he
    exact Prod.ext ht (Fin.ext hs)

include small in
private theorem perBlock (a : FreeBlock R V) (expanded : Bool) :
    (∑ c : {x : Bool × Cables R r w link g // originKey hg room x = a},
      recordCost expanded (cableWidth c.val.2)) ≤ 4 + if expanded then g else 0 := by
  let pred := fun c : Bool × Cables R r w link g =>
    fieldBlock w (2*w+R*link) link g c.2 c.1 = (a.1,a.2.val)
  let eqv := Equiv.subtypeEquivRight (fun c => originKey_iff hg room c a)
  have reorder :
      (∑ c : {x : Bool × Cables R r w link g // originKey hg room x = a},
        recordCost expanded (cableWidth c.val.2)) =
      ∑ c : {x // pred x}, recordCost expanded (cableWidth c.val.2) :=
    Fintype.sum_equiv eqv _ _ (fun _ => rfl)
  have hc : Fintype.card {x // pred x} ≤ 4 := by
    simpa only [Fintype.card_subtype] using
      physical_ends_per_block (r := r) w (2*w+R*link) link g (by omega) hg small a.1 a.2.val
  have hw := physical_width_per_block (r := r) w (2*w+R*link) link g (by omega) hg a.1 a.2.val
  rw [reorder]
  cases expanded
  · change (∑ _ : {x // pred x}, (1 : ℕ)) ≤ 4+0
    simpa using hc
  · change (∑ c : {x // pred x}, (1+cableWidth c.val.2)) ≤ 4+g
    rw [sum_add_distrib,sum_const,card_univ,nsmul_one,Nat.cast_id]
    exact Nat.add_le_add hc hw

include hg small room in
/-- At an arbitrary set of final host vertices, charge the exterior
incidences to the original team and block of each end. -/
theorem BlockHosts.endRecords_cell (expanded : Bool) (test : N.Site → Prop) :
    h.bundle.endRecords expanded test ≤
      testedWidth (fun _ : FreeBlock R V => 4 + if expanded then g else 0)
        (fun a => test (h.groupOwner a)) := by
  let A := Bool × Cables R r w link g
  let key := originKey (R := R) (r := r) (w := w) (link := link) hg room
  let val := fun c : A => if test (h.bundle.endpoint c.2 c.1) then recordCost expanded (cableWidth c.2) else 0
  have atKey (c : A) : h.bundle.endpoint c.2 c.1 = h.groupOwner (key c) := rfl
  change (∑ c : A, val c) ≤ ∑ a : FreeBlock R V, if test (h.groupOwner a) then _ else 0
  rw [← Fintype.sum_fiberwise key val]
  apply Finset.sum_le_sum
  intro a _
  have same (x : {x : A // key x = a}) : h.bundle.endpoint x.val.2 x.val.1 = h.groupOwner a :=
    (atKey x.val).trans (congrArg h.groupOwner x.property)
  by_cases ha : test (h.groupOwner a)
  · simp only [val,same,ite_eq_left ha]
    exact perBlock hg small room a expanded
  · simp only [val,same,ite_eq_right ha,sum_const_zero,le_refl]

include hg small room in
/-- The true compact network costs the unchanged boxes and internal cables,
plus at most five public records and two blocks of bits for each retained
team and original site in the cell. -/
theorem BlockHosts.grouped_cell (expanded : Bool) (prior payload : N.Site → ℕ) (test : N.Site → Prop) :
    localRecords (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R V) (fun _ => g))
        expanded prior payload test ≤
      boxCableRecords N expanded prior payload test +
        testedWidth (fun _ : FreeBlock R V => 5 + if expanded then 2*g else 0)
          (fun a => test (h.groupOwner a)) := by
  have before := h.bundle.localRecords_layout expanded prior payload test
  let free := testedWidth (fun _ : FreePort R r w => recordCost expanded 1)
    (fun f => test (N.attach (h.bundle.ports (.inl f))))
  change boxCableRecords h.bundle.layout expanded prior payload test + free =
    boxCableRecords N expanded prior payload test + free + h.bundle.endRecords expanded test at before
  have boxes : boxCableRecords h.bundle.layout expanded prior payload test =
      boxCableRecords N expanded prior payload test + h.bundle.endRecords expanded test := by omega
  change boxCableRecords h.bundle.layout expanded prior payload test +
    testedWidth (fun _ : FreeBlock R V => recordCost expanded g) (fun a => test (h.groupOwner a)) ≤ _
  rw [boxes, Nat.add_assoc]
  apply Nat.add_le_add_left
  refine (Nat.add_le_add_right (h.endRecords_cell hg small room expanded test) _).trans ?_
  unfold testedWidth
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : test (h.groupOwner a) <;> cases expanded <;> simp [ha,recordCost]
  omega

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end
