-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0256
import OAI.Fused.B0259
import OAI.Fused.B0242
import OAI.Fused.B0244

-- SOURCE OAI.Computability.BorderVNP.ShortenCatalogProgram
section
/-!
# From finitely prepared stage templates to the concrete physical program

The stage's relative sites, length cutoff, word length, quotient depth
threshold and concentration constants are fixed before its fan-in or input
packs. Its operation acts on the actual child networks. The canonical
histogram outputs are stored directly, including their tracked midpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Crossing Epoch CombiningStep PlacedStep
open scoped Classical

variable {D m k d : ℕ} {I P : Type} [Fintype I] {K : Type*} {bits : P → ℕ}

/-- The three geometric properties needed as inputs to the prepared
motion, signed-bin matching and concentration selection. -/
structure Catalog.PlacedAt (S : Finset (HyperbolicHost I)) (h : ℝ)
    (p : PlacedPack D P bits K I d) : Prop where
  /-- Every retained or inserted vertex is in a listed relative site class. -/
  sites : ∀ v, Catalog.relative d (p.site v) ∈ S
  /-- All charged cables satisfy the same fixed short scale. -/
  short : ∀ c, p.charged c = true → dist (p.site (p.pack.layout.src c)) (p.site (p.pack.layout.dst c)) ≤ 2*h
  /-- The tracked center of every active cable lies within half its endpoint distance of its source. -/
  midpoint : ∀ c, p.active c = true → dist (p.midpoint c) (p.site (p.pack.layout.src c)) ≤
    dist (p.site (p.pack.layout.src c)) (p.site (p.pack.layout.dst c)) / 2

variable [NeZero D] [Field K] {B : Type} [Fintype B] {child : Fin k → PlacedPack D P bits K I d} {out : ℕ}

/-- The successor catalog and unchanged short cap establish the full
preparation predicate on each actual output. Its tracked midpoint is
the quotient midpoint of these very endpoints. -/
theorem Catalog.PlacedAt.result (e : PaidIdentity K D m) (s : PlacedStep m B out child) (q : s.Index e)
    (next : Finset (HyperbolicHost I)) (h : ℝ)
    (hs : ∀ v, Catalog.relative out ((s.result e q).site v) ∈ next)
    (hl : ∀ c, (s.result e q).charged c = true →
      dist ((s.result e q).site ((s.result e q).pack.layout.src c))
        ((s.result e q).site ((s.result e q).pack.layout.dst c)) ≤ 2*h) :
    Catalog.PlacedAt next h (s.result e q) := by
  refine ⟨hs,hl,?_⟩
  intro c _
  let p := s.result e q
  exact (surfaceMidpoint_dist (p.site (p.pack.layout.src c)) (p.site (p.pack.layout.dst c))).1.le

namespace Adaptive

/-- A single uniform geometric preparation at a given finite catalog. Its
exact pack operation, both measured inputs and the next preparation are
available at every sufficiently deep quotient and every positive fan-in. -/
structure StageTemplate (e : PaidIdentity K D m) (I : Type) [Fintype I] (hCap hSaving ν : ℝ)
    (S : Finset (HyperbolicHost I)) where
  /-- Fixed relative addresses in one tile. -/
  Bin : Type
  /-- Enumeration of these addresses. -/
  [finite : Fintype Bin]
  /-- Relative-site catalog prepared for all possible joint output histograms. -/
  nextSites : Finset (HyperbolicHost I)
  /-- Chosen Hecke word length. -/
  word : ℕ
  /-- Lowest admissible output depth. -/
  floor : ℕ
  /-- Multiplier from minimum positive segment length. -/
  meanFactor : ℝ
  /-- Multiplier for the chosen independent whole-pack motions. -/
  motionFactor : ℝ
  /-- Both multipliers can be used in the stage calibration. -/
  nonneg : 0 ≤ meanFactor ∧ 0 ≤ motionFactor
  /-- Realize a geometric operation on these exact children, together with
  its measured motion data and closure on every attained histogram. -/
  run : ∀ (d : ℕ), floor ≤ d → ∀ {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K I (d+2*word)),
    (∀ i, Catalog.PlacedAt S hCap (child i)) →
    ∃ s : PlacedStep m Bin d child, Nonempty (Measurements s hk hSaving ν meanFactor motionFactor) ∧
      ∀ q : s.Index e, Catalog.PlacedAt nextSites hCap (s.result e q)

attribute [instance] StageTemplate.finite

variable {hCap hSaving ν : ℝ} {e : PaidIdentity K D m} {S : Finset (HyperbolicHost I)}

/-- Use a stage on the actual scheduled input level by transporting along
the exact integer depth equation. -/
theorem StageTemplate.atLevel (t : StageTemplate e I hCap hSaving ν S) {old next : ℕ}
    (hlevel : old = next+2*t.word) (hfloor : t.floor ≤ next) (hk : 0 < k)
    (child : Fin k → PlacedPack D P bits K I old) (hchild : ∀ i, Catalog.PlacedAt S hCap (child i)) :
    ∃ s : PlacedStep m t.Bin next child, Nonempty (Measurements s hk hSaving ν t.meanFactor t.motionFactor) ∧
      ∀ q : s.Index e, Catalog.PlacedAt t.nextSites hCap (s.result e q) := by
  subst old
  exact t.run next hfloor hk child hchild

/-- The finite chain of chosen stage preparations. -/
abbrev StagePath (b : ℕ) (e : PaidIdentity K D m) (I : Type) [Fintype I] (hCap hSaving ν : ℝ) :=
  PreparedPath b (StageTemplate e I hCap hSaving ν) (fun _ t => t.nextSites)

variable {b : ℕ} (path : StagePath b e I hCap hSaving ν)

/-- Install one measured program directly on the stage states selected by
the prepared path. Every successor is the original physical result of
its chosen step. All thresholds hold simultaneously for this schedule. -/
theorem StagePath.exists_program (terminal last : ℕ) (hk : 0 < k)
    (hf : ∀ i : Fin b, (path.pattern i).floor ≤ Levels.level (fun j => (path.pattern j).word) terminal last (i.val+1)) :
    let levels := Levels.level (fun i => (path.pattern i).word) terminal last
    let good := fun n (p : PlacedPack D (Port k P n) (width bits k n) K I (levels n)) =>
      Catalog.PlacedAt (path.catalog n) hCap p
    ∃ F : Program (B := fun i => (path.pattern i).Bin) e (fun n (p : Program.Prepared good n) => p.val),
      (∀ i c, Nonempty (Measurements (F.step i c) hk hSaving ν (path.pattern i).meanFactor
        (path.pattern i).motionFactor)) ∧
      ∀ i c q, (F.advance i c q).val = (F.step i c).result e q := by
  intro levels good
  have H (i : Fin b) (c : Fin k → Program.Prepared good i.val) :=
    (path.pattern i).atLevel (Levels.step_depth (fun j => (path.pattern j).word) terminal last i)
      (hf i) hk (fun j => (c j).val) (fun j => (c j).property)
  choose step measure closed using H
  have ok (i : Fin b) (c : Fin k → Program.Prepared good i.val) (q : (step i c).Index e) :
      good (i.val+1) ((step i c).result e q) := by
    change Catalog.PlacedAt (path.catalog (i.val+1)) hCap _
    rw [path.next i]
    exact closed i c q
  exact ⟨Program.ofClosed e good step ok,measure,fun _ _ _ => rfl⟩

end Adaptive
end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCatalogEpoch
section
/-!
# One physical shortening epoch over a finite path of prepared catalogs

Once each finite relative catalog has a geometric stage preparation, no
step witness or physical program has to be supplied by the input packs.
The path, cumulative depth drop and stage coefficients are fixed before
the fan-in. The output bounds and exact public histories belong to a
single program installed on the actual leaves at the given deep level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Epoch Filter Topology PlacedStep
open scoped Classical

variable {I P : Type} [Fintype I] {D m k b : ℕ} [NeZero D] {K : Type*} [Field K]
    {bits : P → ℕ} {e : PaidIdentity K D m} {hCap hSaving ν : ℝ}

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν)

/-- The actual cover depths of the entire prepared path starting at the
specified high level, including a last word reserved for the site motion. -/
def depths (last high : ℕ) : ℕ → ℕ :=
  let word := fun i => (path.pattern i).word
  Levels.level word (high - Levels.totalDrop word last) last

/-- A single high-level threshold checks every intermediate depth floor and
the chosen floor for the final site motion. -/
def threshold (last lastFloor : ℕ) : ℕ := Levels.totalDrop (fun i => (path.pattern i).word) last +
  (lastFloor + ∑ i, (path.pattern i).floor)

/-- Actual admissible public states on the chosen path of quotient levels. -/
abbrev State (P : Type) (bits : P → ℕ) (k last high j : ℕ) :=
  {p : PlacedPack D (Port k P j) (width bits k j) K I (path.depths last high j) //
    Catalog.PlacedAt (path.catalog j) hCap p}

/-- Every such deep input level admits one actual, measured, directly stored
program with all tile counts bounded by the original product tile count. -/
theorem program_at_start (last lastFloor high : ℕ) (hhigh : path.threshold last lastFloor ≤ high)
    (hk : 0 < k) :
    path.depths last high 0 = high ∧
    lastFloor ≤ high - Levels.totalDrop (fun i => (path.pattern i).word) last ∧
    (∀ j, Fintype.card (I → Deck (path.depths last high j+1)) ≤ Fintype.card (I → Deck (high+1))) ∧
    ∃ F : Program (B := fun i => (path.pattern i).Bin) e (fun n (p : path.State P bits k last high n) => p.val),
      (∀ i c, Nonempty (Measurements (F.step i c) hk hSaving ν (path.pattern i).meanFactor
        (path.pattern i).motionFactor)) ∧
      ∀ i c q, (F.advance i c q).val = (F.step i c).result e q := by
  let word := fun i => (path.pattern i).word
  let terminal := high - Levels.totalDrop word last
  obtain ⟨hstart,hlast,hfloor⟩ := Levels.of_start word last lastFloor (fun i => (path.pattern i).floor) hhigh
  refine ⟨hstart,hlast,fun j => ?_,path.exists_program terminal last hk hfloor⟩
  exact (Levels.tiles_le_start word I terminal last j).trans_eq (congrArg (fun n =>
    Fintype.card (I → Deck (n+1))) hstart)

end StagePath

/-- The quantitative epoch on arbitrary actual placed input leaves. Each
stage's input measurements and output catalog closure follow from a single
preparation selected for that relative catalog, before the integer fan-in
and absolute cover levels. No numerical step estimates are inputs. -/
theorem exists_catalog_epoch (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ hSaving : ℝ, 0 < hSaving ∧
    ∀ L A : ℝ, 0 ≤ L → 0 ≤ A → ∃ b : ℕ, 0 < b ∧
    ∀ (hCap : ℝ) (initial : Finset (HyperbolicHost I)),
    (∀ S, Nonempty (StageTemplate e I hCap hSaving ν S)) →
    ∃ path : StagePath b e I hCap hSaving ν, path.catalog 0 = initial ∧
    ∀ Cin Cout : ℝ, 0 ≤ Cin → 0 ≤ Cout →
    ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧ ∀ᶠ k : ℕ in atTop, ∃ _hk : 0 < k,
    ∀ {P : Type} {bits : P → ℕ} (last lastFloor high : ℕ), path.threshold last lastFloor ≤ high →
      ∃ F : Program (B := fun i => (path.pattern i).Bin) e (fun n (p : path.State P bits k last high n) => p.val),
        (∀ i c q, (F.advance i c q).val = (F.step i c).result e q) ∧
        ∀ (M : ℝ), 0 ≤ M → ∀ a : Leaves k (path.State P bits k last high 0) b,
          allLeaves (fun p => p.val.length ≤ M * L ∧ p.val.concentration ≤ M * (Cin/weight)) b a →
          ∀ q : (F.system.histories b le_rfl a).Index,
          let out := ((F.system.layer b).state ((F.system.histories b le_rfl a).term q)).val
          (A*out.length + weight*Cout*out.concentration) / (k : ℝ)^b ≤
            M/2 + E * Fintype.card (I → Deck (high+1)) := by
  obtain ⟨ν,hν,hSaving,hh,epoch⟩ := exists_physical_epoch (I := I) e hm
  refine ⟨ν,hν,hSaving,hh,?_⟩
  intro L A hL hA
  obtain ⟨b,hb,calibrate⟩ := epoch L A hL hA
  refine ⟨b,hb,?_⟩
  intro hCap initial prepare
  obtain ⟨path,hpath⟩ := exists_prepared_path (StageTemplate e I hCap hSaving ν)
    (fun _ t => t.nextSites) prepare b initial
  refine ⟨path,hpath,?_⟩
  intro Cin Cout hin hout
  obtain ⟨weight,hw,E,hE,event⟩ := calibrate (fun i => (path.pattern i).Bin)
    (fun i => (path.pattern i).meanFactor) (fun i => (path.pattern i).motionFactor) Cin Cout
    (fun i => (path.pattern i).nonneg.1) (fun i => (path.pattern i).nonneg.2) hin hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [event] with k h
  obtain ⟨hk,h⟩ := h
  refine ⟨hk,?_⟩
  intro P bits last lastFloor high hhigh
  obtain ⟨_,_,vol,F,measured,stored⟩ := StagePath.program_at_start (P := P) (bits := bits) path last lastFloor high hhigh hk
  refine ⟨F,stored,?_⟩
  intro M hM a ha q
  exact h (StagePath.depths path last high) (fun n (p : StagePath.State path P bits k last high n) => p.val)
    F M _ hM (Nat.cast_nonneg _) (fun i => by exact_mod_cast vol (i.val+1)) measured a ha q

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundInputGeometry
section
/-!
# Finite relative catalogs of the exact starting subdivision

The relative site alphabet contains the origin and the catalog hop ends.
An oriented catalog segment and one common integral translation recover
both physical cable endpoints and their selected midpoint. At every
sufficiently deep level the cable has its exact positive catalog length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Shortening.Catalog BorderVNP.Crossing BorderVNP.Epoch Finset
open scoped Classical

variable {I P : Type} [Fintype I] {D d : ℕ} {bits : P → ℕ} {R : Type*} [CommSemiring R]
  {L h : ℝ} {p : Pack D P bits R}

/-- Oriented segment type of one fixed catalog hop. -/
noncomputable def hopType (hh : 0 < h) (t : Hop I L h) : SegmentType I where
  center := (framedHop hh t).center
  direction := (framedHop hh t).direction
  unit := (framedHop hh t).unit
  radius := hopLength h t.1 / 2
  positive := half_pos (hopLength_bounds hh t.1).1

/-- The finite normalized site catalog, including all inserted equality sites. -/
noncomputable def startingSites (I : Type) [Fintype I] (L h : ℝ) : Finset (HyperbolicHost I) :=
  insert (normalize (productOrigin I)) (univ.image (fun t : Hop I L h => normalize (hopPosition t 1)))

/-- Site locations of the real starting network are in the fixed relative site alphabet. -/
theorem initial_site_catalog (s : SiteRoutes p I d L) (hh : 0 < h) (v : (s.initialPlacedPack hh).pack.layout.Site) :
    relative d ((s.initialPlacedPack hh).site v) ∈ startingSites I L h := by
  classical
  rcases v with v | ⟨e,j⟩
  · change relative d (productProjection _ (translatePoint _ (productOrigin I))) ∈ _
    rw [relative_projection,normalize_translate]
    exact mem_insert_self _ _
  · by_cases he : s.active e
    · change relative d (s.physical h (.inr ⟨e,j⟩)) ∈ _
      rw [s.physical_equality he,relative_projection,normalize_translate]
      exact mem_insert_of_mem (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    · have hj := j.isLt
      simp [routes,he] at hj

/-- One cutoff works for all depths, all inputs and all active subdivided cables. Each
entry identifies its two true endpoints and its true selected midpoint by a single
common tile translation, and realizes the exact catalog length. -/
theorem initial_framed_catalog (I : Type) [Fintype I] {L h : ℝ} (hh : 0 < h) :
    ∃ l, ∀ d, l ≤ d+1 → ∀ {D : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
      {p : Pack D P bits R} (s : SiteRoutes p I d L),
      let initial := s.initialPlacedPack hh
      ∀ e : initial.pack.layout.Edge, initial.charged e = true →
      ∃ (t : Hop I L h) (a : I → gamma 1),
        productProjection (d+1) (translatePoint a (hopType hh t).ends.1) = initial.site (initial.pack.layout.src e) ∧
        productProjection (d+1) (translatePoint a (hopType hh t).ends.2) = initial.site (initial.pack.layout.dst e) ∧
        productProjection (d+1) (translatePoint a (hopType hh t).center) = initial.midpoint e ∧
        dist (initial.site (initial.pack.layout.src e)) (initial.site (initial.pack.layout.dst e)) =
          2*(hopType hh t).radius ∧ 2*(hopType hh t).radius ≤ h := by
  obtain ⟨l,hl⟩ := eventually_hop_length (I := I) (L := L) hh
  refine ⟨l,?_⟩
  intro d hd D P bits R _ p s initial e he
  rcases e with ⟨c,j⟩
  change s.active c = true at he
  let t : Hop I L h := (s.step c he,⟨j.val,s.hop_index he j⟩)
  let a := s.origin (p.layout.src c)
  have ha := s.physical_source he j
  have hb := s.physical_target he j
  have hleft : (hopType hh t).ends.1 = hopPosition t 0 := (framedHop hh t).first
  have hright : (hopType hh t).ends.2 = hopPosition t 1 := (framedHop hh t).last
  refine ⟨t,a,?_,?_,?_,?_,?_⟩
  · rw [hleft]; exact ha.symm
  · rw [hright]; exact hb.symm
  · change _ = if he' : s.active c then _ else _
    simp only [he,reduceDIte]
    rfl
  · change dist (s.physical h ((p.layout.subdivide (s.routes h)).src ⟨c,j⟩))
      (s.physical h ((p.layout.subdivide (s.routes h)).dst ⟨c,j⟩)) = 2*(hopType hh t).radius
    rw [ha,hb]
    exact (hl (d+1) hd a t).trans (by change _ = 2*(hopLength h t.1/2); ring)
  · change 2*(hopLength h t.1/2) ≤ h
    linarith [(hopLength_bounds hh t.1).2]

private theorem center_to_first (t : SegmentType I) : dist t.center t.ends.1 = t.radius := by
  have zero : productLine t.direction 0 = productChart 0 := by
    ext1 i
    change tangentLine (unitDirection (t.direction i)) (0 * ‖t.direction i‖) = tangentChart 0
    simp [tangentLine]
  have hc := (congrArg (shiftTo t.center) zero).trans (shiftTo_chart_zero _)
  calc
    _ = dist (shiftTo t.center (productLine t.direction 0))
        (shiftTo t.center (productLine t.direction (-t.radius))) := congrArg (fun x => dist x _) hc.symm
    _ = _ := by rw [(shiftTo_isometry _).dist_eq,dist_productLine,zero_sub,neg_neg,abs_of_pos t.positive,t.unit,mul_one]

/-- The physical input of the prepared epoch satisfies its full three-part catalog predicate
at every sufficiently deep level, uniformly in the starting site pack. -/
theorem initial_placedAt (I : Type) [Fintype I] {L h : ℝ} (hh : 0 < h) :
    ∃ floor, ∀ d, floor ≤ d+1 → ∀ {D : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
      {p : Pack D P bits R} (s : SiteRoutes p I d L),
        PlacedAt (startingSites I L h) h (s.initialPlacedPack hh) := by
  obtain ⟨l,hl⟩ := initial_framed_catalog (L := L) I hh
  refine ⟨l,?_⟩
  intro d hd D P bits R _ p s
  refine ⟨s.initial_site_catalog hh,?_,?_⟩
  · intro e he
    obtain ⟨t,_,_,_,_,hdist,hlen⟩ := hl d hd s e he
    exact hdist.le.trans (hlen.trans (by linarith))
  · intro e he
    obtain ⟨t,a,hs,_,hm,hdist,_⟩ := hl d hd s e (((s.initialPlacedPack hh).active_iff _).mp he).1
    rw [hdist,← hm,← hs]
    apply (productProjection_dist_le _ _ _).trans
    rw [(translatePoint_isometry a).dist_eq,center_to_first]
    linarith

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenActualTemplate
section
/-!
# Preparing the physical stage before choosing the epoch fan-in

The common radius is fixed before any round. Each current finite catalog
then determines a finite frame table, relative bins, a depth floor and the
next site catalog. The same stage operates on arbitrary admissible children,
and every histogram branch returns a new admissible placed pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Framed Adaptive CombiningStep
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

omit [Field K] in
private theorem PlacedStep.Measurements.withFits {P I U : Type} [Fintype I] [Fintype U]
    {bits : P → ℕ} {k d d' : ℕ} {child : Fin k → PlacedPack D P bits K I d}
    {s : PlacedStep m U d' child} {hk : 0 < k} {h h' ν ν' u v : ℝ}
    (M : PlacedStep.Measurements s hk h ν u v) (hh : h ≤ h') (hn : ν ≤ ν') :
    Nonempty (PlacedStep.Measurements s hk h' ν' u v) :=
  ⟨{M with fits := s.placed.fits_mono _ _ _ _ hh hn M.fits}⟩

/-- One actual stage at the prepared scale. The physical preservation of the
relative site list and radius holds for every possible joint histogram. -/
theorem PreparedBins.stageTemplate {S : Finset (HyperbolicHost (Cube D))} {h H ν θ η : ℝ}
    (B : PreparedBins D S h η) (hh : 0 ≤ h) (hH : h ≤ H) (hθ : θ ≤ ν)
    (hsafe : θ ≤ 4) (hη : η ≤ θ/4) : Nonempty (StageTemplate e (Cube D) h H ν S) := by
  obtain ⟨n,l,u,v,hu,hv,run⟩ := (B.eventually_measured (K := K) hh hη).exists
  refine ⟨{
    Bin := B.Bin
    nextSites := B.successorSites n e
    word := n
    floor := l
    meanFactor := u
    motionFactor := v
    nonneg := ⟨hu,hv⟩
    run := ?_
  }⟩
  intro d hd k hk P bits child prep
  obtain ⟨L,ω,g,hold,hchart,hproject,⟨measure⟩⟩ := run d hd (m := m) hk child
    (fun i => (prep i).sites) (fun i => (prep i).short) (fun i => (prep i).midpoint)
  let step := B.placedStep child L ω g
  refine ⟨step,measure.withFits hH hθ,?_⟩
  intro q
  obtain ⟨s,c⟩ := B.result_catalog child L ω g e (fun i => (prep i).sites) hold hchart hproject hsafe measure.fits q
  exact Catalog.PlacedAt.result e step q _ _ s c

/-- Fix one positive radius cap, at most one eighth, simultaneously for every
catalog that might arise in any later round. This leaves the radius needed for
final site rounding, while the quantitative saving still uses its original scale. -/
theorem exists_stageTemplates {H ν : ℝ} (hH : 0 < H) (hν : 0 < ν) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/8 ∧ ∀ S : Finset (HyperbolicHost (Cube D)),
      Nonempty (StageTemplate e (Cube D) h H ν S) := by
  let θ := min ν 1
  have hθ : 0 < θ := lt_min hν zero_lt_one
  let η := θ/4
  have hη : 0 < η := div_pos hθ (by norm_num)
  obtain ⟨h₀,hp,charts⟩ := exists_preparedBins (D := D) hη
  let h := min (min H h₀) (1/8)
  have pos : 0 < h := lt_min (lt_min hH hp) (by norm_num)
  have hs : h ≤ min H h₀ := min_le_left ..
  refine ⟨h,pos,min_le_right ..,?_⟩
  intro S
  obtain ⟨B⟩ := charts h ⟨pos,hs.trans (min_le_right ..)⟩ S
  exact B.stageTemplate e pos.le (hs.trans (min_le_left ..)) (min_le_left ..)
    ((min_le_right ν (1:ℝ)).trans (by norm_num)) le_rfl

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCatalogCertificates
section
/-!
# Keeping additional certificates for the same selected physical operations

A sampled placement can prove both the motion measurements and a public
record update. The program below selects a single jointly certified
operation at every realized child tuple. Thus a capacity or public-row
estimate proved for those same placements remains available after all
adaptive histograms have been chosen.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Epoch PlacedStep
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {I P : Type} [Fintype I] {K : Type*} [Field K]
    {bits : P → ℕ} {e : PaidIdentity K D m} {hCap hSaving ν : ℝ}

/-- Choose all finite templates together with their stronger stage
certificates before selecting a level or fan-in. The successor catalog
is the successor of the same certified template. -/
theorem exists_stage_path_with (b : ℕ) (initial : Finset (HyperbolicHost I))
    (certificate : ∀ S, StageTemplate e I hCap hSaving ν S → Prop)
    (prepare : ∀ S, ∃ t : StageTemplate e I hCap hSaving ν S, certificate S t) :
    ∃ path : StagePath b e I hCap hSaving ν, path.catalog 0 = initial ∧
      ∀ i, certificate (path.catalog i.val) (path.pattern i) := by
  let T := fun S => {t : StageTemplate e I hCap hSaving ν S // certificate S t}
  obtain ⟨p,hp⟩ := exists_prepared_path T (fun _ t => t.val.nextSites)
    (fun S => (prepare S).elim fun t ht => ⟨⟨t,ht⟩⟩) b initial
  exact ⟨⟨p.catalog,fun i => (p.pattern i).val,p.next⟩,hp,fun i => (p.pattern i).property⟩

namespace Program

variable {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}

/-- Choose and store one concrete step satisfying an arbitrary joint
certificate on the original child tuple. Every local coefficient table,
midpoint, and charged edge is the one from that chosen result. -/
theorem exists_with
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (certificate : ∀ (i : Fin b) (c : Fin k → Prepared good i.val),
      PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val) → Prop)
    (select : ∀ (i : Fin b) (c : Fin k → Prepared good i.val),
      ∃ s : PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val), certificate i c s ∧
        ∀ q : s.Index e, good (i.val+1) (s.result e q)) :
    ∃ F : Program (B := B) e (fun n (p : Prepared good n) => p.val),
      (∀ i c, certificate i c (F.step i c)) ∧
      ∀ i c q, (F.advance i c q).val = (F.step i c).result e q := by
  choose step cert closed using select
  exact ⟨ofClosed e good step closed,cert,fun _ _ _ => rfl⟩

end Program

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν) (last high : ℕ)

set_option maxHeartbeats 800000 in
/-- Select one program carrying both the analytic measurements and any
additional public or resource certificate for the very same stage choices.
The additional selection premise is on a single physical operation per
child tuple, before the profile is chosen. -/
theorem exists_program_with (hk : 0 < k)
    (extra : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
      PlacedStep m (path.pattern i).Bin (path.depths last high (i.val+1)) (fun j => (c j).val) → Prop)
    (select : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
      ∃ s : PlacedStep m (path.pattern i).Bin (path.depths last high (i.val+1)) (fun j => (c j).val),
        Nonempty (Measurements s hk hSaving ν (path.pattern i).meanFactor (path.pattern i).motionFactor) ∧
        extra i c s ∧ ∀ q : s.Index e, Catalog.PlacedAt (path.catalog (i.val+1)) hCap (s.result e q)) :
    ∃ F : Program (B := fun i => (path.pattern i).Bin) e (fun n (p : path.State P bits k last high n) => p.val),
      (∀ i c, Nonempty (Measurements (F.step i c) hk hSaving ν (path.pattern i).meanFactor
        (path.pattern i).motionFactor)) ∧ (∀ i c, extra i c (F.step i c)) ∧
      ∀ i c q, (F.advance i c q).val = (F.step i c).result e q := by
  let good := fun n (p : PlacedPack D (Port k P n) (width bits k n) K I (path.depths last high n)) =>
    Catalog.PlacedAt (path.catalog n) hCap p
  let cert := fun (i : Fin b) (c : Fin k → Program.Prepared good i.val)
      (s : PlacedStep m (path.pattern i).Bin (path.depths last high (i.val+1)) (fun j => (c j).val)) =>
    Nonempty (Measurements s hk hSaving ν (path.pattern i).meanFactor (path.pattern i).motionFactor) ∧ extra i c s
  have pick (i : Fin b) (c : Fin k → Program.Prepared good i.val) :=
    (select i c).imp fun s hs => show cert i c s ∧ ∀ q : s.Index e, good (i.val+1) (s.result e q) from
      ⟨⟨hs.1,hs.2.1⟩,hs.2.2⟩
  obtain ⟨F,hF,hstore⟩ := Program.exists_with (B := fun i => (path.pattern i).Bin) good cert pick
  exact ⟨F,fun i c => (hF i c).1,fun i c => (hF i c).2,hstore⟩

end StagePath
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenStageRecords
section
/-!
# Keeping both physical record bounds on the selected stage path

The record bound quantifies over all prior records and private payloads
on the actual child sites and over both counting modes. One joint choice
of motion and placement supplies the analytic measurements, successor
catalog membership and physical record update for every histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Epoch Crossing Adaptive
open scoped Classical

variable {D m k b d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I P B : Type} [Fintype I]
    [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}

/-- A uniform bound on descriptor count and expanded weight at every
output tile, for arbitrary input site data on this exact chosen step. -/
def PlacedStep.RecordFactor (s : PlacedStep m B d' child) (e : PaidIdentity K D m) (C : ℕ) : Prop :=
  ∀ [Fintype P] (q : s.Index e) (ex : Bool) (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (M : ℕ),
    (∀ i t, localRecords (child i).pack.layout ex (prior i) (payload i)
      (fun v => productTileName d ((child i).site v) = t) ≤ M) →
    ∀ o, 1 + s.resultLocalRecords e q ex prior payload o ≤ C*k*(1+M)

namespace Adaptive

variable {e : PaidIdentity K D m} {hCap hSaving ν : ℝ} {S : Finset (HyperbolicHost I)}

/-- A stage's jointly realizable record factor. All future table entries,
fan-ins, quotient levels, and histograms use the same C. -/
def StageTemplate.HasRecordFactor (t : StageTemplate e I hCap hSaving ν S) (C : ℕ) : Prop :=
  ∀ (d : ℕ), t.floor ≤ d → ∀ {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K I (d+2*t.word)), (∀ i, Catalog.PlacedAt S hCap (child i)) →
    ∃ s : PlacedStep m t.Bin d child,
      Nonempty (PlacedStep.Measurements s hk hSaving ν t.meanFactor t.motionFactor) ∧
        s.RecordFactor e C ∧ ∀ q : s.Index e, Catalog.PlacedAt t.nextSites hCap (s.result e q)

/-- Transport the joint record and motion certificate along a scheduled level equality. -/
theorem StageTemplate.HasRecordFactor.atLevel {t : StageTemplate e I hCap hSaving ν S} {C : ℕ}
    (cert : t.HasRecordFactor C) {old next : ℕ} (heq : old = next+2*t.word) (hf : t.floor ≤ next)
    (hk : 0 < k) (child : Fin k → PlacedPack D P bits K I old) (valid : ∀ i, Catalog.PlacedAt S hCap (child i)) :
    ∃ s : PlacedStep m t.Bin next child,
      Nonempty (PlacedStep.Measurements s hk hSaving ν t.meanFactor t.motionFactor) ∧
        s.RecordFactor e C ∧ ∀ q : s.Index e, Catalog.PlacedAt t.nextSites hCap (s.result e q) := by
  subst old
  exact cert next hf hk child valid

/-- One actual program carries both its measurements and a uniform record
factor for each selected step. All stored sites, wires and payload slots
are the physical output of that same selected histogram. -/
theorem StagePath.program_at_start_records (path : StagePath b e I hCap hSaving ν)
    (C : Fin b → ℕ) (hc : ∀ i, (path.pattern i).HasRecordFactor (C i))
    (last lastFloor high : ℕ) (hh : path.threshold last lastFloor ≤ high) (hk : 0 < k) :
    ∃ F : Program (B := fun i => (path.pattern i).Bin) e (fun j (p : path.State P bits k last high j) => p.val),
      (∀ i c, Nonempty (PlacedStep.Measurements (F.step i c) hk hSaving ν
        (path.pattern i).meanFactor (path.pattern i).motionFactor)) ∧
      (∀ i c, (F.step i c).RecordFactor e (C i)) ∧
      ∀ i c q, (F.advance i c q).val = (F.step i c).result e q := by
  let word := fun i => (path.pattern i).word
  let terminal := high - Levels.totalDrop word last
  obtain ⟨_,_,floor⟩ := Levels.of_start word last lastFloor (fun i => (path.pattern i).floor) hh
  apply path.exists_program_with last high hk (fun i _ s => s.RecordFactor e (C i))
  intro i c
  obtain ⟨s,meas,records,closed⟩ := (hc i).atLevel (Levels.step_depth word terminal last i)
    (floor i) hk (fun j => (c j).val) (fun j => (c j).property)
  exact ⟨s,meas,records,fun q => path.next i ▸ closed q⟩

end Adaptive
end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenActualRecordTemplate
section
/-!
# Actual measured stage preparations retaining the record certificate

The selected physical child labels, Hecke samples, canonical charts and
histogram network are shared by the length, concentration and record proofs.
Thus the same finite templates suffice for every tile depth, every positive
fan-in and every choice of input tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Framed Adaptive CombiningStep
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

set_option maxHeartbeats 900000 in
/-- A prepared bin system supplies a jointly measured stage and a uniform
physical record factor. The source labels and motion of a child tuple are
chosen once for all histogram branches and all site payloads. -/
theorem PreparedBins.stageTemplate_records {S : Finset (HyperbolicHost (Cube D))} {h H ν θ η : ℝ}
    (B : PreparedBins D S h η) (hm : 0 < m) (hh : 0 ≤ h) (hH : h ≤ H) (ht : 0 ≤ θ)
    (hθ : θ ≤ ν) (hsafe : θ ≤ 4) (hη : η ≤ θ/4) :
    ∃ t : StageTemplate e (Cube D) h H ν S, ∃ C : ℕ, t.HasRecordFactor C := by
  obtain ⟨n,l,u,v,hu,hv,run⟩ := (B.eventually_measured (K := K) hh hη).exists
  obtain ⟨C,records⟩ := B.result_localRecords_of_children e n hm hh ht
  have joint (d : ℕ) (hd : max 1 l ≤ d) {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
      (prep : ∀ i, Catalog.PlacedAt S h (child i)) :
      ∃ s : PlacedStep m B.Bin d child, Nonempty (PlacedStep.Measurements s hk H ν u v) ∧
        s.RecordFactor e C ∧ ∀ q : s.Index e, Catalog.PlacedAt (B.successorSites n e) h (s.result e q) := by
    cases d with
    | zero => omega
    | succ d =>
      let : NeZero k := ⟨Nat.ne_of_gt hk⟩
      obtain ⟨L,ω,g,hold,hchart,hproject,⟨measure⟩⟩ := run (d+1) ((le_max_right ..).trans hd) (m := m) hk child
        (fun i => (prep i).sites) (fun i => (prep i).short) (fun i => (prep i).midpoint)
      let s := B.placedStep child L ω g
      have wide : Nonempty (PlacedStep.Measurements s hk H ν u v) :=
        ⟨{measure with fits := s.placed.fits_mono _ s.bin s.perm s.positive hH hθ measure.fits}⟩
      refine ⟨s,wide,?_,?_⟩
      · intro fp
        exact records d child L ω g hold hchart hproject measure.fits
      · intro q
        obtain ⟨sites,cap⟩ := B.result_catalog child L ω g e (fun i => (prep i).sites)
          hold hchart hproject hsafe measure.fits q
        exact Catalog.PlacedAt.result e s q _ _ sites cap
  let t : StageTemplate e (Cube D) h H ν S := {
    Bin := B.Bin
    nextSites := B.successorSites n e
    word := n
    floor := max 1 l
    meanFactor := u
    motionFactor := v
    nonneg := ⟨hu,hv⟩
    run := fun d hd {_} hk {_ _} child prep => (joint d hd hk child prep).imp fun _ hs => ⟨hs.1,hs.2.2⟩ }
  exact ⟨t,C,joint⟩

/-- The common short scale works for every subsequent finite catalog, with
both measured rows and all physical records certified on one selected operation. -/
theorem exists_record_templates {H ν : ℝ} (hm : 0 < m) (hH : 0 < H) (hν : 0 < ν) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/8 ∧ ∀ S : Finset (HyperbolicHost (Cube D)),
      ∃ t : StageTemplate e (Cube D) h H ν S, ∃ C : ℕ, t.HasRecordFactor C := by
  let θ := min ν 1
  have ht : 0 < θ := lt_min hν zero_lt_one
  let η := θ/4
  obtain ⟨h₀,hp,charts⟩ := exists_preparedBins (D := D) (show 0 < η from div_pos ht (by norm_num))
  let h := min (min H h₀) (1/8)
  have hh : 0 < h := lt_min (lt_min hH hp) (by norm_num)
  have small : h ≤ min H h₀ := min_le_left ..
  refine ⟨h,hh,min_le_right ..,?_⟩
  intro S
  obtain ⟨B⟩ := charts h ⟨hh,small.trans (min_le_right ..)⟩ S
  exact B.stageTemplate_records e hm hh.le (small.trans (min_le_left ..)) ht.le (min_le_left ..)
    ((min_le_right ν 1).trans (by norm_num)) le_rfl

/-- The entire relative site sequence and all its record constants are
chosen from the original catalog and finite number of rounds before
the fan-in, depth and physical leaf tuple. -/
theorem exists_record_path {H ν : ℝ} (hm : 0 < m) (hH : 0 < H) (hν : 0 < ν) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/8 ∧ ∀ (b : ℕ) (initial : Finset (HyperbolicHost (Cube D))),
      ∃ path : StagePath b e (Cube D) h H ν, path.catalog 0 = initial ∧
      ∃ C : Fin b → ℕ, ∀ i, (path.pattern i).HasRecordFactor (C i) := by
  obtain ⟨h,hh,hshort,prep⟩ := exists_record_templates e hm hH hν
  refine ⟨h,hh,hshort,?_⟩
  intro b initial
  obtain ⟨path,hpath,hcert⟩ := exists_stage_path_with (e := e) b initial
    (fun _ t => ∃ C : ℕ, t.HasRecordFactor C) prep
  choose C hC using hcert
  exact ⟨path,hpath,C,hC⟩

end Shortening

end BorderVNP
end Computability
end OAI
end
