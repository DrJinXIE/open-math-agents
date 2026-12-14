-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0227
import OAI.Fused.B0176
import OAI.Fused.B0136
import OAI.Fused.B0228
import OAI.Fused.B0177
import OAI.Fused.B0197x0
import OAI.Fused.B0214
import OAI.Computability.BorderVNP.CoverSiteRoundingLoads
import OAI.Fused.B0021

-- SOURCE OAI.Computability.BorderVNP.ShortenProfileCatalog
section
/-!
# Catalogs for the output of an arbitrary actual combining step

Every histogram uses the same bank sites and terminal positions. A moved old
site and an inserted site therefore have relative types in a finite catalog
chosen before the input fan-in or profile multiplicities. The old site case
covers every retained local box, including ends of uncharged cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Crossing Epoch Cover Cover.Frame Hecke Set CombiningStep
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {D m : ℕ} {K : Type*} [Field K]

/-- Sites of the common one-copy banks and control spokes, before any histogram is selected. -/
abbrev BankSite (e : PaidIdentity K D m) :=
  Unit ⊕ (Fin D × Bool) ⊕ Σ a, (e.net a).Site

/-- The histogram-independent position of a bank or terminal site. -/
noncomputable def bankPosition (e : PaidIdentity K D m) :
    BankSite e → EuclideanSpace ℝ (Fin D)
  | .inl _ => 0
  | .inr (.inl u) => antipodalPosition u
  | .inr (.inr ⟨a,v⟩) => (e.net a).position v

/-- Every physical profile site occupies its fixed bank position for every count tuple. -/
theorem profile_position (e : PaidIdentity K D m) (j : ℕ) (hist : Fin e.count → ℕ)
    (v : (e.profile j hist).Site) :
    (e.profile j hist).position v = bankPosition e (show BankSite e from v) := by
  change BankSite e at v
  rcases v with _ | _ | ⟨_,_⟩ <;> rfl

/-- A round's finite choices, prepared from the previous catalog. Chart
representatives use lifted base-tile coordinates; their tile address is separate. -/
structure Pattern (I : Type*) [Fintype I] (D : ℕ) where
  /-- Number of whole-pack motions in the finite frame list. -/
  moves : ℕ
  /-- Common congruence depth needed to clear all motion denominators. -/
  depth : ℕ
  /-- Permutation of surface factors for each motion. -/
  perm : Fin moves → Equiv.Perm I
  /-- Frame motion on each factor. -/
  matrix : Fin moves → I → SL
  /-- Each motion uses this fixed low residue window. -/
  clears : ∀ n i, Clears (matrix n i) depth
  /-- Number of relative bin representatives. -/
  bins : ℕ
  /-- Placement of the canonical crossing at a relative representative. -/
  chart : Fin bins → SeedChart I D

/-- Relative sites in every moved copy, obtained from the finite low frame tables. -/
noncomputable def Pattern.movedSites (p : Pattern I D) (S : Finset (HyperbolicHost I)) :
    Finset (HyperbolicHost I) :=
  let h := finite_moved_points p.perm p.matrix p.clears S.finite_toSet
  h.choose_spec.1.toFinset

/-- The low-window table covers every retained site after every possible deck translation. -/
theorem Pattern.mem_movedSites (p : Pattern I D) (S : Finset (HyperbolicHost I))
    (n : Fin p.moves) (x : HyperbolicHost I) (hx : normalize x ∈ S) (deck : I → gamma 1) :
    normalize (translatePoint deck (motion (p.perm n) (p.matrix n) x)) ∈ p.movedSites S := by
  let h := finite_moved_points p.perm p.matrix p.clears S.finite_toSet
  exact h.choose_spec.1.mem_toFinset.mpr (h.choose_spec.2 n x hx deck)

/-- Relative positions of all retained and inserted sites after one step.
Its parameters contain neither fan-in nor histogram counts. -/
noncomputable def Pattern.nextSites (p : Pattern I D) (e : PaidIdentity K D m) (S : Finset (HyperbolicHost I)) :
    Finset (HyperbolicHost I) :=
  p.movedSites S ∪ Finset.univ.image (fun t : Fin p.bins × BankSite e =>
    normalize ((p.chart t.1).atSite (bankPosition e t.2)))

/-- Prepare all successive relative site catalogs before selecting the fan-in.
The next motion and chart list can be chosen from the current catalog. -/
noncomputable def siteCatalogs (e : PaidIdentity K D m) (initial : Finset (HyperbolicHost I))
    (round : ℕ → Finset (HyperbolicHost I) → Pattern I D) : ℕ → Finset (HyperbolicHost I)
  | 0 => initial
  | n+1 =>
    let s := siteCatalogs e initial round n
    (round n s).nextSites e s

variable {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A] [NeZero D]
variable (e : PaidIdentity K D m) (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
variable (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (d : ℕ)

/-- The catalog applies to the concrete post-step quotient sites. Retained
old records are moved in their own copy; every joint histogram bank is
installed at the canonical representative of its seed's relative bin. -/
theorem actual_sites (pat : Pattern I D) (initial : Finset (HyperbolicHost I))
    (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1)))
    (q : Counts e p bin perm)
    (copyMotion : p.layout.Site → Fin pat.moves) (oldLift : p.layout.Site → HyperbolicHost I)
    (oldDeck : p.layout.Site → I → gamma 1) (ho : ∀ v, normalize (oldLift v) ∈ initial)
    (hm : ∀ v, g.old v = productProjection (d+1) (translatePoint (oldDeck v)
      (motion (pat.perm (copyMotion v)) (pat.matrix (copyMotion v)) (oldLift v))))
    (code : A → Fin pat.bins) (chartEq : ∀ a, g.chart a = pat.chart (code a))
    (deck : A → I → gamma 1)
    (hp : ∀ a z, g.project a z = productProjection (d+1) (translatePoint (deck a) z)) :
    ∀ v : (physical p bin perm e positive q).Site,
      relative d (g.postSites p bin perm e positive q v) ∈ pat.nextSites e initial := by
  rintro (v | ⟨a,v⟩)
  · change relative d (g.old v) ∈ _
    erw [hm v,relative_projection]
    exact Finset.mem_union_left _ (pat.mem_movedSites initial _ _ (ho v) _)
  · change relative d (g.project a ((g.chart a).atSite
      ((e.profile (SeedIntervals.blocks p.layout bin perm m a) (q a).val).position v))) ∈ _
    erw [hp,relative_projection,normalize_translate,chartEq,profile_position e _ _ v]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(code a,(v : BankSite e)),Finset.mem_univ _,rfl⟩)

/-- The next segment catalog follows from the finite site list using bounded
relative carries. It represents actual distances even for winding quotient
graphs, by choosing one jointly lifted endpoint pair per charged edge. -/
theorem actual_segments (pat : Pattern I D) (initial : Finset (HyperbolicHost I)) (L : ℝ) :
    ∃ V : Set (SegmentType I), V.Finite ∧ ∀ {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A]
      (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
      (positive : p.layout.Edge → Bool) (d : ℕ)
      (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))) (q : Counts e p bin perm),
      (∀ v, relative d (g.postSites p bin perm e positive q v) ∈ pat.nextSites e initial) →
      ∀ c : (physical p bin perm e positive q).Edge,
      let N := physical p bin perm e positive q
      let z := g.postSites p bin perm e positive q
      z (N.src c) ≠ z (N.dst c) → dist (z (N.src c)) (z (N.dst c)) ≤ L →
        ∃ s ∈ V, Realizes (z (N.src c)) (z (N.dst c)) s.ends := by
  obtain ⟨V,hV,h⟩ := finite_segments (pat.nextSites e initial).finite_toSet L
  refine ⟨V,hV,?_⟩
  intro P bits A _ p bin perm positive d g q hs c N z hne hlen
  exact h d _ _ (hs (N.src c)) (hs (N.dst c)) hne hlen

end Shortening.Catalog

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCatalogBounds
section
/-!
# Uniform charged-wire types in the next round

Finite chart templates bound every inserted interior wire. A hook uses its
own old endpoint lift, so its length is bounded by the bin tolerance plus a
template distance. Retained charged wires keep their old length bound.
Consequently the finite catalog of relative segments contains every positive
charged output and has a positive minimum length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Catalog Set
open scoped Classical

namespace AddressPartition

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits} {A : Type} [Fintype A]
variable {Q : Type*} [PseudoMetricSpace Q]

/-- Every charged wire in the sewn pack is a retained wire, a named hook,
or one of the profile's internal cables. Bounds on these three classes suffice. -/
theorem edge_bound (t : AddressPartition N A)
    (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))
    (old : N.Site → Q) (sites : ∀ a, (G a).Site → Q) (charged : N.Edge → Bool) {L : ℝ}
    (hret : ∀ c, charged c = true → dist (old (N.src c)) (old (N.dst c)) ≤ L)
    (hhook : ∀ a k, dist (oldEndpoint N (t.part a) old k) (sites a ((G a).attach k)) ≤ L)
    (hint : ∀ a c, dist (sites a ((G a).src c)) (sites a ((G a).dst c)) ≤ L) :
    let out := (N.cut t.selected).sew (t.parallel G)
    let z : out.Site → Q := Sum.elim old (t.parallelSites G sites)
    ∀ c : out.Edge, profileCharges N t.selected (t.parallel G) charged c = true →
      dist (z (out.src c)) (z (out.dst c)) ≤ L := by
  intro out z c hc
  rcases c with k | c | ⟨a,c⟩
  · obtain ⟨⟨a,u⟩,rfl⟩ := t.portIndex.surjective k
    change dist (oldEndpoint N t.selected old (t.includePort a u))
      (t.parallelSites G sites ((t.parallel G).attach (t.includePort a u))) ≤ L
    rw [t.attach_include]
    cases u with
    | inl e => exact hhook a (.inl e)
    | inr e => exact hhook a (.inr e)
  · exact hret c.val hc
  · exact hint a c

end AddressPartition

namespace Catalog

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type*} [Fintype I]

/-- The finite catalog's radii are the actual half-lengths of its wires. -/
theorem SegmentType.distance_ends (v : SegmentType I) : dist v.ends.1 v.ends.2 = 2*v.radius := by
  unfold SegmentType.ends
  rw [(shiftTo_isometry v.center).dist_eq, dist_productLine, v.unit, mul_one]
  rw [show -v.radius-v.radius = -(2*v.radius) by ring,abs_neg,abs_of_nonneg (by linarith [v.positive])]

/-- A finite positive segment catalog gives a positive minimum for the next
step's bins, including the case in which there are no charged segments. -/
theorem minimum_length {V : Set (SegmentType I)} (hv : V.Finite) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ d (x y : SurfaceHost I (d+1)) v, v ∈ V → Realizes x y v.ends → μ ≤ dist x y := by
  let s := insert (1 : ℝ) (hv.toFinset.image fun v => 2*v.radius)
  have hn : s.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨s.min' hn,?_,?_⟩
  · have h := Finset.min'_mem s hn
    rcases Finset.mem_insert.mp h with h | h
    · rw [h]; norm_num
    · obtain ⟨v,_,h⟩ := Finset.mem_image.mp h
      rw [← h]; linarith only [v.positive]
  · intro d x y v h hxy
    obtain ⟨_,_,_,hd⟩ := hxy
    rw [← hd,v.distance_ends]
    exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (hv.mem_toFinset.mpr h)))

/-- Actual output widths do not affect the uniform geometric length bound.
Old endpoints may live in any quotient admitting the indicated local lifts. -/
theorem uniform_wire_length (e : PaidIdentity K D m) (pat : Pattern I D) (L δ : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {Q : Type*} [PseudoMetricSpace Q] {P : Type*} {bits : P → ℕ}
      {A : Type} [Fintype A] (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
      (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
      (g : CombiningStep.Placement (m := m) p bin perm I Q) (q : CombiningStep.Counts e p bin perm)
      (code : A → Fin pat.bins), (∀ a, g.chart a = pat.chart (code a)) →
      (∀ c, (bin c).isSome = true → dist (g.old (p.layout.src c)) (g.old (p.layout.dst c)) ≤ L) →
      (∀ a u, dist (g.lift a u) ((g.chart a).atTerminal ((SeedIntervals.bundle p.layout bin perm m positive a).terminal u)) ≤ δ) →
      ∀ c, CombiningStep.postMask p bin perm e positive q c = true →
        let N := CombiningStep.physical p bin perm e positive q
        let z := g.postSites p bin perm e positive q
        dist (z (N.src c)) (z (N.dst c)) ≤ R := by
  let inner := fun u : Fin pat.bins × BankSite e => (pat.chart u.1).atSite (bankPosition e u.2)
  let term := fun u : Fin pat.bins × (Fin D × Bool) => (pat.chart u.1).atTerminal u.2
  let window := (range inner) ∪ (range term)
  have hw : window.Finite := (finite_range inner).union (finite_range term)
  obtain ⟨C,hC⟩ := ((hw.prod hw).image (fun z => dist z.1 z.2)).bddAbove
  have bound {x y} (hx : x ∈ window) (hy : y ∈ window) : dist x y ≤ C := hC ⟨(x,y),⟨hx,hy⟩,rfl⟩
  let R := max (max 0 L) (max C (δ+C))
  have hR : 0 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨R,hR,?_⟩
  intro Q _ P bits A _ p bin perm positive g q code hcharts hret hnear
  let t := SeedIntervals.partition p.layout bin perm m
  let b := SeedIntervals.bundle p.layout bin perm m positive
  let j := SeedIntervals.blocks p.layout bin perm m
  let G := seedNetwork e j (p := CombiningStep.pieces (m := m) p bin perm) t b q
  let up := fun a v => (g.chart a).atSite ((G a).position v)
  let down := fun a v => g.project a (up a v)
  have hin (a : A) (v : (G a).Site) : up a v ∈ window := by
    left
    exact ⟨(code a,(v : BankSite e)),congrArg₂ SeedChart.atSite (hcharts a).symm
      (profile_position e (j a) (q a).val v).symm⟩
  apply t.edge_bound G g.old down (fun c => (bin c.1).isSome)
  · intro c hc
    exact (hret _ hc).trans ((le_max_right _ _).trans (le_max_left _ _))
  · intro a k
    rw [← g.projects a k]
    refine (g.nonexpanding a _ _).trans ?_
    let mid := (g.chart a).atTerminal ((b a).terminal k)
    have hmid : mid ∈ window := Or.inr ⟨(code a,(b a).terminal k),
      congrArg (fun c : SeedChart I D => c.atTerminal ((b a).terminal k)) (hcharts a).symm⟩
    have hdist := dist_triangle (g.lift a k) mid (up a ((G a).attach k))
    exact (hdist.trans (add_le_add (hnear _ _) (bound hmid (hin _ _)))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · intro a c
    exact (g.nonexpanding a _ _).trans ((bound (hin a ((G a).src c)) (hin a ((G a).dst c))).trans
      ((le_max_left _ _).trans (le_max_right _ _)))

end Catalog
end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCatalogStep
section
/-!
# Preparing the next shortening round

The site's finite-type data, segment lengths, frames, and minimum positive
length are chosen from the previous catalog and its finite motions and
canonical crossings. They work for every pack size, every deep quotient,
and every histogram, including paths on which earlier selectors are cut.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Crossing Cover Epoch CombiningStep Set
open scoped Classical

variable {I : Type*} [Fintype I] {D m : ℕ} [NeZero D] {K : Type*} [Field K]
variable {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A]

/-- Realization of the public finite motion and relative-bin table in a physical
combining step. Each old record and each new seed has its own tile address. -/
structure PublicPlacement (pat : Pattern I D) (initial : Finset (HyperbolicHost I))
    (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (d : ℕ) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))) where
  /-- Index of the chosen motion of the copy containing the site. -/
  copyMotion : p.layout.Site → Fin pat.moves
  /-- A lift of the old site in its own copy's tile. -/
  oldLift : p.layout.Site → HyperbolicHost I
  /-- Extra post-motion deck translation of that copy. -/
  oldDeck : p.layout.Site → I → gamma 1
  /-- Every old site's relative position is already catalogued. -/
  oldType : ∀ v, normalize (oldLift v) ∈ initial
  /-- The public motion takes the old lifted site to the displayed quotient position. -/
  moved : ∀ v, g.old v = productProjection (d+1) (translatePoint (oldDeck v)
    (motion (pat.perm (copyMotion v)) (pat.matrix (copyMotion v)) (oldLift v)))
  /-- Relative seed address, after stripping the absolute tile index. -/
  code : A → Fin pat.bins
  /-- The lifted chart is the chart of the prepared relative seed address. -/
  chartEq : ∀ a, g.chart a = pat.chart (code a)
  /-- Absolute tile containing the seed representative. -/
  deck : A → I → gamma 1
  /-- Inserting sites uses exactly the specified deck shift and quotient projection. -/
  projects : ∀ a z, g.project a z = productProjection (d+1) (translatePoint (deck a) z)

/-- The successor catalog and its positive lower length cutoff hold uniformly
through every actual histogram branch. All data in the conclusion are chosen
before the quotient level, fan-in, site records and histogram counts. -/
theorem prepared_step (pat : Pattern I D) (initial : Finset (HyperbolicHost I)) (e : PaidIdentity K D m)
    (L h ν : ℝ) (hν : 0 ≤ ν) :
    ∃ R : ℝ, 0 ≤ R ∧ ∃ V : Set (SegmentType I), V.Finite ∧ ∃ μ : ℝ, 0 < μ ∧
      ∀ {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A]
        (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
        (positive : p.layout.Edge → Bool) (d : ℕ)
        (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))),
        PublicPlacement pat initial p bin perm d g →
        (∀ c, (bin c).isSome = true → dist (g.old (p.layout.src c)) (g.old (p.layout.dst c)) ≤ L) →
        g.fits p bin perm positive h ν → ∀ q : Counts e p bin perm,
        let out := physical p bin perm e positive q
        let z := g.postSites p bin perm e positive q
        (∀ v : out.Site, relative d (z v) ∈ pat.nextSites e initial) ∧
        ∀ c : out.Edge, postMask p bin perm e positive q c = true →
          dist (z (out.src c)) (z (out.dst c)) ≤ R ∧
          (z (out.src c) ≠ z (out.dst c) → μ ≤ dist (z (out.src c)) (z (out.dst c)) ∧
            ∃ v ∈ V, Realizes (z (out.src c)) (z (out.dst c)) v.ends) := by
  obtain ⟨R,hR,wire⟩ := uniform_wire_length e pat L (ν/4*h)
  obtain ⟨V,hV,seg⟩ := finite_segments (pat.nextSites e initial).finite_toSet R
  obtain ⟨μ,hμ,hmin⟩ := minimum_length hV
  refine ⟨R,hR,V,hV,μ,hμ,?_⟩
  intro P bits A _ p bin perm positive d g data oldLen fits q out z
  have sites := actual_sites e p bin perm positive d pat initial g q data.copyMotion data.oldLift
    data.oldDeck data.oldType data.moved data.code data.chartEq data.deck data.projects
  have lengths := wire p bin perm positive g q data.code data.chartEq oldLen (fun a u =>
    (fits.2 a u).trans (mul_le_mul_of_nonneg_left (fits.1 a).2 (by positivity)))
  refine ⟨sites,?_⟩
  intro c hc
  have hlen := lengths c hc
  refine ⟨hlen,?_⟩
  intro hne
  obtain ⟨v,hv,hxy⟩ := seg d _ _ (sites (out.src c)) (sites (out.dst c)) hne hlen
  exact ⟨hmin d _ _ v hv hxy,v,hv,hxy⟩

end Shortening.Catalog

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenFramedPlacement
section
/-!
# A common pack motion acts on actual framed segment endpoints

A catalogued oriented cable has one midpoint frame in each factor, chosen
from its tangent direction, and one lift of its tile name. A pack sample
permutes the factors, applies the sampled Hecke words and then translates
by the sampled deck name. The geometry uses the same quotient frames and
relative chart as the bin probabilities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Epoch Hecke Set UpperHalfPlane
open scoped Classical Matrix

variable {I : Type*} [Fintype I] {n d : ℕ}

/-- The component speeds of an oriented segment type. -/
noncomputable def speed (s : Catalog.SegmentType I) (i : I) : ℝ := ‖s.direction i‖

/-- The actual pre-motion frame for the endpoint chart, including its input tile lift. -/
noncomputable def sourceFrame (s : Catalog.SegmentType I) (b : I → gamma 1) (p : Equiv.Perm I) (i : I) : SL :=
  gammaSL 1 (b (p i)) * frameOfTangent (s.center (p i)) (s.direction (p i))

/-- The componentwise group elements of a single sampled Hecke word tuple. -/
noncomputable def wordMatrix (w : ProductSample (lattice 1) elliptic I n) (i : I) : SL :=
  Hecke.motion (step (lattice 1) elliptic) (w i).1.val (w i).2

omit [Fintype I] in
/-- All component words are cleared at the same depth, including the shorter words. -/
theorem wordMatrix_clears (w : ProductSample (lattice 1) elliptic I n) (i : I) :
    Clears (wordMatrix w i) n := (clears_motion _ _).mono (Nat.le_of_lt_succ (w i).1.isLt)

/-- Center tile before post-translation, using exactly the carry of the moved frame. -/
noncomputable def movedCarry (s : Catalog.SegmentType I) (b : I → gamma 1) (p : Equiv.Perm I)
    (w : ProductSample (lattice 1) elliptic I n) (i : I) : Deck d :=
  (frameCarry (wordMatrix w i * sourceFrame s b p i) : Deck d)

/-- The charted midpoint and direction used by the actual pack-sample bin test. -/
noncomputable def configuration (s : Catalog.SegmentType I) (b : I → gamma 1)
    (p : Equiv.Perm I) (w : ProductSample (lattice 1) elliptic I n) :
    HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) :=
  segmentChart (speed s) p (productPoint (lattice 1) elliptic n (sourceFrame s b p) w)

/-- All represented centers lie in the product of the closed base Dirichlet tiles. -/
def window (I : Type*) : Set (HyperbolicHost I) := {x | ∀ i, x i ∈ dirichlet 1}

/-- The tie-resolved position window for relative frames, with boundary representatives
assigned before classifying cables by tile. -/
def relativeWindow (I : Type*) : Set (HyperbolicHost I) := {x | ∀ i, x i ∈ planeTile 0}

omit [Fintype I] in
/-- The Borel relative window lies in the common compact Dirichlet window. -/
theorem relativeWindow_subset : relativeWindow I ⊆ window I := fun _ hx i => (hx i).1

omit [Fintype I] in
/-- The common center window is compact. -/
theorem window_compact : IsCompact (window I) := by
  have hc := isCompact_univ_pi (fun _ : I => dirichlet_compact 1)
  convert hc.image (PiLp.continuous_toLp 2 (fun _ : I => ℍ)) using 1
  ext x
  constructor
  · intro hx
    exact ⟨WithLp.ofLp x,fun i _ => hx i,rfl⟩
  · rintro ⟨v,hv,rfl⟩ i
    exact hv i (mem_univ i)

/-- The actual center lies in the exact position tile in every factor. -/
theorem configuration_center (s : Catalog.SegmentType I) (b : I → gamma 1)
    (p : Equiv.Perm I) (w : ProductSample (lattice 1) elliptic I n) (i : I) :
    (configuration s b p w).1 i ∈ planeTile 0 :=
  relativeFrame_mem (wordMatrix w i * sourceFrame s b p i)

/-- The relative direction tested by the bins has exactly unit product norm. -/
theorem configuration_unit (s : Catalog.SegmentType I) (b : I → gamma 1)
    (p : Equiv.Perm I) (w : ProductSample (lattice 1) elliptic I n) :
    ‖(configuration s b p w).2‖ = 1 := by
  have he (i : I) : ‖(configuration s b p w).2 i‖ = ‖s.direction (p i)‖ := by
    change ‖‖s.direction (p i)‖ • ((positionAngle _).2 : ℂ)‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),Circle.norm_coe,mul_one]
  have eq : ‖(configuration s b p w).2‖^2 = ‖s.direction‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp_rw [he]
    exact Equiv.sum_comp p (fun j => ‖s.direction j‖^2)
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq).trans s.unit

omit [Fintype I] in
/-- The product of a deck post-translation and a sampled word is a valid surface motion. -/
theorem sample_clears (s : PackSample (lattice 1) elliptic I d n) (i : I) :
    Clears (gammaSL 1 (s.2.2 i).out * wordMatrix s.2.1 i) n := by
  simpa using (clears_lattice 1 (g := gammaSL 1 (s.2.2 i).out) ⟨_,rfl⟩).mul (wordMatrix_clears s.2.1 i)

/-- Apply the full sample, including its factor permutation and left post-translation,
to one point. The same function acts on every site of a pack. -/
noncomputable def sampleMove (s : PackSample (lattice 1) elliptic I d n) :
    SurfaceHost I (d+2*n) → SurfaceHost I d := productMotion d s.1 (sample_clears s)

omit [Fintype I] in
/-- Direct image on lifts before relative normalization, for use on retained sites. -/
theorem sampleMove_projection (s : PackSample (lattice 1) elliptic I d n) (x : HyperbolicHost I) :
    sampleMove s (productProjection _ x) =
      productProjection d (translatePoint (fun i => (s.2.2 i).out) (Catalog.motion s.1 (wordMatrix s.2.1) x)) := by
  ext1 i
  change projectPoint d ((gammaSL 1 (s.2.2 i).out * wordMatrix s.2.1 i) • x (s.1 i)) = _
  rw [mul_smul]; rfl

private theorem project_equal_reps (a b : gamma 1) (e : (a : Deck d) = b) (x : ℍ) :
    projectPoint d (gammaSL 1 a • x) = projectPoint d (gammaSL 1 b • x) := by
  have h := QuotientGroup.eq.mp e
  have h' : b.val * a.val⁻¹ ∈ gamma d := (gammaNormal d).mem_comm h
  apply Quotient.sound
  refine ⟨⟨b.val*a.val⁻¹,h'⟩,?_⟩
  change gammaSL 1 (b*a⁻¹) • (gammaSL 1 a • x) = _
  rw [map_mul,map_inv,mul_smul,inv_smul_smul]

/-- The integral representative used for installing a canonical site at a sampled
absolute tile. -/
noncomputable def deckRep (t : I → Deck d) (i : I) : gamma 1 := (t i).out

/-- Both signs of the whole moved geodesic are reconstructed by the actual relative
chart and a *single* absolute tile shift. This equality also holds at intermediate times. -/
theorem projects_line (s : Catalog.SegmentType I) (b : I → gamma 1)
    (sample : PackSample (lattice 1) elliptic I d n) (t : ℝ) :
    let conf := configuration s b sample.1 sample.2.1
    let tile := shiftedAddress sample.2.2 (movedCarry s b sample.1 sample.2.1)
    sampleMove sample (productProjection (d+2*n) (translatePoint b (shiftTo s.center (productLine s.direction t)))) =
      productProjection d (translatePoint (deckRep tile) (shiftTo conf.1 (productLine conf.2 t))) := by
  intro conf tile
  let p := sample.1
  let w := sample.2.1
  let f (i : I) := wordMatrix w i * sourceFrame s b p i
  let rel (i : I) := relativeFrame (f i)
  have hsrc := framePoint_ofTangent s.center s.direction t
  have hchart : framePoint (speed s ∘ p) rel t = shiftTo conf.1 (productLine conf.2 t) :=
    framePoint_chart _ (fun i => norm_nonneg _) rel t
  rw [← hsrc,← hchart]
  ext1 i
  let z := tangentLine 1 (t * speed s (p i))
  change projectPoint d ((gammaSL 1 (sample.2.2 i).out * wordMatrix w i) •
    (gammaSL 1 (b (p i)) • (frameOfTangent (s.center (p i)) (s.direction (p i)) • z))) =
    projectPoint d (gammaSL 1 (deckRep tile i) • (rel i • z))
  have eq : gammaSL 1 (frameCarry (f i)) * rel i = f i := carry_mul_relative _
  have he : (((sample.2.2 i).out * frameCarry (f i) : gamma 1) : Deck d) = deckRep tile i := by
    rw [QuotientGroup.mk_mul,QuotientGroup.out_eq']
    exact (QuotientGroup.out_eq' (tile i)).symm
  have rep := project_equal_reps _ _ he (rel i • z)
  calc
    _ = projectPoint d (gammaSL 1 (sample.2.2 i).out • (f i • z)) := by simp [f,sourceFrame,mul_smul]
    _ = projectPoint d (gammaSL 1 ((sample.2.2 i).out * frameCarry (f i)) • (rel i • z)) := by
      rw [map_mul,mul_smul (gammaSL 1 (sample.2.2 i).out) (gammaSL 1 (frameCarry (f i))) (rel i • z), ← mul_smul (gammaSL 1 (frameCarry (f i))) (rel i) z,eq]
    _ = _ := rep

end Shortening.Framed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenFramedEndpoints
section
/-!
# Signed slots and true quotient lengths for sampled packs

The measured direction bin uses `true` for the negative end of the geodesic.
After decoding its tile shift and relative direction, both resulting points
are exactly the old slots moved by the whole-pack sample. On sufficiently
deep surfaces the common short length is preserved exactly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Epoch Crossing Hecke Set
open scoped Classical

variable {D d n : ℕ} {I : Type*} [Fintype I]

omit [Fintype I] in
private theorem productLine_neg (v : PiLp 2 (fun _ : I => ℂ)) (t : ℝ) :
    productLine (-v) t = productLine v (-t) := by
  ext1 i
  change tangentLine (unitDirection (-(v i))) (t * ‖-(v i)‖) =
    tangentLine (unitDirection (v i)) ((-t)*‖v i‖)
  by_cases h : v i = 0
  · simp [h,tangentLine]
  · simp [tangentLine,unitDirection,h,neg_mul,smul_neg,neg_smul]

/-- Projection at the specified absolute output tile. -/
noncomputable def tileProject (t : I → Deck d) (x : HyperbolicHost I) : SurfaceHost I d :=
  productProjection d (translatePoint (deckRep t) x)

/-- Installing a lifted pattern cannot increase distances in the quotient. -/
theorem tileProject_nonexpanding (t : I → Deck d) (x y : HyperbolicHost I) :
    dist (tileProject t x) (tileProject t y) ≤ dist x y :=
  (productProjection_dist_le _ _ _).trans_eq ((translatePoint_isometry _).dist_eq _ _)

/-- The data supplied to the canonical placement construction for a moved cable. -/
noncomputable def record {S : Type} (s : Catalog.SegmentType (Cube D)) (kind : S)
    (b : Cube D → gamma 1) (sample : PackSample (lattice 1) elliptic (Cube D) d n) :
    CanonicalPlacement.Segment (Cube D → Deck d) S (relativeWindow (Cube D)) where
  tile := shiftedAddress sample.2.2 (movedCarry s b sample.1 sample.2.1)
  kind := kind
  center := (configuration s b sample.1 sample.2.1).1
  direction := (configuration s b sample.1 sample.2.1).2
  mem := configuration_center s b sample.1 sample.2.1
  norm := configuration_unit s b sample.1 sample.2.1

/-- The point read from either signed slot of the sampled segment is exactly
the point obtained by moving its corresponding input endpoint. -/
theorem projects {S : Type} (s : Catalog.SegmentType (Cube D)) (kind : S)
    (b : Cube D → gamma 1) (sample : PackSample (lattice 1) elliptic (Cube D) d n) (neg : Bool) :
    let y := record s kind b sample
    tileProject y.tile (endpoint y.center y.direction s.radius neg) =
      sampleMove sample (productProjection _ (translatePoint b (if neg then s.ends.1 else s.ends.2))) := by
  intro y
  cases neg with
  | false => exact (projects_line s b sample s.radius).symm
  | true =>
    change tileProject y.tile (shiftTo y.center (productLine (-y.direction) s.radius)) = _
    rw [productLine_neg]
    exact (projects_line s b sample (-s.radius)).symm

/-- On deep levels the actual distance between the moved quotient endpoints equals
the length measured in the lifted segment catalog, uniformly in every listed motion. -/
theorem eventually_length (R : ℝ) (hR : 0 ≤ R) :
    ∃ l, ∀ d ≥ l, ∀ n (s : Catalog.SegmentType I) (b : I → gamma 1)
      (sample : PackSample (lattice 1) elliptic I d n), 2*s.radius ≤ R →
      dist (sampleMove sample (productProjection _ (translatePoint b s.ends.1)))
        (sampleMove sample (productProjection _ (translatePoint b s.ends.2))) = 2*s.radius := by
  obtain ⟨l,hl⟩ := eventually_productProjection_isometry (I := I) R
  refine ⟨l,?_⟩
  intro d hd n s b sample hr
  let c := configuration s b sample.1 sample.2.1
  let a := deckRep (shiftedAddress sample.2.2 (movedCarry s b sample.1 sample.2.1))
  let pos (t : ℝ) := translatePoint a (shiftTo c.1 (productLine c.2 t))
  have hdist : dist (pos (-s.radius)) (pos s.radius) = 2*s.radius := by
    rw [show dist (pos (-s.radius)) (pos s.radius) =
      dist (productLine c.2 (-s.radius)) (productLine c.2 s.radius) by
        unfold pos; rw [(translatePoint_isometry a).dist_eq,(shiftTo_isometry c.1).dist_eq]]
    rw [dist_productLine,configuration_unit,mul_one,show -s.radius-s.radius = -(2*s.radius) by ring,
      abs_neg,abs_of_nonneg (by linarith [s.positive])]
  have hnear : pos s.radius ∈ Metric.closedBall (pos (-s.radius)) R := by
    change dist (pos s.radius) (pos (-s.radius)) ≤ R
    rw [dist_comm,hdist]; exact hr
  have hs := (hl d hd (pos (-s.radius))).dist_eq
    ⟨pos (-s.radius),Metric.mem_closedBall_self hR⟩ ⟨pos s.radius,hnear⟩
  change dist (productProjection d (pos (-s.radius))) (productProjection d (pos s.radius)) =
    dist (pos (-s.radius)) (pos s.radius) at hs
  change dist (sampleMove sample (productProjection _ (translatePoint b (shiftTo s.center (productLine s.direction (-s.radius))))))
    (sampleMove sample (productProjection _ (translatePoint b (shiftTo s.center (productLine s.direction s.radius))))) = _
  rw [projects_line,projects_line]
  exact hs.trans hdist

/-- Public numbering of the finite Hecke candidate list, prepared independently of the seed charts. -/
noncomputable def sampleNames (I : Type*) [Fintype I] (n : ℕ) :
    (Equiv.Perm I × ProductSample (lattice 1) elliptic I n) ≃
      Fin (Fintype.card (Equiv.Perm I × ProductSample (lattice 1) elliptic I n)) :=
  Fintype.equivFin _

/-- A finite catalog of moves used by the iteration depends only on the word cutoff
and the seed table, independently of the level at which the moves are applied. -/
noncomputable def samplePattern (I : Type*) [Fintype I] (D n bins : ℕ) (chart : Fin bins → SeedChart I D) :
    Catalog.Pattern I D := by
  classical
  let M := Equiv.Perm I × ProductSample (lattice 1) elliptic I n
  let e := sampleNames I n
  exact
    { moves := Fintype.card M
      depth := n
      perm := fun m => (e.symm m).1
      matrix := fun m => wordMatrix (e.symm m).2
      clears := fun m => wordMatrix_clears (e.symm m).2
      bins := bins
      chart := chart }

/-- Identify the catalog entry for the chosen permutation and words, leaving the
variable final deck translation outside the finite pattern. -/
theorem samplePattern_move (D bins : ℕ) (chart : Fin bins → SeedChart I D)
    (s : PackSample (lattice 1) elliptic I d n) :
    ∃ j : Fin (samplePattern I D n bins chart).moves, ∀ x : HyperbolicHost I,
      sampleMove s (productProjection _ x) = productProjection d
        (translatePoint (deckRep s.2.2) (Catalog.motion ((samplePattern I D n bins chart).perm j)
          ((samplePattern I D n bins chart).matrix j) x)) := by
  let e := sampleNames I n
  refine ⟨e (s.1,s.2.1),?_⟩
  intro x
  simp only [samplePattern,e,Equiv.symm_apply_apply]
  exact sampleMove_projection s x

end Shortening.Framed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPreparedBins
section
/-!
# Preparing the short segment types and their canonical charts

For a fixed upper bound on all wire lengths, the relative sites determine a
finite list of types valid at every congruence level. We discard types longer
than the common upper bound before choosing a chart. This gives the same
positive scale throughout all the rounds of an epoch, including when the set
of relative sites changes after every profile replacement.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Hecke Set MeasureTheory Filter Packing
open scoped Topology Classical

variable {D : ℕ}

/-- The catalog radius measures exactly half of the distance between its two lifted endpoints. -/
theorem Catalog.SegmentType.dist_ends {I : Type*} [Fintype I] (s : Catalog.SegmentType I) :
    dist s.ends.1 s.ends.2 = 2*s.radius := by
  change dist (shiftTo s.center _) (shiftTo s.center _) = _
  rw [(shiftTo_isometry s.center).dist_eq,dist_productLine,s.unit,mul_one,
    show -s.radius-s.radius = -(2*s.radius) by ring,abs_neg,abs_of_nonneg (by linarith [s.positive])]

/-- Finite public geometric data chosen for one combining round. No field
coefficients, packet width, fan-in, cover level or profile histogram enter this list. -/
structure PreparedBins (D : ℕ) (S : Finset (HyperbolicHost (Cube D))) (h η : ℝ) where
  /-- Finite ordered type list. -/
  types : Finset (Catalog.SegmentType (Cube D))
  /-- One reserved public type provides an address for inactive cable descriptors. -/
  nonempty : types.Nonempty
  /-- Every prepared type is short at the common scale. -/
  short : ∀ t ∈ types, t.radius ≤ h
  /-- Every actual nonconstant cable of length at most `2h` appears at every level. -/
  represents : ∀ d (x y : SurfaceHost (Cube D) (d+1)),
    Catalog.relative d x ∈ S → Catalog.relative d y ∈ S → x ≠ y → dist x y ≤ 2*h →
    ∃ t ∈ types, Catalog.Realizes x y t.ends
  /-- The canonical chart at each prepared segment type. -/
  chart : ∀ t : types, BinChart D (Framed.relativeWindow (Cube D)) t.val.radius η
  /-- Even boundary representatives use the tie-resolved base tile. -/
  relative : ∀ t b, (chart t).center b ∈ Framed.relativeWindow (Cube D)
  /-- Every actual test is measurable, with Haar-null frontier. -/
  regular : ∀ (t : types) b, MeasurableSet ((chart t).code ⁻¹' {b}) ∧
    configurationLaw (productPositions (Cube D)) (Framed.speed t.val)
      (frontier ((chart t).code ⁻¹' {b})) = 0
  /-- Each signed direction action preserves the ideal bin masses. -/
  invariant : ∀ (t : types) j b,
    configurationLaw (productPositions (Cube D)) (Framed.speed t.val) ((chart t).code ⁻¹' {(chart t).perm j b}) =
    configurationLaw (productPositions (Cube D)) (Framed.speed t.val) ((chart t).code ⁻¹' {b})

/-- One common short scale works for every possible input catalog, even catalogs
arising from a different fan-in or an earlier stage in a physical epoch. -/
theorem exists_preparedBins {η : ℝ} (hη : 0 < η) :
    ∃ hMax > 0, ∀ h ∈ Ioc (0:ℝ) hMax, ∀ S : Finset (HyperbolicHost (Cube D)),
      Nonempty (PreparedBins D S h η) := by
  obtain ⟨hMax,hm,hbins⟩ := exists_binChart_subset (D := D) hη
  refine ⟨hMax,hm,?_⟩
  intro h hh S
  obtain ⟨V,hV,hcatalog⟩ := Catalog.finite_segments S.finite_toSet (2*h)
  let reserved : Catalog.SegmentType (Cube D) :=
    ⟨WithLp.toLp 2 (fun _ => UpperHalfPlane.I),PiLp.single 2 (fun _ => false) (1:ℂ),h,
      by rw [PiLp.norm_single,norm_one],hh.1⟩
  let V' := hV.toFinset.filter (fun t => t.radius ≤ h)
  let T := insert reserved V'
  have hshort (t) (ht : t ∈ T) : t.radius ≤ h := by
    rcases Finset.mem_insert.mp ht with he | he
    · subst t; exact le_rfl
    · exact (Finset.mem_filter.mp he).2
  let c₀ : HyperbolicHost (Cube D) := WithLp.toLp 2
    (fun _ => gammaSL 1 (toBaseTile UpperHalfPlane.I) • UpperHalfPlane.I)
  have hc₀ : c₀ ∈ Framed.relativeWindow (Cube D) := fun _ => toBaseTile_mem UpperHalfPlane.I
  have test (t : T) := hbins t.val.radius ⟨t.val.positive,(hshort t.val t.property).trans hh.2⟩
    (productPositions (Cube D)) (Framed.speed t.val) (Framed.window (Cube D)) Framed.window_compact
    (Framed.relativeWindow (Cube D)) Framed.relativeWindow_subset c₀ t.val.direction t.val.unit
  choose charts spec using test
  refine ⟨⟨T,Finset.insert_nonempty _ _,hshort,?_,charts,?_,fun t => (spec t).2.1,fun t => (spec t).2.2⟩⟩
  swap
  · intro t b
    rcases (spec t).1 b with hm | he
    · exact hm
    · simpa only [he] using hc₀
  intro d x y hx hy hne hxy
  obtain ⟨t,ht,hr⟩ := hcatalog d x y hx hy hne hxy
  have he := hr.choose_spec.2.2
  rw [t.dist_ends] at he
  exact ⟨t,Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hV.mem_toFinset.mpr ht,by linarith⟩),hr⟩

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- The positive minimum length used to bound the midpoint bit concentration exists
also when the prepared catalog is empty. -/
theorem PreparedBins.exists_minLength : ∃ δ > 0, ∀ t : B.types, δ ≤ 2*t.val.radius := by
  by_cases hn : Nonempty B.types
  · let U := B.types.image (fun t => 2*t.radius)
    have hu : U.Nonempty := (show B.types.Nonempty from ⟨hn.some.val,hn.some.property⟩).image _
    refine ⟨U.min' hu,?_,fun t => Finset.min'_le _ _ (Finset.mem_image_of_mem _ t.property)⟩
    obtain ⟨t,_,he⟩ := Finset.mem_image.mp (U.min'_mem hu)
    rw [←he]; linarith [t.positive]
  · exact ⟨1,zero_lt_one,fun t => (hn ⟨t⟩).elim⟩

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenFramedPacks
section
/-!
# Canonical placement and actual bin tags of a parallel pack

The source catalog records both lifts of each active input cable, using one
common integral translation for the two ends. The same sampled motion is
applied to all sites of a copy. The resulting physical placement is indexed
by exactly the bins appearing in the rational Hecke and deck mean.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Hecke Epoch Crossing Packing PackMotions
open scoped Classical

variable {D copies d n : ℕ} {P S : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → S) (shape : Active input active → Catalog.SegmentType (Cube D))
    (b : Active input active → Cube D → gamma 1)
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) d n)

/-- Physical segment records for the disjoint union of all copies with their individually
chosen whole-pack motions. -/
noncomputable def parallelData (c : (parallelPacks input).layout.Edge) :
    Option (CanonicalPlacement.Segment (Cube D → Deck d) S (relativeWindow (Cube D))) :=
  if h : active c.1 c.2 then
    let w : Active input active := ⟨c.1,c.2,h⟩
    some (record (shape w) (kind w) (b w) (ω c.1))
  else none

/-- The canonical bin of each cable in the parallel network is the exact sampled
bin counted by the arithmetic Hecke/deck mean. -/
theorem parallel_bin (r : S → ℝ) {η : ℝ} (C : ∀ s, BinChart D (relativeWindow (Cube D)) (r s) η) :
    CanonicalPlacement.bin r C (parallelPacks input) (parallelData input active kind shape b ω) =
      jointBin input (sampledBin input active (speed ∘ shape)
        (fun w x => (⟨kind w,(C (kind w)).code x⟩ : Σ k, Fin (C k).bins))
        (fun w => sourceFrame (shape w) (b w)) (fun w => movedCarry (shape w) (b w))) ω := by
  funext c
  by_cases hc : active c.1 c.2
  · simp [CanonicalPlacement.bin,parallelData,jointBin,sampledBin,hc]
    rfl
  · simp [CanonicalPlacement.bin,parallelData,jointBin,sampledBin,hc]

/-- The selected pack samples applied to the original sites of the input copies. -/
noncomputable def movedOld (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n))
    (v : (parallelPacks input).layout.Site) : SurfaceHost (Cube D) d :=
  sampleMove (ω v.1) (sites v.1 v.2)

/-- On sufficiently deep covers the chart records of all copies realize the actual moved
sites and preserve true quotient lengths. The depth threshold is selected before the
motion words, deck labels, catalog, and network. -/
theorem parallel_realizes (R : ℝ) (hR : 0 ≤ R) :
    ∃ l, ∀ d ≥ l, ∀ n copies {P : Type} {bits : P → ℕ} (input : Fin copies → Pack D P bits K)
      (active : ∀ i, (input i).layout.Edge → Bool)
      (kind : Active input active → S) (shape : Active input active → Catalog.SegmentType (Cube D))
      (b : Active input active → Cube D → gamma 1) (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) d n)
      (r : S → ℝ) (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n)),
      (∀ w, (shape w).radius = r (kind w)) → (∀ w, 2*(shape w).radius ≤ R) →
      (∀ w : Active input active, productProjection _ (translatePoint (b w) (shape w).ends.1) =
        sites w.1 ((input w.1).layout.src w.2.val)) →
      (∀ w : Active input active, productProjection _ (translatePoint (b w) (shape w).ends.2) =
        sites w.1 ((input w.1).layout.dst w.2.val)) →
      CanonicalPlacement.Realizes r (parallelPacks input) (parallelData input active kind shape b ω)
        (movedOld input ω sites) (tileProject (d := d)) := by
  obtain ⟨l,hl⟩ := eventually_length (I := Cube D) R hR
  refine ⟨l,?_⟩
  intro d hd n copies P bits input active kind shape b ω r sites hk hr hs ht
  have get {c : (parallelPacks input).layout.Edge} {y}
      (hy : parallelData input active kind shape b ω c = some y) :
      ∃ h : active c.1 c.2, let w : Active input active := ⟨c.1,c.2,h⟩
        y = record (shape w) (kind w) (b w) (ω c.1) := by
    by_cases h : active c.1 c.2
    · exact ⟨h,(Option.some.inj (by simpa [parallelData,h] using hy)).symm⟩
    · simp [parallelData,h] at hy
  constructor
  · intro c y hy
    obtain ⟨h,rfl⟩ := get hy
    let w : Active input active := ⟨c.1,c.2,h⟩
    have he := projects (shape w) (kind w) (b w) (ω c.1) true
    simp only [ite_true] at he
    rw [hs w] at he
    change tileProject _ (endpoint _ _ (r (kind w)) true) = _
    rw [← hk w]
    exact he
  · intro c y hy
    obtain ⟨h,rfl⟩ := get hy
    let w : Active input active := ⟨c.1,c.2,h⟩
    have he := projects (shape w) (kind w) (b w) (ω c.1) false
    simp only [Bool.false_eq_true,ite_false] at he
    rw [ht w] at he
    change tileProject _ (endpoint _ _ (r (kind w)) false) = _
    rw [← hk w]
    exact he
  · intro c y hy
    obtain ⟨h,rfl⟩ := get hy
    let w : Active input active := ⟨c.1,c.2,h⟩
    have he := hl d hd n (shape w) (b w) (ω c.1) (hr w)
    rw [hs w,ht w,hk w] at he
    exact he

end Shortening.Framed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenFramedPublicPlacement
section
/-!
# The sampled canonical placements implement the finite iteration pattern

The motion table is indexed by the permutation and Hecke words. The seed
table is indexed by the relative class and its bin. Neither table depends
on the output level, the number of input records, or the deck post-shift.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Hecke Epoch Crossing Packing PackMotions CombiningStep
open scoped Classical

variable {D n : ℕ} {S : Type} [Fintype S] (r : S → ℝ) {η : ℝ}
    (C : ∀ s, BinChart D (relativeWindow (Cube D)) (r s) η)

/-- Finite public pattern for one round of actual frame and canonical-bin motions. -/
noncomputable def publicPattern (n : ℕ) : Catalog.Pattern (Cube D) D := by
  let e := Fintype.equivFin ((s : S) × Fin (C s).bins)
  exact samplePattern (Cube D) D n _ (fun k => (C (e.symm k).1).seed (e.symm k).2)

/-- The canonical public motion number of a permutation and its component words. -/
noncomputable def publicMoveCode (n : ℕ) :
    (Equiv.Perm (Cube D) × ProductSample (lattice 1) elliptic (Cube D) n) ≃ Fin (publicPattern r C n).moves :=
  sampleNames (Cube D) n

/-- The motion at this number acts by the selected sample’s permutation. -/
theorem publicMoveCode_perm (u : Equiv.Perm (Cube D) × ProductSample (lattice 1) elliptic (Cube D) n) :
    (publicPattern r C n).perm (publicMoveCode r C n u) = u.1 := by
  exact congrArg Prod.fst ((sampleNames (Cube D) n).symm_apply_apply u)

/-- Its component matrices are exactly the words used in the sampled histogram. -/
theorem publicMoveCode_matrix (u : Equiv.Perm (Cube D) × ProductSample (lattice 1) elliptic (Cube D) n) :
    (publicPattern r C n).matrix (publicMoveCode r C n u) = wordMatrix u.2 := by
  exact congrArg (fun v => wordMatrix v.2) ((sampleNames (Cube D) n).symm_apply_apply u)

/-- The relative public seed name, with the absolute deck name removed. -/
noncomputable def seedCode (n : ℕ) {T : Type} (a : CanonicalPlacement.Address r C T) :
    Fin (publicPattern r C n).bins := Fintype.equivFin _ a.2

/-- The enumerated chart table is the canonical seed at this actual bin. -/
theorem publicPattern_chart {T : Type} (a : CanonicalPlacement.Address r C T) :
    (publicPattern r C n).chart (seedCode r C n a) = CanonicalPlacement.chart r C a := by
  let e := Fintype.equivFin ((s : S) × Fin (C s).bins)
  change (C (e.symm (e a.2)).1).seed (e.symm (e a.2)).2 = (C a.2.1).seed a.2.2
  rw [e.symm_apply_apply]

variable {copies d m : ℕ} [NeZero D] {P : Type} {bits : P → ℕ} {K : Type*} [Field K]
    (input : Fin copies → Pack D P bits K)
    (data : (parallelPacks input).layout.Edge → Option
      (CanonicalPlacement.Segment (Cube D → Deck (d+1)) S (relativeWindow (Cube D))))
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1+2*n))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

/-- Produce the public placement certificate needed by the catalog recursion, for any
physical placement built from the checked sampled sites and canonical seed projections. -/
noncomputable def publicPlacementForBin (bin : (parallelPacks input).layout.Edge →
    Option (CanonicalPlacement.Address r C (Cube D → Deck (d+1)))) (initial : Finset (HyperbolicHost (Cube D)))
    (lifts : ∀ i, (input i).layout.Site → HyperbolicHost (Cube D))
    (hlift : ∀ i v, productProjection (d+1+2*n) (lifts i v) = sites i v)
    (hcatalog : ∀ i v, Catalog.normalize (lifts i v) ∈ initial)
    (g : Placement (m := m) (parallelPacks input) bin
      (CanonicalPlacement.perm r C) (Cube D) (SurfaceHost (Cube D) (d+1)))
    (hold : g.old = movedOld input ω sites)
    (hchart : g.chart = CanonicalPlacement.chart r C)
    (hproject : g.project = fun a => tileProject a.1) :
    Catalog.PublicPlacement (publicPattern r C n) initial (parallelPacks input)
      bin (CanonicalPlacement.perm r C) d g := by
  exact
    { copyMotion := fun v => publicMoveCode r C n ((ω v.1).1,(ω v.1).2.1)
      oldLift := fun v => lifts v.1 v.2
      oldDeck := fun v => deckRep (ω v.1).2.2
      oldType := fun v => hcatalog v.1 v.2
      moved := fun v => by
        rw [hold]; change sampleMove (ω v.1) (sites v.1 v.2) = _
        rw [← hlift v.1 v.2]
        rw [publicMoveCode_perm,publicMoveCode_matrix]
        exact sampleMove_projection (ω v.1) (lifts v.1 v.2)
      code := seedCode r C n
      chartEq := fun a => hchart ▸ (publicPattern_chart r C a).symm
      deck := fun a => deckRep a.1
      projects := fun a z => by rw [hproject]; rfl }

/-- Produce the public placement certificate needed by the catalog recursion, for any
physical placement built from the checked sampled sites and canonical seed projections. -/
noncomputable def publicPlacement (initial : Finset (HyperbolicHost (Cube D)))
    (lifts : ∀ i, (input i).layout.Site → HyperbolicHost (Cube D))
    (hlift : ∀ i v, productProjection (d+1+2*n) (lifts i v) = sites i v)
    (hcatalog : ∀ i v, Catalog.normalize (lifts i v) ∈ initial)
    (g : Placement (m := m) (parallelPacks input) (CanonicalPlacement.bin r C (parallelPacks input) data)
      (CanonicalPlacement.perm r C) (Cube D) (SurfaceHost (Cube D) (d+1)))
    (hold : g.old = movedOld input ω sites)
    (hchart : g.chart = CanonicalPlacement.chart r C)
    (hproject : g.project = fun a => tileProject a.1) :
    Catalog.PublicPlacement (publicPattern r C n) initial (parallelPacks input)
      (CanonicalPlacement.bin r C (parallelPacks input) data) (CanonicalPlacement.perm r C) d g :=
  publicPlacementForBin r C input sites ω _ initial lifts hlift hcatalog g hold hchart hproject

/-- An actual quotient site always has a lift. -/
theorem exists_site_lift {I : Type*} (d : ℕ) (x : SurfaceHost I d) :
    ∃ z : HyperbolicHost I, productProjection d z = x := by
  let z : HyperbolicHost I := WithLp.toLp 2 fun i => (x i).out
  refine ⟨z,?_⟩
  ext1 i
  exact Quotient.out_eq (x i)

/-- An input site's relative membership supplies the lifted membership used by
`publicPlacement`, for a single simultaneous choice on all retained sites. -/
theorem exists_catalog_site_lifts {I V : Type*} (d : ℕ)
    (initial : Finset (HyperbolicHost I)) (x : V → SurfaceHost I (d+1))
    (h : ∀ v, Catalog.relative d (x v) ∈ initial) :
    ∃ z : V → HyperbolicHost I, (∀ v, productProjection (d+1) (z v) = x v) ∧
      ∀ v, Catalog.normalize (z v) ∈ initial := by
  choose z hz using fun v => exists_site_lift (d+1) (x v)
  exact ⟨z,hz,fun v => by rw [← Catalog.relative_projection d,hz]; exact h v⟩

end Shortening.Framed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPreparedLabels
section
/-!
# Actual catalog labels, moved cable placement and mean coverage

Every positive short charged cable with endpoints in the current finite
relative site catalog has a common lift of its two endpoints. A single
sample moves all sites of each original pack. On sufficiently deep levels
the canonical charts then fit the physical sorted slots, and their sampled
bin means cover at least half the actual combined charged length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Set Filter
open scoped Classical Topology

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) {copies d n : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) d)

/-- The ordered relative segment and the integral tile lift of every actual active cable. -/
structure Labels where
  /-- The public index of the relative segment. -/
  kind : Active input active → B.types
  /-- One jointly chosen tile lift for both endpoints. -/
  lift : Active input active → Cube D → gamma 1
  src : ∀ w : Active input active, productProjection _ (translatePoint (lift w) (kind w).val.ends.1) =
    sites w.1 ((input w.1).layout.src w.2.val)
  dst : ∀ w : Active input active, productProjection _ (translatePoint (lift w) (kind w).val.ends.2) =
    sites w.1 ((input w.1).layout.dst w.2.val)
  length : ∀ w : Active input active,
    dist (sites w.1 ((input w.1).layout.src w.2.val)) (sites w.1 ((input w.1).layout.dst w.2.val)) =
      2*(kind w).val.radius

/-- The geometric catalog applies to every actual input pack in a combining step. -/
theorem exists_labels (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1))
    (hc : ∀ i v, Catalog.relative d (sites i v) ∈ S)
    (hn : ∀ w : Active input active, sites w.1 ((input w.1).layout.src w.2.val) ≠
      sites w.1 ((input w.1).layout.dst w.2.val))
    (hs : ∀ w : Active input active, dist (sites w.1 ((input w.1).layout.src w.2.val))
      (sites w.1 ((input w.1).layout.dst w.2.val)) ≤ 2*h) : Nonempty (Labels B input active sites) := by
  have H (w : Active input active) := B.represents d _ _ (hc w.1 _) (hc w.1 _) (hn w) (hs w)
  choose t ht b hb using H
  exact ⟨⟨fun w => ⟨t w,ht w⟩, b,fun w => (hb w).1,fun w => (hb w).2.1,
    fun w => (hb w).2.2.symm.trans (t w).dist_ends⟩⟩

/-- The absolute address of a charted relative midpoint is its selected tile even on a seam. -/
theorem tileProject_address (t : Cube D → Deck (d+1)) (c : HyperbolicHost (Cube D))
    (hc : c ∈ relativeWindow (Cube D)) : productTileName d (tileProject t c) = t := by
  funext i
  change ((toBaseTile (gammaSL 1 (deckRep t i) • c i))⁻¹ : Deck (d+1)) = t i
  have he : toBaseTile (c i) = 1 := (existsUnique_mem_planeTile 0 (c i)).unique (toBaseTile_mem _)
    (by simpa using hc i)
  rw [toBaseTile_smul,he,one_mul,QuotientGroup.mk_inv,inv_inv]
  exact QuotientGroup.out_eq' _

/-- One test chart, indexed by the full relative type and its direction bin. -/
abbrev Bin := Σ t : B.types, Fin (B.chart t).bins

/-- Old segment length at each relative type. -/
def length (t : B.types) := 2*t.val.radius

/-- The tag function underlying the actual finite sample distribution. -/
noncomputable def tag (kind : Active input active → B.types) (b : Active input active → Cube D → gamma 1) :=
  sampledBin (depth := d) (n := n) input active
    (fun w => speed (kind w).val) (fun w x => (⟨kind w,(B.chart (kind w)).code x⟩ : B.Bin))
    (fun w => sourceFrame (kind w).val (b w)) (fun w => movedCarry (kind w).val (b w))

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSegment
section
/-!
# Reading an oriented segment from its two public endpoint records

A single congruence level distinguishes all integral endpoint displacements in
the finite catalog. The two normalized site tags and the quotient of the low
tile addresses therefore identify a jointly lifted, distance-realizing segment.
This permits the geometric labels to be recovered after cables have been split
and sewn, when the stored records give only ordered site identifiers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Epoch Catalog PreparedBins PackMotions
open scoped Classical

variable {I : Type*} [Fintype I]

/-- Integral name of the tile containing a lifted point. -/
noncomputable def origin (x : HyperbolicHost I) : I → gamma 1 := (toTile x)⁻¹

/-- The integral tile displacement of the destination relative to the source. -/
noncomputable def displacement (s : SegmentType I) : I → gamma 1 :=
  (origin s.ends.1)⁻¹ * origin s.ends.2

omit [Fintype I] in
private theorem translate_comp (a b : I → gamma 1) (x : HyperbolicHost I) :
    translatePoint a (translatePoint b x) = translatePoint (a*b) x := by
  ext1 i
  change gammaSL 1 (a i) • (gammaSL 1 (b i) • x i) = gammaSL 1 (a i * b i) • x i
  rw [map_mul,mul_smul]

omit [Fintype I] in
private theorem origin_normalize (x : HyperbolicHost I) : translatePoint (origin x) (normalize x) = x := by
  ext1 i
  change gammaSL 1 ((toTile x i)⁻¹) • (gammaSL 1 (toTile x i) • x i) = x i
  rw [map_inv,inv_smul_smul]

/-- A fixed low residue determines every integral displacement in any given finite
table, including simultaneous displacement in all product factors. -/
theorem exists_separating_level {T : Type*} [Finite T] (v : T → I → gamma 1) :
    ∃ k, ∀ t u, (∀ i, (v t i : Deck k) = (v u i : Deck k)) → v t = v u := by
  let matrix (z : (T × T) × I) : Mat := split ((v z.1.1 z.2)⁻¹ * v z.1.2 z.2).val.val
  obtain ⟨k,hk⟩ := eventually_identity_on_compact (Set.finite_range matrix).isCompact
  refine ⟨k,fun t u h => funext fun i => ?_⟩
  let w := (v t i)⁻¹ * v u i
  have hw : (w : Deck k) = 1 := by
    change (↑((v t i)⁻¹ * v u i) : Deck k) = 1
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_inv,h i,inv_mul_cancel]
  have hmem : w ∈ (gamma k).subgroupOf (gamma 1) := (QuotientGroup.eq_one_iff w).mp hw
  have he := hk k le_rfl ⟨w.val,hmem⟩ (Set.mem_range_self (f := matrix) ((t,u),i))
  exact inv_mul_eq_one.mp (Subtype.ext he : w = 1)

/-- The fixed low-level table key of an oriented catalog segment. -/
noncomputable def key (k : ℕ) (s : SegmentType I) :
    HyperbolicHost I × HyperbolicHost I × (I → Deck k) :=
  (normalize s.ends.1,normalize s.ends.2,fun i => (displacement s i : Deck k))

/-- Key computed on the public records of a source and a destination site. -/
noncomputable def endpointKey {k d : ℕ} (hk : k ≤ d+1) (x y : SurfaceHost I (d+1)) :
    HyperbolicHost I × HyperbolicHost I × (I → Deck k) :=
  (relative d x,relative d y,fun i => deckReduction hk ((productAddress d x i)⁻¹ * productAddress d y i))

omit [Fintype I] in
private theorem reduced_origin (d : ℕ) (x : HyperbolicHost I) :
    productAddress d (productProjection (d+1) x) = reduceMove d (origin x) := rfl

/-- A real shortest segment has the key read from its endpoints, for every low window. -/
theorem key_of_realizes {k d : ℕ} (hk : k ≤ d+1) {x y : SurfaceHost I (d+1)}
    {s : SegmentType I} (h : Realizes x y s.ends) : key k s = endpointKey hk x y := by
  rcases h with ⟨a,rfl,rfl,_⟩
  apply Prod.ext
  · simp [key,endpointKey,relative_projection,normalize_translate]
  apply Prod.ext
  · simp [key,endpointKey,relative_projection,normalize_translate]
  funext i
  change (displacement s i : Deck k) = deckReduction hk (_⁻¹ * _)
  rw [productAddress_translate,productAddress_translate,reduced_origin,reduced_origin]
  simp only [Pi.mul_apply]
  rw [show ((reduceMove d a i * reduceMove d (origin s.ends.1) i)⁻¹ *
    (reduceMove d a i * reduceMove d (origin s.ends.2) i)) =
    (reduceMove d (origin s.ends.1) i)⁻¹ * reduceMove d (origin s.ends.2) i by group]
  change (↑((origin s.ends.1 i)⁻¹ * origin s.ends.2 i) : Deck k) =
    deckReduction hk ((↑(origin s.ends.1 i) : Deck (d+1))⁻¹ * ↑(origin s.ends.2 i))
  rw [map_mul,map_inv,QuotientGroup.mk_mul,QuotientGroup.mk_inv]
  rfl

/-- Segments with the same full normalized endpoint data differ only by one
integral translation. Their orientation and length agree. -/
private theorem congruent_ends {s t : SegmentType I}
    (hl : normalize s.ends.1 = normalize t.ends.1) (hr : normalize s.ends.2 = normalize t.ends.2)
    (hm : displacement s = displacement t) :
    let b := origin t.ends.1 * (origin s.ends.1)⁻¹
    translatePoint b s.ends.1 = t.ends.1 ∧ translatePoint b s.ends.2 = t.ends.2 := by
  let b := origin t.ends.1 * (origin s.ends.1)⁻¹
  change translatePoint b s.ends.1 = t.ends.1 ∧ translatePoint b s.ends.2 = t.ends.2
  have ends {x y : HyperbolicHost I} (hn : normalize x = normalize y)
      (ha : b * origin x = origin y) : translatePoint b x = y := by
    calc
      _ = translatePoint b (translatePoint (origin x) (normalize x)) := by rw [origin_normalize]
      _ = translatePoint (origin y) (normalize y) := by rw [translate_comp,ha,hn]
      _ = y := origin_normalize y
  refine ⟨ends hl (by simp [b,mul_assoc]),ends hr ?_⟩
  change origin t.ends.1 * (origin s.ends.1)⁻¹ * origin s.ends.2 = origin t.ends.2
  rw [mul_assoc,show (origin s.ends.1)⁻¹ * origin s.ends.2 = displacement t from hm]
  simp [displacement]

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Finite table entry at a normalized endpoint and low-displacement key. -/
noncomputable def lookup (k : ℕ) (u : HyperbolicHost (Cube D) × HyperbolicHost (Cube D) ×
    (Cube D → Deck k)) : Option B.types :=
  if hm : ∃ s : B.types, key k s.val = u then some hm.choose else none

private theorem lookup_correct_of_separates (k : ℕ)
    (hk : ∀ t u : B.types, (∀ i, (displacement t.val i : Deck k) = (displacement u.val i : Deck k)) →
      displacement t.val = displacement u.val) {d : ℕ} (hkd : k ≤ d+1) (x y : SurfaceHost (Cube D) (d+1))
    (hx : relative d x ∈ S) (hy : relative d y ∈ S) (hne : x ≠ y) (hlen : dist x y ≤ 2*h) :
    ∃ t : B.types, lookup B k (endpointKey hkd x y) = some t ∧ Realizes x y t.val.ends := by
  obtain ⟨v,hv,hr⟩ := B.represents d x y hx hy hne hlen
  let t : B.types := ⟨v,hv⟩
  have kt : key k t.val = endpointKey hkd x y := key_of_realizes hkd hr
  have found : ∃ s : B.types, key k s.val = endpointKey hkd x y := ⟨t,kt⟩
  let s := found.choose
  have eq : key k s.val = key k t.val := found.choose_spec.trans kt.symm
  have hm := hk s t fun i => congrFun (congrArg (fun z => z.2.2) eq) i
  obtain ⟨hl,hd⟩ := congruent_ends (congrArg Prod.fst eq) (congrArg (fun z => z.2.1) eq) hm
  let b := origin t.val.ends.1 * (origin s.val.ends.1)⁻¹
  obtain ⟨a,ha,he,hlen⟩ := hr
  refine ⟨s,by simp [lookup,found,s],a*b,?_,?_,?_⟩
  · rw [← translate_comp,hl]; exact ha
  · rw [← translate_comp,hd]; exact he
  · exact ((translatePoint_isometry b).dist_eq _ _).symm.trans (by rw [hl,hd]; exact hlen)

/-- The same distinguishing window recognizes coincident endpoints and recovers
joint lifts of all positive-length short cables. Identity is included as an extra
candidate in the finite separation argument, even for an empty segment catalog. -/
theorem exists_total_lookup_level :
    ∃ k, ∀ {d : ℕ} (hk : k ≤ d+1),
      (∀ x : SurfaceHost (Cube D) (d+1), lookup B k (endpointKey hk x x) = none) ∧
      ∀ x y : SurfaceHost (Cube D) (d+1), relative d x ∈ S → relative d y ∈ S →
        x ≠ y → dist x y ≤ 2*h → ∃ t : B.types,
        lookup B k (endpointKey hk x y) = some t ∧ Realizes x y t.val.ends := by
  let move : Option B.types → Cube D → gamma 1 := fun t => t.elim 1 fun u => displacement u.val
  obtain ⟨k,sep⟩ := exists_separating_level move
  refine ⟨k,fun {d} hk => ⟨?_,lookup_correct_of_separates B k (fun t u => sep (some t) (some u)) hk⟩⟩
  intro x
  have empty : ¬ ∃ s : B.types, key k s.val = endpointKey hk x x := by
    rintro ⟨s,he⟩
    have hn : normalize s.val.ends.1 = normalize s.val.ends.2 :=
      (congrArg Prod.fst he).trans (congrArg (fun z => z.2.1) he).symm
    have hd : displacement s.val = 1 := sep (some s) none fun i => by
      simpa [move,key,endpointKey] using congrFun (congrArg (fun z => z.2.2) he) i
    have hi : origin s.val.ends.1 = origin s.val.ends.2 := inv_mul_eq_one.mp hd
    have hab : s.val.ends.1 = s.val.ends.2 := by
      calc
        _ = translatePoint (origin s.val.ends.1) (normalize s.val.ends.1) := (origin_normalize _).symm
        _ = translatePoint (origin s.val.ends.2) (normalize s.val.ends.2) := by rw [hi,hn]
        _ = _ := origin_normalize _
    have hz := s.val.dist_ends
    rw [hab,dist_self] at hz
    linarith [s.val.positive]
  simp [lookup,empty]

/-- Reading just two endpoint records recovers an actual joint lift of every
active cable at every depth above the single finite distinguishing window. -/
theorem exists_lookup_level :
    ∃ k, ∀ {d : ℕ} (hk : k ≤ d+1) (x y : SurfaceHost (Cube D) (d+1)),
      relative d x ∈ S → relative d y ∈ S → x ≠ y → dist x y ≤ 2*h →
      ∃ t : B.types, lookup B k (endpointKey hk x y) = some t ∧ Realizes x y t.val.ends := by
  obtain ⟨k,hk⟩ := exists_total_lookup_level B
  exact ⟨k,fun h => (hk h).2⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochMotionEnergy
section
/-!
# Concentration of physical wire midpoints under one sampled pack motion

The move acts on the entire set of midpoints. Its tile fibers are uniformly
bounded by the covering degree and local path lifting. The simultaneous
factor permutation and deck posttranslation are included in the estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover Cover.Frame Epoch Hecke Finset
open scoped Classical

variable {I E : Type} [Fintype I] [Fintype E]

/-- Moving a distribution of records across a bijective renaming of tiles
preserves its concentration exactly. -/
theorem relabel_tile_concentration {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (e : S ≃ T) (a : E → S) (w : E → ℝ) :
    tileConcentration (tileMass (fun i => e (a i)) w) = tileConcentration (tileMass a w) := by
  classical
  have he (s : S) : tileMass (fun i => e (a i)) w (e s) = tileMass a w s := by simp [tileMass]
  unfold tileConcentration binEnergy
  rw [← Fintype.card_congr e, ← e.sum_comp (fun t => (tileMass (fun i => e (a i)) w t)^2)]
  simp_rw [he]

set_option maxHeartbeats 1200000 in
/-- Midpoint tile concentration of any single sampled motion, including its
component permutation and integral deck shifts. The multiplier depends on
the word depth and dimension, uniformly over all cover levels and inputs. -/
theorem sampleMove_nearby_tile_concentration (ρ : ℝ) (n : ℕ) :
    ∃ N : ℕ, ∀ d (s : PackSample (lattice 1) elliptic I (d+2) n)
      {E : Type} [Fintype E] (measured mid : E → SurfaceHost I (d+2+2*n)) (w : E → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, dist (measured i) (mid i) ≤ ρ) →
      tileConcentration (tileMass (fun i => productTileName (d+1) (sampleMove s (mid i))) w) ≤
        (N : ℝ) * tileConcentration (tileMass (fun i k => addressAt (d+2+2*n) (by omega) (measured i k)) w) := by
  classical
  obtain ⟨N,hN⟩ := rounding_load_bounds ρ n (Fintype.card I)
  refine ⟨N,?_⟩
  intro d s E _ measured mid w hw hdist
  let ι := (Fintype.equivFin I).symm
  let j := ι.trans s.1
  let before (i : E) (k : I) := addressAt (d+2+2*n) (by omega) (measured i k)
  let after (i : E) := productTileName (d+1) (sampleMove s (mid i))
  let center (i : E) (k : Fin (Fintype.card I)) := measured i (j k)
  let out := ι.symm.arrowCongr (Equiv.refl (Deck (d+2)))
  let inp := j.symm.arrowCongr (Equiv.refl (Deck (d+2+2*n)))
  let g (k : Fin (Fintype.card I)) := gammaSL 1 (s.2.2 (ι k)).out * wordMatrix s.2.1 (ι k)
  have hg (k) : Clears (g k) n := sample_clears s (ι k)
  have H := (hN d g hg w (fun z : E × Unit => w z.1) hw (fun z => ⟨hw z.1,le_rfl⟩)
    center (fun z k => mid z.1 (j k)) (fun z k => (PiLp.dist_apply_le _ _ (j k)).trans (hdist z.1))).2
  have H' : tileConcentration (tileMass (fun z : E × Unit => out (after z.1)) (fun z => w z.1)) ≤
      (N:ℝ) * Fintype.card Unit * tileConcentration (tileMass (fun i => inp (before i)) w) := H
  have hunit : tileMass (fun z : E × Unit => out (after z.1)) (fun z => w z.1) = tileMass (fun i => out (after i)) w := by
    funext t
    simp [tileMass,Fintype.sum_prod_type]
  rw [hunit] at H'
  calc
    _ = tileConcentration (tileMass (fun i => out (after i)) w) := (relabel_tile_concentration out after w).symm
    _ ≤ (N:ℝ) * Fintype.card Unit * tileConcentration (tileMass (fun i => inp (before i)) w) := H'
    _ = (N:ℝ) * tileConcentration (tileMass before w) := by
      simp only [Fintype.card_unique,Nat.cast_one,mul_one]
      exact congrArg ((N:ℝ) * ·) (relabel_tile_concentration inp before w)

/-- In particular this controls the concentration of the very same chosen
source midpoint before and after its pack motion. -/
theorem sampleMove_tile_concentration (n : ℕ) :
    ∃ N : ℕ, ∀ d (s : PackSample (lattice 1) elliptic I (d+2) n)
      {E : Type} [Fintype E] (mid : E → SurfaceHost I (d+2+2*n)) (w : E → ℝ), (∀ i, 0 ≤ w i) →
      tileConcentration (tileMass (fun i => productTileName (d+1) (sampleMove s (mid i))) w) ≤
        (N : ℝ) * tileConcentration (tileMass (fun i k => addressAt (d+2+2*n) (by omega) (mid i k)) w) := by
  obtain ⟨N,hN⟩ := sampleMove_nearby_tile_concentration (I := I) 0 n
  exact ⟨N,fun d s _ _ mid w hw => hN d s mid mid w hw (fun i => by simp)⟩

end Shortening.Framed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenWireCap
section
/-!
# The small wire-length cap is invariant across shortening rounds

The distance between the spatial chart and the corresponding geodesic at
radius `r` is at most `r` times the tangent norm. Thus the endpoint hook
and each interior cable stay within the old cap `2h` whenever the canonical
half-lengths lie in `[0,h]`. This same scale can be fixed before the epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Catalog CombiningStep
open scoped Classical

variable {I : Type*} [Fintype I]

/-- At every nonnegative radius, the chart-to-geodesic discrepancy costs
at most the radius times the full product tangent norm. -/
theorem product_hook_le_radius {r : ℝ} (hr : 0 ≤ r) (v : PiLp 2 (fun _ : I => ℂ)) :
    dist (productChart (r • v)) (productLine v r) ≤ r * ‖v‖ := by
  rw [← sq_le_sq₀ dist_nonneg (mul_nonneg hr (norm_nonneg _)), host_dist_sq, mul_pow,
    PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  apply pow_le_pow_left₀ dist_nonneg
  have hi : 0 ≤ r * ‖v i‖ := mul_nonneg hr (norm_nonneg _)
  have hpt : (r * ‖v i‖) • unitDirection (v i) = r • v i := by
    rw [mul_smul, norm_smul_unitDirection]
  change dist (tangentChart (r • v i)) (tangentLine (unitDirection (v i)) (r * ‖v i‖)) ≤ _
  rw [← hpt,tangentChart_hook _ (unitDirection_norm _) hi]
  exact sub_le_self _ (Real.arsinh_nonneg_iff.mpr hi)

variable {D : ℕ}

/-- Two sites in the Euclidean unit ball install at distance at most one
full original segment length. -/
theorem SeedChart.atSite_dist (c : SeedChart I D) (hr : 0 ≤ c.radius)
    {u v : EuclideanSpace ℝ (Fin D)} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    dist (c.atSite u) (c.atSite v) ≤ 2*c.radius := by
  unfold atSite
  rw [(shiftTo_isometry c.center).dist_eq]
  refine (productChart_dist_le _ _).trans ?_
  rw [dist_smul₀,c.axes.isometry.dist_eq,Real.norm_eq_abs,abs_of_nonneg hr]
  have hlen : dist u v ≤ 2 := (dist_le_norm_add_norm _ _).trans (by linarith)
  exact (mul_le_mul_of_nonneg_left hlen hr).trans_eq (mul_comm _ _)

/-- Bound the discrepancy at an actual physical terminal. -/
theorem SeedChart.atTerminal_dist (c : SeedChart I D) (hr : 0 ≤ c.radius) (u : Fin D × Bool) :
    dist (c.atTerminal u) (c.atSite (antipodalPosition u)) ≤ c.radius := by
  unfold atTerminal atSite
  rw [(shiftTo_isometry c.center).dist_eq,dist_comm]
  refine (product_hook_le_radius hr _).trans (mul_le_of_le_one_right hr ?_)
  rw [c.axes.norm_map]
  rcases u with ⟨i,b⟩
  cases b <;> simp [antipodalPosition]

variable [NeZero D] {m : ℕ} {K : Type*} [Field K] {P : Type*} {bits : P → ℕ}
variable {A : Type} [Fintype A] {Q : Type*} [PseudoMetricSpace Q]

/-- A single cap `2h` is preserved by every actual joint histogram. The
endpoint tolerance can always be narrowed to `min ν 1`, in which case the
hypothesis `η ≤ 4` holds independently of the paid identity. -/
theorem preserved_wire_cap (e : PaidIdentity K D m) (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (g : Placement (m := m) p bin perm I Q) {η h : ℝ} (hη : η ≤ 4)
    (fits : g.fits p bin perm positive h η)
    (hret : ∀ c, (bin c).isSome = true → dist (g.old (p.layout.src c)) (g.old (p.layout.dst c)) ≤ 2*h)
    (q : Counts e p bin perm) :
    ∀ c : (physical p bin perm e positive q).Edge, postMask p bin perm e positive q c = true →
      let N := physical p bin perm e positive q
      let z := g.postSites p bin perm e positive q
      dist (z (N.src c)) (z (N.dst c)) ≤ 2*h := by
  let t := SeedIntervals.partition p.layout bin perm m
  let b := SeedIntervals.bundle p.layout bin perm m positive
  let j := SeedIntervals.blocks p.layout bin perm m
  let G := seedNetwork e j (p := pieces (m := m) p bin perm) t b q
  let up := fun a v => (g.chart a).atSite ((G a).position v)
  let down := fun a v => g.project a (up a v)
  apply t.edge_bound G g.old down (fun c => (bin c.1).isSome)
  · intro c hc; exact hret _ hc
  · intro a u
    rw [← g.projects a u]
    refine (g.nonexpanding a _ _).trans ?_
    let c := g.chart a
    have hterm : (G a).position ((G a).attach u) = antipodalPosition ((b a).terminal u) :=
      e.profile_placedAt (j a) (q a).val ((b a).terminal u)
    change dist (g.lift a u) (c.atSite ((G a).position ((G a).attach u))) ≤ 2*h
    rw [hterm]
    have hnear := fits.2 a u
    have hh := c.atTerminal_dist (fits.1 a).1 ((b a).terminal u)
    have hfrac : (η/4) * c.radius ≤ c.radius :=
      mul_le_of_le_one_left (fits.1 a).1 (by linarith)
    exact (dist_triangle _ (c.atTerminal ((b a).terminal u)) _).trans
      ((add_le_add (hnear.trans hfrac) hh).trans (by linarith only [(fits.1 a).2]))
  · intro a x
    refine (g.nonexpanding a _ _).trans ?_
    exact ((g.chart a).atSite_dist (fits.1 a).1 ((G a).in_ball ((G a).src x)) ((G a).in_ball ((G a).dst x))).trans
      (mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num))

omit [Field K] [Fintype A] in
/-- Tightening the bin and hook tolerances preserves all conditions for the
original savings. -/
theorem CombiningStep.Placement.fits_mono (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (g : Placement (m := m) p bin perm I Q) {h h' ν ν' : ℝ}
    (hh : h ≤ h') (hν : ν ≤ ν') (fits : g.fits p bin perm positive h ν) :
    g.fits p bin perm positive h' ν' :=
  ⟨fun a => ⟨(fits.1 a).1, (fits.1 a).2.trans hh⟩, fun a u =>
    (fits.2 a u).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hν (by norm_num))
      (fits.1 a).1)⟩

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochSampleVariance
section
/-!
# The variance radius of the actual sampled bin counts

Splitting a tile count by relative direction, length and speed can only
decrease the sum of its squares. The absolute tile part of every sampled
active wire address equals the tile of its physically moved midpoint.
Thus the single-pack radius required by (6.2) is bounded by its old
midpoint concentration times the fixed motion-fiber constant.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Cover Cover.Frame Epoch Framed Hecke Packing PackMotions SeedIntervals Finset
open scoped Classical BorderVNP.Epoch.Cube


variable {D : ℕ} {P : Type} {bits : P → ℕ}

private theorem refined_tile_energy {T B : Type} [Fintype T] [DecidableEq T] [Fintype B]
    (N : Network D P bits) (mask : N.Edge → Bool) (tag : N.Edge → Option (T × B))
    (loc : {x : N.Edge // mask x = true} → T) (hm : ∀ x, (tag x).isSome = mask x)
    (ht : ∀ x : {x : N.Edge // mask x = true}, ∀ a, tag x.val = some a → loc x = a.1) :
    binEnergy (fun a => (count N tag a : ℝ)) ≤ binEnergy (tileMass loc (fun x => (N.width x.val : ℝ))) := by
  classical
  let f (t : T) (b : B) := (count N tag (t,b) : ℝ)
  have row (t : T) : (∑ b, f t b) = tileMass loc (fun x => (N.width x.val : ℝ)) t := by
    simp only [f,count_eq_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
    rw [sum_comm]
    let g (x : N.Edge) := ∑ b : B, if tag x = some (t,b) then (N.width x : ℝ) else 0
    change ∑ x, g x = _
    rw [← Fintype.sum_subtype_add_sum_subtype (fun x => mask x = true) g]
    have hz : (∑ x : {x : N.Edge // ¬mask x = true}, g x.val) = 0 := by
      apply sum_eq_zero
      intro x _
      have hn : tag x.val = none := by
        cases he : tag x.val with
        | none => rfl
        | some a => exact False.elim (x.property ((hm x.val).symm.trans (by simp [he])))
      simp [g,hn]
    rw [hz,add_zero]
    apply sum_congr rfl
    intro x _
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ((hm x.val).trans x.property)
    rcases a with ⟨t',b'⟩
    by_cases h : t' = t <;> simp [g,ha,ht x _ ha,h]
  have hrow (t : T) : (∑ b, f t b ^ 2) ≤ (tileMass loc (fun x => (N.width x.val : ℝ)) t)^2 := by
    rw [← row,pow_two,sum_mul]
    apply sum_le_sum
    intro b _
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := f t) (fun _ _ => Nat.cast_nonneg _) (mem_univ b))
      (Nat.cast_nonneg _)
  unfold binEnergy
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun t _ => hrow t

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) {copies d n : ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → B.types) (lift : Active input active → Cube D → gamma 1)

/-- The particular midpoint carried by a catalogued active wire, in its source
quotient. Translating the whole lifted geodesic by the wire's common tile lift
preserves its midpoint and both oriented endpoints. -/
noncomputable def labelMidpoint (w : Active input active) : SurfaceHost (Cube D) d :=
  productProjection _ (translatePoint (lift w) (kind w).val.center)

private theorem shift_line_zero {I : Type*} (x : HyperbolicHost I) (v : PiLp 2 (fun _ : I => ℂ)) :
    shiftTo x (productLine v 0) = x := by
  refine (congrArg (shiftTo x) ?_).trans (shiftTo_chart_zero x)
  ext1 i
  change tangentLine (unitDirection (v i)) (0 * ‖v i‖) = tangentChart 0
  simp [tangentLine]

/-- The absolute component of the actual finite sample bin is exactly the
tile name of the moved midpoint, including for a center on a seam. -/
theorem sample_midpoint_tile (w : Active input active)
    (s : PackSample (lattice 1) elliptic (Cube D) (d+2) n) :
    productTileName (d+1) (sampleMove s (labelMidpoint (d := d+2+2*n) B input active kind lift w)) =
      shiftedAddress s.2.2 (movedCarry (kind w).val (lift w) s.1 s.2.1) := by
  let t := shiftedAddress s.2.2 (movedCarry (kind w).val (lift w) s.1 s.2.1)
  let conf := configuration (kind w).val (lift w) s.1 s.2.1
  have H := projects_line (kind w).val (lift w) s 0
  change sampleMove s (productProjection _ (translatePoint (lift w)
    (shiftTo (kind w).val.center (productLine (kind w).val.direction 0)))) =
    tileProject t (shiftTo conf.1 (productLine conf.2 0)) at H
  rw [shift_line_zero,shift_line_zero] at H
  exact (congrArg (productTileName (d+1)) H).trans
    (tileProject_address t conf.1 (configuration_center (kind w).val (lift w) s.1 s.2.1))

set_option maxHeartbeats 1200000 in
/-- Relative-bin counts refine the physical moved midpoint tile counts. -/
theorem tag_refines_midpoints (i : Fin copies) (s : PackSample (lattice 1) elliptic (Cube D) (d+2) n) :
    binEnergy (fun a => (count (input i).layout (B.tag (d := d+2) (n := n) input active kind lift i s) a : ℝ)) ≤
    binEnergy (tileMass (fun x : {x : (input i).layout.Edge // active i x = true} =>
      productTileName (d+1) (sampleMove s (labelMidpoint (d := d+2+2*n) B input active kind lift ⟨i,x⟩)))
      (fun x => ((input i).layout.width x.val : ℝ))) := by
  classical
  let E := {x : (input i).layout.Edge // active i x = true}
  let mid (x : E) := labelMidpoint (d := d+2+2*n) B input active kind lift ⟨i,x⟩
  let loc (x : E) := productTileName (d+1) (sampleMove s (mid x))
  let w (x : E) := ((input i).layout.width x.val : ℝ)
  let tag := B.tag (d := d+2) (n := n) input active kind lift i s
  have hm (x) : (tag x).isSome = active i x := by
    by_cases hx : active i x = true
    · simp [tag,PreparedBins.tag,sampledBin,hx]
    · simp [tag,PreparedBins.tag,sampledBin,Bool.eq_false_iff.mpr hx]
  have ht (x : E) (a) (ha : tag x.val = some a) : loc x = a.1 := by
    have hs := sample_midpoint_tile (d := d) (n := n) B input active kind lift ⟨i,x⟩ s
    have he := Option.some.inj (by simpa [tag,PreparedBins.tag,sampledBin,x.property] using ha)
    exact hs.trans (congrArg Prod.fst he)
  exact refined_tile_energy (input i).layout (active i) tag loc hm ht

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPreparedMidpoints
section
/-!
# Midpoint addresses for the actual prepared placements

The midpoint of a classified cable is the projection of its sampled chart
center in its own tile. The fitted placement preserves its endpoint distance,
so projection gives the required bound by half its true length. The same
tie-resolved tile test identifies the centers of the replacement seeds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Set
open scoped Classical

variable {D : ℕ} [NeZero D] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) {copies d n m : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) ((d+1)+2*n))
    (L : Labels B input active sites)
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

omit [NeZero D] in
private theorem dist_center_src {c : HyperbolicHost (Cube D)} {v : Direction D ℂ} {r : ℝ}
    (hv : ‖v‖ = 1) (hr : 0 ≤ r) : dist c (endpoint c v r true) = r := by
  have hz : productLine (-v) 0 = productChart 0 := by
    ext1 i
    change tangentLine _ (0 * _) = tangentChart 0
    simp [tangentLine]
  calc
    _ = dist (shiftTo c (productLine (-v) 0)) (shiftTo c (productLine (-v) r)) := by
      rw [hz,shiftTo_chart_zero]; rfl
    _ = r := by rw [(shiftTo_isometry c).dist_eq,dist_productLine,zero_sub,abs_neg,abs_of_nonneg hr,norm_neg,hv,mul_one]

/-- The midpoint and address hypotheses of the two physical epoch bounds hold for
every sampled placement, with the same midpoint for its record and concentration counts. -/
theorem physical_midpoints :
    let mb := B.tag (d := d+1) (n := n) input active L.kind L.lift
    let bin := jointBin input mb ω
    let p := parallelPacks input
    let perm := CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart (T := Cube D → Deck (d+1))
    ∀ (g : Placement (m := m) p bin perm (Cube D) (SurfaceHost (Cube D) (d+1))),
      g.old = movedOld input ω sites →
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart →
      g.project = (fun a => tileProject a.1) →
      ∃ (oldMid : p.layout.Edge → SurfaceHost (Cube D) (d+1))
        (addr : p.layout.Edge → (Cube D → Deck (d+1)) × B.Bin),
        (∀ c a, bin c = some a → addr c = a ∧ a.1 = productTileName d (oldMid c) ∧
          dist (oldMid c) (g.old (p.layout.src c)) ≤ dist (g.old (p.layout.src c)) (g.old (p.layout.dst c))/2) ∧
        ∀ a, (perm 0 a).1 = productTileName d (g.project a (g.chart a).center) := by
  intro mb bin p perm g hold hchart hproject
  let shape := fun w : Active input active => (L.kind w).val
  let data := parallelData input active L.kind shape L.lift ω
  let r := fun t : B.types => t.val.radius
  have hbins : CanonicalPlacement.bin r B.chart p data = bin :=
    parallel_bin input active L.kind shape L.lift ω r B.chart
  let mid := fun c : p.layout.Edge => match data c with
    | some y => tileProject y.tile y.center
    | none => surfaceMidpoint (g.old (p.layout.src c)) (g.old (p.layout.dst c))
  let reserve : B.types := ⟨B.nonempty.choose,B.nonempty.choose_spec⟩
  let fallback : B.Bin := ⟨reserve,(B.chart reserve).code (reserve.val.center,reserve.val.direction)⟩
  let addr := fun c : p.layout.Edge => (bin c).getD (productTileName d (mid c),fallback)
  refine ⟨mid,addr,?_,?_⟩
  · intro c a ha
    refine ⟨by simp [addr,ha],?_⟩
    have he := congrFun hbins c
    rw [ha] at he
    change (data c).map (CanonicalPlacement.address r B.chart) = some a at he
    cases hd : data c with
    | none => simp [hd] at he
    | some y =>
      have hy : CanonicalPlacement.address r B.chart y = a := Option.some.inj (by simpa [hd] using he)
      subst a
      have hm : mid c = tileProject y.tile y.center := by simp [mid,hd]
      rw [hm]
      refine ⟨(tileProject_address y.tile y.center y.mem).symm,?_⟩
      have hs : tileProject y.tile (endpoint y.center y.direction (r y.kind) true) = g.old (p.layout.src c) := by
        by_cases hc : active c.1 c.2
        · let w : Active input active := ⟨c.1,c.2,hc⟩
          have hey : record (shape w) (L.kind w) (L.lift w) (ω c.1) = y :=
            Option.some.inj (by simpa [data,parallelData,hc,w] using hd)
          subst y
          rw [hold]
          have hproj := projects (shape w) (L.kind w) (L.lift w) (ω c.1) true
          simp only [ite_true] at hproj
          rw [L.src w] at hproj
          exact hproj
        · simp [data,parallelData,hc] at hd
      rw [g.bin_length _ _ ha,hchart,← hs]
      calc
        _ ≤ dist y.center (endpoint y.center y.direction (r y.kind) true) := tileProject_nonexpanding _ _ _
        _ = r y.kind := dist_center_src y.norm y.kind.val.positive.le
        _ = _ := by change r y.kind = 2*r y.kind/2; ring
  · intro a
    rw [hproject,hchart]
    exact (tileProject_address a.1 _ (B.relative a.2.1 a.2.2)).symm

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPreparedMean
section
/-!
# The norm of the sampled bin mean for prepared segment types

Uniform post-translation divides the total active width equally among tiles.
The shortest prepared length then bounds this width by the normalized
charged length. The resulting multiplier is fixed before the cover level,
the fan-in and the sampled motions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions Set Filter
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) {copies d n : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (kind : Active input active → B.types) (b : Active input active → Cube D → gamma 1)

/-- Each tagged relative classifier fiber is either a regular bin of its type
or the empty set when the two public type indices differ. -/
theorem measurable_catalogCode (t : B.types) (u : B.Bin) :
    MeasurableSet ((fun x => (⟨t,(B.chart t).code x⟩ : B.Bin)) ⁻¹' {u}) := by
  rcases u with ⟨u,b⟩
  by_cases he : t = u
  · subst u
    simpa only [Set.preimage,mem_singleton_iff,Sigma.mk.inj_iff,heq_eq_eq,true_and] using (B.regular t b).1
  · have hf : (fun x => (⟨t,(B.chart t).code x⟩ : B.Bin)) ⁻¹' {⟨u,b⟩} = ∅ := by
      ext x
      simp [Sigma.ext_iff,he]
    rw [hf]; exact MeasurableSet.empty

set_option maxHeartbeats 600000 in
/-- The true mean norm bound for the chosen whole-pack sample, directly in terms
of the charged length of the actual measured union of input sites. -/
theorem tag_mean_norm {δ : ℝ} (hδ : 0 < δ) (hmin : ∀ t : B.types, δ ≤ B.length t)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) d n)
    (hl : ∀ w : Active input active, ∀ s : PackSample (lattice 1) elliptic (Cube D) d n,
      dist (sampleMove s (sites w.1 ((input w.1).layout.src w.2.val)))
        (sampleMove s (sites w.1 ((input w.1).layout.dst w.2.val))) = B.length (kind w)) :
    let mb := B.tag (d := d) (n := n) input active kind b
    Real.sqrt (Fintype.card (Cube D → Deck d)) * Real.sqrt (binEnergy (binMean input mb (sampleProb d n))) ≤
      δ⁻¹ * (chargedLength (parallelPacks input).layout (movedOld input ω sites)
        (fun c => (jointBin input mb ω c).isSome) / copies) := by
  intro mb
  have H := sampledBinMean_norm_le_chargedLength (I := Cube D) (B := B.Bin) (depth := d) (n := n) (Q := SurfaceHost (Cube D) d) input active (fun w => speed (kind w).val)
    (fun w x => (⟨kind w,(B.chart (kind w)).code x⟩ : B.Bin))
    (fun w => sourceFrame (kind w).val (b w)) (fun w => movedCarry (kind w).val (b w))
    (fun w => B.measurable_catalogCode (kind w))
    (fun i s v => sampleMove s (sites i v)) ω (fun w => B.length (kind w)) hδ (fun w => hmin (kind w)) hl
  dsimp only [mb,tag,movedOld]
  rw [inv_mul_eq_div]
  exact H

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end
