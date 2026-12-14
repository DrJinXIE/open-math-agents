-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0153x2
import OAI.Fused.B0060x3
import OAI.Fused.B0083
import OAI.Fused.B0103x4
import OAI.Fused.B0107x0
import OAI.Fused.B0026
import OAI.Fused.B0021
import Mathlib.MeasureTheory.Measure.Real
import OAI.Fused.B0018
import OAI.Fused.B0061x1
import OAI.Fused.B0137
import OAI.Computability.VPVNP.RAMTapeSuccessorRecord

-- SOURCE OAI.Computability.BorderVNP.ShortenAddressQuotient
section
/-!
# Combining seeds in the quotient host

The old sites live in the quotient. For each seed we lift its endpoint slots
in a common neighborhood of the canonical crossing. Separate slots at a single
old site may use different lifts. Projecting the inserted profile back to the
quotient does not increase any interior or hook distance.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {Q : Type*} [PseudoMetricSpace Q]
variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- A nonexpanding projection does not increase interior wire lengths. -/
theorem placedCost_project (G : Network D P bits) (sites : G.Site → HyperbolicHost I)
    (π : HyperbolicHost I → Q) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y) :
    placedCost G (π ∘ sites) ≤ placedCost G sites :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (hπ _ _) (Nat.cast_nonneg _)

/-- A separate lift of every old endpoint bounds the corresponding hook. -/
theorem hookCost_project [Fintype P] (G : Network D P bits) (sites : G.Site → HyperbolicHost I)
    (π : HyperbolicHost I → Q) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (old : P → Q) (lifts : P → HyperbolicHost I) (hl : ∀ i, π (lifts i) = old i) :
    hookCost G (π ∘ sites) old ≤ hookCost G sites lifts := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← hl i]
  exact hπ _ _

variable {m : ℕ} {K : Type*} [Field K] {A : Type} [Fintype A]

/-- Actual charged length after projecting each seed's inserted sites into the quotient. -/
noncomputable def combinedQuotientLength (e : PaidIdentity K D m) (j : A → ℕ)
    (p : Pack D P bits K) (t : AddressPartition p.layout A)
    (b : ∀ a, Bundle p.layout (t.part a) (j a * m))
    (old : p.layout.Site → Q) (charged : p.layout.Edge → Bool)
    (π : A → HyperbolicHost I → Q) (charts : A → SeedChart I D) (q : ProfileCounts e j) : ℝ :=
  let nets := seedNetwork e j t b q
  let atSeed := fun a v => π a ((charts a).atSite ((nets a).position v))
  chargedLength ((p.layout.cut t.selected).sew (t.parallel nets))
    (Sum.elim old (t.parallelSites nets atSeed)) (profileCharges p.layout t.selected _ charged)

/-- All profiles save the same fraction of the matched length in the quotient.
The original segment lengths are measured there. The only lifts needed are
the individual hook endpoints for each seed. -/
theorem quotient_combining_saving (e : PaidIdentity K D m) (hD : 0 < D) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ {Q : Type*} [PseudoMetricSpace Q] {P : Type*} {bits : P → ℕ}
      (p : Pack D P bits K) {A : Type} [Fintype A] (t : AddressPartition p.layout A)
      (j : A → ℕ) (b : ∀ a, Bundle p.layout (t.part a) (j a*m))
      (old : p.layout.Site → Q) (charged : p.layout.Edge → Bool)
      (π : A → HyperbolicHost I → Q) (charts : A → SeedChart I D)
      (lifts : ∀ a, p.layout.CutPorts (t.part a) → HyperbolicHost I),
      (∀ a x y, dist (π a x) (π a y) ≤ dist x y) →
      (∀ a u, π a (lifts a u) = oldEndpoint p.layout (t.part a) old u) →
      (∀ a, (charts a).radius ∈ Set.Icc (0 : ℝ) h) →
      (∀ a c, c ∈ t.part a → charged c = true) →
      (∀ a (c : ↥(t.part a)), dist (old (p.layout.src c.val)) (old (p.layout.dst c.val)) =
        2*(charts a).radius) →
      (∀ a u, dist (lifts a u) ((charts a).atTerminal ((b a).terminal u)) ≤ ν/4*(charts a).radius) →
      ∀ q : ProfileCounts e j, combinedQuotientLength e j p t b old charged π charts q ≤
        chargedLength p.layout old charged - (ν/2) * ∑ a, selectedLength p.layout old (t.part a) := by
  obtain ⟨ν,hν,budget⟩ := e.profile_uniform_saving hD hm
  obtain ⟨h,hh,placeBound⟩ := place_profile_saving (I := I) hν
  refine ⟨ν,hν,h,hh,?_⟩
  intro Q _ P bits p A _ t j b old charged π charts lifts hπ hlift hr hc hlen hnear q
  let nets := seedNetwork e j t b q
  let up := fun a v => (charts a).atSite ((nets a).position v)
  let down := fun a => π a ∘ up a
  have hlocal (a : A) :
      placedCost (nets a) (down a) + hookCost (nets a) (down a) (oldEndpoint p.layout (t.part a) old) ≤
        (1-ν/2) * selectedLength p.layout old (t.part a) := by
    refine (add_le_add (placedCost_project _ _ (π a) (hπ a))
      (hookCost_project _ _ (π a) (hπ a) _ _ (hlift a))).trans ?_
    have hcost : (nets a).cost ≤ (1-ν) * ∑ u : p.layout.CutPorts (t.part a),
        (p.layout.cutWidths (t.part a) u : ℝ) := by
      rw [(b a).hookWidth, Nat.cast_mul]
      change (e.profile (j a) (q a).val).cost ≤ _
      convert budget (j a) (q a).val (profileCounts_total e j q a) using 1
      ring
    have hnear' (u : p.layout.CutPorts (t.part a)) : dist (lifts a u)
        (shiftTo (charts a).center (productLine ((charts a).axes ((nets a).position ((nets a).attach u)))
          (charts a).radius)) ≤ ν/4*(charts a).radius := by
      have hpos : (nets a).position ((nets a).attach u) = antipodalPosition ((b a).terminal u) :=
        e.profile_placedAt (j a) (q a).val ((b a).terminal u)
      rw [hpos]
      exact hnear a u
    have hx := placeBound (charts a).radius (hr a) (nets a) (charts a).axes (charts a).center
      (lifts a) hcost hnear'
    let V := ∑ u : p.layout.CutPorts (t.part a), (p.layout.cutWidths (t.part a) u : ℝ)
    have hraw : placedCost (nets a) (up a) + hookCost (nets a) (up a) (lifts a) ≤
        (1-ν/2) * (charts a).radius * V := hx
    rw [(b a).selectedLength_eq old (charts a).radius (hlen a)]
    exact hraw.trans_eq (mul_assoc _ _ _)
  change chargedLength ((p.layout.cut t.selected).sew (t.parallel nets))
    (Sum.elim old (t.parallelSites nets down)) (profileCharges p.layout t.selected _ charged) ≤ _
  apply (t.chargedLength_parallel old nets down charged hc).le.trans
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ => hlocal a
  rw [← Finset.mul_sum] at hsum
  linarith only [hsum]

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCombiningStep
section
/-!
# The exact combining operation and its length estimate

Starting with the union of the moved input packs, sort and split its charged
cables into pools, insert all physical histogram networks at once, and sum
over the public profile tuples. The resulting sewn networks satisfy the
first line of (6.3) when the finite motion estimates hold. All old distances
are measured in the quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch SeedIntervals
open scoped BigOperators Classical

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (e : PaidIdentity K D m) (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool)

/-- The exact refinement into consecutive intervals, before inserting profiles. -/
noncomputable def pieces : Pack D P bits K :=
  ⟨layout p.layout bin perm m, p.layout.bandTables (label p.layout bin perm m) p.table⟩

/-- Public count tuple for the actual matched multiplicities. -/
abbrev Counts := ProfileCounts e (blocks p.layout bin perm m)

/-- Physical output of the combining step indexed by the profile tuple. -/
noncomputable def output (first : Fin D × Bool) (q : Counts e p bin perm) : Pack D P bits K :=
  seedOutput e (blocks p.layout bin perm m) (p := pieces (m := m) p bin perm)
    (partition p.layout bin perm m) (bundle p.layout bin perm m positive) first q

/-- Subdivision and all profile insertions together preserve the full pack tensor. -/
theorem exact_sum (first : Fin D × Bool) (x : Ports bits) :
    p.tensor x = ∑ q : Counts e p bin perm, (output e p bin perm positive first q).tensor x := by
  refine (p.layout.value_bands (label p.layout bin perm m) p.table x).symm.trans ?_
  exact sum_seedOutputs e _ (p := pieces (m := m) p bin perm)
    (partition p.layout bin perm m) (bundle p.layout bin perm m positive) first x

/-- Continue an adaptive profile transcript after the deterministic interval split. -/
noncomputable def history (first : Fin D × Bool) (next : ∀ q : Counts e p bin perm,
    History (output e p bin perm positive first q)) : History p :=
  History.refinePack (q := pieces (m := m) p bin perm)
    (fun x => (p.layout.value_bands (label p.layout bin perm m) p.table x).symm) <|
    .step (combineSeeds e _ (p := pieces (m := m) p bin perm) (partition p.layout bin perm m)
      (bundle p.layout bin perm m positive) first) (fun i => next ((Fintype.equivFin _).symm i))

variable (I : Type*) [Fintype I] (Q : Type*) [PseudoMetricSpace Q]

/-- Public placements of the moved inputs and of the canonical seed crossings.
Only the selected slots of a single seed have to be lifted together. -/
structure Placement where
  /-- Actual quotient sites of all input vertices. -/
  old : p.layout.Site → Q
  /-- A tangent chart for each matched crossing. -/
  chart : A → SeedChart I D
  /-- Projection of each lifted neighborhood back into the quotient host. -/
  project : A → HyperbolicHost I → Q
  /-- Endpoint lifts in this seed's neighborhood. -/
  lift : ∀ a, (layout p.layout bin perm m).CutPorts ((partition p.layout bin perm m).part a) →
    HyperbolicHost I
  /-- Projecting a cable never increases its length. -/
  nonexpanding : ∀ a u v, dist (project a u) (project a v) ≤ dist u v
  /-- Each local lift projects to its own old slot at its actual site. -/
  projects : ∀ a u, project a (lift a u) =
    oldEndpoint (layout p.layout bin perm m) ((partition p.layout bin perm m).part a) old u
  /-- Input bin addresses record the actual common segment length. -/
  bin_length : ∀ c a, bin c = some a → dist (old (p.layout.src c)) (old (p.layout.dst c)) = 2*(chart a).radius
  /-- Direction permutations do not change the length coordinate. -/
  invariant : ∀ i a, (chart (perm i a)).radius = (chart a).radius

variable {I Q}

/-- The quotient charged length of the combined pack before shortening. -/
noncomputable def Placement.input (g : Placement (m := m) p bin perm I Q) : ℝ :=
  chargedLength p.layout g.old (fun c => (bin c).isSome)

/-- The actual quotient charged length of the output associated with the specified counts. -/
noncomputable def Placement.result (g : Placement (m := m) p bin perm I Q) (q : Counts e p bin perm) : ℝ :=
  combinedQuotientLength e _ (pieces (m := m) p bin perm) (partition p.layout bin perm m)
    (bundle p.layout bin perm m positive) g.old (fun c => (bin c.1).isSome) g.project g.chart q

/-- Radius and endpoint tolerance in the common tangent charts. -/
def Placement.fits (g : Placement (m := m) p bin perm I Q) (h ν : ℝ) : Prop :=
  (∀ a, (g.chart a).radius ∈ Set.Icc (0 : ℝ) h) ∧
  ∀ a u, dist (g.lift a u) ((g.chart a).atTerminal ((bundle p.layout bin perm m positive a).terminal u)) ≤
    ν/4 * (g.chart a).radius

/-- Every actual output at a combining step obeys the first inequality of
(6.3). The matched-length saving, pool rounding, preservation of all tensors,
and quotient projection have all been accounted for on the concrete networks.
The two motion hypotheses are the mean coverage and the deviation in (6.2). -/
theorem normalized_length (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ {Q : Type*} [PseudoMetricSpace Q] {P : Type*} {bits : P → ℕ}
      (p : Pack D P bits K) {T B : Type} [Fintype T] [Fintype B]
      (bin : p.layout.Edge → Option (T × B)) (perm : Fin D → Equiv.Perm (T × B))
      (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I Q),
      g.fits p bin perm positive h ν → ∀ copies : ℝ, 0 < copies →
      ∀ (mean : T × B → ℝ) (err : ℝ),
      (g.input p bin perm / copies) / 2 ≤ matchedLength perm (fun a => 2*(g.chart a).radius) mean →
      Real.sqrt (Fintype.card T) *
        Real.sqrt (binEnergy (fun a => (count p.layout bin a : ℝ) / copies - mean a)) ≤ err →
      ∀ q : Counts e p bin perm, g.result e p bin perm positive q / copies ≤
        (1 - (ν/2)/2) * (g.input p bin perm / copies) +
        (ν/2) * ((D : ℝ) * ((2*h) * (Real.sqrt (Fintype.card B) * err))) +
        (ν/2) * ((∑ a, (2*(g.chart a).radius) * (D*m : ℕ)) / copies) := by
  obtain ⟨ν,hν,h,hh,hsave⟩ := quotient_combining_saving (I := I) e
    (Nat.pos_of_ne_zero (NeZero.ne D)) hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro Q _ P bits p T B _ _ bin perm positive g fits copies hk mean err hmean hdev q
  let t := partition p.layout bin perm m
  let b := bundle p.layout bin perm m positive
  let l := fun a : T × B => 2*(g.chart a).radius
  have hl (a : T × B) : 0 ≤ l a ∧ l a ≤ 2*h :=
    ⟨mul_nonneg (by norm_num) (fits.1 a).1, mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num)⟩
  have hinv (i : Fin D) (a) : l (perm i a) = l a := by dsimp [l]; rw [g.invariant i a]
  have charged (a) (c) (hc : c ∈ t.part a) : (bin c.1).isSome = true := by
    have he := bin_selected p.layout bin perm m (a := a) ⟨c,hc⟩
    rw [he]; rfl
  have lengths (a) (c : ↥(t.part a)) : dist (g.old (p.layout.src c.val.1)) (g.old (p.layout.dst c.val.1)) =
      2*(g.chart a).radius := (g.bin_length _ _ (bin_selected p.layout bin perm m c)).trans (hinv _ _)
  have raw := hsave (pieces (m := m) p bin perm) t _ b g.old (fun c => (bin c.1).isSome)
    g.project g.chart g.lift g.nonexpanding g.projects fits.1 charged lengths fits.2 q
  have hsel := (t.selectedLength_sum g.old).symm.trans
    (SeedIntervals.selectedLength_eq p.layout bin perm m g.old l g.bin_length hinv)
  have hraw : g.result e p bin perm positive q ≤ g.input p bin perm - (ν/2) *
      (∑ a, l a * pooledBits m (fun d => count p.layout bin (perm d a))) := by
    exact raw.trans_eq (congrArg₂ (fun x y : ℝ => x - (ν/2)*y)
      (p.layout.chargedLength_bands (label p.layout bin perm m) g.old (fun c => (bin c).isSome)) hsel)
  have hdiv := div_le_div_of_nonneg_right hraw hk.le
  rw [sub_div, mul_div_assoc] at hdiv
  simpa only [Fintype.card_fin] using normalized_length_saving perm l hl (by positivity) hinv
    (count p.layout bin) mean hk (show 0 ≤ ν/2 by positivity) hm hmean hdev hdiv

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSeedTags
section
/-! # The parameter-ring identity and use-bit readback for simultaneous seed profiles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial
open scoped BigOperators Classical

variable {D m b : ℕ} {P : Type*} {bits : P → ℕ} {E Param Gadget Team : Type*}
    [Field E] {A : Type} [Fintype A]
variable (src : Pack D P bits (Entry Param Gadget)) (e : PaidIdentity E D m)
    (position : e.Entry → Gadget) (j : A → ℕ) (t : AddressPartition src.layout A)
    (bundle : ∀ a, Bundle src.layout (t.part a) (j a*m)) (first : Fin D × Bool)
    (q : ProfileCounts e j)

/-- Network of all selected profiles, attached to the cut in seed order. -/
noncomputable abbrev seedLayout :=
  t.parallel (fun a => (bundle a).expose (e.profile (j a) (q a).val))

/-- Each local bank reads and counts its concrete one-copy gadget positions. -/
noncomputable def seedInner :
    (seedLayout src e j t bundle q).Tables (Entry Param Gadget) :=
  t.parallelTables _ (fun a => (bundle a).exposeTables _
    (profileTags e position (j a) (q a).val first))

/-- Physical result of the simultaneous replacement, indexed directly by
the attained public histogram at each seed. -/
noncomputable def seedTags : Pack D P bits (Entry Param Gadget) :=
  let O := src.layout.cut t.selected
  let G := seedLayout src e j t bundle q
  ⟨O.sew G, O.sewTables G (src.layout.cutTables t.selected src.table)
    (seedInner src e position j t bundle first q)⟩

/-- A source's grouped unary labels survive every public histogram insertion. -/
noncomputable def seedWords [Fintype Team] [Fintype Param]
    (words : PowerWords Team Param Gadget b src.layout src.table) :
    PowerWords Team Param Gadget b (seedTags src e position j t bundle first q).layout
      (seedTags src e position j t bundle first q).table :=
  words.cutSew t.selected _ _ (fun ⟨a,v⟩ _ _ =>
    profile_noPower e position (j a) (q a).val first v _ _)

/-- For every choice of private fine variables, specialization of the true
field-valued seed identities gives an exact polynomial sum. In particular,
the weighted unary positions remain formal throughout the adaptive construction. -/
theorem sum_seedTags (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i)
    (x : Ports bits) :
    (interpretPack values src).tensor x =
      ∑ q : ProfileCounts e j, (interpretPack values (seedTags src e position j t bundle first q)).tensor x := by
  let empty : Pack D P bits E := ⟨src.layout, fun _ _ _ => 0⟩
  let G := seedLayout src e j t bundle
  let scalar (h : ProfileCounts e j) : (G h).Tables E :=
    t.parallelTables _ (seedTables e j (p := empty) t bundle first h)
  let inner (h : ProfileCounts e j) : (G h).Tables (MvPolynomial Param E) :=
    fun v z y => C (scalar h v z y)
  have field (s : Ports (src.layout.cutWidths t.selected)) :
      src.layout.cutEquality t.selected s = ∑ h, (G h).value (scalar h) s :=
    sum_seedNetworks e j (p := empty) t bundle first s
  have joint (s : Ports (src.layout.cutWidths t.selected)) :
      src.layout.cutEquality (R := MvPolynomial Param E) t.selected s =
        ∑ h, (G h).value (inner h) s := by
    have eq := congrArg (C : E →+* MvPolynomial Param E) (field s)
    simpa only [Network.cutEquality, apply_ite C, map_one, map_zero, map_sum, map_prod,
      Network.value, Network.read, inner] using eq
  refine (src.layout.value_replace t.selected (interpretPack values src).table G inner joint x).trans ?_
  apply Finset.sum_congr rfl
  intro h _
  apply congrArg (fun tab : ((src.layout.cut t.selected).sew (G h)).Tables (MvPolynomial Param E) =>
    ((src.layout.cut t.selected).sew (G h)).value tab x)
  funext v z y
  rcases v with old | ⟨a,w⟩
  · rfl
  · exact (interpret_profileTags e position values lookup (j a) (h a).val first w _ _).symm

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochProfileWidth
section
/-!
# Width entering a tile after sewing the selected profile

The sum below is over actual physical edges of the replacement pack. Each
selected interval contributes two endpoint hooks, each seed contributes its
finite profile network, and each unselected interval is retained just once.
Thus the weighted output count in a tile is bounded by the input count in
its neighboring donor addresses times a constant fixed before the pack
size, widths or histogram choices are given.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A]

/-- Total hook and internal-profile width created per matched block, uniformly
over every attainable histogram of every size. -/
noncomputable def profileWidthBound (e : PaidIdentity K D m) : ℕ :=
  2*D*m + Fintype.card (Fin D × Bool) * Nat.clog 2 e.count +
    (∑ _ : Fin D × Bool, m) + ∑ a, ∑ x, (e.net a).width x

omit [Fintype A] in
/-- Hook widths and actual profile-internal widths at one seed are at most the
matched block count times the fixed width bound. -/
theorem seed_width_le (e : PaidIdentity K D m) (j : A → ℕ) {p : Pack D P bits K}
    (t : AddressPartition p.layout A) (b : ∀ a, Bundle p.layout (t.part a) (j a*m))
    (q : ProfileCounts e j) (a : A) :
    (∑ k, p.layout.cutWidths (t.part a) k) +
      (∑ x, (seedNetwork e j t b q a).width x) ≤ profileWidthBound e * j a := by
  have hhook : (∑ k, p.layout.cutWidths (t.part a) k) = 2 * D * (j a*m) := by
    exact_mod_cast (b a).hookWidth
  have hsum := profileCounts_total e j q a
  have terminal_ball (port : Fin D × Bool) : ‖antipodalPosition port‖ ≤ 1 := by
    rcases port with ⟨i,v⟩; cases v <;> simp [antipodalPosition]
  have hnet := Profile.totalWidth e.net antipodalPosition terminal_ball (j a) (q a).val hsum
  have hfactor (i : Fin e.count) : (q a).val i ≤ j a :=
    (single_le_sum (f := (q a).val) (fun k _ => Nat.zero_le _) (mem_univ i)).trans_eq hsum
  have hbound : (∑ i, (q a).val i * ∑ x, (e.net i).width x) ≤
      j a * (∑ i, ∑ x, (e.net i).width x) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hfactor i)
  change _ + (∑ x, (Profile.network e.net antipodalPosition terminal_ball (j a) (q a).val).width x) ≤ _
  rw [hhook,hnet]
  unfold profileWidthBound
  linarith only [hbound]

/-- Width of edges selected by a test, such as positive-length charged
midpoint incidences in one output tile. -/
noncomputable def testedWidth {E : Type*} [Fintype E] (width : E → ℕ) (test : E → Prop) : ℕ :=
  ∑ e, if test e then width e else 0

/-- Width of active old intervals at each actual address. -/
noncomputable def addressWidth {E : Type*} [Fintype E] (width : E → ℕ)
    (active : E → Prop) (addr : E → A) (a : A) : ℕ :=
  testedWidth width (fun x => active x ∧ addr x = a)

omit [Fintype A] in
private theorem testedWidth_near {E : Type*} [Fintype E] (width : E → ℕ) (active : E → Prop)
    (addr : E → A) (near : Finset A) :
    testedWidth width (fun e => active e ∧ addr e ∈ near) =
      ∑ a ∈ near, addressWidth width active addr a := by
  unfold addressWidth testedWidth
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases he : active e <;> simp [he]

variable (e : PaidIdentity K D m) (j : A → ℕ) {p : Pack D P bits K}
  (t : AddressPartition p.layout A) (b : ∀ a, Bundle p.layout (t.part a) (j a*m))
  (q : ProfileCounts e j)

/-- The concrete sewn output layout of a joint histogram choice. -/
noncomputable abbrev sewnProfile := (p.layout.cut t.selected).sew (t.parallel (seedNetwork e j t b q))

/-- Each old retained cable and each new charged hook or profile edge is
charged to a nearby donor address. In particular a single occupied bin with
a large bundle is counted at its full width. -/
theorem sewnProfile_width_le
    (active : p.layout.Edge → Prop) (addr : p.layout.Edge → A) (donor : Equiv.Perm A)
    (near : Finset A) (post : (sewnProfile e j t b q).Edge → Prop)
    (hretain : ∀ x : {x : p.layout.Edge // x ∉ t.selected}, post (.inr (.inl x)) →
      active x.val ∧ addr x.val ∈ near)
    (hhook : ∀ a k, post (.inl (t.includePort a k)) → donor a ∈ near)
    (hnew : ∀ a x, post (.inr (.inr ⟨a,x⟩)) → donor a ∈ near)
    (hwidth : ∀ a, j a ≤ addressWidth p.layout.width active addr (donor a)) :
    testedWidth (sewnProfile e j t b q).width post ≤
      (1 + profileWidthBound e) * ∑ a ∈ near, addressWidth p.layout.width active addr a := by
  classical
  let count := addressWidth p.layout.width active addr
  let nets := seedNetwork e j t b q
  let keep (x : {x : p.layout.Edge // x ∉ t.selected}) :=
    if post (.inr (.inl x)) then p.layout.width x.val else 0
  let hook (k : p.layout.CutPorts t.selected) :=
    if post (.inl k) then p.layout.cutWidths t.selected k else 0
  let new (a : A) (x : (nets a).Edge) :=
    if post (.inr (.inr ⟨a,x⟩)) then (nets a).width x else 0
  have hdecomp : testedWidth (sewnProfile e j t b q).width post =
      (∑ x, keep x) + ∑ a, ((∑ k, hook (t.includePort a k)) + ∑ x, new a x) := by
    change (∑ x : p.layout.CutPorts t.selected ⊕
      ({x : p.layout.Edge // x ∉ t.selected} ⊕ (Σ a, (nets a).Edge)),
      if post x then (sewnProfile e j t b q).width x else 0) = _
    rw [Fintype.sum_sum_type]
    change (∑ k, hook k) + (∑ x : {x : p.layout.Edge // x ∉ t.selected} ⊕ (Σ a, (nets a).Edge),
      if post (.inr x) then (sewnProfile e j t b q).width (.inr x) else 0) = _
    rw [Fintype.sum_sum_type (fun x : {x : p.layout.Edge // x ∉ t.selected} ⊕ (Σ a, (nets a).Edge) =>
      if post (.inr x) then (sewnProfile e j t b q).width (.inr x) else 0)]
    change (∑ k, hook k) + ((∑ x, keep x) + ∑ x : Σ a, (nets a).Edge, new x.1 x.2) = _
    rw [← Equiv.sum_comp t.portIndex hook, Fintype.sum_sigma, Fintype.sum_sigma, sum_add_distrib]
    change (∑ a, ∑ k, hook (t.includePort a k)) + ((∑ x, keep x) + ∑ a, ∑ x, new a x) = _
    omega
  have hkeep : (∑ x, keep x) ≤ ∑ a ∈ near, count a := by
    let f (x : p.layout.Edge) := if active x ∧ addr x ∈ near then p.layout.width x else 0
    have hp (x : {x : p.layout.Edge // x ∉ t.selected}) : keep x ≤ f x.val := by
      dsimp [keep, f]
      by_cases h : post (.inr (.inl x))
      · simp [h,hretain x h]
      · simp [h]
    calc
      _ ≤ ∑ x : {x : p.layout.Edge // x ∉ t.selected}, f x.val := sum_le_sum fun x _ => hp x
      _ ≤ ∑ x, f x := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun x => x ∉ t.selected) f]
        exact Nat.le_add_right _ _
      _ = ∑ a ∈ near, count a := by
        rw [← testedWidth_near p.layout.width active addr near]
        apply sum_congr rfl
        intro x _
        by_cases hx : active x ∧ addr x ∈ near <;> simp [f,hx]
  have hparts (a : A) :
      (∑ k, hook (t.includePort a k)) + (∑ x, new a x) ≤
        if donor a ∈ near then profileWidthBound e * count (donor a) else 0 := by
    by_cases hn : donor a ∈ near
    · rw [ite_eq_left hn]
      apply le_trans _ (le_trans (seed_width_le e j t b q a) (Nat.mul_le_mul_left _ (hwidth a)))
      apply Nat.add_le_add
      · apply sum_le_sum
        intro k _
        have hk : p.layout.cutWidths t.selected (t.includePort a k) = p.layout.cutWidths (t.part a) k :=
          by cases k <;> rfl
        dsimp only [hook]
        rw [hk]
        split_ifs <;> omega
      · apply sum_le_sum
        intro x _
        change (if post (.inr (.inr ⟨a,x⟩)) then (nets a).width x else 0) ≤ (nets a).width x
        split_ifs <;> omega
    · have hh (k) : ¬post (.inl (t.includePort a k)) := fun h => hn (hhook a k h)
      have hN (x : (nets a).Edge) : ¬post (.inr (.inr ⟨a,x⟩)) := fun h => hn (hnew a x h)
      simp [hn,hook,new,hh,hN]
  have hsum := sum_le_sum (s := univ) fun a _ => hparts a
  have hdonor : (∑ a, if donor a ∈ near then profileWidthBound e * count (donor a) else 0) =
      profileWidthBound e * ∑ a ∈ near, count a := by
    rw [Equiv.sum_comp donor (fun a => if a ∈ near then profileWidthBound e * count a else 0)]
    rw [← sum_filter, Finset.filter_mem_eq_inter, univ_inter, mul_sum]
  rw [hdecomp, add_mul, one_mul]
  exact Nat.add_le_add hkeep (hsum.trans_eq hdonor)

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochSewnConcentration
section
/-!
# Concentration of the actual sewn profile

After normalizing by the input multiplicity, the count of every output
tile satisfies the bounded-neighbor estimate with one fixed expansion
constant. Equation (6.2) then gives the concentration part of (6.3)
for the joint histogram's real physical pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Epoch Crossing Finset
open scoped Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {T B : Type} [Fintype T] [Fintype B]

/-- The second estimate in (6.3) with the left-hand side computed from
the eligible physical edges of the concrete simultaneous profile replacement.
Eligibility can select precisely the positive-length charged segments whose
midpoint lies in the given output tile. -/
theorem sewnProfile_concentration (e : PaidIdentity K D m) (j : T × B → ℕ)
    {p : Pack D P bits K} (t : AddressPartition p.layout (T × B))
    (b : ∀ a, Bundle p.layout (t.part a) (j a*m)) (q : ProfileCounts e j)
    (active : p.layout.Edge → Prop) (addr : p.layout.Edge → T × B) (donor : Equiv.Perm (T × B))
    (near : T → Finset (T × B)) (post : T → (sewnProfile e j t b q).Edge → Prop)
    (hretain : ∀ o (x : {x : p.layout.Edge // x ∉ t.selected}), post o (.inr (.inl x)) →
      active x.val ∧ addr x.val ∈ near o)
    (hhook : ∀ o a k, post o (.inl (t.includePort a k)) → donor a ∈ near o)
    (hnew : ∀ o a x, post o (.inr (.inr ⟨a,x⟩)) → donor a ∈ near o)
    (hwidth : ∀ a, j a ≤ addressWidth p.layout.width active addr (donor a))
    (fanIn fanOut : ℕ) (hIn : ∀ o, (near o).card ≤ fanIn)
    (hOut : ∀ a, (univ.filter fun o => a ∈ near o).card ≤ fanOut)
    (g : T × B → ℝ) {k W err : ℝ} (hk : 0 < k)
    (hmean : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy g) ≤ W)
    (hdev : Real.sqrt (Fintype.card T) * Real.sqrt
      (binEnergy fun a => addressWidth p.layout.width active addr a / k - g a) ≤ err) :
    Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy (fun o =>
      testedWidth (sewnProfile e j t b q).width (post o) / k)) ≤
      ((1 + profileWidthBound e : ℕ) : ℝ) * Real.sqrt ((fanIn : ℝ) * fanOut) * (W + err) := by
  let G : ℝ := (1 + profileWidthBound e : ℕ)
  let s (a : T × B) : ℝ := addressWidth p.layout.width active addr a / k
  let x (o : T) : ℝ := testedWidth (sewnProfile e j t b q).width (post o) / k
  have hG : 0 < G := by dsimp [G]; positivity
  have hx (o : T) : 0 ≤ x o / G := by dsimp [x]; positivity
  have hload (o : T) : x o / G ≤ ∑ a ∈ near o, s a := by
    have h := sewnProfile_width_le e j t b q active addr donor (near o) (post o)
      (hretain o) (hhook o) (hnew o) hwidth
    have hcast : (testedWidth (sewnProfile e j t b q).width (post o) : ℝ) ≤
        G * ∑ a ∈ near o, (addressWidth p.layout.width active addr a : ℝ) := by
      dsimp only [G]
      exact_mod_cast h
    rw [div_le_iff₀ hG]
    dsimp only [x,s]
    rw [← Finset.sum_div]
    calc
      _ ≤ (G * ∑ a ∈ near o, (addressWidth p.layout.width active addr a : ℝ)) / k :=
        div_le_div_of_nonneg_right hcast hk.le
      _ = _ := by ring
  have h := normalized_concentration near s g (fun o => x o / G) fanIn fanOut
    hx hload hIn hOut hmean hdev
  have henergy : binEnergy (fun o => x o / G) = binEnergy x / G^2 := by
    simp only [binEnergy, div_pow, Finset.sum_div]
  have hsqrt : Real.sqrt (binEnergy (fun o => x o / G)) = Real.sqrt (binEnergy x) / G := by
    rw [henergy,Real.sqrt_div (show 0 ≤ binEnergy x from sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hG.le]
  rw [hsqrt, ← mul_div_assoc, div_le_iff₀ hG] at h
  change Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy x) ≤ G * _ * _
  calc
    _ ≤ (Real.sqrt ((fanIn : ℝ) * fanOut) * (W+err)) * G := h
    _ = _ := by ring

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochLocalRecords
section
/-!
# Local descriptor and expanded counts

Each local box, cable end, and external interval occupies a public record.
The expanded count adds the widths read there, private payloads and individual
uses of term tables. Additional prior records and their associated payloads
can be charged to their retained sites. Counting the ends separately is
essential: a long uncharged wire need not have its other end nearby.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {T : Type*}

/-- Charge of a descriptor carrying the given number of extra words or bits.
The public mode ignores all payloads. -/
def recordCost (expanded : Bool) (width : ℕ) := 1 + if expanded then width else 0

/-- A box contains any previous local histories and data attributed to this
site, in addition to its own mandatory public descriptor. -/
def boxCost (expanded : Bool) (prior payload : ℕ) := prior + recordCost expanded payload

/-- Total cost of all the physical records whose incident site passes the
tile test. Separate tests on the two ends support nonlocal uncharged wires. -/
noncomputable def localRecords (N : Network D P bits) (expanded : Bool)
    (prior payload : N.Site → ℕ) (test : N.Site → Prop) : ℕ :=
  testedWidth (fun v => boxCost expanded (prior v) (payload v)) test +
  testedWidth (fun e => recordCost expanded (N.width e)) (fun e => test (N.src e)) +
  testedWidth (fun e => recordCost expanded (N.width e)) (fun e => test (N.dst e)) +
  testedWidth (fun i => recordCost expanded (bits i)) (fun i => test (N.attach i))

private theorem aggregate_testedWidth {E : Type*} [Fintype E] (weight : E → ℕ) (addr : E → T) (near : Finset T) :
      testedWidth weight (fun x => addr x ∈ near) = ∑ o ∈ near, testedWidth weight (fun x => addr x = o) := by
  classical
  unfold testedWidth
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp

/-- Cost on any set of input tiles is the sum of the separate tile costs,
including all retained boxes and both physical cable ends. -/
theorem localRecords_near (N : Network D P bits) (expanded : Bool) (prior payload : N.Site → ℕ)
    (tile : N.Site → T) (near : Finset T) :
    localRecords N expanded prior payload (fun v => tile v ∈ near) =
      ∑ o ∈ near, localRecords N expanded prior payload (fun v => tile v = o) := by
  classical
  simp only [localRecords, sum_add_distrib]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (aggregate_testedWidth _ tile near) (aggregate_testedWidth _ (fun e => tile (N.src e)) near))
    (aggregate_testedWidth _ (fun e => tile (N.dst e)) near))
    (aggregate_testedWidth _ (fun i => tile (N.attach i)) near)

/-- Passing from a parent cable to its `J` ordered bands charges its widths
exactly once, even when the table materializes records for empty bands. -/
theorem bands_localRecords {J : Type} [Fintype J] [Nonempty J] (N : Network D P bits)
    (label : ∀ e : N.Edge, Fin (N.width e) → J) (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    localRecords (N.bands label) expanded prior payload test ≤
      Fintype.card J * localRecords N expanded prior payload test := by
  classical
  let C := Fintype.card J
  have hC : 1 ≤ C := Fintype.card_pos
  have he (get : N.Edge → N.Site) :
      (∑ eb : N.Edge × J, if test (get eb.1) then recordCost expanded ((N.bands label).width eb) else 0) ≤
        C * testedWidth (fun e => recordCost expanded (N.width e)) (fun e => test (get e)) := by
    rw [Fintype.sum_prod_type, testedWidth, mul_sum]
    apply sum_le_sum
    intro e _
    by_cases ht : test (get e)
    · simp only [ht,ite_true]
      cases expanded with
      | false => simp [recordCost,C]
      | true =>
        simp only [recordCost, ite_true, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
          mul_one, N.sum_bands_width label e, mul_add]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hC) C
    · simp [ht]
  let boxes := testedWidth (fun v => boxCost expanded (prior v) (payload v)) test
  let ports := testedWidth (fun i => recordCost expanded (bits i)) (fun i => test (N.attach i))
  have hbox := Nat.le_mul_of_pos_left boxes hC
  have hport := Nat.le_mul_of_pos_left ports hC
  have hs := he N.src
  have hd := he N.dst
  change boxes + _ + _ + ports ≤ C * (boxes + _ + _ + ports)
  simp only [mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hbox hs) hd) hport

/-- All public box and cable-end records introduced by one fixed profile. -/
noncomputable def profileDescriptorBound {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m) :=
  Fintype.card ((e.profile 0 (fun _ => 0)).Site) +
    2 * Fintype.card ((e.profile 0 (fun _ => 0)).Edge)

/-- Local factor uses implicit at the banks. The same profile table is used
once per occurrence in its term subsequence. -/
def bankUses {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ) :
    (e.profile j p).Site → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr ⟨i,_⟩) => p i

/-- Uniform bound on expanded individual bank uses at one seed. -/
theorem sum_bankUses_le {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)
    (j : ℕ) (q : Fin e.count → ℕ) (hq : ∑ i, q i = j) :
    ∑ v, bankUses e j q v ≤ j * ∑ i, Fintype.card (e.net i).Site := by
  change (∑ v : Unit ⊕ ((Fin D × Bool) ⊕ (Σ i, (e.net i).Site)), bankUses e j q v) ≤ _
  rw [Fintype.sum_sum_type (fun v : Unit ⊕ ((Fin D × Bool) ⊕ (Σ i, (e.net i).Site)) => bankUses e j q v),
    Fintype.sum_sum_type (fun v : (Fin D × Bool) ⊕ (Σ i, (e.net i).Site) =>
    bankUses e j q (.inr v)), Fintype.sum_sigma]
  simp only [bankUses, sum_const_zero, zero_add, sum_const, card_univ, nsmul_eq_mul, mul_sum]
  exact sum_le_sum fun i _ => (Nat.mul_le_mul_left _ ((single_le_sum (f := q) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans_eq hq)).trans_eq (Nat.mul_comm _ _)

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCombiningConcentration
section
/-!
# Concentration of the sorted and sewn output

Interval subdivision preserves each bin's bit count. One chosen direction
at each seed supplies enough actual bits to pay for that seed's hooks and
new cables. The tile count below includes exactly the positive-length
charged edges in the specified midpoint tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch SeedIntervals
open scoped BigOperators Classical

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

omit [Field K] [Fintype A] in
/-- The widths of all active interval bands at a bin sum to its original population. -/
theorem bandAddressWidth (addr : p.layout.Edge → A)
    (haddr : ∀ c a, bin c = some a → addr c = a) (a : A) :
    addressWidth (layout p.layout bin perm m).width (fun c => (bin c.1).isSome = true)
      (fun c => addr c.1) a = count p.layout bin a := by
  unfold addressWidth testedWidth
  rw [count_eq_sum]
  refine (Fintype.sum_prod_type (fun c : p.layout.Edge × Band D =>
    @ite ℕ ((bin c.1).isSome = true ∧ addr c.1 = a) (Classical.propDecidable _)
      ((layout p.layout bin perm m).width c) 0)).trans ?_
  apply Finset.sum_congr rfl
  intro c _
  have he : ((bin c).isSome = true ∧ addr c = a) ↔ bin c = some a := by
    cases hb : bin c with
    | none => simp
    | some a' => simp [haddr c a' hb]
  by_cases hc : bin c = some a
  · simpa [hc, haddr c a hc] using p.layout.sum_bands_width (label p.layout bin perm m) c
  · simp [he, hc]

omit [Field K] [Fintype A] in
/-- The first direction supplies at least one input bit per block whenever
the one-copy width is positive. -/
theorem blocks_le_donor (hm : 0 < m) (a : A) :
    blocks p.layout bin perm m a ≤ count p.layout bin (perm 0 a) := by
  have h := take_le p.layout bin perm m (perm 0 a) 0
  simp only [take, Equiv.symm_apply_apply, common] at h
  exact (Nat.le_mul_of_pos_right _ hm).trans (h.trans (Nat.div_le_self ..))

variable {I : Type*} [Fintype I] {Q : Type*} [PseudoMetricSpace Q]
variable (e : PaidIdentity K D m) (positive : p.layout.Edge → Bool)

/-- The actual sewn layout independently of its local coefficient entries. -/
noncomputable abbrev physical (q : Counts e p bin perm) :=
  sewnProfile e (blocks p.layout bin perm m) (p := pieces (m := m) p bin perm)
    (partition p.layout bin perm m) (bundle p.layout bin perm m positive) q

/-- Quotient placement of retained old sites and inserted profile sites. -/
noncomputable def Placement.postSites (g : Placement (m := m) p bin perm I Q)
    (q : Counts e p bin perm) : (physical p bin perm e positive q).Site → Q :=
  let t := partition p.layout bin perm m
  let G := seedNetwork e _ (p := pieces (m := m) p bin perm) t (bundle p.layout bin perm m positive) q
  Sum.elim g.old (t.parallelSites G (fun a v => g.project a ((g.chart a).atSite ((G a).position v))))

/-- Designated output cables, including the hooks and selectors. -/
noncomputable def postMask (q : Counts e p bin perm) : (physical p bin perm e positive q).Edge → Bool :=
  profileCharges (layout p.layout bin perm m) (partition p.layout bin perm m).selected _
    (fun c => (bin c.1).isSome)

/-- The cost used in the length estimate is on the same edges, with the same
quotient placements and charge mask used in the concentration estimate. -/
theorem result_eq_chargedLength (g : Placement (m := m) p bin perm I Q) (q : Counts e p bin perm) :
    g.result e p bin perm positive q = chargedLength (physical p bin perm e positive q)
      (g.postSites p bin perm e positive q) (postMask p bin perm e positive q) := rfl

/-- Only positive-length charged segments contribute to an output midpoint tile. -/
def Placement.inTile {T : Type*} (g : Placement (m := m) p bin perm I Q)
    (q : Counts e p bin perm) (tile : (physical p bin perm e positive q).Edge → T)
    (o : T) (c : (physical p bin perm e positive q).Edge) : Prop :=
  let N := physical p bin perm e positive q
  let place := g.postSites p bin perm e positive q
  postMask p bin perm e positive q c = true ∧
    place (N.src c) ≠ place (N.dst c) ∧ tile c = o

variable {T B : Type} [Fintype T] [Fintype B]

/-- The second line of (6.3) for the concrete sorted-interval output, using
the measured support of retained midpoints, hooks and new profile segments.
All population and donor-width estimates come from the actual pool allocation. -/
theorem normalized_concentration (p : Pack D P bits K) (bin : p.layout.Edge → Option (T × B))
    (perm : Fin D → Equiv.Perm (T × B)) (e : PaidIdentity K D m) (hm : 0 < m)
    (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I Q)
    (q : Counts e p bin perm) (tile : (physical p bin perm e positive q).Edge → T)
    (addr : p.layout.Edge → T × B) (haddr : ∀ c a, bin c = some a → addr c = a)
    (near : T → Finset (T × B))
    (hretain : ∀ o (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}),
      g.inTile p bin perm e positive q tile o (.inr (.inl c)) → addr c.val.1 ∈ near o)
    (hhook : ∀ o a k, g.inTile p bin perm e positive q tile o
      (.inl ((partition p.layout bin perm m).includePort a k)) → perm 0 a ∈ near o)
    (hnew : ∀ o a x, g.inTile p bin perm e positive q tile o (.inr (.inr ⟨a,x⟩)) → perm 0 a ∈ near o)
    (fanIn fanOut : ℕ) (hIn : ∀ o, (near o).card ≤ fanIn)
    (hOut : ∀ a, (Finset.univ.filter fun o => a ∈ near o).card ≤ fanOut)
    (mean : T × B → ℝ) {copies W err : ℝ} (hk : 0 < copies)
    (hmean : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy mean) ≤ W)
    (hdev : Real.sqrt (Fintype.card T) *
      Real.sqrt (binEnergy fun a => count p.layout bin a / copies - mean a) ≤ err) :
    Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy (fun o =>
      testedWidth (physical p bin perm e positive q).width (g.inTile p bin perm e positive q tile o) / copies)) ≤
      ((1 + profileWidthBound e : ℕ) : ℝ) * Real.sqrt ((fanIn : ℝ) * fanOut) * (W + err) := by
  let n := layout p.layout bin perm m
  let active := fun c : n.Edge => (bin c.1).isSome = true
  let label := fun c : n.Edge => addr c.1
  have hcount (a) : addressWidth (pieces (m := m) p bin perm).layout.width active label a = count p.layout bin a :=
    bandAddressWidth (m := m) p bin perm addr haddr a
  apply sewnProfile_concentration e _ (p := pieces (m := m) p bin perm)
    (partition p.layout bin perm m) (bundle p.layout bin perm m positive) q active label
    (perm 0) near (g.inTile p bin perm e positive q tile)
    (fun o c hc => ⟨hc.1, hretain o c hc⟩) hhook hnew _ fanIn fanOut hIn hOut mean hk hmean
  · simpa only [hcount] using hdev
  · intro a; rw [hcount]; exact blocks_le_donor p bin perm hm a

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPackMotions
section
/-!
# Choosing whole-pack motions from actual sorted bin populations

The chosen motion for a pack acts jointly on all of its cables. Tags of
different input packs remain independent until their disjoint union is
formed. Its integer bin population is exactly the sum of the individual
moved populations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch SeedIntervals Packing
open scoped BigOperators Classical

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) {A M : Type} [Fintype M]
variable (movedBin : ∀ i, M → (input i).layout.Edge → Option A)

/-- The bin of a cable in the moved disjoint union; its copy tag determines
which of the selected whole-pack motions acts on it. -/
def jointBin (ω : Fin copies → M) : (parallelPacks input).layout.Edge → Option A :=
  fun c => movedBin c.1 (ω c.1) c.2

omit [Fintype M] in
/-- Populations of the moved copies add exactly before matching. -/
theorem joint_count (ω : Fin copies → M) (a : A) :
    count (parallelPacks input).layout (jointBin input movedBin ω) a =
      ∑ i, count (input i).layout (movedBin i (ω i)) a := by
  simp only [count_eq_sum]
  exact Fintype.sum_sigma (fun z : Σ i, (input i).layout.Edge =>
    if movedBin z.1 (ω z.1) z.2 = some a then (input z.1).layout.width z.2 else 0)

/-- The bin mean in (6.2), as the average of the expected actual cable counts. -/
noncomputable def binMean (prob : Fin copies → M → ℝ) (a : A) : ℝ :=
  (∑ i, motionMean prob (fun l m b => (count (input l).layout (movedBin l m) b : ℝ)) i a) / copies

/-- Actual independent whole-pack motions can achieve (6.2) on the disjoint
union's sorted-bin populations. No independence within a pack is required. -/
theorem choose_motions [NeZero copies] [Fintype A] (prob : Fin copies → M → ℝ)
    (hpos : ∀ i m, 0 ≤ prob i m) (hprob : ∀ i, ∑ m, prob i m = 1)
    {tiles radius : ℝ} (ht : 0 ≤ tiles) (hr : 0 ≤ radius)
    (hbound : ∀ i m, tiles * binEnergy (fun a => (count (input i).layout (movedBin i m) a : ℝ)) ≤ radius^2) :
    ∃ ω : Fin copies → M, Real.sqrt tiles *
      Real.sqrt (binEnergy (fun a => count (parallelPacks input).layout (jointBin input movedBin ω) a / copies -
        binMean input movedBin prob a)) ≤ radius / Real.sqrt copies := by
  obtain ⟨ω,hω⟩ := exists_concentrated_motions prob hpos hprob
    (fun i m a => (count (input i).layout (movedBin i m) a : ℝ)) ht hr hbound
  refine ⟨ω, ?_⟩
  simp only [binMean, joint_count, Nat.cast_sum, Fintype.card_fin] at *
  exact hω

variable {Q : Type*} [PseudoMetricSpace Q]

omit [Fintype M] in
/-- Length in the moved disjoint union is the sum of the individual moved
charged lengths. -/
theorem joint_length (ω : Fin copies → M) (place : ∀ i, M → (input i).layout.Site → Q) :
    chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
      (fun c => (jointBin input movedBin ω c).isSome) =
      ∑ i, chargedLength (input i).layout (place i (ω i)) (fun c => (movedBin i (ω i) c).isSome) := by
  unfold chargedLength
  exact Fintype.sum_sigma (fun c : Σ i, (input i).layout.Edge =>
    if (movedBin c.1 (ω c.1) c.2).isSome then ((input c.1).layout.width c.2 : ℝ) *
      dist (place c.1 (ω c.1) ((input c.1).layout.src c.2)) (place c.1 (ω c.1) ((input c.1).layout.dst c.2))
    else 0)

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPackMotionMean
section
/-!
# The finite-motion law on the actual charged cables

The bin mean used to choose whole-pack motions equals the weighted sum of the
marginal laws of the original charged cables. Uncharged cables stay in the
network and contribute zero to all bin counts. A single motion acts on every
cable of a given pack; the identity uses linearity of the finite sums.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch SeedIntervals Packing
open scoped BigOperators Classical

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) {A M : Type} [Fintype M]
variable (charged : ∀ i, (input i).layout.Edge → Bool)
variable (movedBin : ∀ i, M → (input i).layout.Edge → Option A)
variable (prob : Fin copies → M → ℝ)

/-- Charged input cables, tagged by the pack which moves them together. -/
abbrev Active := Σ i : Fin copies, {e : (input i).layout.Edge // charged i e = true}

/-- An active cable's actual bit width divided by the number of packs. -/
noncomputable def normalizedWidth (w : Active input charged) : ℝ :=
  ((input w.1).layout.width w.2.val : ℝ) / copies

/-- Marginal probability of one actual moved cable arriving in an address. -/
noncomputable def finiteWireLaw (w : Active input charged) (a : A) : ℝ :=
  ∑ m, if movedBin w.1 m w.2.val = some a then prob w.1 m else 0

private theorem sum_active {E R : Type*} [Fintype E] [AddCommMonoid R] (tag : E → Bool) (f : E → R)
    (hf : ∀ e, tag e ≠ true → f e = 0) :
    (∑ e, f e) = ∑ e : {e : E // tag e = true}, f e.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (p := fun e => tag e = true) f]
  have h : (∑ e : {e : E // ¬ tag e = true}, f e.val) = 0 :=
    Finset.sum_eq_zero fun e _ => hf e.val e.property
  rw [h, add_zero]

private theorem wire_mean (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (i : Fin copies) (a : A) :
    motionMean prob (fun l m b => (count (input l).layout (movedBin l m) b : ℝ)) i a =
      ∑ e : {e : (input i).layout.Edge // charged i e = true},
        ((input i).layout.width e.val : ℝ) * finiteWireLaw input charged movedBin prob ⟨i,e⟩ a := by
  unfold motionMean
  simp only [count_eq_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  let f := fun e : (input i).layout.Edge => ∑ m, prob i m *
    (if movedBin i m e = some a then ((input i).layout.width e : ℝ) else 0)
  change ∑ e, f e = _
  rw [sum_active (charged i) f]
  · apply Finset.sum_congr rfl
    intro e _
    change (∑ m, prob i m * (if movedBin i m e.val = some a then _ else 0)) = _
    rw [finiteWireLaw, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    by_cases he : movedBin i m e.val = some a <;> simp [he, mul_comm]
  · intro e h
    apply Finset.sum_eq_zero
    intro m _
    have hn : movedBin i m e ≠ some a := by
      intro hsome
      apply h
      rw [← hmask i m e, hsome]
      rfl
    simp [hn]

/-- The actual mean of moved sorted bin populations is the sum of the normalized single-wire laws. -/
theorem binMean_eq_binCounts (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e) :
    binMean input movedBin prob =
      binCounts (normalizedWidth input charged) (finiteWireLaw input charged movedBin prob) := by
  funext a
  rw [binMean, Finset.sum_div, binCounts, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [wire_mean input charged movedBin prob hmask, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  unfold normalizedWidth
  ring

/-- If a marginal probability is nonzero, at least one motion actually put that cable in the bin. -/
theorem finiteWireLaw_support (w : Active input charged) (a : A)
    (hw : finiteWireLaw input charged movedBin prob w a ≠ 0) :
    ∃ m, movedBin w.1 m w.2.val = some a := by
  by_contra! h
  apply hw
  simp [finiteWireLaw, h]

/-- The true marginal wire laws are probabilities when each active wire is assigned to a bin. -/
theorem finiteWireLaw_sum [Fintype A] (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (hp : ∀ i, ∑ m, prob i m = 1) (w : Active input charged) :
    ∑ a, finiteWireLaw input charged movedBin prob w a = 1 := by
  unfold finiteWireLaw
  rw [Finset.sum_comm, ← hp w.1]
  apply Finset.sum_congr rfl
  intro m _
  have hm : (movedBin w.1 m w.2.val).isSome = true := (hmask _ _ _).trans w.2.property
  cases h : movedBin w.1 m w.2.val with
  | none => simp [h] at hm
  | some b => simp

variable {Q : Type*} [PseudoMetricSpace Q]
variable (place : ∀ i, M → (input i).layout.Site → Q)

omit [Fintype M] in
/-- Normalized charged length of the actual moved union is the sum over the original tagged
cables of their normalized widths times their motion-invariant lengths. -/
theorem normalized_joint_length (ω : Fin copies → M) (wireLength : Active input charged → ℝ)
    (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (hmove : ∀ (w : Active input charged) m, dist (place w.1 m ((input w.1).layout.src w.2.val))
      (place w.1 m ((input w.1).layout.dst w.2.val)) = wireLength w) :
    chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun c => (jointBin input movedBin ω c).isSome) / copies =
      ∑ w : Active input charged, normalizedWidth input charged w * wireLength w := by
  rw [joint_length input movedBin, Finset.sum_div, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  unfold chargedLength
  simp_rw [hmask]
  let f := fun e : (input i).layout.Edge => if charged i e then
    ((input i).layout.width e : ℝ) * dist (place i (ω i) ((input i).layout.src e))
      (place i (ω i) ((input i).layout.dst e)) else 0
  change (∑ e, f e) / copies = _
  rw [sum_active (charged i) f (fun e h => by simp [f,h]), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  simp only [f, e.property, ite_true]
  rw [hmove ⟨i,e⟩ (ω i)]
  unfold normalizedWidth
  ring

/-- The first half-mean inequality of (6.3) for the actual input union, proved from the finite
law's single-wire variation estimates and the ideal wire laws' symmetry and length support. -/
theorem half_binMean [NeZero D] [Fintype A] (ω : Fin copies → M) (perm : Fin D → Equiv.Perm A)
    (length : A → ℝ) (wireLength : Active input charged → ℝ) (ideal : Active input charged → A → ℝ)
    (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (hmove : ∀ (w : Active input charged) m, dist (place w.1 m ((input w.1).layout.src w.2.val))
      (place w.1 m ((input w.1).layout.dst w.2.val)) = wireLength w)
    (hwire : ∀ w, 0 ≤ wireLength w) (hbin : ∀ a, 0 ≤ length a)
    (hlen : ∀ j a, length (perm j a) = length a)
    (htag : ∀ (w : Active input charged) m a, movedBin w.1 m w.2.val = some a → length a = wireLength w)
    (hprob : ∀ w, ∑ a, ideal w a = 1)
    (hsupp : ∀ w a, ideal w a ≠ 0 → length a = wireLength w)
    (hinv : ∀ w j a, ideal w (perm j a) = ideal w a)
    (hclose : ∀ w, ∑ a, |finiteWireLaw input charged movedBin prob w a - ideal w a| ≤ 1 / (2 * D)) :
    (chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun c => (jointBin input movedBin ω c).isSome) / copies) / 2 ≤
      matchedLength perm length (binMean input movedBin prob) := by
  rw [normalized_joint_length input charged movedBin place ω wireLength hmask hmove,
    binMean_eq_binCounts input charged movedBin prob hmask]
  apply half_mean_length_of_wire_mixing perm (normalizedWidth input charged) wireLength length
    (finiteWireLaw input charged movedBin prob) ideal (fun w => by unfold normalizedWidth; positivity)
    hwire hbin hlen hprob _ hsupp hinv
  · simpa only [Fintype.card_fin] using hclose
  · intro w a h
    obtain ⟨m,hm⟩ := finiteWireLaw_support input charged movedBin prob w a h
    exact htag w m a hm

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPackMotionMeanMeasure
section
/-!
# Deck-uniform ideal bin probabilities in the moved pack

The ideal single-wire law samples a configuration from its continuous
position/direction law and a destination tile uniformly. Its normalization
uses the measurable partition into the actual relative configuration bins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch Packing MeasureTheory Set
open scoped BigOperators Classical

variable {X : Type*} {B T : Type} [MeasurableSpace X] [Fintype B] [Fintype T]

/-- Ideal probability of a destination tile and a relative bin under the continuous
configuration measure and the independent uniform final deck translation. -/
noncomputable def tileBinLaw (μ : Measure X) (code : X → B) (a : T × B) : ℝ :=
  μ.real (code ⁻¹' {a.2}) / Fintype.card T

/-- All actual relative bins and tiles account for one unit of ideal mass. -/
theorem tileBinLaw_sum [Nonempty T] (μ : Measure X) [IsProbabilityMeasure μ]
    (code : X → B) (hm : ∀ b, MeasurableSet (code ⁻¹' {b})) :
    ∑ a : T × B, tileBinLaw μ code a = 1 := by
  rw [Fintype.sum_prod_type]
  have h : (∑ b, μ.real (code ⁻¹' {b})) = 1 := by
    simpa using (sum_measureReal_preimage_singleton (μ := μ) Finset.univ (f := code) (fun b _ => hm b))
  simp only [tileBinLaw, ← Finset.sum_div, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hT : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

omit [Fintype B] in
/-- A nonzero ideal bin mass has a configuration carrying that address. -/
theorem tileBinLaw_support (μ : Measure X) (code : X → B) (a : T × B) :
    tileBinLaw μ code a ≠ 0 → ∃ x, code x = a.2 := by
  intro h
  by_contra! he
  have hem : code ⁻¹' {a.2} = ∅ := by ext x; simp [he x]
  simp [tileBinLaw,hem] at h

variable {D copies : ℕ} [NeZero D] {P : Type} {bits : P → ℕ} {K : Type*} {M : Type} [Fintype M]
variable (input : Fin copies → Pack D P bits K)
variable (charged : ∀ i, (input i).layout.Edge → Bool)
variable (movedBin : ∀ i, M → (input i).layout.Edge → Option (T × B))
variable (prob : Fin copies → M → ℝ)
variable {Q : Type*} [PseudoMetricSpace Q] (place : ∀ i, M → (input i).layout.Site → Q)

/-- Applying continuous configuration-bin estimates and uniform deck translation to the actual
pack counts proves the required half-length bound. The length labels and signed-permutation
invariance concern the individual geometric bins, before aggregation into any pack mean. -/
theorem half_binMean_of_measure [Nonempty T] (ω : Fin copies → M) (perm : Fin D → Equiv.Perm (T × B))
    (length : T × B → ℝ) (wireLength : Active input charged → ℝ)
    (μ : Active input charged → Measure X) [∀ w, IsProbabilityMeasure (μ w)]
    (code : Active input charged → X → B)
    (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (hmove : ∀ (w : Active input charged) m, dist (place w.1 m ((input w.1).layout.src w.2.val))
      (place w.1 m ((input w.1).layout.dst w.2.val)) = wireLength w)
    (hbin : ∀ a, 0 ≤ length a) (hlen : ∀ j a, length (perm j a) = length a)
    (htag : ∀ (w : Active input charged) m a, movedBin w.1 m w.2.val = some a → length a = wireLength w)
    (hm : ∀ w b, MeasurableSet ((code w) ⁻¹' {b}))
    (hgeom : ∀ w t x, length (t, code w x) = wireLength w)
    (hinv : ∀ w j a, μ w ((code w) ⁻¹' {(perm j a).2}) = μ w ((code w) ⁻¹' {a.2}))
    (hclose : ∀ w, ∑ a, |finiteWireLaw input charged movedBin prob w a - tileBinLaw (μ w) (code w) a|
      ≤ 1 / (2 * D)) :
    (chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun c => (jointBin input movedBin ω c).isSome) / copies) / 2 ≤
      matchedLength perm length (binMean input movedBin prob) := by
  apply half_binMean input charged movedBin prob place ω perm length wireLength
    (fun w => tileBinLaw (μ w) (code w)) hmask hmove _ hbin hlen htag _ _ _ hclose
  · intro w
    rw [← hmove w (ω w.1)]
    exact dist_nonneg
  · intro w
    exact tileBinLaw_sum (μ w) (code w) (hm w)
  · intro w a h
    obtain ⟨x,hx⟩ := tileBinLaw_support (μ w) (code w) a h
    rw [← hgeom w a.1 x, hx]
  · intro w j a
    exact congrArg (fun mass => ENNReal.toReal mass / Fintype.card T) (hinv w j a)

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochProfileRecords
section
/-! # Descriptor and expanded costs of a seed's histogram network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K]

/-- Per-block bound for internal widths and individual table uses, including
the selector word and its histogram checks. -/
noncomputable def profilePayloadBound (e : PaidIdentity K D m) : ℕ :=
  2 * profileWidthBound e + ∑ i, Fintype.card (e.net i).Site

private theorem sum_recordCost {E : Type*} [Fintype E] (exp : Bool) (v : E → ℕ) :
    ∑ i, recordCost exp (v i) = Fintype.card E + if exp then ∑ i, v i else 0 := by
  cases exp <;> simp [recordCost, sum_add_distrib]

/-- Total number of internal descriptors and expanded costs of one actual seed
profile. External hooks will be charged to the old cable ends separately. -/
theorem seed_internal_records_le (e : PaidIdentity K D m) (exp : Bool) (j : ℕ)
    (q : Fin e.count → ℕ) (hq : ∑ i, q i = j) :
    (∑ v, recordCost exp (bankUses e j q v)) +
      2 * (∑ c, recordCost exp ((e.profile j q).width c)) ≤
    profileDescriptorBound e + (if exp then profilePayloadBound e * j else 0) := by
  rw [sum_recordCost, sum_recordCost]
  have he : (∑ c, (e.profile j q).width c) ≤ j * profileWidthBound e := by
    have ht (u : Fin D × Bool) : ‖antipodalPosition u‖ ≤ 1 := by rcases u with ⟨i,b⟩; cases b <;> simp [antipodalPosition]
    have hw := Profile.totalWidth e.net antipodalPosition ht j q hq
    change (∑ c, (Profile.network e.net antipodalPosition ht j q).width c) ≤ _
    rw [hw]
    have hqle (i : Fin e.count) : q i ≤ j :=
      (single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hq
    have hbank : (∑ i, q i * ∑ c, (e.net i).width c) ≤ j * ∑ i, ∑ c, (e.net i).width c := by
      rw [mul_sum]; exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hqle i)
    unfold profileWidthBound
    nlinarith only [hbank,Nat.zero_le (j*(2*D*m))]
  have hcardS : Fintype.card (e.profile j q).Site = Fintype.card (e.profile 0 (fun _ => 0)).Site := rfl
  have hcardE : Fintype.card (e.profile j q).Edge = Fintype.card (e.profile 0 (fun _ => 0)).Edge := rfl
  rw [hcardS,hcardE]
  cases exp with
  | false => simp [profileDescriptorBound]
  | true =>
    simp only [ite_true, profileDescriptorBound, profilePayloadBound]
    linarith only [he, sum_bankUses_le e j q hq]

/-- The retained old end of an inserted hook. -/
noncomputable def oldHookSite {P : Type*} {bits : P → ℕ} (N : Network D P bits) (S : Finset N.Edge)
    (k : N.CutPorts S) : N.Site := (N.cut S).attach (.inr k)

/-- Cost of all retained or exposed old ends at the given site test. -/
noncomputable def endRecords {P : Type*} {bits : P → ℕ} (N : Network D P bits) (exp : Bool)
    (test : N.Site → Prop) : ℕ :=
  testedWidth (fun c => recordCost exp (N.width c)) (fun c => test (N.src c)) +
  testedWidth (fun c => recordCost exp (N.width c)) (fun c => test (N.dst c))

/-- The old ends exposed as hooks form a subset of the old end records. -/
theorem hook_records_le {P : Type*} {bits : P → ℕ} (N : Network D P bits) (S : Finset N.Edge)
    (exp : Bool) (test : N.Site → Prop) :
    (∑ k : N.CutPorts S, if test (oldHookSite N S k) then recordCost exp (N.cutWidths S k) else 0) ≤
      endRecords N exp test := by
  classical
  have side (f : N.Edge → ℕ) : (∑ e : ↥S, f e.val) ≤ ∑ e, f e := by
    rw [Finset.sum_coe_sort]
    exact sum_le_sum_of_subset (subset_univ _)
  rw [Fintype.sum_sum_type (fun k : ↥S ⊕ ↥S =>
    if test (oldHookSite N S k) then recordCost exp (N.cutWidths S k) else 0)]
  exact Nat.add_le_add (side (fun c => if test (N.src c) then recordCost exp (N.width c) else 0))
    (side (fun c => if test (N.dst c) then recordCost exp (N.width c) else 0))

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridCells
section
/-! # Public Cayley cells for the private routes of Proposition 7.2

A cell and a generator index determine each channel and its two endpoints, whether or
not a private route uses the channel. Packing uses the private hop directions and their
congestion bound. The local record count charges both ends separately, including loops.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {G J : Type} [Group G] [Fintype G] [Fintype J]
variable (cell : N.Site → G) (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (step : J → G) (H : ℕ)

/-- The directed cable numbered `(g,j)` runs from `g` to `g * step j`. -/
noncomputable abbrev cayleyGrid : Network D P bits :=
  (N.cellNetwork cell position).uniformGrid (fun q : G × J => q.1) (fun q => q.1 * step q.2) H

/-- Load counted at a cell's source ends on the distinct-cell wires. -/
noncomputable def crossingLoad (g : G) : ℕ :=
  ∑ e : N.CrossingEdge cell, if cell (N.src e.val) = g then N.width e.val else 0

/-- Choose a neighbor label privately for each crossing hop. A bound on the outgoing
width at a cell bounds the load of every one of its directed cables. -/
noncomputable def cayleyPacking
    (neighbor : ∀ e : N.CrossingEdge cell, ∃ j, cell (N.src e.val) * step j = cell (N.dst e.val))
    (congestion : ∀ g, N.crossingLoad cell g ≤ H) :
    (N.cellNetwork cell position).ChannelPacking (fun q : G × J => q.1)
      (fun q => q.1 * step q.2) H := by
  let ch (e : N.CrossingEdge cell) : G × J := (cell (N.src e.val), (neighbor e).choose)
  refine ⟨ch, fun _ => rfl, fun e => (neighbor e).choose_spec, fun q => ?_⟩
  have hsum : (∑ e : {e : N.CrossingEdge cell // ch e = q}, N.width e.val.val) =
      ∑ e : N.CrossingEdge cell, if ch e = q then N.width e.val else 0 := by
    rw [← sum_filter, sum_subtype (p := fun e => ch e = q) _ (fun _ => by simp)]
  apply le_trans (b := ∑ e : {e : N.CrossingEdge cell // ch e = q}, N.width e.val.val)
  · exact (sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ => rfl).le
  rw [hsum]
  apply le_trans _ (congestion q.1)
  apply sum_le_sum
  intro e _
  by_cases he : ch e = q
  · simp [he, show cell (N.src e.val) = q.1 from congrArg Prod.fst he]
  · simp [he]

/-- The cell boxes and all public neighbor cables together compute the original fine
network on the same external input. -/
theorem value_cayleyGrid {R : Type*} [CommSemiring R] (table : N.Tables R) (x : Ports bits)
    (neighbor : ∀ e : N.CrossingEdge cell, ∃ j, cell (N.src e.val) * step j = cell (N.dst e.val))
    (congestion : ∀ g, N.crossingLoad cell g ≤ H) :
    (N.cayleyGrid cell position step H).value
      ((N.cayleyPacking cell position step H neighbor congestion).tables
        (N.cellTables cell position table)) x = N.value table x :=
  ((N.cayleyPacking cell position step H neighbor congestion).value_uniformGrid _ x).trans
    (N.value_cellNetwork cell position table x)

/-- Subdivide the original routes, retain same-cell hops in their boxes, and pack the
remaining wires into the public grid. The output tensor is unchanged for every input. -/
theorem exists_grid_of_routes {R : Type*} [CommSemiring R] (table : N.Tables R)
    (routes : N.WireRoutes) (cells : (N.subdivide routes).Site → G)
    (neighbor : ∀ e : (N.subdivide routes).CrossingEdge cells,
      ∃ j, cells ((N.subdivide routes).src e.val) * step j = cells ((N.subdivide routes).dst e.val))
    (congestion : ∀ g, (N.subdivide routes).crossingLoad cells g ≤ H) :
    ∃ table' : ((N.subdivide routes).cayleyGrid cells position step H).Tables R,
      ∀ x, ((N.subdivide routes).cayleyGrid cells position step H).value table' x = N.value table x :=
  ⟨_, fun x => ((N.subdivide routes).value_cayleyGrid cells position step H
    (N.subdivideTables routes table) x neighbor congestion).trans (N.value_subdivide routes table x)⟩

/-- Exact descriptor count at any public grid cell. In expanded mode, a cable record
also charges all its bits. Each generator has one initial and one final end at the cell. -/
theorem cayleyGrid_records [Fintype P] (expanded : Bool) (prior payload : G → ℕ) (g : G) :
    localRecords (N.cayleyGrid cell position step H) expanded prior payload (· = g) =
      boxCost expanded (prior g) (payload g) + 2 * Fintype.card J * recordCost expanded H +
        testedWidth (fun i => recordCost expanded (bits i)) (fun i => cell (N.attach i) = g) := by
  let w := recordCost expanded H
  have src : (∑ q : G × J, if q.1 = g then w else 0) = Fintype.card J * w := by
    rw [Fintype.sum_prod_type_right]
    simp
  have dst : (∑ q : G × J, if q.1 * step q.2 = g then w else 0) = Fintype.card J * w := by
    rw [Fintype.sum_prod_type_right]
    have leg (j : J) : (∑ s : G, if s * step j = g then w else 0) = w := by
      calc
        _ = ∑ s : G, if s = g then w else 0 :=
          Equiv.sum_comp (Equiv.mulRight (step j)) (fun s => if s = g then w else 0)
        _ = _ := by simp
    simp [leg]
  unfold localRecords
  change (∑ i : G, if i = g then boxCost expanded (prior i) (payload i) else 0) +
    (∑ q : G × J, if q.1 = g then w else 0) + (∑ q : G × J, if q.1 * step q.2 = g then w else 0) +
    _ = _
  rw [src, dst]
  simp only [sum_ite_eq', mem_univ, ite_true]
  dsimp only [w]
  ring

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridRepeat
section
/-! # Keeping the bottom bundle on the same public grid

All copies of a cell occupy the same physical box. On each directed host channel the
copy-number slices of one wide cable carry the independent indices of the copies.
External slots remain individually addressable for the original exterior contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Packing BorderVNP.Shortening
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (b : ℕ)

/-- Repeat every cable width in the physical grid while keeping one cable per direction
and cell. External ports carry the original copy labels. -/
abbrev repeatGrid : Network D (Fin b × P) (fun p => bits p.2) where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width e := b * N.width e
  attach p := N.attach p.2
  position := N.position
  in_ball := N.in_ball

/-- Split every physical cable word into its consecutive one-copy words. -/
def repeatWords : (N.repeatGrid b).Assignment ≃ (Fin b → N.Assignment) where
  toFun z i e := Profile.blocks (z e) i
  invFun a e := Profile.blocks.symm (fun i => a i e)
  left_inv z := funext fun e => Profile.blocks.symm_apply_apply (z e)
  right_inv a := by funext i e; exact congrFun (Profile.blocks.apply_symm_apply (fun j => a j e)) i

variable {R : Type*} [CommSemiring R]

/-- The one private box reads its table on each cable slice, multiplying the independent
copy factors. The same private table and slice convention are used throughout the bundle. -/
noncomputable def repeatTables (table : N.Tables R) : (N.repeatGrid b).Tables R :=
  fun v a x => ∏ i : Fin b, table v (fun e => Profile.blocks (a e) i)
    (fun p => x ⟨(i,p.val),p.property⟩)

/-- The contracted repeated box computes the pointwise product on independent external
assignments. No copy's edge assignment is tied to the assignment of any other copy. -/
theorem value_repeatGrid (table : N.Tables R) (x : Ports (fun p : Fin b × P => bits p.2)) :
    (N.repeatGrid b).value (N.repeatTables b table) x =
      ∏ i : Fin b, N.value table (fun p => x (i,p)) := by
  classical
  unfold value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (N.repeatWords b)
  intro z
  change (∏ v : N.Site, ∏ i : Fin b, N.read table (N.repeatWords b z i) (fun p => x (i,p)) v) =
    ∏ i : Fin b, ∏ v : N.Site, N.read table (N.repeatWords b z i) (fun p => x (i,p)) v
  rw [Finset.prod_comm]

/-- In the paper's pack tree the physical bottom grid may replace the disjoint copies
without changing the tensor on its copy-indexed external slots. -/
theorem repeatGrid_tensor_parallel (table : N.Tables R) :
    (Pack.mk (N.repeatGrid b) (N.repeatTables b table)).tensor =
      (parallelPacks (fun _ : Fin b => (⟨N,table⟩ : ValuedPack R D bits))).tensor := by
  funext x
  exact (N.value_repeatGrid b table x).trans
    (parallel_value (fun _ : Fin b => N) (fun _ => table) x).symm

/-- Each local box and its directed neighbor records are charged once. The widths of
internal words are multiplied by `b`, and the external records repeat for every copy. -/
theorem repeatGrid_records [Fintype P] (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    localRecords (N.repeatGrid b) expanded prior payload test =
      testedWidth (fun v => boxCost expanded (prior v) (payload v)) test +
      testedWidth (fun e => recordCost expanded (b * N.width e)) (fun e => test (N.src e)) +
      testedWidth (fun e => recordCost expanded (b * N.width e)) (fun e => test (N.dst e)) +
      b * testedWidth (fun p => recordCost expanded (bits p)) (fun p => test (N.attach p)) := by
  unfold localRecords
  congr 1
  unfold testedWidth
  rw [Fintype.sum_prod_type]
  simp

/-- On the Cayley grid, the exact charge per site is one box, two ends per direction,
and the copy-indexed external records. Every end is a single record of width `b*H`. -/
theorem repeatCayley_records {G J : Type} [Group G] [Fintype G] [Fintype J] [Fintype P]
    (cell : N.Site → G) (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (step : J → G) (H : ℕ) (expanded : Bool) (prior payload : G → ℕ) (g : G) :
    localRecords ((N.cayleyGrid cell position step H).repeatGrid b) expanded prior payload (· = g) =
      boxCost expanded (prior g) (payload g) + 2 * Fintype.card J * recordCost expanded (b * H) +
        b * testedWidth (fun i => recordCost expanded (bits i)) (fun i => cell (N.attach i) = g) := by
  rw [repeatGrid_records]
  have hc := N.cayleyGrid_records cell position step (b*H) expanded prior payload g
  unfold localRecords at hc
  exact congrArg (· + b * _) (Nat.add_right_cancel hc)

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCellCapacity
section
/-! # Compact bank size is charged to the actual incident records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)

private theorem filter_sum {A : Type*} [Fintype A] (p : A → Prop) (f : A → ℕ) :
    (∑ t : {t // p t}, f t.val) = ∑ t, if p t then f t else 0 := by
  rw [← sum_filter, sum_subtype (p := p) _ (fun _ => by simp) f]

/-- Summing both endpoint widths counts every internal wire twice and every crossing
endpoint once. All attached port widths occur once. -/
theorem incidence_width :
    guessedSize N cell c + suppliedSize N cell c + guessedSize N cell c =
    testedWidth N.width (fun e => cell (N.src e) = c) +
    testedWidth N.width (fun e => cell (N.dst e) = c) +
    testedWidth bits (fun p => cell (N.attach p) = c) := by
  have inside : guessedSize N cell c = ∑ e : N.Edge,
      if cell (N.src e) = c ∧ cell (N.dst e) = c then N.width e else 0 := by
    unfold guessedSize
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro e he
      simp only [Set.mem_range,Subtype.exists,exists_prop,exists_eq_right] at he
      simp [he]
    · intro e
      simp [e.property]
  have crossing : (∑ e : Boundary N cell c, N.width e.val.val) = ∑ e : N.Edge,
      if cell (N.src e) ≠ cell (N.dst e) ∧ (cell (N.src e) = c ∨ cell (N.dst e) = c) then N.width e else 0 := by
    apply Fintype.sum_of_injective (fun e : Boundary N cell c => e.val.val) (Subtype.val_injective.comp Subtype.val_injective)
    · intro e he
      have hn : ¬(cell (N.src e) ≠ cell (N.dst e) ∧ (cell (N.src e) = c ∨ cell (N.dst e) = c)) :=
        fun h => he ⟨⟨⟨e,h.1⟩,h.2⟩,rfl⟩
      simp [hn]
    · intro e
      simp [e.val.property,e.property]
  unfold suppliedSize testedWidth
  simp only [inside,Fintype.sum_sum_type,suppliedWidth,Sum.elim_inl,Sum.elim_inr]
  have portEq := filter_sum (fun p => cell (N.attach p) = c) bits
  rw [crossing,portEq]
  have point (e : N.Edge) :
      (if cell (N.src e) = c ∧ cell (N.dst e) = c then N.width e else 0) +
      (if cell (N.src e) ≠ cell (N.dst e) ∧ (cell (N.src e) = c ∨ cell (N.dst e) = c) then N.width e else 0) +
      (if cell (N.src e) = c ∧ cell (N.dst e) = c then N.width e else 0) =
      (if cell (N.src e) = c then N.width e else 0) + (if cell (N.dst e) = c then N.width e else 0) := by
    by_cases hs : cell (N.src e) = c <;> by_cases hd : cell (N.dst e) = c <;>
      by_cases he : cell (N.src e) = cell (N.dst e) <;> simp_all
  have heq := congrArg (fun f : N.Edge → ℕ => ∑ e, f e) (funext point)
  simp only [sum_add_distrib] at heq
  omega

private theorem mono {A : Type*} [Fintype A] (f : A → ℕ) (p : A → Prop) :
    testedWidth f p ≤ testedWidth (fun x => recordCost true (f x)) p := by
  unfold testedWidth
  apply sum_le_sum
  intro x _
  by_cases h : p x <;> simp [h,recordCost]


/-- All canonical wire and supplied bits fit in the paper's local expanded record count. -/
theorem wireCapacity_le (prior payload : N.Site → ℕ) :
    guessedSize N cell c + suppliedSize N cell c ≤
      localRecords N true prior payload (fun v => cell v = c) := by
  have hs := mono N.width (fun e => cell (N.src e) = c)
  have hd := mono N.width (fun e => cell (N.dst e) = c)
  have hp := mono bits (fun p => cell (N.attach p) = c)
  have he := incidence_width N cell c
  unfold localRecords
  dsimp only
  omega

omit [Fintype P] in
/-- Site staging uses exactly the sum of the required widths on the owning cell. -/
theorem siteSize_eq (aux : N.Site → ℕ) : siteSize N cell c aux = testedWidth aux (fun v => cell v = c) :=
  filter_sum _ _

end Packing.CellAddresses

namespace Packing.CellAddresses

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)

/-- The sum of per-site staging costs in a cell is controlled by the sum of
the original physical charges in that cell. -/
theorem stagedCapacity_le (aux prior payload : N.Site → ℕ) (K : ℕ)
    (stage : ∀ v, aux v ≤ K*localRecords N true prior payload (fun u => u = v)) :
    guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c ≤
      (K+1)*localRecords N true prior payload (fun v => cell v = c) := by
  let sites := univ.filter (fun v : N.Site => cell v = c)
  have cost := localRecords_near N true prior payload id sites
  have same : (fun u : N.Site => id u ∈ sites) = (fun u => cell u = c) := by
    funext u; apply propext; simp [sites]
  rw [same] at cost
  simp only [id_eq] at cost
  have ha : siteSize N cell c aux = ∑ v ∈ sites, aux v := by
    rw [siteSize_eq,testedWidth,←sum_filter]
  have hb := sum_le_sum (s := sites) (fun v _ => stage v)
  rw [← mul_sum,← cost,← ha] at hb
  have hw := wireCapacity_le N cell c prior payload
  rw [Nat.add_mul,one_mul]
  omega

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPowerCopies
section
/-! # Power words in repeated bottom boxes and parallel child packs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Packing Shortening MvPolynomial
open scoped Classical BigOperators

variable {D b c : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]

/-- One slice of the incident words at a repeated public grid box. Hidden
private variables can differ among the copies, so each slice has its own table. -/
def gridSlice {N : Network D P bits} {V : Type*} (i : Fin c) (table : N.Tables V) :
    (N.repeatGrid c).Tables V :=
  fun v z x => table v (fun e => Profile.blocks (z e) i)
    (fun p => x ⟨(i,p.val),p.property⟩)

/-- A public bottom site multiplies all conditioned copy terms in one box. -/
noncomputable def repeatedTags {N : Network D P bits}
    (tags : Fin c → N.Tables (Entry Param Gadget)) : (N.repeatGrid c).Tables (Entry Param Gadget) :=
  fun v z x => ∏ i, gridSlice i (tags i) v z x

omit [Fintype Param] in
/-- The interpreted grouped box contracts exactly as the product of all the
conditioned copies on independent external words. -/
theorem value_repeatedTags {N : Network D P bits} {E : Type*} [CommSemiring E]
    (tags : Fin c → N.Tables (Entry Param Gadget)) (values : Gadget → E)
    (x : Ports (fun p : Fin c × P => bits p.2)) :
    (N.repeatGrid c).value (fun v z y => interpret values (repeatedTags tags v z y)) x =
      ∏ i, N.value (fun v z y => interpret values (tags i v z y)) (fun p => x (i,p)) := by
  unfold Network.value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (N.repeatWords c)
  intro a
  simp only [Network.read, repeatedTags, map_prod, gridSlice, Network.repeatWords]
  exact Finset.prod_comm

namespace PowerWords

/-- Keeping all copy numbers as part of the original batch labels makes
the single, repeated grid site account for each unary word precisely once. -/
noncomputable def repeated {N : Network D P bits}
    (tags : Fin c → N.Tables (Entry Param Gadget))
    (words : ∀ i, PowerWords Team Param Gadget b N (tags i)) :
    PowerWords (Fin c × Team) Param Gadget b (N.repeatGrid c) (repeatedTags tags) where
  site w := (words w.1.1).site (w.1.2, w.2)
  selected v z x w := if repeatedTags tags v z x = 0 then false else
    gridSlice w.1.1 (words w.1.1).selected v z x (w.1.2, w.2)
  located v z x w hb := by
    split at hb
    · contradiction
    · exact (words w.1.1).located v _ _ _ hb
  exact v z x := by
    by_cases hz : repeatedTags tags v z x = 0
    · simp only [hz, ite_true, slotPower_false, Finset.sum_const_zero]
      rfl
    · simp only [hz, ite_false]
      have allp := Finset.prod_ne_zero_iff.mp hz
      rw [repeatedTags, counters_prod (fun i => gridSlice i (tags i) v z x)
        (fun i => allp i (Finset.mem_univ i)), counters_passed]
      change (∑ i, (counters (tags i v _ _)).1) = _
      simp_rw [(words _).exact]
      simp only [PowerSlot, Fintype.sum_prod_type, gridSlice, slotPower]
      rfl

private theorem child_sum (i : I) (sel : PowerSlot Team Param b → Bool) :
    (∑ w, slotPower w (sel w)) =
      ∑ w : PowerSlot (I × Team) Param b, slotPower w
        (if w.1.1 = i then sel (w.1.2,w.2) else false) := by
  simp only [PowerSlot, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    rfl
  · intro j _ hji
    simp [hji]
  · simp

/-- Parallel packs use the pair of the child index and its batch as their
new batch label. All seed and initial sites retain their own local tables. -/
noncomputable def parallel {N : I → Network D P bits}
    (tags : ∀ i, (N i).Tables (Entry Param Gadget))
    (words : ∀ i, PowerWords Team Param Gadget b (N i) (tags i)) :
    PowerWords (I × Team) Param Gadget b (Network.parallel N) (Network.parallelTables N tags) where
  site w := ⟨w.1.1, (words w.1.1).site (w.1.2, w.2)⟩
  selected v z x w := if w.1.1 = v.1 then
    Network.parallelTables N (fun i => (words i).selected) v z x (w.1.2, w.2) else false
  located v z x w hb := by
    rcases v with ⟨i,v⟩
    rcases w with ⟨⟨j,t⟩,p,k⟩
    split at hb
    · rename_i hj
      change j = i at hj
      subst j
      exact congrArg (Sigma.mk i) ((words i).located v _ _ (t,p,k) hb)
    · contradiction
  exact v z x := by
    rcases v with ⟨i,v⟩
    change (counters (tags i v _ _)).1 = _
    refine ((words i).exact v _ _).trans ?_
    exact child_sum i (Network.parallelTables N (fun i => (words i).selected) ⟨i,v⟩ z x)

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamProbeWordLift
section
/-! # Appending a high zero bit to a physical RAM operand

Every read/write sort pair uses an extra phase bit in its address ordinal. The
ordinary RAM still has its full address space. Before staging the five sorter
words, a fixed table overwrites each scratch copy of a RAM operand by its exact
zero extension. Both the source and all unrelated stacks are preserved.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP RAMTape SuccessorFields SliceArithmetic.CallClear

variable {K : Type} [DecidableEq K]

/-- Clear the old copy, push its high zero, then prepend the low bits of the unchanged source. -/
def extendWord (src dst tmp : K) : FiniteRoutine K :=
  ((clear dst).followedBy (FiniteRoutine.ofRoutine (Routine.push dst false))).followedBy
    (prependCopy src dst tmp)

/-- Bit-exact zero extension. The width of the RAM word affects only the execution time. -/
theorem extendWord_runs (src dst tmp : K) (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (s : Stacks K) (hs : s tmp = []) :
    (extendWord src dst tmp).Runs ((s dst).length + 5*(s src).length + 4) s
      (Function.update s dst (s src ++ [false])) := by
  let u := Function.update s dst []
  let v := Function.update s dst [false]
  have a := clear_runs dst s
  have b : (FiniteRoutine.ofRoutine (Routine.push dst false)).Runs 1 u v := by
    change (Routine.push dst false).Runs _ _ _
    simpa [u, v, Function.update_idem] using Routine.runs_push dst false u
  have c := prependCopy_runs src dst tmp hsd hst hdt v (by simpa [v, hdt.symm] using hs)
  simpa only [extendWord, u, v, Function.update_of_ne hsd, Function.update_self, Function.update_idem,
    show (s dst).length+1+1+(5*(s src).length+2) = (s dst).length+5*(s src).length+4 by omega] using
      (a.followedBy b).followedBy c

/-- Straight-line table of zero extensions, one per operand. -/
def extendAll {ι : Type} (tmp : K) (src dst : ι → K) : List ι → FiniteRoutine K
  | [] => .ret
  | k :: ks => (extendWord (src k) (dst k) tmp).followedBy (extendAll tmp src dst ks)

end TeamProbeEmit

end BorderVNP
end Computability
end OAI
end
