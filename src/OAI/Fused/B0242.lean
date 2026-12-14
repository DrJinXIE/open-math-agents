-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0228
import OAI.Computability.BorderVNP.CoverSiteRoundingLoads
import OAI.Fused.B0103x4
import OAI.Fused.B0176
import OAI.Fused.B0227
import OAI.Fused.B0136
import OAI.Computability.BorderVNP.ShortenEpochPhysicalMidpoints
import OAI.Fused.B0197x0
import OAI.Fused.B0026
import OAI.Fused.B0107x0
import OAI.Fused.B0131x3
import OAI.Fused.B0194x2

-- SOURCE OAI.Computability.BorderVNP.CoverSiteRoundingResult
section
/-!
# The final site-rounding estimates of Lemma 6.1

The last motion is fixed globally for the pack. Its positive nonlocal width
is the width of segments whose endpoints go to distinct sites. Each such
width contributes at both sites to the incidence histogram. The two bounds
below use exactly the same motion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset UpperHalfPlane BorderVNP.Cover.Frame

private theorem center_return : toBaseTile I = 1 := by
  let u := toBaseTile I
  have h := (toBaseTile_mem I).1 u
  have he : gammaSL 1 u • I = I := dist_le_zero.mp (by change dist (gammaSL 1 u • I) I ≤ dist (gammaSL 1 u • I) (gammaSL 1 u • I) at h; rwa [dist_self] at h)
  exact eq_one_of_fix u I he

/-- The site's own deck address is precisely the label used to define it. -/
theorem surfaceAddress_site (d : ℕ) (t : Deck (d+1)) : surfaceAddress d (deckSite d t) = t := by
  induction t using QuotientGroup.induction_on with
  | _ b =>
    change (((toBaseTile (gammaSL 1 b • I))⁻¹ : gamma 1) : Deck (d+1)) = _
    rw [toBaseTile_smul,center_return,one_mul,inv_inv]

/-- Rounding does not change the tile address. -/
theorem surfaceAddress_roundedSite (d : ℕ) (x : Surface (d+1)) :
    surfaceAddress d (roundedSite d x) = surfaceAddress d x := surfaceAddress_site d _

private theorem productRoundingFailure_mem {q : ℕ} (d : ℕ) (x y : Fin q → Surface (d+1)) :
    0 ≤ productRoundingFailure d x y ∧ productRoundingFailure d x y ≤ 1 := by
  classical
  unfold productRoundingFailure
  split_ifs <;> norm_num

/-- Joint site rounding bounds the nonlocal bits and the concentration of their two
endpoint incidences simultaneously. The first constant is independent of the length
list, the cover level, the motion denominator, and the network. -/
theorem site_rounding_bounds : ∃ C ≥ (0:ℝ), ∀ {L : Type} [Fintype L] (r : L → ℝ),
    (∀ l, 0 ≤ r l) → (∀ l, 4*r l ≤ 1) →
    ∃ (a m : ℕ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a),
    ∀ (q : ℕ) (ρ : ℝ), ∃ N : ℕ, ∀ d {W : Type*} [Fintype W] (ℓ : W → L) (w : W → ℝ),
      (∀ j, 0 ≤ w j) →
      ∀ (c : W → Fin q → Surface (d+2+2*a)) (p : W × Bool → Fin q → Surface (d+2+2*a)),
      (∀ j k, dist (p (j,false) k) (p (j,true) k) ≤ r (ℓ j)) →
      (∀ b k, dist (c b.1 k) (p b k) ≤ ρ) →
      ∃ σ : Fin q → Fin m,
      let out (b : W × Bool) (k : Fin q) := surfaceMotion (hu (σ k)) (d+2) (p b k)
      let keep (j : W) := w j * productRoundingFailure (d+1) (out (j,false)) (out (j,true))
      let centers (j : W) (k : Fin q) := addressAt (d+2+2*a) (by omega) (c j k)
      let ends (b : W × Bool) (k : Fin q) := surfaceAddress (d+1) (roundedSite (d+1) (out b k))
      (∑ j, keep j) ≤ q*C * ∑ j, w j * r (ℓ j) ∧
        tileConcentration (tileMass ends (fun b => keep b.1)) ≤
          2*N * tileConcentration (tileMass centers w) := by
  classical
  obtain ⟨C,hC,choice⟩ := exists_rounding_choice
  refine ⟨C,hC,?_⟩
  intro L _ r hnon hsmall
  obtain ⟨a,m,u,hu,hs⟩ := choice r hnon hsmall
  refine ⟨a,m,u,hu,?_⟩
  intro q ρ
  obtain ⟨N,hload⟩ := rounding_load_bounds ρ a q
  refine ⟨N,?_⟩
  intro d W _ ℓ w hw c p hd hr
  obtain ⟨σ,hσ⟩ := hs q (d+1) ℓ w hw (fun j => p (j,false)) (fun j => p (j,true)) hd
  refine ⟨σ,?_⟩
  intro out keep centers ends
  have hkeep (b : W × Bool) : 0 ≤ keep b.1 ∧ keep b.1 ≤ w b.1 := by
    have h := productRoundingFailure_mem (d+1) (out (b.1,false)) (out (b.1,true))
    exact ⟨mul_nonneg (hw _) h.1, (mul_le_mul_of_nonneg_left h.2 (hw _)).trans_eq (mul_one _)⟩
  have hl := (hload d (fun k => u (σ k)) (fun k => hu (σ k)) w (fun b => keep b.1) hw hkeep c p hr).2
  have he : ends = fun b k => surfaceAddress (d+1) (out b k) :=
    funext fun b => funext fun k => surfaceAddress_roundedSite (d+1) (out b k)
  rw [he]
  exact ⟨hσ,by simpa [centers,out,mul_comm (2:ℝ)] using hl⟩

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverSiteRoundingFinite
section
/-!
# Final rounding on any finite product of congruence surfaces

The frame motion table and tile loads are invariant under renaming the
coordinate set. This allows the same table to be used directly on a host
whose factors are indexed by the sign vectors of the crossing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset BorderVNP.Cover.Frame
open scoped Classical

/-- The bit recorded if the two endpoints round to distinct product sites. -/
noncomputable def coordinateRoundingFailure {I : Type*} (d : ℕ) (x y : I → Surface (d+1)) : ℝ :=
  if (fun i => roundedSite d (x i)) = (fun i => roundedSite d (y i)) then 0 else 1

private theorem rounding_reindex {I : Type*} {q : ℕ} (e : I ≃ Fin q) (d : ℕ) (x y : I → Surface (d+1)) :
    productRoundingFailure d (x ∘ e.symm) (y ∘ e.symm) = coordinateRoundingFailure d x y := by
  have he : (fun i => roundedSite d (x (e.symm i))) = (fun i => roundedSite d (y (e.symm i))) ↔
      (fun i => roundedSite d (x i)) = (fun i => roundedSite d (y i)) := by
    constructor
    · intro h; exact funext fun i => by simpa using congrFun h (e i)
    · intro h; exact funext fun i => congrFun h (e.symm i)
  simp only [productRoundingFailure,coordinateRoundingFailure,Function.comp_apply,he]

private theorem tileConcentration_reindex {E T U : Type*} [Fintype E] [Fintype T] [Fintype U]
    [DecidableEq T] [DecidableEq U] (e : T ≃ U) (loc : E → T) (w : E → ℝ) :
    tileConcentration (tileMass (e ∘ loc) w) = tileConcentration (tileMass loc w) := by
  have h (t) : tileMass (e ∘ loc) w (e t) = tileMass loc w t := by simp [tileMass]
  unfold tileConcentration Epoch.binEnergy
  rw [Fintype.card_congr e,← e.sum_comp (fun u => (tileMass (e ∘ loc) w u)^2)]
  simp only [h]

/-- A single finite Hecke table controls total rounded width and both endpoint
loads on every finite product, with the same constants on every level. -/
theorem finite_site_rounding_bounds : ∃ C ≥ (0:ℝ), ∀ {L : Type} [Fintype L] (r : L → ℝ),
    (∀ l, 0 ≤ r l) → (∀ l, 4*r l ≤ 1) →
    ∃ (a m : ℕ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a),
    ∀ (I : Type*) [Fintype I] (ρ : ℝ), ∃ N : ℕ, ∀ d {W : Type*} [Fintype W] (ℓ : W → L) (w : W → ℝ),
      (∀ j, 0 ≤ w j) →
      ∀ (c : W → I → Surface (d+2+2*a)) (p : W × Bool → I → Surface (d+2+2*a)),
      (∀ j k, dist (p (j,false) k) (p (j,true) k) ≤ r (ℓ j)) →
      (∀ b k, dist (c b.1 k) (p b k) ≤ ρ) →
      ∃ σ : I → Fin m,
      let out (b : W × Bool) (k : I) := surfaceMotion (hu (σ k)) (d+2) (p b k)
      let keep (j : W) := w j * coordinateRoundingFailure (d+1) (out (j,false)) (out (j,true))
      let centers (j : W) (k : I) := addressAt (d+2+2*a) (by omega) (c j k)
      let ends (b : W × Bool) (k : I) := surfaceAddress (d+1) (roundedSite (d+1) (out b k))
      (∑ j, keep j) ≤ Fintype.card I*C * ∑ j, w j * r (ℓ j) ∧
        tileConcentration (tileMass ends (fun b => keep b.1)) ≤
          2*N * tileConcentration (tileMass centers w) := by
  obtain ⟨C,hC,choose⟩ := site_rounding_bounds
  refine ⟨C,hC,?_⟩
  intro L _ r hr hsmall
  obtain ⟨a,m,u,hu,h⟩ := choose r hr hsmall
  refine ⟨a,m,u,hu,?_⟩
  intro I _ ρ
  let e := Fintype.equivFin I
  obtain ⟨N,hN⟩ := h (Fintype.card I) ρ
  refine ⟨N,?_⟩
  intro d W _ ℓ w hw c p hd hc
  obtain ⟨σ,hσ⟩ := hN d ℓ w hw (fun j => c j ∘ e.symm) (fun b => p b ∘ e.symm)
    (fun j k => hd j (e.symm k)) (fun b k => hc b (e.symm k))
  refine ⟨σ ∘ e,?_⟩
  intro out keep centers ends
  let key (l : ℕ) := e.arrowCongr (Equiv.refl (Deck l))
  have moved (b : W × Bool) (k : Fin (Fintype.card I)) :
      surfaceMotion (hu (σ k)) (d+2) (p b (e.symm k)) = out b (e.symm k) := by
    simp [out]
  have hk (j : W) : w j * productRoundingFailure (d+1)
      (fun k => surfaceMotion (hu (σ k)) (d+2) (p (j,false) (e.symm k)))
      (fun k => surfaceMotion (hu (σ k)) (d+2) (p (j,true) (e.symm k))) = keep j := by
    simp_rw [moved]; exact congrArg (w j * ·) (rounding_reindex e (d+1) (out (j,false)) (out (j,true)))
  dsimp only [Function.comp_apply] at hσ
  simp_rw [hk] at hσ
  refine ⟨hσ.1,?_⟩
  have hl := hσ.2
  simp_rw [moved] at hl
  change tileConcentration (tileMass (key (d+2) ∘ ends) (fun b => keep b.1)) ≤
    2*N * tileConcentration (tileMass (key (d+2+2*a) ∘ centers) w) at hl
  simpa only [tileConcentration_reindex] using hl

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundRecords
section
/-!
# Retained public and expanded records at the final site motion

Every old descriptor is tested at the moved location of its own incident site.
This treats both ends of a long uncharged cable separately. The motion has
boundedly many input tiles per output tile, and rounding preserves that tile
name.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open BorderVNP.Crossing BorderVNP.Shortening BorderVNP.Cover BorderVNP.Cover.Frame Finset
open scoped Classical

private theorem width_test_mono {E : Type*} [Fintype E] (f : E → ℕ) {s t : E → Prop}
    (h : ∀ x, s x → t x) : testedWidth f s ≤ testedWidth f t := by
  unfold testedWidth
  apply sum_le_sum
  intro x _
  by_cases hs : s x
  · simp [hs,h x hs]
  · simp [hs]

private theorem localRecords_mono {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (ex : Bool) (prior payload : N.Site → ℕ) {s t : N.Site → Prop}
    (h : ∀ v, s v → t v) : localRecords N ex prior payload s ≤ localRecords N ex prior payload t := by
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (width_test_mono _ h)
    (width_test_mono _ (fun e => h (N.src e)))) (width_test_mono _ (fun e => h (N.dst e))))
      (width_test_mono _ (fun p => h (N.attach p)))

/-- One uniform per-tile record factor works for every candidate final motion, for both
public and expanded data, and includes all original boxes, ports, ends and histories. -/
theorem final_round_record_bounds (a : ℕ) (I : Type) [Fintype I] : ∃ C : ℕ, ∀ d (g : I → SL) (hg : ∀ i, Clears (g i) a)
    {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (x : N.Site → SurfaceHost I (d+2+2*a)) (prior payload : N.Site → ℕ) (ex : Bool)
    (M : ℕ), (∀ s, localRecords N ex prior payload (fun v =>
        (fun k => addressAt (d+2+2*a) (by omega) (x v k)) = s) ≤ M) →
    ∀ t, localRecords N ex prior payload (fun v =>
        (fun k => surfaceAddress (d+1) (roundedSite (d+1) (surfaceMotion (hg k) (d+2) (x v k)))) = t) ≤ C*M := by
  classical
  obtain ⟨C,hC⟩ := finite_product_motion_neighbors 0 a I
  refine ⟨C,?_⟩
  intro d g hg D P _ bits N x prior payload ex M hm t
  obtain ⟨sources,hin,_,hmem⟩ := hC d g hg
  let src (v : N.Site) (k : I) := addressAt (d+2+2*a) (by omega) (x v k)
  let dest (v : N.Site) (k : I) := surfaceAddress (d+1) (surfaceMotion (hg k) (d+2) (x v k))
  have he (v : N.Site) : src v ∈ sources (dest v) := hmem (fun k => x v k) (fun k => x v k) (by simp)
  simp only [surfaceAddress_roundedSite]
  change localRecords N ex prior payload (fun v => dest v = t) ≤ C*M
  calc
    _ ≤ localRecords N ex prior payload (fun v => src v ∈ sources t) :=
      localRecords_mono (s := fun v => dest v = t) (t := fun v => src v ∈ sources t)
        _ _ _ _ (fun v hv => hv ▸ he v)
    _ = _ := localRecords_near _ _ _ _ src (sources t)
    _ ≤ ∑ _s ∈ sources t, M := sum_le_sum (fun s _ => hm s)
    _ ≤ C*M := by simpa using Nat.mul_le_mul_right M (hin t)

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundInitial
section
/-!
# The site potential and its initial segment realization

The nonlocal site width `B` counts each active wire once. The incidence
histogram counts both ends. The subdivision of the actual input pack turns the
site potential into the two initial bounds used in the shortening recurrence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Epoch Finset
open scoped Classical

variable {D : ℕ} {P R I : Type*} [Fintype I] {bits : P → ℕ} {d : ℕ} {L h : ℝ}
  {p : Pack D P bits R} (s : SiteRoutes p I d L)

/-- Total nonlocal charged width of the site pack. -/
noncomputable def nonlocalWidth : ℝ := ∑ e, if s.active e then (p.layout.width e : ℝ) else 0

/-- Incidence concentration at the start and end sites of every active wire. -/
noncomputable def incidenceConcentration : ℝ := tileConcentration s.incidence

/-- The quantity `I = B + λ Xsite` of Lemma 6.1, evaluated on an actual pack. -/
noncomputable def potential (weight : ℝ) : ℝ := s.nonlocalWidth + weight * s.incidenceConcentration

/-- Nonlocal width and incidence concentration are both nonnegative. -/
theorem nonneg_width_concentration : 0 ≤ s.nonlocalWidth ∧ 0 ≤ s.incidenceConcentration := by
  refine ⟨sum_nonneg (fun _ _ => ?_),mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩
  split_ifs <;> positivity

/-- Initial length and concentration in the precise normalization expected by
`Shortening.exists_shortening_epoch`. Both estimates use the actual geodesic subdivision. -/
theorem initial_for_recurrence (hh : 0 < h) (hL : 0 ≤ L) {weight M : ℝ} (hweight : 0 < weight)
    (hM : s.potential weight ≤ M) :
    chargedLength (p.layout.subdivide (s.routes h)) (s.physical h) (fun j => s.active j.1) ≤ M*L ∧
    tileConcentration (s.midpointBits hh) ≤ M * (Fintype.card (Hop I L h) / weight) := by
  obtain ⟨hw,hx⟩ := s.nonneg_width_concentration
  change s.nonlocalWidth + weight * s.incidenceConcentration ≤ M at hM
  have h1 : s.nonlocalWidth ≤ M := by linarith [mul_nonneg hweight.le hx]
  have h2 : s.incidenceConcentration ≤ M / weight := (le_div_iff₀ hweight).mpr (by linarith)
  constructor
  · apply (s.chargedLength_subdivided hh).trans
    simpa only [nonlocalWidth,mul_comm L] using (mul_le_mul_of_nonneg_right h1 hL)
  have he : tileConcentration (s.midpointBits hh) ≤
      (Fintype.card (Hop I L h) : ℝ)*s.incidenceConcentration := s.initial_midpoint_concentration hh
  exact he.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans_eq (by ring))

/-- Subdivision preserves the exact tensor and bounds both modes of the physical record count
with one catalog-dependent constant. -/
theorem initial_tensor_records [Fintype P] [CommSemiring R] (prior payload : p.layout.Site → ℕ) :
    (s.subdivided h).tensor = p.tensor ∧
    ∀ (expanded : Bool) (M : ℕ), (∀ a : I → Deck (d+1), localRecords p.layout expanded prior payload
      (fun v => reduceMove d (s.origin v) = a) ≤ M) →
      ∀ b, 1 + localRecords (s.subdivided h).layout expanded
        (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0))
        (fun v => productAddress d (s.physical h v) = b) ≤
        (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L h)))*(1+M) := by
  refine ⟨s.tensor_subdivided h,?_⟩
  intro ex M hold b
  have hr := s.localRecords_subdivided_le (h := h) ex prior payload M hold b
  apply (Nat.add_le_add_left hr 1).trans
  rw [Nat.mul_add,Nat.mul_one]
  omega

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundWires
section
/-!
# The rounded active wire set and its endpoint histogram

Filtering the physical cable list by the old charge and then by the final
rounding event gives exactly the active edges of the new site realization.
The two Boolean labels in the rounding estimate are the actual two ends.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Cover BorderVNP.Shortening BorderVNP.Crossing Finset
open scoped Classical

variable {I : Type} [Fintype I] {d D : ℕ} {P R : Type*} {bits : P → ℕ} {p : Pack D P bits R}

/-- The physical site at the indicated end of a cable. -/
def endAt (N : Network D P bits) (e : N.Edge) (b : Bool) : N.Site :=
  if b then N.dst e else N.src e

/-- Active physical cables in the last segment pack. -/
abbrev Wires (p : Pack D P bits R) (ch : p.layout.Edge → Bool) := {e // ch e = true}

private theorem sum_wires {E A : Type*} [Fintype E] [AddCommMonoid A] (ch : E → Bool) (f : E → A) :
    (∑ e : {e // ch e = true}, f e.val) = ∑ e, if ch e then f e else 0 := by
  classical
  let F (e : E) := if ch e then f e else 0
  have hy : (∑ e : {e // ch e = true}, F e.val) = ∑ e : {e // ch e = true}, f e.val :=
    sum_congr rfl (fun e _ => by simp [F,e.property])
  have hn : (∑ e : {e // ¬ch e = true}, F e.val) = 0 := sum_eq_zero (fun e _ => by simp [F,e.property])
  change _ = ∑ e, F e
  rw [← Fintype.sum_subtype_add_sum_subtype (p := fun e => ch e = true) F,hy,hn,add_zero]

/-- Actual weighted length is a sum over the physically charged cable subtype. -/
theorem length_as_sum {l : ℕ} (pos : p.layout.Site → SurfaceHost I l)
    (ch : p.layout.Edge → Bool) :
    (∑ e : Wires p ch, (p.layout.width e.val : ℝ)*dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))) =
      chargedLength p.layout pos ch := sum_wires ch (fun e => (p.layout.width e : ℝ)*dist (pos (p.layout.src e)) (pos (p.layout.dst e)))

/-- Changing a rounded endpoint is exactly changing its tile address. -/
theorem failure_address (x y : SurfaceHost I (d+1)) :
    coordinateRoundingFailure d (fun k => x k) (fun k => y k) =
    if productAddress d x = productAddress d y then 0 else 1 := by
  classical
  unfold coordinateRoundingFailure
  congr 1
  apply propext
  constructor
  · intro h
    funext k
    have hk := congrArg (surfaceAddress d) (congrFun h k)
    simpa only [productAddress,surfaceAddress_roundedSite] using hk
  · intro h
    funext k
    exact congrArg (deckSite d) (congrFun h k)

variable {L : ℝ}

/-- The returned width and histogram are exactly those of the rounded site realization.
This also counts the source and destination separately for a directed cable. -/
theorem final_wire_identities (pos : p.layout.Site → SurfaceHost I (d+1)) (ch : p.layout.Edge → Bool)
    (s : SiteRoutes p I d L)
    (hs : ∀ v, reduceMove d (s.origin v) = productAddress d (pos v))
    (hc : ∀ e, s.active e ↔ ch e ∧ productAddress d (pos (p.layout.src e)) ≠ productAddress d (pos (p.layout.dst e))) :
    let keep (e : Wires p ch) := (p.layout.width e.val : ℝ)*coordinateRoundingFailure d
      (fun k => pos (p.layout.src e.val) k) (fun k => pos (p.layout.dst e.val) k)
    let ends (b : Wires p ch × Bool) (k : I) := surfaceAddress d
      (roundedSite d (pos (endAt p.layout b.1.val b.2) k))
    s.nonlocalWidth = ∑ e, keep e ∧ s.incidence = tileMass ends (fun b => keep b.1) := by
  classical
  let a (v : p.layout.Site) := productAddress d (pos v)
  let f (e : p.layout.Edge) := (p.layout.width e : ℝ) * coordinateRoundingFailure d
    (fun k => pos (p.layout.src e) k) (fun k => pos (p.layout.dst e) k)
  have hf (e : p.layout.Edge) : (if s.active e then (p.layout.width e : ℝ) else 0) =
      if ch e then f e else 0 := by
    dsimp [f]; rw [failure_address]
    split_ifs <;> simp_all
  constructor
  · change (∑ e, if s.active e then (p.layout.width e : ℝ) else 0) = ∑ e : Wires p ch, f e.val
    rw [sum_wires]; exact sum_congr rfl (fun e _ => hf e)
  · funext t
    simp only [SiteRoutes.incidence, SiteRoutes.sourceAddress, hs, tileMass, surfaceAddress_roundedSite,
      Fintype.sum_prod_type, Fintype.sum_bool, endAt, Bool.false_eq_true, ↓reduceIte, sum_add_distrib]
    have H (site : p.layout.Edge → p.layout.Site) :
        (∑ e : s.Active, if a (site e.val) = t then (p.layout.width e.val : ℝ) else 0) =
          ∑ e : Wires p ch, if a (site e.val) = t then f e.val else 0 := by
      rw [sum_wires s.active (fun e => if a (site e) = t then (p.layout.width e : ℝ) else 0),
        sum_wires ch (fun e => if a (site e) = t then f e else 0)]
      apply sum_congr rfl
      intro e _
      by_cases h : a (site e) = t
      · simpa only [h,ite_true] using hf e
      · simp [h]
    rw [add_comm]
    exact congrArg₂ (· + ·) (H p.layout.dst) (H p.layout.src)

/-- Physical midpoint population on the last segment pack, including its actual depth. -/
noncomputable def midpointMass {l : ℕ} (hl : 0 < l) (pos : p.layout.Site → SurfaceHost I l)
    (ch : p.layout.Edge → Bool) :=
  tileMass (fun e : Wires p ch => fun k => addressAt l hl
    (surfaceMidpoint (pos (p.layout.src e.val)) (pos (p.layout.dst e.val)) k)) (fun e => (p.layout.width e.val : ℝ))

end Epoch.Round

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundFinish
section
/-!
# Final motion and site realization of an actual pack

The length-to-site coefficient is fixed before the finite length alphabet.
The site budget is chosen before that alphabet as well. All bounds on width,
incidence, and retained public or expanded records refer to the same motion
and to the same algebraic pack, including its unchanged coefficient tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Cover BorderVNP.Cover.Frame BorderVNP.Shortening BorderVNP.Crossing Finset
open scoped Classical

/-- The final physical site realization. Its type pins the underlying tensor to the given
input segment pack. The level loss and all concentration and record factors are uniform
over cover depth and network size. -/
theorem final_site_rounding :
    ∃ C ≥ (0:ℝ), ∀ (I : Type) [Fintype I] (h : ℝ), ∃ L > (0:ℝ),
    (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) → s ∈ allowedMoves I L) ∧
    ∀ {T : Type} [Fintype T] (r : T → ℝ), (∀ j, 0 ≤ r j) → (∀ j, 4*r j ≤ 1) → (∀ j, r j ≤ h) →
    ∃ (a m N H : ℕ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a),
    ∀ d {D : ℕ} {P R : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits R)
      (pos : p.layout.Site → SurfaceHost I (d+2+2*a)) (ch : p.layout.Edge → Bool)
      (tag : Wires p ch → T),
      (∀ e : Wires p ch, dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val)) = r (tag e)) →
    ∃ (σ : I → Fin m) (s : SiteRoutes p I (d+1) L),
      let moved (v : p.layout.Site) := productMotion (d+2) (Equiv.refl _) (fun k => hu (σ k)) (pos v)
      (∀ v k, s.site v k = roundedSite (d+1) (moved v k)) ∧
      (∀ e, s.active e ↔ ch e ∧ productAddress (d+1) (moved (p.layout.src e)) ≠
        productAddress (d+1) (moved (p.layout.dst e))) ∧
      s.nonlocalWidth ≤ Fintype.card I*C*chargedLength p.layout pos ch ∧
      s.incidenceConcentration ≤ 2*N*tileConcentration (midpointMass (by omega) pos ch) ∧
      ∀ (ex : Bool) (prior payload : p.layout.Site → ℕ) (M : ℕ),
        (∀ t, localRecords p.layout ex prior payload (fun v => (fun k =>
          addressAt (d+2+2*a) (by omega) (pos v k)) = t) ≤ M) →
        ∀ t, localRecords p.layout ex prior payload (fun v => reduceMove (d+1) (s.origin v) = t) ≤ H*M := by
  classical
  obtain ⟨C,hC,hchoose⟩ := finite_site_rounding_bounds
  refine ⟨C,hC,?_⟩
  intro I _ h
  obtain ⟨L,hL,hgen,hroutes⟩ := rounded_site_routes (I := I) h
  refine ⟨L,hL,hgen,?_⟩
  intro T _ r hr h4 hlen
  obtain ⟨a,m,u,hu,hn⟩ := hchoose r hr h4
  obtain ⟨N,select⟩ := hn (I := I) (max h 0)
  obtain ⟨H,hload⟩ := final_round_record_bounds a I
  refine ⟨a,m,N,H,u,hu,?_⟩
  intro d D P R _ bits p pos ch tag he
  let w (e : Wires p ch) := (p.layout.width e.val : ℝ)
  let center (e : Wires p ch) := surfaceMidpoint (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))
  let ends (b : Wires p ch × Bool) := pos (endAt p.layout b.1.val b.2)
  have hab (e : Wires p ch) (k : I) : dist (ends (e,false) k) (ends (e,true) k) ≤ r (tag e) :=
    (PiLp.dist_apply_le _ _ k).trans_eq (he e)
  have hne (b : Wires p ch × Bool) (k : I) : dist (center b.1 k) (ends b k) ≤ max h 0 := by
    apply (PiLp.dist_apply_le (center b.1) (ends b) k).trans
    obtain ⟨e,t⟩ := b
    have hh := hlen (tag e)
    have hm := surfaceMidpoint_dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))
    rw [he e] at hm
    cases t
    · change dist _ (pos (p.layout.src e.val)) ≤ _
      rw [hm.1]; linarith [hr (tag e),le_max_left h 0]
    · change dist _ (pos (p.layout.dst e.val)) ≤ _
      rw [hm.2]; linarith [hr (tag e),le_max_left h 0]
  obtain ⟨σ,hwidth,hinc⟩ := select d tag w (fun _ => Nat.cast_nonneg _) (fun e k => center e k)
    (fun b k => ends b k) hab hne
  let moved (v : p.layout.Site) := productMotion (d+2) (Equiv.refl _) (fun k => hu (σ k)) (pos v)
  have hshort (e : p.layout.Edge) (hc : ch e) : dist (moved (p.layout.src e)) (moved (p.layout.dst e)) ≤ h :=
    (productMotion_dist_le _ _ _ _ _).trans ((he ⟨e,hc⟩).le.trans (hlen (tag ⟨e,hc⟩)))
  obtain ⟨s,hs,hc,hsites⟩ := hroutes p moved ch hshort
  obtain ⟨hb,hx⟩ := final_wire_identities moved ch s hs hc
  refine ⟨σ,s,hsites,hc,?_,?_,?_⟩
  · rw [hb,← length_as_sum pos ch]
    simpa [← he,w,ends,endAt,moved,productMotion] using hwidth
  · unfold SiteRoutes.incidenceConcentration
    rw [hx]
    convert! hinc using 1
  · intro ex prior payload M hM t
    simp only [hs]
    have hz := hload d (fun k => u (σ k)) (fun k => hu (σ k)) p.layout pos prior payload ex M hM t
    simp only [surfaceAddress_roundedSite] at hz
    convert! hz using 2

end Epoch.Round

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochQuotientRecords
section
/-! # Uniform tile caps for the quotient-sewn physical layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Cover Epoch Finset SeedIntervals
open scoped Classical

variable {D m d : ℕ} [NeZero D] {I B : Type} [Fintype I] [Fintype B]
    {K : Type*} [Field K] {P : Type*} {bits : P → ℕ}

variable (p : Pack D P bits K) (bin : p.layout.Edge → Option ((I → Deck (d+1)) × B))
    (perm : Fin D → Equiv.Perm ((I → Deck (d+1)) × B)) (e : PaidIdentity K D m) (positive : p.layout.Edge → Bool)
    (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))) (q : Counts e p bin perm)

/-- Each old-side hook end and its new-side attachment lie within a uniform
distance. This estimate applies also to hooks of zero width. -/
theorem Placement.hook_attachment_distance {h ν : ℝ} (hν : 0 ≤ ν)
    (fits : g.fits p bin perm positive h ν) :
    let t := partition p.layout bin perm m
    let G := seedNetwork e _ (p := pieces (m := m) p bin perm) t (bundle p.layout bin perm m positive) q
    ∀ k, dist (g.old (oldHookSite (layout p.layout bin perm m) t.selected k))
      (g.postSites p bin perm e positive q (.inr ((t.parallel G).attach k))) ≤ 2*h + ν/4*h := by
  intro t G k
  obtain ⟨⟨a,u⟩,rfl⟩ := t.portIndex.surjective k
  let C := g.chart a
  let π := g.project a
  let v := (G a).attach u
  let x := (G a).position v
  let z := (bundle p.layout bin perm m positive a).terminal u
  have ho : g.old (oldHookSite (layout p.layout bin perm m) t.selected (t.includePort a u)) =
      π (g.lift a u) := by
    refine Eq.trans ?_ (g.projects a u).symm
    cases u <;> rfl
  have hn : g.postSites p bin perm e positive q (.inr ((t.parallel G).attach (t.includePort a u))) =
      π (C.atSite x) :=
    congrArg (fun s => g.postSites p bin perm e positive q (.inr s)) (t.attach_include G a u)
  rw [show t.portIndex ⟨a,u⟩ = t.includePort a u from rfl,ho,hn]
  apply (g.nonexpanding a _ _).trans
  have ht := dist_triangle (g.lift a u) (C.atTerminal z) C.center
  rw [Epoch.SeedChart.dist_atTerminal_center C (fits.1 a).1] at ht
  have hx := Epoch.SeedChart.dist_atSite_center C (fits.1 a).1 x ((G a).in_ball v)
  have hd := dist_triangle (g.lift a u) C.center (C.atSite x)
  rw [dist_comm C.center (C.atSite x)] at hd
  have hz := mul_le_mul_of_nonneg_left (fits.1 a).2 (show 0 ≤ ν/4 by positivity)
  linarith only [hd,ht,hx,fits.2 a u,(fits.1 a).2,hz]

private theorem nearby_tiles {ρ : ℝ} :
    ∃ V : ℕ, ∀ d, ∃ near : (I → Deck (d+1)) → Finset ((I → Deck (d+1))),
      (∀ t, (near t).card ≤ V) ∧ ∀ x y : SurfaceHost I (d+1), dist x y ≤ ρ →
      productTileName d x ∈ near (productTileName d y) := by
  obtain ⟨V,hV⟩ := quotient_seed_neighbors (I := I) (B := Unit) ρ
  refine ⟨V,?_⟩
  intro d
  obtain ⟨near,hin,_,hm⟩ := hV d
  refine ⟨fun t => (near t).image Prod.fst,fun t => card_image_le.trans (by simpa using hin t),?_⟩
  exact fun x y hd => mem_image_of_mem _ (hm x y hd ())

/-- One constant controls the physical descriptor and expanded-record counts
after the simultaneous replacements at every depth. Only the chart fit, the
actual input-midpoint addresses, and the donor seed center's tile are supplied.
All incidence and finite-neighborhood bounds are discharged geometrically. -/
theorem physical_quotient_record_cap (hm : 0 < m) (h ν : ℝ) (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ C : ℕ, ∀ d, ∀ {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
        (bin : p.layout.Edge → Option ((I → Deck (d+1)) × B)) (perm : Fin D → Equiv.Perm ((I → Deck (d+1)) × B))
        (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))),
      g.fits p bin perm positive h ν →
      ∀ (oldMid : p.layout.Edge → SurfaceHost I (d+1)),
      (∀ c a, bin c = some a → a.1 = productTileName d (oldMid c) ∧
        dist (oldMid c) (g.old (p.layout.src c)) ≤ dist (g.old (p.layout.src c)) (g.old (p.layout.dst c))/2) →
      (∀ a, (perm 0 a).1 = productTileName d (g.project a (g.chart a).center)) →
      ∀ (q : Counts e p bin perm) (expanded : Bool) (prior payload : p.layout.Site → ℕ) (M : ℕ),
      (∀ o, localRecords p.layout expanded prior payload (fun v => productTileName d (g.old v) = o) ≤ M) →
      let t := partition p.layout bin perm m
      let b := bundle p.layout bin perm m positive
      let j := blocks p.layout bin perm m
      ∀ o, 1 + localRecords (physical p bin perm e positive q) expanded
        (sewnPrior e j (p := pieces (m := m) p bin perm) t b q prior)
        (sewnPayload e j (p := pieces (m := m) p bin perm) t b q payload)
        (fun v => productTileName d (g.postSites p bin perm e positive q v) = o) ≤ C * (1+M) := by
  classical
  let ρ := 2*h + ν/4*h
  have hr : h ≤ ρ := by dsimp [ρ]; nlinarith only [hh,mul_nonneg hν hh]
  obtain ⟨V,hV⟩ := nearby_tiles (I := I) (ρ := ρ)
  obtain ⟨L,hL⟩ := quotient_seed_neighbors (I := I) (B := B) ρ
  let S := L * Fintype.card B
  let U := 1 + V + S*V
  refine ⟨1+(3*Fintype.card (Band D)+profilePayloadBound e)*U+S*profileDescriptorBound e,?_⟩
  intro d P _ bits p bin perm positive g fits oldMid hmid hctr q expanded prior payload M hcap t b j o
  obtain ⟨neighbor,hcard,hmem⟩ := hV d
  obtain ⟨seeds,hseeds,_,hseedmem⟩ := hL d
  let near := (seeds o).map (perm 0).symm.toEmbedding
  let tiles := insert o (neighbor o ∪ (seeds o).biUnion (fun a => neighbor a.1))
  have hnear (a : (I → Deck (d+1)) × B) : a ∈ near ↔ perm 0 a ∈ seeds o := by simp [near]
  have htiles : tiles.card ≤ U := by
    have hbi := card_biUnion_le (s := seeds o) (t := fun a => neighbor a.1)
    have hs : (∑ a ∈ seeds o, (neighbor a.1).card) ≤ S*V :=
      (sum_le_sum (s := seeds o) fun a _ => hcard a.1).trans (by simpa using Nat.mul_le_mul_right V (hseeds o))
    have hi := card_insert_le o (neighbor o ∪ (seeds o).biUnion (fun a => neighbor a.1))
    have hu := card_union_le (neighbor o) ((seeds o).biUnion (fun a => neighbor a.1))
    have hn := hcard o
    dsimp only [tiles,U]
    omega
  have hncard : near.card ≤ S := (card_map _).le.trans (hseeds o)
  let tile := fun v => productTileName d (g.old v)
  let post := fun v => productTileName d (g.postSites p bin perm e positive q v) = o
  apply physical_records_le p bin perm e hm positive q expanded prior payload tile tiles near post
    M U S hcap htiles hncard
  · intro v hv
    exact (show tile v = o from hv) ▸ mem_insert_self _ _
  · intro k hk
    have he := hmem _ _ (g.hook_attachment_distance p bin perm e positive q hν fits k)
    change productTileName d _ = o at hk
    rw [hk] at he
    exact mem_insert_of_mem (mem_union_left _ he)
  · intro a v hv
    let G := seedNetwork e j (p := pieces (m := m) p bin perm) t b q
    let x := g.project a ((g.chart a).atSite ((G a).position v))
    have hd : dist x (g.project a (g.chart a).center) ≤ ρ :=
      (g.nonexpanding a _ _).trans ((Epoch.SeedChart.dist_atSite_center _ (fits.1 a).1 _ ((G a).in_ball v)).trans
        ((fits.1 a).2.trans hr))
    have he := hseedmem _ x ((dist_comm _ _).le.trans hd) (perm 0 a).2
    rw [←hctr,show productTileName d x = o from hv] at he
    exact (hnear a).mpr he
  · intro c a ha hc
    obtain ⟨ht,hd⟩ := hmid c (perm 0 a) hc
    have hlen := g.bin_length c (perm 0 a) hc
    have hb : dist (g.old (p.layout.src c)) (oldMid c) ≤ ρ := by
      rw [dist_comm]; linarith only [hd,hlen,(fits.1 (perm 0 a)).2,hr]
    have he := hmem _ _ hb
    rw [←ht] at he
    exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨_,(hnear a).mp ha,he⟩))

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPhysicalRows
section
/-!
# Both shortening estimates on the actual output at a quotient level

The paid identity fixes a length-saving factor and a scale before any
round is prepared. After choosing the round's relative bins, minimum length
and motion list, its coefficient is independent of the absolute tile count,
input fan-in, and profile counts. The only additive term is proportional to
the number of tiles, from discarding the incomplete pools.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch Cover SeedIntervals Finset
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type} [Fintype I]

/-- Tile-normalized Euclidean norm of a finite population. -/
noncomputable def tileNorm {T : Type*} [Fintype T] (f : T → ℝ) :=
  Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy f)

/-- Dividing each population by the positive input multiplicity divides
the actual concentration by the same multiplicity. -/
theorem tileNorm_div {T : Type*} [Fintype T] (f : T → ℝ) {k : ℝ} (hk : 0 < k) :
    tileNorm (fun t => f t / k) = tileNorm f / k := by
  have hE : binEnergy (fun t => f t / k) = binEnergy f / k^2 := by
    simp only [binEnergy, div_pow, sum_div]
  rw [tileNorm, tileNorm, hE, Real.sqrt_div (show 0 ≤ binEnergy f from sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hk.le,
    mul_div_assoc]

variable {B : Type} [Fintype B] {d : ℕ} {P : Type*} {bits : P → ℕ}

/-- The output coordinate X, using only positive-length charged cables,
counted in tiles of their physical quotient midpoints. -/
noncomputable def Placement.outputConcentration
    (p : Pack D P bits K) (bin : p.layout.Edge → Option ((I → Deck (d+1)) × B))
    (perm : Fin D → Equiv.Perm ((I → Deck (d+1)) × B)) (e : PaidIdentity K D m)
    (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1)))
    (q : Counts e p bin perm) : ℝ :=
  let tile := fun x => productTileName d (g.outputMidpoint p bin perm e positive q x)
  tileNorm fun o => testedWidth (physical p bin perm e positive q).width (g.inTile p bin perm e positive q tile o)

set_option maxHeartbeats 1500000 in
/-- A uniform coefficient for both lines of (6.3) at one prepared round.
The mean factor may be the inverse of its minimum positive segment
length, and the motion factor comes from its bounded tile predecessors.
The same estimates hold on every realized branch in every sufficiently
deep quotient satisfying the displayed input midpoint and bin identities. -/
theorem physical_rows (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ {B : Type} [Fintype B]
      (meanFactor motionFactor : ℝ), 0 ≤ meanFactor → 0 ≤ motionFactor →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (d k : ℕ), 0 < k → ∀ {P : Type*} {bits : P → ℕ}
      (p : Pack D P bits K) (bin : p.layout.Edge → Option ((I → Deck (d+1)) × B))
      (perm : Fin D → Equiv.Perm ((I → Deck (d+1)) × B)) (positive : p.layout.Edge → Bool)
      (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))), g.fits p bin perm positive h ν →
      ∀ (oldMid : p.layout.Edge → SurfaceHost I (d+1)) (addr : p.layout.Edge → ((I → Deck (d+1)) × B)),
      (∀ c a, bin c = some a → addr c = a ∧ a.1 = productTileName d (oldMid c) ∧
        dist (oldMid c) (g.old (p.layout.src c)) ≤ dist (g.old (p.layout.src c)) (g.old (p.layout.dst c))/2) →
      (∀ a, (perm 0 a).1 = productTileName d (g.project a (g.chart a).center)) →
      ∀ (mean : ((I → Deck (d+1)) × B) → ℝ) (Xmax V : ℝ), 0 ≤ Xmax →
        (Fintype.card (I → Deck (d+1)) : ℝ) ≤ V →
        let W := g.input p bin perm / k
        W / 2 ≤ matchedLength perm (fun a => 2*(g.chart a).radius) mean →
        Real.sqrt (Fintype.card (I → Deck (d+1))) * Real.sqrt (binEnergy mean) ≤ meanFactor * W →
        Real.sqrt (Fintype.card (I → Deck (d+1))) *
          Real.sqrt (binEnergy fun a => count p.layout bin a / k - mean a) ≤ motionFactor * Xmax / Real.sqrt k →
        ∀ q : Counts e p bin perm,
        g.result e p bin perm positive q / k ≤ max 0 (1-(ν/2)/2) * W +
          C * (Real.sqrt k)⁻¹ * Xmax + C * V ∧
        g.outputConcentration p bin perm e positive q / k ≤ C * (W + (Real.sqrt k)⁻¹ * Xmax) := by
  obtain ⟨ν,hν,h,hh,length⟩ := normalized_length (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro B _ u v hu hv
  obtain ⟨M,locality⟩ := physical_midpoint_support (I := I) (B := B) e h ν hh.le hν.le
  let G : ℝ := ((1 + profileWidthBound e : ℕ) : ℝ) *
    Real.sqrt (((M * Fintype.card B : ℕ) : ℝ) * M)
  let E := (ν/2) * ((D : ℝ) * (2*h * Real.sqrt (Fintype.card B)))
  let R := (ν/2) * ((Fintype.card B : ℝ) * (2*h * (D*m : ℕ)))
  let C := max (max (E*v) R) (max (G*u) (G*v))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hC : 0 ≤ C := (mul_nonneg hE hv).trans ((le_max_left ..).trans (le_max_left ..))
  have hEv : E*v ≤ C := (le_max_left ..).trans (le_max_left ..)
  have hR : R ≤ C := (le_max_right ..).trans (le_max_left ..)
  have hGu : G*u ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hGv : G*v ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,hC,?_⟩
  intro d k hk P bits p bin perm positive g fits oldMid addr hbin hctr mean X V hX hV W half hmean dev q
  let T := I → Deck (d+1)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  let t := (Real.sqrt k)⁻¹
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hw : 0 ≤ W := by
    apply div_nonneg _ hk'.le
    unfold Placement.input chargedLength
    apply sum_nonneg
    intro x _; split_ifs <;> positivity
  obtain ⟨near,hin,hout,hs⟩ := locality d
  obtain ⟨hret,hhook,hnew⟩ := hs p bin perm positive g fits oldMid addr hbin hctr q
  let tile := fun x => productTileName d (g.outputMidpoint p bin perm e positive q x)
  have hlen := length p bin perm positive g fits k hk' mean _ half dev q
  have hconc := normalized_concentration p bin perm e hm positive g q tile addr
    (fun c a hc => (hbin c a hc).1) near hret hhook hnew (M*Fintype.card B) M hin (fun a => by
      apply le_trans _ (hout a)
      apply Nat.le_of_eq
      apply congrArg Finset.card
      ext o
      simp) mean hk' hmean dev
  let n := fun o => (testedWidth (physical p bin perm e positive q).width (g.inTile p bin perm e positive q tile o) : ℝ)
  change tileNorm (fun o => n o / k) ≤ G * (u*W + v*X/Real.sqrt k) at hconc
  rw [tileNorm_div n hk'] at hconc
  have hsum : (∑ a, (2*(g.chart a).radius) * (D*m : ℕ)) ≤
      (Fintype.card T : ℝ) * ((Fintype.card B : ℝ) * (2*h * (D*m : ℕ))) := by
    calc
      _ ≤ ∑ _ : T × B, 2*h * (D*m : ℕ) := sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num)) (Nat.cast_nonneg _)
      _ = _ := by simp [Fintype.card_prod]; ring
  have hsum0 : 0 ≤ ∑ a, (2*(g.chart a).radius) * (D*m : ℕ) :=
    sum_nonneg fun a _ => mul_nonneg (mul_nonneg (by norm_num) (fits.1 a).1) (Nat.cast_nonneg _)
  have hround : (ν/2) * ((∑ a, (2*(g.chart a).radius) * (D*m : ℕ)) / k) ≤ C*V := by
    have hr0 : 0 ≤ R := by dsimp [R]; positivity
    calc
      _ ≤ (ν/2) * ((Fintype.card T : ℝ) * ((Fintype.card B : ℝ) * (2*h * (D*m : ℕ)))) :=
        mul_le_mul_of_nonneg_left ((div_le_self hsum0 hk1).trans hsum) (by positivity)
      _ = R * Fintype.card T := by dsimp [R]; ring
      _ ≤ R * V := mul_le_mul_of_nonneg_left hV hr0
      _ ≤ C * V := mul_le_mul_of_nonneg_right hR ((Nat.cast_nonneg _).trans hV)
  constructor
  · refine hlen.trans (add_le_add (add_le_add ?_ ?_) hround)
    · exact mul_le_mul_of_nonneg_right (le_max_right ..) hw
    · calc
        _ = E*v * t * X := by dsimp [E,t]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEv ht) hX
  · change tileNorm n / k ≤ _
    refine hconc.trans ?_
    calc
      _ = G*u * W + (G*v)*(t*X) := by dsimp [t]; ring
      _ ≤ C * W + C*(t*X) :=
        add_le_add (mul_le_mul_of_nonneg_right hGu hw) (mul_le_mul_of_nonneg_right hGv (mul_nonneg ht hX))
      _ = _ := by ring

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPlacedStep
section
/-!
# Placed packs and one physical node of an epoch

A node combines the concrete valued networks of its children. Its selector
histogram indexes the output and its measured coordinates are evaluated
from the same quotient placements and edge widths used to prove the two
shortening estimates. Input midpoints may be specified by the geodesic
subdivision, and new midpoints are chosen on the sewn quotient segments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Crossing Epoch Packing CombiningStep Finset
open scoped Classical

/-- A pack at a specified cover level with its actual quotient sites, public
charge mask, and midpoints for the tile population. -/
structure PlacedPack (D : ℕ) (P : Type) (bits : P → ℕ) (K : Type*) (I : Type) [Fintype I] (d : ℕ) where
  /-- The physical layout and its local coefficient tables. -/
  pack : Pack D P bits K
  /-- Quotient sites occupied by its vertices. -/
  site : pack.layout.Site → SurfaceHost I (d+1)
  /-- All designated charged edges, including coincident ones. -/
  charged : pack.layout.Edge → Bool
  /-- The chosen midpoint of each cable. -/
  midpoint : pack.layout.Edge → SurfaceHost I (d+1)

variable {D m d d' k : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {I : Type} [Fintype I]

namespace PlacedPack

variable (p : PlacedPack D P bits K I d)

/-- Unnormalized total charged length W. -/
noncomputable def length : ℝ := chargedLength p.pack.layout p.site p.charged

/-- Only positive-length charged edges contribute to the population of
the tile of their chosen midpoint. -/
def occupies (t : I → Deck (d+1)) (c : p.pack.layout.Edge) : Prop :=
  p.charged c = true ∧ p.site (p.pack.layout.src c) ≠ p.site (p.pack.layout.dst c) ∧
    productTileName d (p.midpoint c) = t

/-- The unnormalized intermediate concentration X of this pack. -/
noncomputable def concentration : ℝ := tileNorm fun t => testedWidth p.pack.layout.width (p.occupies t)

/-- Both measured quantities are nonnegative on every actual branch. -/
theorem nonneg : 0 ≤ p.length ∧ 0 ≤ p.concentration := by
  refine ⟨sum_nonneg fun c _ => ?_,mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩
  split_ifs <;> positivity

end PlacedPack

variable [NeZero D] [Field K] {B : Type} [Fintype B]

/-- An actual combining operation on the disjoint union of the child packs.
Its data may depend on all the previously selected public histories. -/
structure PlacedStep (m : ℕ) (B : Type) [Fintype B] (d' : ℕ) (child : Fin k → PlacedPack D P bits K I d) where
  /-- Measured bin tag of each cable after moving the disjoint children. -/
  bin : (parallelPacks (fun i => (child i).pack)).layout.Edge → Option ((I → Deck (d'+1)) × B)
  /-- Signed direction permutations used by the pool allocation. -/
  perm : Fin D → Equiv.Perm ((I → Deck (d'+1)) × B)
  /-- The carried orientation of each cable in this union. -/
  positive : (parallelPacks (fun i => (child i).pack)).layout.Edge → Bool
  /-- Input placements after the chosen motions and the new seed charts. -/
  placed : Placement (m := m) (parallelPacks fun i => (child i).pack) bin perm I (SurfaceHost I (d'+1))

namespace PlacedStep

variable {child : Fin k → PlacedPack D P bits K I d} (s : PlacedStep m B d' child)
variable (e : PaidIdentity K D m)

/-- This operation's attained joint histogram indices. -/
abbrev Index := Counts e (parallelPacks fun i => (child i).pack) s.bin s.perm

/-- The measured pack of a public output histogram. -/
noncomputable def result (q : s.Index e) : PlacedPack D (Fin k × P) (fun z => bits z.2) K I d' where
  pack := output e _ s.bin s.perm s.positive (0,false) q
  site := s.placed.postSites _ s.bin s.perm e s.positive q
  charged := postMask _ s.bin s.perm e s.positive q
  midpoint := s.placed.outputMidpoint _ s.bin s.perm e s.positive q

/-- The measured length agrees with the first physical row's coordinate. -/
theorem length_result (q : s.Index e) : (s.result e q).length =
    s.placed.result e _ s.bin s.perm s.positive q := rfl

set_option maxHeartbeats 1200000 in
/-- The midpoint concentration agrees with the second physical row's coordinate. -/
theorem concentration_result (q : s.Index e) : (s.result e q).concentration =
    s.placed.outputConcentration _ s.bin s.perm e s.positive q := rfl

set_option maxHeartbeats 1200000 in
/-- Summing these very same measured output packs preserves the arbitrary
tensor of the disjoint input children, with arbitrary outside connections. -/
theorem tensor_sum (x : Ports fun z : Fin k × P => bits z.2) :
    (parallelPacks (fun i => (child i).pack)).tensor x =
      ∑ q : s.Index e, (s.result e q).pack.tensor x :=
  by
    refine (exact_sum e _ s.bin s.perm s.positive (0,false) x).trans ?_
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext q
    simp

/-- Geometric conservation for each oriented child cable. Motion may discard
a charge tag on a coincident cable, whose contribution to length is zero. -/
def KeepsLength : Prop :=
  ∀ i (c : (child i).pack.layout.Edge),
    (if (s.bin ⟨i,c⟩).isSome then
      dist (s.placed.old ⟨i,(child i).pack.layout.src c⟩) (s.placed.old ⟨i,(child i).pack.layout.dst c⟩)
    else 0) = (if (child i).charged c then dist ((child i).site ((child i).pack.layout.src c))
      ((child i).site ((child i).pack.layout.dst c)) else 0)

omit [Field K] in
/-- Cablewise preservation identifies the moved union's total W with
the sum of the lengths of the actual children. -/
theorem input_length (keeps : s.KeepsLength) :
    s.placed.input _ s.bin s.perm = ∑ i, (child i).length := by
  unfold Placement.input PlacedPack.length chargedLength
  let cost (c : Σ i, (child i).pack.layout.Edge) : ℝ :=
    if (s.bin c).isSome then ((child c.1).pack.layout.width c.2 : ℝ) *
      dist (s.placed.old ⟨c.1,(child c.1).pack.layout.src c.2⟩)
        (s.placed.old ⟨c.1,(child c.1).pack.layout.dst c.2⟩) else 0
  refine (Fintype.sum_sigma cost).trans ?_
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro c _
  dsimp only [cost]
  simpa only [mul_ite, mul_zero] using congrArg (((child i).pack.layout.width c : ℝ) * ·) (keeps i c)

end PlacedStep
end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundPlacedInitial
section
/-!
# Starting a physical epoch at the actual subdivided site pack

The initial midpoint of each charged subsegment is the projection of its
catalog frame center. Only positive-length segments enter the population
used by the combining step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Shortening.CombiningStep BorderVNP.Epoch BorderVNP.Crossing Finset
open scoped Classical

variable {D d : ℕ} {I P : Type} [Fintype I] {R : Type*} [CommSemiring R]
  {bits : P → ℕ} {L h : ℝ} {p : Pack D P bits R} (s : SiteRoutes p I d L)

/-- The physical input pack, with its true retained sites and translated catalog midpoints. -/
noncomputable def initialPlacedPack (hh : 0 < h) : PlacedPack D P bits R I d where
  pack := s.subdivided h
  site := s.physical h
  charged e := s.active e.1
  midpoint e := if he : s.active e.1 then productProjection (d+1)
    (translatePoint (s.origin (p.layout.src e.1)) (framedHop hh
      (s.step e.1 he,⟨e.2.val,s.hop_index he e.2⟩)).center)
    else surfaceMidpoint (s.physical h ((s.subdivided h).layout.src e)) (s.physical h ((s.subdivided h).layout.dst e))

private theorem pop_le (hh : 0 < h) (t : I → Deck (d+1)) :
    (testedWidth (s.initialPlacedPack hh).pack.layout.width ((s.initialPlacedPack hh).occupies t) : ℝ) ≤
      s.midpointBits hh t := by
  classical
  let F (e : p.layout.Edge) := if he : s.active e then
    ∑ j : Fin (hopCount L h), if s.segmentAddress hh ⟨e,he⟩ j = t then (p.layout.width e : ℝ) else 0 else 0
  have hF : (∑ e, F e) = s.midpointBits hh t := by
    rw [← Fintype.sum_subtype_add_sum_subtype (p := fun e => s.active e = true) F]
    have hn : (∑ e : {e // ¬ s.active e = true}, F e.val) = 0 :=
      sum_eq_zero (fun e _ => by simp [F,e.property])
    rw [hn,add_zero]
    apply sum_congr rfl
    intro e _
    simp [F,e.property]
  rw [← hF]
  unfold testedWidth
  push_cast
  change (∑ x : Σ e, Fin ((s.routes h).interior e + 1), if (s.initialPlacedPack hh).occupies t x then (p.layout.width x.1 : ℝ) else 0) ≤ _
  rw [Fintype.sum_sigma]
  apply sum_le_sum
  intro e _
  by_cases he : s.active e
  · have hn : (s.routes h).interior e + 1 = hopCount L h := by simp [routes,he,hopCount]
    simp only [F,he,reduceDIte]
    rw [← Equiv.sum_comp (finCongr hn) (fun j => if s.segmentAddress hh ⟨e,he⟩ j = t then (p.layout.width e : ℝ) else 0)]
    apply sum_le_sum
    intro j _
    by_cases ho : (s.initialPlacedPack hh).occupies t ⟨e,j⟩
    · have ht := ho.2.2
      change productTileName d (if hh' : s.active e then _ else _) = t at ht
      simp only [he,reduceDIte] at ht
      have haddr : s.segmentAddress hh ⟨e,he⟩ (finCongr hn j) = t := ht
      change (if (s.initialPlacedPack hh).occupies t ⟨e,j⟩ then (p.layout.width e : ℝ) else 0) ≤
        (if s.segmentAddress hh ⟨e,he⟩ (finCongr hn j) = t then (p.layout.width e : ℝ) else 0)
      simp only [ho,haddr,ite_true,le_refl]
    · simp [ho]
      split_ifs <;> positivity
  · simp only [F,he]
    have hn (j : Fin ((s.routes h).interior e + 1)) : ¬(s.initialPlacedPack hh).occupies t ⟨e,j⟩ :=
      fun hh' => he hh'.1
    simp [hn]

/-- Actual input coordinates for the recurrence. The input tensor is exactly the
site pack tensor. The initial concentration omits any geometrically coincident edge. -/
theorem initial_placed_bounds (hh : 0 < h) (hL : 0 ≤ L) {weight M : ℝ} (hw : 0 < weight)
    (hM : s.potential weight ≤ M) :
    (s.initialPlacedPack hh).pack.tensor = p.tensor ∧ (s.initialPlacedPack hh).length ≤ M*L ∧
    (s.initialPlacedPack hh).concentration ≤ M * (Fintype.card (Hop I L h) / weight) := by
  obtain ⟨hlen,hx⟩ := s.initial_for_recurrence hh hL hw hM
  refine ⟨s.tensor_subdivided h,hlen,le_trans ?_ hx⟩
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  exact sum_le_sum (fun t _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (s.pop_le hh t) 2)

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPlacedMeasurements
section
/-!
# Measured inputs to a physical shortening node

A verified motion contributes its bin mean, matching guarantee, midpoint
tile names, and measured deviation. These data give the two recurrence
rows with the actual arithmetic average and maximum over the node's own
children. All these hypotheses concern the motion and the original wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedStep

open Crossing Cover CombiningStep Epoch SeedIntervals Packing Finset
open scoped Classical

variable {D m d d' k : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type} [Fintype I]
    {P B : Type} {bits : P → ℕ} [Fintype B] {child : Fin k → PlacedPack D P bits K I d}

/-- The largest midpoint concentration among the actual children. -/
noncomputable def childMaximum (child : Fin k → PlacedPack D P bits K I d) (hk : 0 < k) : ℝ :=
  univ.sup' ⟨⟨0,hk⟩,mem_univ _⟩ fun i => (child i).concentration

/-- Measurements and exact geometric identifications for the publicly
chosen motions, before sorting or inserting any profile. -/
structure Measurements (s : PlacedStep m B d' child) (hk : 0 < k) (h ν u v : ℝ) where
  /-- Actual integer-count bin means, including the uniform deck shift. -/
  mean : ((I → Deck (d'+1)) × B) → ℝ
  /-- Chosen midpoints of the moved input cables, used for address lookup. -/
  oldMid : (parallelPacks fun i => (child i).pack).layout.Edge → SurfaceHost I (d'+1)
  /-- Public address of each moved cable when it participates in the matching. -/
  addr : (parallelPacks fun i => (child i).pack).layout.Edge → ((I → Deck (d'+1)) × B)
  /-- The selected motions preserve all width-weighted distances cable by cable. -/
  keeps : s.KeepsLength
  /-- Endpoint lifts in the selected bins fit the canonical chart. -/
  fits : s.placed.fits _ s.bin s.perm s.positive h ν
  /-- The midpoint tag agrees with the actual address and is within half the cable length. -/
  midpoint : ∀ c a, s.bin c = some a → addr c = a ∧ a.1 = productTileName d' (oldMid c) ∧
    dist (oldMid c) (s.placed.old ((parallelPacks fun i => (child i).pack).layout.src c)) ≤
    dist (s.placed.old ((parallelPacks fun i => (child i).pack).layout.src c))
      (s.placed.old ((parallelPacks fun i => (child i).pack).layout.dst c)) / 2
  /-- A seed and its signed direction permutations retain the same center tile. -/
  center : ∀ a, (s.perm 0 a).1 = productTileName d' (s.placed.project a (s.placed.chart a).center)
  /-- The true motion mean covers at least half of the input's average length. -/
  half : (s.placed.input _ s.bin s.perm / k) / 2 ≤ matchedLength s.perm
    (fun a => 2*(s.placed.chart a).radius) mean
  /-- The exact tile marginal and minimum segment length bound the mean norm. -/
  norm : Real.sqrt (Fintype.card (I → Deck (d'+1))) * Real.sqrt (binEnergy mean) ≤
    u * (s.placed.input _ s.bin s.perm / k)
  /-- Equation (6.2) for the publicly chosen motions of these children. -/
  deviation : Real.sqrt (Fintype.card (I → Deck (d'+1))) *
    Real.sqrt (binEnergy fun a => count (parallelPacks fun i => (child i).pack).layout s.bin a / k - mean a) ≤
      v * childMaximum child hk / Real.sqrt k

/-- A stage coefficient chosen before the quotient levels, the fan-in, the
child states and all their histograms. -/
def Calibration (e : PaidIdentity K D m) (I B : Type) [Fintype I] [Fintype B] (h ν u v C : ℝ) : Prop :=
      ∀ {P : Type} {bits : P → ℕ} {d d' k : ℕ} (hk : 0 < k)
      (child : Fin k → PlacedPack D P bits K I d) (s : PlacedStep m B d' child),
      Measurements s hk h ν u v → ∀ (V : ℝ), (Fintype.card (I → Deck (d'+1)) : ℝ) ≤ V →
      ∀ q : s.Index e,
      let W := (∑ i, (child i).length) / k
      let X := childMaximum child hk
      (s.result e q).length / k ≤ max 0 (1-(ν/2)/2) * W + C * (Real.sqrt k)⁻¹ * X + C * V ∧
      (s.result e q).concentration / k ≤ C * (W + (Real.sqrt k)⁻¹ * X)

/-- The two exact recurrence rows for measured physical nodes, with the
saving and scale chosen before the relative bins and before all levels. -/
theorem measured_rows (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ (B : Type) [Fintype B]
      (u v : ℝ), 0 ≤ u → 0 ≤ v → ∃ C : ℝ, 0 ≤ C ∧
      Calibration e I B h ν u v C := by
  obtain ⟨ν,hν,h,hh,uniform⟩ := physical_rows (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro B _ u v hu hv
  obtain ⟨C,hC,bound⟩ := uniform (B := B) u v hu hv
  refine ⟨C,hC,?_⟩
  intro P bits d d' k hk child s data V hV q W X
  let z : Fin k := ⟨0,hk⟩
  have hX : 0 ≤ childMaximum child hk := by
    unfold childMaximum
    exact (PlacedPack.nonneg (child z)).2.trans
      (Finset.le_sup' (s := (Finset.univ : Finset (Fin k))) (fun i => (child i).concentration) (mem_univ z))
  have h := bound d' k hk _ s.bin s.perm s.positive s.placed data.fits
    data.oldMid data.addr data.midpoint data.center data.mean _ V hX hV data.half data.norm data.deviation q
  rw [s.input_length data.keeps] at h
  exact h

end Shortening.PlacedStep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenRetable
section
/-! # Replaying a public geometric step after specialization

A placed pack has quotient coordinates, charged wires and midpoints that
are independent of its scalar tables. The fixed geometric program can
choose its moves on reference-field packs and the finite field can use
those very choices on the same public layouts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000

namespace Shortening

open Crossing Epoch CombiningStep
open scoped Classical

variable {D d next k m : ℕ} {P I B : Type} [Fintype I] [Fintype B] {bits : P → ℕ}
variable {K E : Type*}

/-- Give a publicly placed pack new scalar tables on its existing layout. -/
def PlacedPack.retable (p : PlacedPack D P bits K I d) (t : p.pack.layout.Tables E) :
    PlacedPack D P bits E I d where
  pack := ⟨p.pack.layout,t⟩
  site := p.site
  charged := p.charged
  midpoint := p.midpoint

variable [Field K] [Field E] [NeZero D] {child : Fin k → PlacedPack D P bits K I d}
variable (step : PlacedStep m B next child) (t : ∀ i, (child i).pack.layout.Tables E)

/-- Retain the chosen bin, permutation, orientation and quotient charts on
every old wire, including the selected lifts at both ends of each seed. -/
noncomputable def PlacedStep.retable : PlacedStep m B next (fun i => (child i).retable (t i)) where
  bin := step.bin
  perm := step.perm
  positive := step.positive
  placed := ⟨step.placed.old,step.placed.chart,step.placed.project,step.placed.lift,
    step.placed.nonexpanding,step.placed.projects,step.placed.bin_length,step.placed.invariant⟩

variable (e : PaidIdentity K D m) (y : e.Entry → E)
variable (hy : ∀ f : MvPolynomial e.Entry ℤ,
  MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)

/-- A reduction keeps the entire original geometric output on each attained
histogram. Only the scalar tables are replaced. -/
theorem PlacedStep.retable_result (q : step.Index e) :
    (step.retable t).result (e.specialize y hy) q =
      (step.result e q).retable ((step.retable t).result (e.specialize y hy) q).pack.table := rfl

/-- Hence the same charge and concentration estimates apply over the
selected finite field, using the original reference-field constants. -/
theorem PlacedStep.retable_measures (q : step.Index e) :
    ((step.retable t).result (e.specialize y hy) q).length = (step.result e q).length ∧
    ((step.retable t).result (e.specialize y hy) q).concentration = (step.result e q).concentration :=
  ⟨rfl,rfl⟩

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTaggedStep
section
/-! # Conditioned input entries on the very same step as the physical pack geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Packing PlacedStep
open scoped BigOperators Classical

variable {D b m : ℕ} {P : Type} {bits : P → ℕ} {Team Param Gadget E : Type*}
    [Fintype Team] [Fintype Param]

/-- The conditioned table and its original power words, on a prescribed
public network. The choice of the underlying network is external to the
private entries and is fixed by the adaptive geometry. -/
structure Tracked (Team Param Gadget : Type*) [Fintype Team] [Fintype Param] (b : ℕ)
    (N : Network D P bits) where
  /-- The passing or rejection record and scalar counts at every local input. -/
  tags : N.Tables (Entry Param Gadget)
  /-- Individual original power positions remain available at their owning boxes. -/
  words : PowerWords Team Param Gadget b N tags

namespace Tracked

variable {N : Network D P bits}

private theorem univ_eq {X : Type*} (f g : Fintype X) :
    @Finset.univ X f = @Finset.univ X g :=
  congrArg (@Fintype.elems X) (Subsingleton.elim f g)

/-- A conditioned public pack interpreted over its true parameter ring. -/
noncomputable def valued [CommSemiring E] (values : Gadget → E)
    (t : Tracked Team Param Gadget b N) : Pack D P bits (MvPolynomial Param E) :=
  ⟨N, fun v z x => interpret values (t.tags v z x)⟩

variable {k : ℕ} {I : Type} [Fintype I] {B : Type} [Fintype B] {l l' : ℕ}
    [Field E] [NeZero D] (e : PaidIdentity E D m) (position : e.Entry → Gadget)
    {child : Fin k → PlacedPack D P bits E I l} (step : PlacedStep m B l' child)
    (input : ∀ i, Tracked Team Param Gadget b (child i).pack.layout)

/-- The same move, permuted bins, selected prefixes and profile choices as
the given physical step, now evaluating the conditioned private tables. -/
noncomputable def output (q : step.Index e) :
    Tracked (Fin k × Team) Param Gadget b (step.result e q).pack.layout := by
  let src := parallelPacks (fun i => (⟨(child i).pack.layout,(input i).tags⟩ :
    Pack D P bits (Entry Param Gadget)))
  let w := PowerWords.parallel (fun i => (input i).tags) (fun i => (input i).words)
  exact ⟨(roundTags src step.bin step.perm e position step.positive (0,false) q).table,
    roundWords src step.bin step.perm e position step.positive (0,false) w q⟩

set_option maxHeartbeats 1500000 in
/-- Each attained histogram gets exactly its mathematical weight after
conditioning. In particular the admissible histogram indices do not depend
on the private factors, the live pin, or the scalar values they read. -/
theorem sum_output (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i)
    (x : Ports fun z : Fin k × P => bits z.2) :
    (∏ i, ((input i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : step.Index e, ((output e position step input q).valued values).tensor x := by
  let src := parallelPacks (fun i => (⟨(child i).pack.layout,(input i).tags⟩ :
    Pack D P bits (Entry Param Gadget)))
  refine (Network.parallel_value (fun i => (child i).pack.layout)
    (fun i v z y => interpret values ((input i).tags v z y)) x).symm.trans ?_
  refine (roundTags_sum src step.bin step.perm e position step.positive (0,false) values lookup x).trans ?_
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact univ_eq _ _

end Tracked
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEpochTransport
section
/-! # Tagged initial wire subdivision and the flat batch numbering between epochs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Adaptive Packing
open scoped BigOperators Classical

variable {D k b : ℕ} {P Team Team' Param Gadget : Type} [Fintype Team] [Fintype Team']
    [Fintype Param] {bits : P → ℕ} {N : Network D P bits}
    {tags : N.Tables (Entry Param Gadget)}

namespace PowerWords

/-- Renumbering the batch labels does not change a single polynomial factor. -/
noncomputable def relabel (w : PowerWords Team Param Gadget b N tags) (batch : Team' ≃ Team) :
    PowerWords Team' Param Gadget b N tags where
  site s := w.site (batch s.1, s.2)
  selected v z x s := w.selected v z x (batch s.1,s.2)
  located v z x s h := w.located v z x (batch s.1,s.2) h
  exact v z x := by
    refine (w.exact v z x).trans ?_
    exact Fintype.sum_equiv (batch.symm.prodCongr (Equiv.refl (Param × Fin b))) _ _
      (fun s => by simp [slotPower])

/-- At a subdivision vertex, only the retained original sites read a
power word. Every new site is an equality check with zero exponents. -/
noncomputable def subdivide (w : PowerWords Team Param Gadget b N tags) (routes : Network.WireRoutes N) :
    PowerWords Team Param Gadget b (N.subdivide routes) (N.subdivideTables routes tags) where
  site s := Sum.inl (w.site s)
  selected := by
    rintro (old | new) z x s
    · exact decide (N.subdivideTables routes
        (fun v a y => if w.selected v a y s then (1 : ℕ) else 0) (.inl old) z x ≠ 0)
    · exact false
  located v z x s h := by
    rcases v with old | new
    · change decide ((if w.selected old _ _ s then (1:ℕ) else 0) ≠ 0) = true at h
      have pass (bit : Bool) : decide ((if bit then (1:ℕ) else 0) ≠ 0) = true → bit = true := by
        cases bit <;> simp
      exact congrArg Sum.inl (w.located old _ _ s (pass _ h))
    · contradiction
  exact v z x := by
    rcases v with old | new
    · refine (w.exact old _ _).trans ?_
      apply Finset.sum_congr rfl
      intro s _
      change slotPower s (w.selected old _ _ s) =
        slotPower s (decide ((if w.selected old _ _ s then (1:ℕ) else 0) ≠ 0))
      cases w.selected old _ _ s <;> rfl
    · change (counters (if _ then (1 : Entry Param Gadget) else 0)).1 = ∑ s, slotPower s false
      rw [guard_noPower]
      simp

end PowerWords

namespace Tracked

/-- Install the actual initial subdivision used by the physical epoch. -/
noncomputable def subdivide (t : Tracked Team Param Gadget b N) (routes : Network.WireRoutes N) :
    Tracked Team Param Gadget b (N.subdivide routes) :=
  ⟨N.subdivideTables routes t.tags, t.words.subdivide routes⟩

/-- Subdivision commutes with interpretation, including at all added Boolean guards. -/
theorem subdivide_tensor {E : Type*} [CommSemiring E]
    (t : Tracked Team Param Gadget b N) (routes : Network.WireRoutes N)
    (values : Gadget → E) (x : Ports bits) :
    ((t.subdivide routes).valued values).tensor x = (t.valued values).tensor x := by
  refine Eq.trans ?_ (N.value_subdivide routes (t.valued values).table x)
  apply congrArg (fun T : (N.subdivide routes).Tables (MvPolynomial Param E) => (N.subdivide routes).value T x)
  funext v z y
  rcases v with old | new
  · rfl
  · change interpret values (if _ then 1 else 0) = (if _ then 1 else 0)
    split <;> simp_all

variable {steps : ℕ} {M : Network D (Port k P steps) (width bits k steps)}

/-- The flat child numbering of the public input and output fields. Sites
and internal wires are identical, so only the external slot reads change. -/
noncomputable def flat (t : Tracked Team Param Gadget b M) :
    Tracked Team Param Gadget b (flattenPack steps (⟨M,t.tags⟩ : Pack D _ _ (Entry Param Gadget))).layout := by
  let selected := (flattenPack steps (⟨M,t.words.selected⟩ : Pack D _ _ (PowerSlot Team Param b → Bool))).table
  exact ⟨(flattenPack steps (⟨M,t.tags⟩ : Pack D _ _ (Entry Param Gadget))).table,
    ⟨t.words.site, selected, fun v _ _ w h => t.words.located v _ _ w h, fun v _ _ => t.words.exact v _ _⟩⟩

/-- Every free slot still names its own original copy after flattening the pack. -/
theorem flat_tensor {E : Type*} [CommSemiring E] (t : Tracked Team Param Gadget b M)
    (values : Gadget → E) (x : Ports (fun q : Fin (k^steps) × P => bits q.2)) :
    (t.flat.valued values).tensor x = (t.valued values).tensor (nestedPorts bits k steps x) := rfl

end Tracked
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSew
section
/-! # Closing paired external bits at the actual stored host sites

The two occurrences of an exterior bit share one position in a cable.
Consecutive bit positions may occupy a single cable when both attachment
sites agree throughout the interval. A cable may also be a loop. The old
vertex boxes remain in place and each occurrence of a free bit continues
to read the slot at its own vertex.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening CellEntries
open scoped Classical BigOperators

variable {D : ℕ} {P Free Cable : Type} [Fintype Cable]

/-- The public partition of stored input slots into free bits and the two
ordered ends of each interval of exterior wires. -/
structure Bundle (N : Network D P (fun _ => 1)) (Free Cable : Type) (width : Cable → ℕ) where
  /-- The physical port for each remaining input and each linked endpoint bit. -/
  ports : Free ⊕ (Bool × (Σ c, Fin (width c))) ≃ P
  /-- Actual stored host of the low-team or high-team end of a cable. -/
  endpoint : Cable → Bool → N.Site
  atEnd : ∀ c side j, N.attach (ports (.inr (side,⟨c,j⟩))) = endpoint c side

namespace Bundle

variable {width : Cable → ℕ} {N : Network D P (fun _ => 1)} (B : Bundle N Free Cable width)

/-- The exterior cable goes directly between its two stored attachments.
Coincident attachments retain the same cable assignment at both occurrences. -/
def layout : Network D Free (fun _ => 1) where
  Site := N.Site
  Edge := N.Edge ⊕ Cable
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim N.src (fun c => B.endpoint c false)
  dst := Sum.elim N.dst (fun c => B.endpoint c true)
  width := Sum.elim N.width width
  attach f := N.attach (B.ports (.inl f))
  position := N.position
  in_ball := N.in_ball

/-- Read a free input or the indexed bit of a shared exterior cable. -/
def slotValue (x : Ports (fun _ : Free => 1)) (y : Ports width) :
    Free ⊕ (Bool × (Σ c, Fin (width c))) → Fin 1 → Bool
  | .inl f => x f
  | .inr (_,⟨c,j⟩) => fun _ => y c j

/-- Assignment to the ports of the original compressed pack. -/
def joined (x : Ports (fun _ : Free => 1)) (y : Ports width) : Ports (fun _ : P => 1) :=
  fun p => slotValue x y (B.ports.symm p)

private def localSlot (v : N.Site)
    (z : ∀ e : {e : B.layout.Edge // B.layout.src e = v ∨ B.layout.dst e = v},
      Fin (B.layout.width e.val) → Bool)
    (x : {f : Free // B.layout.attach f = v} → Fin 1 → Bool) :
    (s : Free ⊕ (Bool × (Σ c, Fin (width c)))) → N.attach (B.ports s) = v → Fin 1 → Bool
  | .inl f, h => x ⟨f,h⟩
  | .inr (false,⟨c,j⟩), h => fun _ => z ⟨.inr c,Or.inl ((B.atEnd c false j).symm.trans h)⟩ j
  | .inr (true,⟨c,j⟩), h => fun _ => z ⟨.inr c,Or.inr ((B.atEnd c true j).symm.trans h)⟩ j

/-- Each unchanged local table reads its original incident cables and the
appropriate stored positions in its external interval cables. -/
def tables {R : Type*} (T : N.Tables R) : B.layout.Tables R := fun v z x =>
  T v (fun e => z ⟨.inl e.val,e.property⟩) (fun p =>
    B.localSlot v z x (B.ports.symm p.val) ((congrArg N.attach (B.ports.apply_symm_apply _)).trans p.property))

private theorem localSlot_shared (a : B.layout.Assignment) (x : Ports (fun _ : Free => 1))
    (v : N.Site) (s : Free ⊕ (Bool × (Σ c, Fin (width c)))) (h : N.attach (B.ports s) = v) :
    B.localSlot v (fun e => a e.val) (fun p => x p.val) s h =
      slotValue x (fun c => a (.inr c)) s := by
  rcases s with f | ⟨side,c,j⟩
  · rfl
  · cases side <;> rfl

/-- For a complete cable assignment the local table reads both exterior
occurrences from exactly the bit shared by their two stored sites. -/
theorem read {R : Type*} (T : N.Tables R) (a : B.layout.Assignment) (x : Ports (fun _ : Free => 1))
    (v : N.Site) : B.layout.read (B.tables T) a x v =
      N.read T (fun e => a (.inl e)) (B.joined x (fun c => a (.inr c))) v := by
  apply congrArg (T v (fun e => a (.inl e.val)))
  funext p
  exact B.localSlot_shared a x v (B.ports.symm p.val) _

/-- Sewing the compressed pack sums once over each external bit, for
every fixed setting of the literal and index slots. -/
theorem value {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports (fun _ : Free => 1)) :
    B.layout.value (B.tables T) x = ∑ y : Ports width, N.value T (B.joined x y) := by
  let eqv : B.layout.Assignment ≃ Ports width × N.Assignment :=
    (Equiv.sumPiEquivProdPi (fun e : N.Edge ⊕ Cable => Fin (Sum.elim N.width width e) → Bool)).trans
      (Equiv.prodComm _ _)
  let term := fun y : Ports width × N.Assignment => ∏ v, N.read T y.2 (B.joined x y.1) v
  have hs : B.layout.value (B.tables T) x = ∑ y, term y := by
    unfold Network.value
    apply Fintype.sum_equiv eqv _ _
    intro a
    apply Finset.prod_congr rfl
    intro v _
    exact B.read T a x v
  exact hs.trans (Fintype.sum_prod_type term)

/-- The unary use bits continue to be owned by their original boxes. Each
owner's read uses the same free and paired cable positions as its tag. -/
def words {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}
    {tags : N.Tables (Entry Param Gadget)} (w : PowerWords Team Param Gadget b N tags) :
    PowerWords Team Param Gadget b B.layout (B.tables tags) where
  site := w.site
  selected := B.tables w.selected
  located v _ _ i h := w.located v _ _ i h
  exact v _ _ := w.exact v _ _

/-- The actual sewn layout with all conditioned factors and unary readers. -/
def tracked {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}
    (t : Tracked Team Param Gadget b N) : Tracked Team Param Gadget b B.layout :=
  ⟨B.tables t.tags,B.words t.words⟩

/-- Sewing preserves the full formal parameter-polynomial expansion under
every assignment to the gadget values. -/
theorem tracked_tensor {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [CommSemiring E]
    {b : ℕ} (t : Tracked Team Param Gadget b N) (values : Gadget → E) (x : Ports (fun _ : Free => 1)) :
    ((B.tracked t).valued values).tensor x =
      ∑ y : Ports width, (t.valued values).tensor (B.joined x y) :=
  B.value (t.valued values).table x

end Bundle
end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewVolume
section
/-! # Record and wire costs of exterior interval sewing

A shared cable contributes one descriptor at each of its two actual ends.
Expanded weights also charge the whole width at each end. Sewing leaves
the old local boxes, cables, histories, and their payloads in place.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P Free Cable : Type} [Fintype Cable] {width : Cable → ℕ}
variable {N : Network D P (fun _ => 1)} (B : Bundle N Free Cable width)

/-- The cost of the stored site histories and internal network before charging external ports. -/
noncomputable def boxCableRecords {P : Type} {bits : P → ℕ} (G : Network D P bits) (expanded : Bool)
    (prior payload : G.Site → ℕ) (test : G.Site → Prop) : ℕ :=
  testedWidth (fun v => boxCost expanded (prior v) (payload v)) test +
    testedWidth (fun e => recordCost expanded (G.width e)) (fun e => test (G.src e)) +
    testedWidth (fun e => recordCost expanded (G.width e)) (fun e => test (G.dst e))

/-- The cost at the two ends of all the new exterior intervals. -/
noncomputable def Bundle.endRecords (expanded : Bool) (test : N.Site → Prop) : ℕ :=
  testedWidth (fun x : Bool × Cable => recordCost expanded (width x.2))
    (fun x => test (B.endpoint x.2 x.1))

/-- Exact public or expanded cost at the selected sites after sewing. -/
theorem Bundle.localRecords_layout [Fintype Free] (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    localRecords B.layout expanded prior payload test =
      boxCableRecords N expanded prior payload test +
        testedWidth (fun _ : Free => recordCost expanded 1) (fun f => test (N.attach (B.ports (.inl f)))) +
        B.endRecords expanded test := by
  let w := fun c => recordCost expanded (width c)
  have endSum : ∀ s : Bool, testedWidth (fun e => recordCost expanded (B.layout.width e))
      (fun e => test ((if s then B.layout.dst else B.layout.src) e)) =
      testedWidth (fun e => recordCost expanded (N.width e)) (fun e => test ((if s then N.dst else N.src) e)) +
      testedWidth w (fun c => test (B.endpoint c s)) := by
    intro s
    cases s <;> unfold testedWidth <;>
      change (∑ e : N.Edge ⊕ Cable, _) = _ <;>
      rw [Fintype.sum_sum_type] <;> rfl
  have hw : B.endRecords expanded test =
      testedWidth w (fun c => test (B.endpoint c true)) + testedWidth w (fun c => test (B.endpoint c false)) := by
    unfold Bundle.endRecords testedWidth
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
  unfold localRecords boxCableRecords
  have hs := endSum false
  have hd := endSum true
  simp only [Bool.false_eq_true,ite_false,ite_true] at hs hd
  rw [hs,hd,hw]
  change testedWidth _ test + (_ + _) + (_ + _) + testedWidth (fun _ : Free => recordCost expanded 1) _ =
    testedWidth _ test + _ + _ + testedWidth (fun _ : Free => recordCost expanded 1) _ + (_ + _)
  ac_rfl

/-- The fine one-bit port presentation charges each bit of a linked interval at both
ends. Free inputs keep their separate records in this presentation. -/
theorem Bundle.fine_records [Fintype Free] [Fintype P] (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    localRecords N expanded prior payload test =
      boxCableRecords N expanded prior payload test +
        testedWidth (fun _ : Free => recordCost expanded 1) (fun f => test (N.attach (B.ports (.inl f)))) +
        testedWidth (fun x : Bool × Cable => width x.2 * recordCost expanded 1)
          (fun x => test (B.endpoint x.2 x.1)) := by
  have hp : (∑ p : P, if test (N.attach p) then recordCost expanded 1 else 0) =
      ∑ z, if test (N.attach (B.ports z)) then recordCost expanded 1 else 0 := by
    symm
    apply Fintype.sum_equiv B.ports
    intro _; rfl
  unfold localRecords boxCableRecords testedWidth
  rw [hp]
  have single (s : Bool) (c : Cable) :
      (∑ _ : Fin (width c), if test (B.endpoint c s) then recordCost expanded 1 else 0) =
        if test (B.endpoint c s) then width c * recordCost expanded 1 else 0 := by
    by_cases h : test (B.endpoint c s) <;> simp [h]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sigma,B.atEnd,single,Nat.add_assoc]

/-- Grouping nonempty exterior intervals can only lower public and expanded record costs. -/
theorem Bundle.localRecords_le_fine [Fintype Free] [Fintype P] (pos : ∀ c, 0 < width c)
    (expanded : Bool) (prior payload : N.Site → ℕ) (test : N.Site → Prop) :
    localRecords B.layout expanded prior payload test ≤ localRecords N expanded prior payload test := by
  rw [B.localRecords_layout,B.fine_records]
  apply Nat.add_le_add_left
  unfold Bundle.endRecords testedWidth
  apply sum_le_sum
  intro x _
  by_cases h : test (B.endpoint x.2 x.1)
  · simp only [h,ite_true]
    have := pos x.2
    cases expanded <;> simp [recordCost] <;> omega
  · simp [h]

/-- Total number of vertices and bit wires, including all open bit positions. -/
noncomputable def wireVolume {P : Type} [Fintype P] {bits : P → ℕ} (G : Network D P bits) : ℕ :=
  Fintype.card G.Site + (∑ e, G.width e) + ∑ p, bits p

/-- One closed bit wire replaces two open bit wires at unchanged vertices. -/
theorem Bundle.volume_layout [Fintype P] [Fintype Free] :
    wireVolume B.layout + ∑ c, width c = wireVolume N := by
  have h := Fintype.card_congr B.ports
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_sigma,Fintype.card_fin] at h
  change Fintype.card N.Site + (∑ e : N.Edge ⊕ Cable, Sum.elim N.width width e) +
    (∑ _ : Free, (1 : ℕ)) + (∑ c, width c) = Fintype.card N.Site + (∑ e, N.width e) + ∑ _ : P, (1 : ℕ)
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,nsmul_eq_mul,mul_one]
  simp only [Nat.cast_id] at *
  omega

/-- Width carried by cables whose endpoints have different cell addresses. -/
noncomputable def intercellWidth {P : Type} {bits : P → ℕ} {C : Type*} (G : Network D P bits)
    (cell : G.Site → C) : ℕ := testedWidth G.width (fun e => cell (G.src e) ≠ cell (G.dst e))

/-- Co-located exterior wires need no intercell communication. -/
theorem Bundle.intercell_layout {C : Type*} (cell : N.Site → C) :
    intercellWidth B.layout cell = intercellWidth N cell +
      testedWidth width (fun c => cell (B.endpoint c false) ≠ cell (B.endpoint c true)) := by
  unfold intercellWidth testedWidth
  change (∑ e : N.Edge ⊕ Cable, _) = _
  rw [Fintype.sum_sum_type]
  rfl

/-- Moving or merging cells can charge at most the sum of all exterior cable widths
in addition to the actual surviving internal intercell width. -/
theorem Bundle.intercell_le {C : Type*} (cell : N.Site → C) :
    intercellWidth B.layout cell ≤ intercellWidth N cell + ∑ c, width c := by
  rw [B.intercell_layout]
  apply Nat.add_le_add_left
  exact sum_le_sum fun c _ => by split <;> simp_all

/-- Every bit of every paired field contributes to the global exterior width exactly once. -/
theorem sum_pieceWidth {F : Type} [Fintype F] (start : F → Bool → ℕ) (g link : ℕ) :
    ∑ c : Pieces start g link, pieceWidth start g c = Fintype.card F * link := by
  simpa only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_prod] using
    Fintype.card_congr (pieceBits (link := link) start g)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end
