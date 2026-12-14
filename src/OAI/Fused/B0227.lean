-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0214
import OAI.Fused.B0136
import OAI.Fused.B0026
import OAI.Fused.B0018
import OAI.Fused.B0083
import OAI.Fused.B0103x4
import OAI.Fused.B0176
import Mathlib.Combinatorics.SimpleGraph.Paths
import OAI.Fused.B0107x0
import OAI.Fused.B0084x0
import OAI.Fused.B0197x0
import OAI.Fused.B0153x2

-- SOURCE OAI.Computability.BorderVNP.CoverLorentzSubdivision
section
/-!
# Fixed geodesic subdivision of the allowed site moves

For each allowed integral displacement choose one oriented unit-speed geodesic.
One integer number of hops works for all catalog entries. Translation changes
only the input tile address: the endpoint and midpoint carries are fixed table
entries of the move and hop.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Matrix UpperHalfPlane BorderVNP.Epoch

variable {I : Type*} [Fintype I]

/-- An oriented unit-speed realization of one integral site move. -/
structure MoveLine (s : I → gamma 1) where
  /-- Unit-speed geodesic starting at the product site. -/
  atTime : ℝ → HyperbolicHost I
  /-- Distance along the line is elapsed time. -/
  isometry : Isometry atTime
  /-- The first endpoint is the distinguished site. -/
  start : atTime 0 = productOrigin I
  /-- The final endpoint is the site reached by the given move. -/
  stop : atTime (moveLength s) = translatePoint s (productOrigin I)

/-- A fixed, level-independent geodesic for each positive allowed displacement. -/
noncomputable def moveLine {L : ℝ} (s : allowedMoves I L) : MoveLine s.val := by
  apply Classical.choice
  have hp := moveLength_pos.mpr (mem_allowedMoves.mp s.2).1
  obtain ⟨c,v,hv,ha,hb⟩ := exists_product_midpoint_line (productOrigin I)
    (translatePoint s.val (productOrigin I)) (dist_pos.mp hp)
  refine ⟨⟨fun t => shiftTo c (productLine v (t - moveLength s.val/2)),?_,?_,?_⟩⟩
  · apply Isometry.of_dist_eq
    intro t u
    rw [(shiftTo_isometry c).dist_eq,dist_productLine,hv,mul_one,Real.dist_eq]
    congr 1
    ring
  · simpa only [zero_sub,moveLength] using ha
  · rw [show moveLength s.val - moveLength s.val/2 = moveLength s.val/2 by ring]
    exact hb

/-- One fixed subdivision count suffices for the entire allowed-move catalog. -/
noncomputable def hopCount (L h : ℝ) : ℕ := ⌈L/h⌉₊ + 1

/-- A table index for one geometric segment in an allowed move. -/
abbrev Hop (I : Type*) [Fintype I] (L h : ℝ) := (allowedMoves I L) × Fin (hopCount L h)

/-- The common length of the pieces of a given integral move. -/
noncomputable def hopLength {L : ℝ} (h : ℝ) (s : allowedMoves I L) : ℝ :=
  moveLength s.val / hopCount L h

/-- Each catalogued subdivision piece has strictly positive length bounded by the cut scale. -/
theorem hopLength_bounds {L h : ℝ} (hh : 0 < h) (s : allowedMoves I L) : 0 < hopLength h s ∧ hopLength h s ≤ h := by
  have hn : 0 < (hopCount L h : ℝ) := by simp [hopCount]; positivity
  have hl := mem_allowedMoves.mp s.2
  refine ⟨div_pos (moveLength_pos.mpr hl.1) hn, (div_le_iff₀ hn).mpr ?_⟩
  have hb : L/h ≤ (hopCount L h : ℝ) := (Nat.le_ceil _).trans (by simp [hopCount])
  exact hl.2.trans ((div_le_iff₀ hh).mp hb |>.trans_eq (mul_comm _ _))

/-- Position at fraction `f` of a particular catalog hop: `f=0,1/2,1` select its start, midpoint,
and end. -/
noncomputable def hopPosition {L h : ℝ} (t : Hop I L h) (f : ℝ) : HyperbolicHost I :=
  (moveLine t.1).atTime (((t.2.val : ℝ)+f)*hopLength h t.1)

/-- Actual distance between the endpoints of each fixed subdivision pattern. -/
theorem dist_hopPosition {L h : ℝ} (hh : 0 < h) (t : Hop I L h) :
    dist (hopPosition t 0) (hopPosition t 1) = hopLength h t.1 := by
  rw [hopPosition,hopPosition,(moveLine t.1).isometry.dist_eq,Real.dist_eq]
  rw [show ((t.2.val:ℝ)+0)*hopLength h t.1 - ((t.2.val:ℝ)+1)*hopLength h t.1 = -hopLength h t.1 by ring,
    abs_neg,abs_of_nonneg (hopLength_bounds hh t.1).1.le]

/-- Adjacent hops in the catalog have exactly the same joining endpoint. -/
theorem hopPosition_next {L h : ℝ} (s : allowedMoves I L) (i j : Fin (hopCount L h))
    (hj : i.val+1 = j.val) : hopPosition (s,i) 1 = hopPosition (s,j) 0 := by
  simp only [hopPosition,add_zero]
  exact congrArg (fun n : ℝ => (moveLine s).atTime (n*hopLength h s)) (by exact_mod_cast hj)

/-- The first hop starts at the distinguished site. -/
theorem hopPosition_first {L h : ℝ} (s : allowedMoves I L) (i : Fin (hopCount L h))
    (hi : i.val = 0) : hopPosition (s,i) 0 = productOrigin I := by
  simp only [hopPosition,hi,Nat.cast_zero,zero_add,zero_mul,(moveLine s).start]

/-- The last hop ends at the site of the prescribed move. -/
theorem hopPosition_last {L h : ℝ} (s : allowedMoves I L) (i : Fin (hopCount L h))
    (hi : i.val+1 = hopCount L h) : hopPosition (s,i) 1 = translatePoint s.val (productOrigin I) := by
  have hn : (hopCount L h : ℝ) ≠ 0 := by simp [hopCount]; positivity
  have he : (i.val:ℝ)+1 = hopCount L h := by exact_mod_cast hi
  simp only [hopPosition,he,hopLength,mul_div_cancel₀ _ hn,(moveLine s).stop]

omit [Fintype I] in
/-- Translating an endpoint from a template changes the tile name by multiplication with the
fixed carry. This formula works also for seam points. -/
theorem productAddress_translate (d : ℕ) (a : I → gamma 1) (z : HyperbolicHost I) :
    productAddress d (productProjection (d+1) (translatePoint a z)) =
      reduceMove d a * productAddress d (productProjection (d+1) z) := by
  funext i
  change (↑(Frame.toBaseTile (gammaSL 1 (a i) • z i))⁻¹ : Deck (d+1)) =
    (↑(a i) : Deck (d+1)) * (↑(Frame.toBaseTile (z i))⁻¹ : Deck (d+1))
  rw [Frame.toBaseTile_smul,_root_.mul_inv_rev,inv_inv,QuotientGroup.mk_mul]

/-- A level-independent integral carry from the start address to a slot of a catalogued hop. -/
noncomputable def hopCarry {L h : ℝ} (t : Hop I L h) (f : ℝ) : I → gamma 1 :=
  fun i => (Frame.toBaseTile ((hopPosition t f) i))⁻¹

/-- The finite subdivision table computes the actual quotient tile of each segment endpoint or
midpoint by a single right multiplication. -/
theorem hopAddress {L h : ℝ} (t : Hop I L h) (f : ℝ) (d : ℕ) (a : I → gamma 1) :
    productAddress d (productProjection (d+1) (translatePoint a (hopPosition t f))) =
      reduceMove d a * reduceMove d (hopCarry t f) := productAddress_translate _ _ _

/-- The sum of the projected hop lengths is at most the initial site-wire length upstairs. -/
theorem sum_projected_hops_le {L h : ℝ} (hh : 0 < h) (s : allowedMoves I L) (d : ℕ) (a : I → gamma 1) :
    ∑ j : Fin (hopCount L h), dist (productProjection d (translatePoint a (hopPosition (s,j) 0)))
      (productProjection d (translatePoint a (hopPosition (s,j) 1))) ≤ moveLength s.val := by
  have hn : (hopCount L h : ℝ) ≠ 0 := by simp [hopCount]; positivity
  calc
    _ ≤ ∑ _j : Fin (hopCount L h), hopLength h s := by
      apply Finset.sum_le_sum
      intro j _
      exact (productProjection_dist_le _ _ _).trans_eq (((translatePoint_isometry a).dist_eq _ _).trans
        (dist_hopPosition hh (s,j)))
    _ = _ := by simp [hopLength]; field_simp

/-- Subdivision gives the initial total charged-length estimate `W ≤ L B` for arbitrary wire
widths and input sites. -/
theorem initial_length_le {L h : ℝ} (hh : 0 < h) {E : Type*} [Fintype E] (d : ℕ)
    (a : E → I → gamma 1) (s : E → allowedMoves I L) (width : E → ℕ) :
    ∑ e, (width e : ℝ) * ∑ j : Fin (hopCount L h),
      dist (productProjection d (translatePoint (a e) (hopPosition (s e,j) 0)))
        (productProjection d (translatePoint (a e) (hopPosition (s e,j) 1))) ≤ L * ∑ e, width e := by
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [mul_comm L]
  exact mul_le_mul_of_nonneg_left ((sum_projected_hops_le hh (s e) d (a e)).trans
    (mem_allowedMoves.mp (s e).2).2) (Nat.cast_nonneg _)

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenRelativeEndpoints
section
/-!
# Finite relative point and segment catalogs

Normalize a point in each surface factor to its actual tie-resolved base
tile. A bounded wire whose endpoints have catalogued relative positions
then has only finitely many types: the second endpoint differs from its
representative by an integral displacement of bounded length. This works
for quotient wires using a separate distance-realizing lift for each one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Cover Cover.Frame Epoch Hecke Set UpperHalfPlane
open scoped Pointwise

variable {I : Type*}

/-- Integral translation from a lifted point's tile to the base tile. -/
noncomputable def toTile (x : HyperbolicHost I) : I → gamma 1 :=
  fun i => Frame.toBaseTile (x i)

/-- Product of the exact relative endpoint positions. -/
noncomputable def normalize (x : HyperbolicHost I) := translatePoint (toTile x) x

/-- Relative endpoint of a quotient point; this is independent of its lift. -/
noncomputable def relative (d : ℕ) (x : SurfaceHost I (d+1)) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => relativePosition d (x i)

/-- Projection commutes with taking the relative endpoint in every factor. -/
theorem relative_projection (d : ℕ) (x : HyperbolicHost I) :
    relative d (productProjection (d+1) x) = normalize x := rfl

private theorem translate_mul (a b : I → gamma 1) (x : HyperbolicHost I) :
    translatePoint (a*b) x = translatePoint a (translatePoint b x) := by
  ext1 i
  change gammaSL 1 (a i*b i) • x i = gammaSL 1 (a i) • (gammaSL 1 (b i) • x i)
  rw [map_mul,mul_smul]

private theorem translate_inv (a : I → gamma 1) (x : HyperbolicHost I) :
    translatePoint a⁻¹ (translatePoint a x) = x := by
  ext1 i
  change gammaSL 1 (a i)⁻¹ • (gammaSL 1 (a i) • x i) = x i
  rw [map_inv, inv_smul_smul]

/-- An integral tile translation changes only the address, even at a seam. -/
theorem normalize_translate (a : I → gamma 1) (x : HyperbolicHost I) :
    normalize (translatePoint a x) = normalize x := by
  ext1 i
  change gammaSL 1 (Frame.toBaseTile (gammaSL 1 (a i) • x i)) • (gammaSL 1 (a i) • x i) = _
  rw [Frame.toBaseTile_smul, map_mul, map_inv, mul_smul, inv_smul_smul]
  rfl

/-- Full product motion on the lifted positions, including the factor permutation. -/
noncomputable def motion (σ : Equiv.Perm I) (g : I → SL) (x : HyperbolicHost I) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => g i • x (σ i)

variable [Fintype I]

/-- A finite catalog of relative sites survives every choice in a fixed finite
motion list, uniformly over input lifts, tile addresses, level and deck translation. -/
theorem finite_moved_points {M : Type*} [Finite M] {a : ℕ}
    (σ : M → Equiv.Perm I) (g : M → I → SL) (clear : ∀ m i, Clears (g m i) a)
    {S : Set (HyperbolicHost I)} (hS : S.Finite) :
    ∃ R : Set (HyperbolicHost I), R.Finite ∧ ∀ m x, normalize x ∈ S →
      ∀ deck : I → gamma 1, normalize (translatePoint deck (motion (σ m) (g m) x)) ∈ R := by
  classical
  let := hS.fintype
  obtain ⟨F,hF,hrel⟩ := finite_relative_catalog
    (fun z : M × I => g z.1 z.2) (fun z => clear z.1 z.2)
    (fun z : S × I => (z.1.val z.2).toSL2R)
  let := hF.fintype
  let coord := fun f : I → F => WithLp.toLp 2 (fun i => (f i).val • UpperHalfPlane.I)
  refine ⟨range coord, finite_range coord, ?_⟩
  intro m x hx deck
  rw [normalize_translate]
  let j := σ m
  let lift := fun i => (toTile x (j i))⁻¹
  let z := fun i => g m i * (gammaSL 1 (lift i) * ((normalize x) (j i)).toSL2R)
  have hf (i) : relativeFrame (z i) ∈ F := hrel (m,i) (⟨normalize x,hx⟩,j i) (lift i)
  refine ⟨fun i => ⟨_,hf i⟩, ?_⟩
  ext1 i
  change relativeFrame (z i) • UpperHalfPlane.I =
    gammaSL 1 (toBaseTile (g m i • x (j i))) • (g m i • x (j i))
  have hz : z i • UpperHalfPlane.I = g m i • x (j i) := by
    change (g m i * (gammaSL 1 ((toTile x (j i))⁻¹) * ((normalize x) (j i)).toSL2R)) •
      UpperHalfPlane.I = _
    rw [mul_smul,mul_smul,UpperHalfPlane.toSL2R_smul_I,map_inv]
    exact congrArg (fun p : UpperHalfPlane => g m i • p)
      (inv_smul_smul (gammaSL 1 (toTile x (j i))) (x (j i)))
  rw [relativeFrame,mul_smul,hz]

/-- Both endpoints of a quotient wire are obtained from this one local
lifted type with one common tile translation, preserving their distance. -/
def Realizes {d : ℕ} (x y : SurfaceHost I (d+1)) (t : HyperbolicHost I × HyperbolicHost I) : Prop :=
  ∃ b : I → gamma 1, productProjection (d+1) (translatePoint b t.1) = x ∧
    productProjection (d+1) (translatePoint b t.2) = y ∧ dist t.1 t.2 = dist x y

/-- Bounded quotient wires with endpoints in a finite relative site catalog
have a finite set of ordered, jointly lifted endpoint pairs, uniform in the level. -/
theorem finite_pairs {S : Set (HyperbolicHost I)} (hS : S.Finite) (L : ℝ) :
    ∃ T : Set (HyperbolicHost I × HyperbolicHost I), T.Finite ∧
      ∀ d (x y : SurfaceHost I (d+1)), relative d x ∈ S → relative d y ∈ S →
        dist x y ≤ L → ∃ t ∈ T, Realizes x y t := by
  classical
  obtain ⟨r,hr⟩ := (hS.image (fun z => dist (productOrigin I) z)).bddAbove
  let moves := {k : I → gamma 1 | moveLength k ≤ r+L+r}
  have hm : moves.Finite := finite_bounded_moves _
  let := hS.fintype
  let := hm.fintype
  let f := fun t : S × moves × S => (t.1.val, translatePoint t.2.1.val t.2.2.val)
  refine ⟨range f,finite_range f,?_⟩
  intro d x y hx hy hlen
  obtain ⟨u,hu,_⟩ := productProjection_closest_lift (productOrigin I) x
  obtain ⟨v,hv,hd⟩ := productProjection_closest_lift u y
  rw [hu] at hd
  have hux : normalize u ∈ S := by rw [← relative_projection d u,hu]; exact hx
  have hvy : normalize v ∈ S := by rw [← relative_projection d v,hv]; exact hy
  let k := toTile u * (toTile v)⁻¹
  have hk : translatePoint k (normalize v) = translatePoint (toTile u) v := by
    dsimp only [k,normalize]
    rw [translate_mul,translate_inv]
  have hdist : dist (normalize u) (translatePoint k (normalize v)) = dist x y := by
    rw [hk,normalize,(translatePoint_isometry _).dist_eq,hd]
  have hkm : k ∈ moves := by
    change dist (productOrigin I) (translatePoint k (productOrigin I)) ≤ r+L+r
    have hb := hr (show dist (productOrigin I) (normalize u) ∈ _ from ⟨_,hux,rfl⟩)
    have he := hr (show dist (productOrigin I) (normalize v) ∈ _ from ⟨_,hvy,rfl⟩)
    have hlast : dist (translatePoint k (normalize v)) (translatePoint k (productOrigin I)) ≤ r := by
      rw [(translatePoint_isometry k).dist_eq,dist_comm]; exact he
    linarith only [hb,hlast,hdist,hlen,
      dist_triangle (productOrigin I) (normalize u) (translatePoint k (normalize v)),
      dist_triangle (productOrigin I) (translatePoint k (normalize v)) (translatePoint k (productOrigin I))]
  refine ⟨(normalize u,translatePoint k (normalize v)), ⟨(⟨_,hux⟩,⟨_,hkm⟩,⟨_,hvy⟩),rfl⟩,
    (toTile u)⁻¹, ?_, ?_,hdist⟩
  · change productProjection (d+1) (translatePoint (toTile u)⁻¹ (translatePoint (toTile u) u)) = x
    rw [translate_inv,hu]
  · change productProjection (d+1) (translatePoint (toTile u)⁻¹ (translatePoint k (normalize v))) = y
    rw [hk,translate_inv,hv]

/-- An oriented relative segment as used by the next round's frame motion. -/
structure SegmentType (I : Type*) [Fintype I] where
  /-- Lifted representative center. -/
  center : HyperbolicHost I
  /-- Product unit tangent, including the speeds of all factors. -/
  direction : PiLp 2 (fun _ : I => ℂ)
  /-- Half-length of the segment. -/
  radius : ℝ
  unit : ‖direction‖ = 1
  positive : 0 < radius

/-- Both oriented endpoints of a relative segment type. -/
noncomputable def SegmentType.ends (s : SegmentType I) : HyperbolicHost I × HyperbolicHost I :=
  (shiftTo s.center (productLine s.direction (-s.radius)), shiftTo s.center (productLine s.direction s.radius))

/-- Positive charged wires admit a finite level-independent catalog including
their lengths, midpoint positions and oriented tangent data. -/
theorem finite_segments {S : Set (HyperbolicHost I)} (hS : S.Finite) (L : ℝ) :
    ∃ V : Set (SegmentType I), V.Finite ∧ ∀ d (x y : SurfaceHost I (d+1)),
      relative d x ∈ S → relative d y ∈ S → x ≠ y → dist x y ≤ L →
        ∃ v ∈ V, Realizes x y v.ends := by
  classical
  obtain ⟨T,hT,h⟩ := finite_pairs hS L
  let U := {t ∈ T | t.1 ≠ t.2}
  have hU : U.Finite := hT.subset fun _ ht => ht.1
  let := hU.fintype
  have line (t : U) := exists_product_midpoint_line t.val.1 t.val.2 t.property.2
  choose c v hv hl hr using line
  let f := fun t : U => (⟨c t,v t,dist t.val.1 t.val.2 / 2,hv t,half_pos (dist_pos.mpr t.property.2)⟩ : SegmentType I)
  refine ⟨range f,finite_range f,?_⟩
  intro d x y hx hy hne hb
  obtain ⟨t,ht,realizes⟩ := h d x y hx hy hb
  have hn : t.1 ≠ t.2 := by
    obtain ⟨_,_,_,hd⟩ := realizes
    exact dist_pos.mp (hd.symm ▸ dist_pos.mpr hne)
  let u : U := ⟨t,ht,hn⟩
  refine ⟨f u,⟨u,rfl⟩,?_⟩
  have eq : (f u).ends = t := Prod.ext (hl u) (hr u)
  rw [eq]; exact realizes

end Shortening.Catalog

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzSubdivisionCounts
section
/-!
# Site loads during geodesic subdivision

The table for each hop sends records to one fixed offset of the initial
tile. Consequently the fan-in and fan-out are bounded independently of
the congruence level, for both public records and expanded bit slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Finset

section Arrays

variable {G S J : Type*} [Group G] [Fintype S] [Fintype J]

/-- Charge each wire at its initial tile and separate the charges by move type. -/
def sourceMass (rows : G → S → ℝ) (g : G) : ℝ := ∑ s, rows g s

/-- Reassign one copy of each record to each prescribed segment slot, preserving its mass. -/
def slotMass (rows : G → S → ℝ) (offset : S × J → G) (b : G) : ℝ :=
  ∑ t : S × J, rows (b * (offset t)⁻¹) t.1

/-- Bounded initial load per tile implies bounded load at every fixed slot type. -/
theorem slotMass_le_max (rows : G → S → ℝ) (offset : S × J → G) {M : ℝ}
    (hpos : ∀ g s, 0 ≤ rows g s) (hM : ∀ g, sourceMass rows g ≤ M) (b : G) :
    slotMass rows offset b ≤ Fintype.card (S × J) * M := by
  calc
    _ ≤ ∑ _t : S × J, M := by
      apply sum_le_sum
      intro t _
      exact (single_le_sum (fun s _ => hpos _ s) (mem_univ t.1)).trans (hM _)
    _ = _ := by simp

/-- Squared midpoint loads are bounded using Cauchy–Schwarz and the fact that every
fixed carry acts as a permutation of the tile names. -/
theorem slotMass_energy [Fintype G] (rows : G → S → ℝ) (offset : S × J → G)
    (hpos : ∀ g s, 0 ≤ rows g s) :
    ∑ b, (slotMass rows offset b)^2 ≤
      (Fintype.card (S × J) : ℝ)^2 * ∑ a, (sourceMass rows a)^2 := by
  let T := Fintype.card (S × J)
  have term (b : G) (t : S × J) : rows (b*(offset t)⁻¹) t.1 ^ 2 ≤ sourceMass rows (b*(offset t)⁻¹)^2 :=
    pow_le_pow_left₀ (hpos _ _) (single_le_sum (fun s _ => hpos _ s) (mem_univ t.1)) 2
  calc
    _ ≤ ∑ b, (T:ℝ) * ∑ t : S × J, sourceMass rows (b*(offset t)⁻¹)^2 := by
      apply sum_le_sum
      intro b _
      calc
        _ ≤ (T:ℝ) * ∑ t : S × J, rows (b*(offset t)⁻¹) t.1 ^ 2 := by
          simpa only [T,slotMass,card_univ] using (sq_sum_le_card_mul_sum_sq
            (s := (univ : Finset (S × J))) (f := fun t => rows (b*(offset t)⁻¹) t.1))
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum (fun t _ => term b t)) (Nat.cast_nonneg _)
    _ = (T:ℝ) * ∑ t : S × J, ∑ b : G, sourceMass rows (b*(offset t)⁻¹)^2 := by
      rw [← mul_sum, sum_comm]
    _ = _ := by
      have he (t : S × J) : (∑ b : G, sourceMass rows (b*(offset t)⁻¹)^2) =
          ∑ b : G, sourceMass rows b^2 :=
        Equiv.sum_comp (Equiv.mulRight ((offset t)⁻¹)) (fun b => sourceMass rows b ^ 2)
      simp_rw [he]
      simp [T,pow_two,mul_assoc]

variable {E : Type*} [Fintype E]

/-- Populate the public rows by grouping the actual wires by source tile and chosen move. -/
noncomputable def sourceRows (atTile : E → G) (move : E → S) (charge : E → ℝ) (a : G) (s : S) : ℝ := by
  classical
  exact ∑ e, if atTile e = a ∧ move e = s then charge e else 0

omit [Group G] [Fintype S] [Fintype J] in
/-- Nonnegative wire charges give nonnegative public rows. -/
theorem sourceRows_nonneg (atTile : E → G) (move : E → S) {charge : E → ℝ} (hc : ∀ e, 0 ≤ charge e) :
    ∀ a s, 0 ≤ sourceRows atTile move charge a s := by
  classical
  exact fun _ _ => sum_nonneg fun e _ => by split_ifs <;> simp_all

omit [Group G] [Fintype J] in
/-- Grouping by move preserves the source count. -/
theorem sourceMass_rows [DecidableEq G] (atTile : E → G) (move : E → S) (charge : E → ℝ) (a : G) :
    sourceMass (sourceRows atTile move charge) a = ∑ e, if atTile e = a then charge e else 0 := by
  classical
  simp only [sourceMass,sourceRows]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : atTile e = a <;> simp [h]

/-- The histogram with carries counts exactly the wires whose actual slot lands at the
specified tile. -/
theorem slotMass_rows [DecidableEq G] (atTile : E → G) (move : E → S) (charge : E → ℝ)
    (offset : S × J → G) (b : G) :
    slotMass (sourceRows atTile move charge) offset b =
      ∑ e, ∑ j : J, if atTile e * offset (move e,j) = b then charge e else 0 := by
  classical
  simp only [slotMass,sourceRows]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (move e)]
  · simp [eq_mul_inv_iff_mul_eq]
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

end Arrays

open BorderVNP.Epoch
open scoped Classical

variable {I : Type*} [Fintype I] {L h : ℝ}

/-- Exact histogram of physical midpoints, with wires indexed by their actual start and move. -/
theorem midpoint_histogram {E : Type*} [Fintype E] (d : ℕ) (a : E → I → gamma 1)
    (s : E → allowedMoves I L) (charge : E → ℝ) (b : I → Deck (d+1)) :
    slotMass (sourceRows (fun e => reduceMove d (a e)) s charge)
      (fun t : Hop I L h => reduceMove d (hopCarry t (1/2))) b =
    ∑ e, ∑ j : Fin (hopCount L h), if productAddress d (productProjection (d+1)
      (translatePoint (a e) (hopPosition (s e,j) (1/2)))) = b then charge e else 0 := by
  classical
  simp_rw [hopAddress]
  exact slotMass_rows _ _ _ _ _

/-- Midpoint concentration after subdivision is bounded by the site-incidence concentration
times the fixed catalog size. Incoming endpoint incidences may also be charged in `ends`. -/
theorem initial_concentration_le (d : ℕ) (rows : (I → Deck (d+1)) → allowedMoves I L → ℝ)
    (ends : (I → Deck (d+1)) → ℝ) (hpos : ∀ a s, 0 ≤ rows a s)
    (he : ∀ a, sourceMass rows a ≤ ends a) :
    Real.sqrt (Fintype.card (I → Deck (d+1))) *
      Real.sqrt (∑ b, (slotMass rows (fun t : Hop I L h => reduceMove d (hopCarry t (1/2))) b)^2) ≤
    Fintype.card (Hop I L h) * (Real.sqrt (Fintype.card (I → Deck (d+1))) *
      Real.sqrt (∑ a, (ends a)^2)) := by
  have hsum : (∑ a, (sourceMass rows a)^2) ≤ ∑ a, (ends a)^2 :=
    sum_le_sum (fun a _ => pow_le_pow_left₀ (sum_nonneg (fun s _ => hpos a s)) (he a) 2)
  have hz := (slotMass_energy rows (fun t : Hop I L h => reduceMove d (hopCarry t (1/2))) hpos).trans
    (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  have hroot := Real.sqrt_le_sqrt hz
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] at hroot
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)

/-- Retaining the old tile records and adding the new first-end, equality-site and last-end
records costs a level-independent multiple of the input per-tile bound. The same proof
applies with expanded records charged by their slot widths. -/
theorem subdivision_tile_load_le (d : ℕ) (rows : (I → Deck (d+1)) → allowedMoves I L → ℝ)
    (retained : (I → Deck (d+1)) → ℝ) {M : ℝ} (hpos : ∀ a s, 0 ≤ rows a s)
    (he : ∀ a, sourceMass rows a ≤ M) (hr : ∀ a, retained a ≤ M) (b : I → Deck (d+1)) :
    retained b + slotMass rows (fun t : Hop I L h => reduceMove d (hopCarry t 0)) b +
      slotMass rows (fun t : Hop I L h => reduceMove d (hopCarry t 0)) b +
      slotMass rows (fun t : Hop I L h => reduceMove d (hopCarry t 1)) b ≤
      (1 + 3*(Fintype.card (Hop I L h) : ℝ))*M := by
  have hs (f : ℝ) := slotMass_le_max rows (fun t : Hop I L h => reduceMove d (hopCarry t f)) hpos he b
  linarith only [hr b,hs 0,hs 1]

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzSitePack
section
/-!
# Subdividing the charged cables of a site pack

At an initial site each charged cable has an allowed move from its starting
address to its final address. The identity subdivision retains every external
port, gives every hop a fresh shared index, and inserts equality tables only on
charged wires. The independent physical placement of the resulting network
uses the corresponding translated geodesic catalog.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open BorderVNP.Epoch BorderVNP.Shortening BorderVNP.Crossing
open scoped Classical

variable {I : Type*} [Fintype I] {L h : ℝ} {D d : ℕ} {P R : Type*} {bits : P → ℕ}

/-- Concrete site addresses and allowed moves for the designated charged edges. -/
structure SiteRoutes (p : Pack D P bits R) (I : Type*) [Fintype I] (d : ℕ) (L : ℝ) where
  /-- Integral representatives of the product site addresses. -/
  origin : p.layout.Site → I → gamma 1
  /-- Exactly the nonlocal charged cables to subdivide. -/
  active : p.layout.Edge → Bool
  /-- Each such wire is one of the fixed site moves. -/
  step : (e : p.layout.Edge) → active e → allowedMoves I L
  /-- Final and initial tile addresses agree with the registered move at this cover level. -/
  aligned : ∀ e (he : active e), reduceMove d (origin (p.layout.dst e)) =
    reduceMove d (origin (p.layout.src e)) * reduceMove d (step e he).val

namespace SiteRoutes

variable {p : Pack D P bits R} (r : SiteRoutes p I d L)

/-- Equality sites for internal index subdivision. Placement in the hyperbolic host is
provided separately by `physical`, as in the general pack representation. -/
noncomputable def routes (h : ℝ) : Network.WireRoutes p.layout where
  interior e := if r.active e then ⌈L/h⌉₊ else 0
  place _ _ := ⟨0,by simp⟩

/-- The exact pack with the equality factors and all the split cable indices. -/
noncomputable def subdivided [CommSemiring R] (h : ℝ) : Pack D P bits R :=
  ⟨p.layout.subdivide (r.routes h),p.layout.subdivideTables (r.routes h) p.table⟩

/-- Subdivision preserves the complete tensor on all external port assignments. -/
theorem tensor_subdivided [CommSemiring R] (h : ℝ) : (r.subdivided h).tensor = p.tensor := by
  funext x
  exact p.layout.value_subdivide (r.routes h) p.table x

/-- The product site corresponding to the address of an original pack vertex. -/
noncomputable def site (v : p.layout.Site) : SurfaceHost I (d+1) :=
  productProjection (d+1) (translatePoint (r.origin v) (productOrigin I))

private theorem site_of_move {e : p.layout.Edge} (he : r.active e) :
    productProjection (d+1) (translatePoint (r.origin (p.layout.src e))
      (translatePoint (r.step e he).val (productOrigin I))) = r.site (p.layout.dst e) := by
  apply PiLp.ext
  intro i
  have hr := congrFun (r.aligned e he) i
  change ((r.origin (p.layout.dst e) i : gamma 1) : Deck (d+1)) =
    ↑(r.origin (p.layout.src e) i) * ↑((r.step e he).val i) at hr
  rw [← QuotientGroup.mk_mul] at hr
  have hs := congrArg (deckSite d) hr.symm
  change projectPoint (d+1) (gammaSL 1 (r.origin (p.layout.src e) i) •
    (gammaSL 1 ((r.step e he).val i) • UpperHalfPlane.I)) = _
  rw [← mul_smul,← map_mul]
  exact hs

/-- The actual quotient location of every old vertex and every inserted equality vertex. -/
noncomputable def physical (h : ℝ) :
    (p.layout.subdivide (r.routes h)).Site → SurfaceHost I (d+1) :=
  Sum.elim r.site (fun j => if he : r.active j.1 then
    productProjection (d+1) (translatePoint (r.origin (p.layout.src j.1))
      ((moveLine (r.step j.1 he)).atTime (((j.2.val:ℝ)+1)*hopLength h (r.step j.1 he))))
    else r.site (p.layout.src j.1))

/-- Every charged index in the subdivided tensor network belongs to the geometric catalog. -/
theorem hop_index {e : p.layout.Edge} (he : r.active e)
    (j : Fin ((r.routes h).interior e + 1)) : j.val < hopCount L h := by
  simpa only [routes,he,ite_true,hopCount] using j.isLt

/-- The source slot of every charged hop is the translated initial endpoint in the catalog. -/
theorem physical_source {e : p.layout.Edge} (he : r.active e)
    (j : Fin ((r.routes h).interior e + 1)) :
    r.physical h ((p.layout.subdivide (r.routes h)).src ⟨e,j⟩) =
      productProjection (d+1) (translatePoint (r.origin (p.layout.src e))
        (hopPosition (r.step e he, ⟨j.val,r.hop_index he j⟩) 0)) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · change r.site (p.layout.src e) = _
    rw [hopPosition_first _ _ rfl]
    rfl
  · simp only [Network.subdivide,Fin.cases_succ,physical,Sum.elim_inr,he,reduceDIte,
      hopPosition,Fin.val_succ,Nat.cast_add,Nat.cast_one,add_zero]

/-- The target slot of every charged hop is the translated final endpoint in the catalog. -/
theorem physical_target {e : p.layout.Edge} (he : r.active e)
    (j : Fin ((r.routes h).interior e + 1)) :
    r.physical h ((p.layout.subdivide (r.routes h)).dst ⟨e,j⟩) =
      productProjection (d+1) (translatePoint (r.origin (p.layout.src e))
        (hopPosition (r.step e he, ⟨j.val,r.hop_index he j⟩) 1)) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Network.subdivide,Fin.lastCases_last,physical,Sum.elim_inl]
    rw [hopPosition_last _ _ (by simp [routes,he,hopCount])]
    exact (r.site_of_move he).symm
  · simp only [Network.subdivide,Fin.lastCases_castSucc,physical,Sum.elim_inr,he,reduceDIte,
      hopPosition,Fin.val_castSucc]

/-- Every physically placed charged hop has length at most the chosen subdivision scale. -/
theorem physical_hop_le {e : p.layout.Edge} (he : r.active e) (hh : 0 < h)
    (j : Fin ((r.routes h).interior e + 1)) :
    dist (r.physical h ((p.layout.subdivide (r.routes h)).src ⟨e,j⟩))
      (r.physical h ((p.layout.subdivide (r.routes h)).dst ⟨e,j⟩)) ≤ hopLength h (r.step e he) := by
  rw [r.physical_source he,r.physical_target he]
  exact (productProjection_dist_le _ _ _).trans_eq (((translatePoint_isometry _).dist_eq _ _).trans
    (dist_hopPosition hh _))

/-- The true network length of the subdivided pack is bounded by the initial total charged
width times the site-move budget. -/
theorem chargedLength_subdivided (hh : 0 < h) :
    chargedLength (p.layout.subdivide (r.routes h)) (r.physical h) (fun j => r.active j.1) ≤
      L * ∑ e, if r.active e then (p.layout.width e : ℝ) else 0 := by
  classical
  unfold chargedLength
  erw [Fintype.sum_sigma]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  by_cases he : r.active e
  · simp only [he,ite_true]
    calc
      _ ≤ ∑ _j : Fin ((r.routes h).interior e + 1), (p.layout.width e : ℝ) * hopLength h (r.step e he) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (r.physical_hop_le he hh j) (Nat.cast_nonneg _)
      _ = (p.layout.width e:ℝ)*moveLength (r.step e he).val := by
        have hn : (hopCount L h : ℝ) ≠ 0 := by simp [hopCount]; positivity
        have hc : (r.routes h).interior e + 1 = hopCount L h := by simp [routes,he,hopCount]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hc,hopLength]
        field_simp
      _ ≤ _ := by
        rw [mul_comm L]
        exact mul_le_mul_of_nonneg_left (mem_allowedMoves.mp (r.step e he).2).2 (Nat.cast_nonneg _)
  · simp [he]

end SiteRoutes
end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzHopCatalog
section
/-!
# Oriented segment templates and the transition back to site packs

The subdivision geodesics have strictly positive, level-independent lengths.
Their finitely many endpoint pairs admit the normalized midpoint presentation
used by the frame motions. When an epoch rounds its short segments back to
sites, the resulting pack carries an allowed route for every nonlocal charged
wire, ready for the next epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane BorderVNP.Epoch BorderVNP.Shortening
open scoped Classical

variable {I : Type*} [Fintype I] {L h : ℝ}

/-- The geometric midpoint and oriented unit tangent template of one catalog segment. -/
structure FramedHop (t : Hop I L h) where
  /-- Center in the lifted host. -/
  center : HyperbolicHost I
  /-- Unit product direction, including possible zero component speeds. -/
  direction : PiLp 2 (fun _ : I => ℂ)
  /-- Unit speed on the full product. -/
  unit : ‖direction‖ = 1
  /-- The catalog's first endpoint. -/
  first : shiftTo center (productLine direction (-(hopLength h t.1/2))) = hopPosition t 0
  /-- The catalog's second endpoint. -/
  last : shiftTo center (productLine direction (hopLength h t.1/2)) = hopPosition t 1

/-- Fix an oriented midpoint line for each of the finitely many strictly positive catalog hops. -/
noncomputable def framedHop (hh : 0 < h) (t : Hop I L h) : FramedHop t := by
  apply Classical.choice
  have hp : 0 < dist (hopPosition t 0) (hopPosition t 1) :=
    (dist_hopPosition hh t).symm ▸ (hopLength_bounds hh t.1).1
  obtain ⟨c,v,hv,ha,hb⟩ := exists_product_midpoint_line _ _ (dist_pos.mp hp)
  rw [dist_hopPosition hh t] at ha hb
  exact ⟨⟨c,v,hv,ha,hb⟩⟩

/-- The oriented template gives a fixed integral carry for the tile of its center. -/
noncomputable def centerCarry (hh : 0 < h) (t : Hop I L h) : I → gamma 1 :=
  fun i => (Frame.toBaseTile ((framedHop hh t).center i))⁻¹

/-- The tile in which an oriented midpoint is binned is a table offset of its start tile. -/
theorem centerAddress (hh : 0 < h) (t : Hop I L h) (d : ℕ) (a : I → gamma 1) :
    productAddress d (productProjection (d+1) (translatePoint a (framedHop hh t).center)) =
      reduceMove d a * reduceMove d (centerCarry hh t) := productAddress_translate _ _ _

/-- Along the true fixed geodesic, all points of a catalog hop stay within the overall
site displacement budget. -/
theorem hop_in_ball (hh : 0 < h) (t : Hop I L h) {f : ℝ} (hf : f ∈ Icc 0 1) :
    hopPosition t f ∈ Metric.closedBall (productOrigin I) L := by
  have hn : (hopCount L h : ℝ) ≠ 0 := by simp [hopCount]; positivity
  have hle : (t.2.val : ℝ)+1 ≤ hopCount L h := by exact_mod_cast t.2.isLt
  have hp := (hopLength_bounds hh t.1).1
  rw [Metric.mem_closedBall,hopPosition,← (moveLine t.1).start,(moveLine t.1).isometry.dist_eq,Real.dist_eq,sub_zero]
  rw [abs_of_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hf.1) hp.le)]
  calc
    _ ≤ (hopCount L h : ℝ)*hopLength h t.1 := mul_le_mul_of_nonneg_right (by linarith [hf.2]) hp.le
    _ = moveLength t.1.val := by dsimp [hopLength]; field_simp
    _ ≤ L := (mem_allowedMoves.mp t.1.2).2

/-- Beyond a fixed level the actual projected, translated wire has precisely its catalogued
length at each subdivision hop. -/
theorem eventually_hop_length (hh : 0 < h) : ∃ l, ∀ d ≥ l, ∀ (a : I → gamma 1) (t : Hop I L h),
    dist (productProjection d (translatePoint a (hopPosition t 0)))
      (productProjection d (translatePoint a (hopPosition t 1))) = hopLength h t.1 := by
  obtain ⟨l,hl⟩ := eventually_productProjection_isometry (I := I) L
  refine ⟨l,?_⟩
  intro d hd a t
  let o := translatePoint a (productOrigin I)
  have hin (f : ℝ) (hf : f ∈ Icc 0 1) : translatePoint a (hopPosition t f) ∈ Metric.closedBall o L :=
    ((translatePoint_isometry a).dist_eq _ _).le.trans (hop_in_ball hh t hf)
  exact ((hl d hd o).dist_eq ⟨_,hin 0 (by simp)⟩ ⟨_,hin 1 (by simp)⟩).trans
    (((translatePoint_isometry a).dist_eq _ _).trans (dist_hopPosition hh t))

/-- All short endpoint pairs round to a pack with genuine allowed site moves, uniformly over
the tensor tables, the nonlocal subset, and the depth of the cover. -/
theorem rounded_site_routes (h : ℝ) : ∃ L : ℝ, 0 < L ∧
    (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) → s ∈ allowedMoves I L) ∧
    ∀ {D d : ℕ} {P R : Type*} {bits : P → ℕ} (p : Pack D P bits R)
      (atPoint : p.layout.Site → SurfaceHost I (d+1)) (charged : p.layout.Edge → Bool),
    (∀ e, charged e → dist (atPoint (p.layout.src e)) (atPoint (p.layout.dst e)) ≤ h) →
    ∃ routes : SiteRoutes p I d L, (∀ v, reduceMove d (routes.origin v) = productAddress d (atPoint v)) ∧
      (∀ e, routes.active e ↔ charged e ∧
        productAddress d (atPoint (p.layout.src e)) ≠ productAddress d (atPoint (p.layout.dst e))) ∧
      ∀ v i, routes.site v i = roundedSite d (atPoint v i) := by
  obtain ⟨L,hL,hgen,hpair⟩ := exists_move_budget (I := I) h
  refine ⟨L,hL,hgen,?_⟩
  intro D d P R bits p pos charged hc
  let a (v : p.layout.Site) (i : I) : gamma 1 := (productAddress d (pos v) i).out
  have ha (v : p.layout.Site) : reduceMove d (a v) = productAddress d (pos v) :=
    funext (fun i => Quotient.out_eq _)
  let active (e : p.layout.Edge) := decide (charged e ∧
    productAddress d (pos (p.layout.src e)) ≠ productAddress d (pos (p.layout.dst e)))
  have hs (e : p.layout.Edge) (he : active e) : ∃ s ∈ allowedMoves I L,
      productAddress d (pos (p.layout.dst e)) = productAddress d (pos (p.layout.src e)) * reduceMove d s := by
    have he' := of_decide_eq_true he
    exact hpair d _ _ (hc e he'.1) he'.2
  let routes : SiteRoutes p I d L :=
    { origin := a, active := active, step := fun e he => ⟨(hs e he).choose,(hs e he).choose_spec.1⟩
      aligned := fun e he => by rw [ha,ha]; exact (hs e he).choose_spec.2 }
  refine ⟨routes,ha,fun e => by simp [routes,active],?_⟩
  intro v i
  exact congrArg (deckSite d) (congrFun (ha v) i)

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzSubdivisionRecords
section
/-!
# The exact record accounting of wire subdivision

At each old box its payload, port intervals and the original cable end records
are retained. An inserted equality site adds precisely one box and two ends of
the width of its cable. This formula applies to both public and expanded counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open BorderVNP.Crossing BorderVNP.Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

/-- Exact public and expanded counts at arbitrary tested sites after equality subdivision. -/
theorem subdivision_records_eq (N : Network D P bits) (routes : Network.WireRoutes N)
    (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : (N.subdivide routes).Site → Prop) :
    localRecords (N.subdivide routes) expanded (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun _ => 0)) test =
      localRecords N expanded prior payload (fun v => test (.inl v)) +
        ∑ e : N.Edge, ∑ j : Fin (routes.interior e), if test (.inr ⟨e,j⟩) then
          1+2*recordCost expanded (N.width e) else 0 := by
  let endCost (e : N.Edge) := recordCost expanded (N.width e)
  let eqCount (e : N.Edge) (j : Fin (routes.interior e)) :=
    if test (.inr ⟨e,j⟩) then 1 else 0
  let ends (e : N.Edge) (j : Fin (routes.interior e)) :=
    if test (.inr ⟨e,j⟩) then endCost e else 0
  have hs (e : N.Edge) : (∑ j : Fin (routes.interior e+1),
      if test ((N.subdivide routes).src ⟨e,j⟩) then endCost e else 0) =
      (if test (.inl (N.src e)) then endCost e else 0) + ∑ j, ends e j := by
    rw [Fin.sum_univ_succ]; rfl
  have hd (e : N.Edge) : (∑ j : Fin (routes.interior e+1),
      if test ((N.subdivide routes).dst ⟨e,j⟩) then endCost e else 0) =
      (∑ j, ends e j) + (if test (.inl (N.dst e)) then endCost e else 0) := by
    rw [Fin.sum_univ_castSucc]
    simp [Network.subdivide,ends]
  have hbox :
      testedWidth (fun v : (N.subdivide routes).Site =>
        boxCost expanded (Sum.elim prior (fun _ => 0) v) (Sum.elim payload (fun _ => 0) v)) test =
      testedWidth (fun v : N.Site => boxCost expanded (prior v) (payload v)) (fun v => test (.inl v)) +
        ∑ e, ∑ j, eqCount e j := by
    unfold testedWidth
    erw [Fintype.sum_sum_type]
    congr 1
    rw [Fintype.sum_sigma]
    simp [eqCount,boxCost,recordCost]
  have hsrc : testedWidth (fun f => recordCost expanded ((N.subdivide routes).width f))
      (fun f => test ((N.subdivide routes).src f)) =
      testedWidth (fun e => endCost e) (fun e => test (.inl (N.src e))) + ∑ e, ∑ j, ends e j := by
    unfold testedWidth
    erw [Fintype.sum_sigma]
    change (∑ e, ∑ j, if test ((N.subdivide routes).src ⟨e,j⟩) then endCost e else 0) = _
    simp_rw [hs]; rw [sum_add_distrib]
  have hdst : testedWidth (fun f => recordCost expanded ((N.subdivide routes).width f))
      (fun f => test ((N.subdivide routes).dst f)) =
      (∑ e, ∑ j, ends e j) + testedWidth (fun e => endCost e) (fun e => test (.inl (N.dst e))) := by
    unfold testedWidth
    erw [Fintype.sum_sigma]
    change (∑ e, ∑ j, if test ((N.subdivide routes).dst ⟨e,j⟩) then endCost e else 0) = _
    simp_rw [hd]; rw [sum_add_distrib]
  have hlocal (e : N.Edge) (j : Fin (routes.interior e)) :
      (if test (.inr ⟨e,j⟩) then 1+2*recordCost expanded (N.width e) else 0) =
      eqCount e j + (ends e j + ends e j) := by
    by_cases h : test (.inr ⟨e,j⟩) <;> simp [eqCount,ends,endCost,h,two_mul]
  unfold localRecords
  rw [hbox,hsrc,hdst]
  simp_rw [hlocal,sum_add_distrib]
  change _ = _ + _
  dsimp only [endCost,Network.subdivide]
  omega

/-- The distinguished center is itself the selected representative of its base-tile address. -/
theorem baseTile_origin : Frame.toBaseTile UpperHalfPlane.I = 1 := by
  let o := UpperHalfPlane.I
  have hd : o ∈ dirichlet 1 := fun u => (dist_self o).le.trans dist_nonneg
  have hm : o ∈ planeTile 0 := by
    refine ⟨hd,?_⟩
    intro u hu
    have hh := hu u
    rw [dist_self] at hh
    have h := dist_eq_zero.mp (le_antisymm hh dist_nonneg)
    rw [h]
  have h1 : gammaSL 1 1 • o ∈ planeTile 0 := by simpa using hm
  exact (existsUnique_mem_planeTile 0 o).unique (Frame.toBaseTile_mem _) h1

variable {I : Type*} [Fintype I] {d : ℕ} {L h : ℝ} {R : Type*} {p : Pack D P bits R}

namespace SiteRoutes

omit [Fintype P] in
/-- Site representatives reconstruct the original deck address, including at the base site. -/
theorem address_site (r : SiteRoutes p I d L) (v : p.layout.Site) :
    productAddress d (r.site v) = reduceMove d (r.origin v) := by
  rw [site,productAddress_translate]
  have h1 : productAddress d (productProjection (d+1) (productOrigin I)) = 1 := by
    funext i
    change (↑(Frame.toBaseTile UpperHalfPlane.I)⁻¹ : Deck (d+1)) = 1
    simp [baseTile_origin]
  rw [h1,mul_one]

omit [Fintype P] in
/-- Each inserted equality site is the end of its preceding charged hop. -/
theorem physical_equality (r : SiteRoutes p I d L) {e : p.layout.Edge} (he : r.active e)
    (j : Fin ((r.routes h).interior e)) :
    r.physical h (.inr ⟨e,j⟩) =
      productProjection (d+1) (translatePoint (r.origin (p.layout.src e))
        (hopPosition (r.step e he,⟨j.val,r.hop_index he j.castSucc⟩) 1)) := by
  simp only [physical,Sum.elim_inr,he,reduceDIte,hopPosition]

end SiteRoutes
end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzSiteLoad
section
/-!
# Per-tile descriptor and expanded bounds for the actual subdivided pack

Grouping old cable ends by source address and move is enough to bound all new
equality boxes and their two ends. The incoming data of any old box, including
previously retained history, remains at its actual site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Crossing BorderVNP.Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {I : Type*} [Fintype I]
  {d : ℕ} {L h : ℝ} {R : Type*} {p : Pack D P bits R}

/-- Source address of each old cable in the product deck group. -/
def sourceAddress (r : SiteRoutes p I d L) (e : p.layout.Edge) : I → Deck (d+1) :=
  reduceMove d (r.origin (p.layout.src e))

/-- Noncharged wires use the empty code, which produces no intermediate equality site. -/
noncomputable def moveCode (r : SiteRoutes p I d L) (e : p.layout.Edge) : Option (allowedMoves I L) :=
  if he : r.active e then some (r.step e he) else none

/-- Endpoint carry of a catalog hop. A dummy code can be charged at its own source. -/
noncomputable def endCarry (d : ℕ) (t : Option (allowedMoves I L) × Fin (hopCount L h)) : I → Deck (d+1) :=
  t.1.elim 1 (fun s => reduceMove d (hopCarry (s,t.2) 1))

omit [Fintype P] in
/-- Each real equality box and its two ends are charged at a true endpoint of the preceding
hop. The terminal hop in the upper bound may contribute an additional record. -/
private theorem equality_load (r : SiteRoutes p I d L) (expanded : Bool) (b : I → Deck (d+1))
    (e : p.layout.Edge) :
    (∑ j : Fin ((r.routes h).interior e), if productAddress d (r.physical h (.inr ⟨e,j⟩)) = b then
      1+2*recordCost expanded (p.layout.width e) else 0) ≤
    3 * ∑ j : Fin (hopCount L h), if r.sourceAddress e * endCarry d (r.moveCode e,j) = b then
      recordCost expanded (p.layout.width e) else 0 := by
  by_cases he : r.active e
  · let n := (r.routes h).interior e
    have hn : n+1 = hopCount L h := by simp [n,routes,he,hopCount]
    let F (i : Fin (hopCount L h)) :=
      if r.sourceAddress e * endCarry d (r.moveCode e,i) = b then recordCost expanded (p.layout.width e) else 0
    have hf (j : Fin n) : productAddress d (r.physical h (.inr ⟨e,j⟩)) =
        r.sourceAddress e * endCarry d (r.moveCode e,(finCongr hn) j.castSucc) := by
      rw [r.physical_equality he,hopAddress]
      simp [moveCode,he,endCarry,sourceAddress]
      rfl
    calc
      _ ≤ ∑ j : Fin n, 3*F (finCongr hn j.castSucc) := by
        apply sum_le_sum
        intro j _
        rw [hf j]
        dsimp only [F]
        split_ifs
        · unfold recordCost; omega
        · simp
      _ ≤ ∑ i : Fin (n+1), 3*F (finCongr hn i) := by rw [Fin.sum_univ_castSucc]; omega
      _ = ∑ i : Fin (hopCount L h), 3*F i := Equiv.sum_comp (finCongr hn) (fun i => 3*F i)
      _ = _ := (mul_sum _ _ _).symm
  · have : IsEmpty (Fin ((r.routes h).interior e)) := Fin.isEmpty_iff.mpr (by simp [routes,he])
    rw [Finset.sum_of_isEmpty]
    exact Nat.zero_le _

/-- The actual `localRecords` for both modes of §6, retaining all old payloads and
histories, satisfies a bound independent of level and pack size. -/
theorem localRecords_subdivided_le (r : SiteRoutes p I d L) (expanded : Bool)
    (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (old : ∀ a : I → Deck (d+1), localRecords p.layout expanded prior payload
      (fun v => reduceMove d (r.origin v) = a) ≤ M) (b : I → Deck (d+1)) :
    localRecords (p.layout.subdivide (r.routes h)) expanded (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun _ => 0)) (fun v => productAddress d (r.physical h v) = b) ≤
      (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L h)))*M := by
  classical
  let w (e : p.layout.Edge) := recordCost expanded (p.layout.width e)
  let rows := sourceRows r.sourceAddress r.moveCode (fun e => (w e : ℝ))
  have hpos := sourceRows_nonneg r.sourceAddress r.moveCode (fun e => Nat.cast_nonneg (w e))
  have hrow (a : I → Deck (d+1)) : sourceMass rows a ≤ (M:ℝ) := by
    rw [show rows = _ by rfl,sourceMass_rows]
    have he : testedWidth w (fun e => r.sourceAddress e = a) ≤ M := by
      apply le_trans _ (old a)
      unfold localRecords
      change testedWidth w (fun e => r.sourceAddress e = a) ≤
        _ + testedWidth w (fun e => r.sourceAddress e = a) + _ + _
      omega
    unfold testedWidth at he
    have he' : (∑ e, if r.sourceAddress e = a then w e else 0) ≤ M := by
      convert! he using 2 with e
      split_ifs <;> rfl
    exact_mod_cast he'
  have hz := slotMass_le_max rows (endCarry (h := h) d) hpos hrow b
  change slotMass (sourceRows r.sourceAddress r.moveCode (fun e => (w e:ℝ))) _ b ≤ _ at hz
  rw [slotMass_rows] at hz
  have hZ : (∑ e, ∑ j : Fin (hopCount L h), if r.sourceAddress e * endCarry d (r.moveCode e,j) = b then
      w e else 0) ≤ Fintype.card (Option (allowedMoves I L) × Fin (hopCount L h))*M := by
    exact_mod_cast hz
  rw [subdivision_records_eq]
  have horig : (fun v => productAddress d (r.physical h (.inl v)) = b) =
      fun v => reduceMove d (r.origin v) = b := by
    funext v
    change (productAddress d (r.site v) = b) = _
    rw [r.address_site]
  rw [horig]
  have hadd := sum_le_sum (s := (univ : Finset p.layout.Edge)) (fun e _ => r.equality_load (h := h) expanded b e)
  rw [← mul_sum] at hadd
  rw [add_mul,one_mul,mul_assoc]
  have final := Nat.add_le_add (old b) (hadd.trans (Nat.mul_le_mul_left 3 hZ))
  convert! final using 2
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> rfl

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridWalks
section
/-! # Realizing host-graph walks as physical cable routes

The ordered vertices of each walk become equality boxes. Its first and last
boxes share the endpoint cell, so those two extra hops never add cross-cell load.
The same visit count controls the private equality records retained in a cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.WalkLayout

open BorderVNP.Crossing BorderVNP.Shortening Finset SimpleGraph
open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {G : Type} (graph : SimpleGraph G) (place : N.Site → G)
variable (walk : ∀ e : N.Edge, graph.Walk (place (N.src e)) (place (N.dst e)))
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- One inserted equality box for every ordered vertex in the physical route. -/
abbrev routes : N.WireRoutes where
  interior e := (walk e).length + 1
  place e i := position ((walk e).getVert i.val)

/-- Old sites retain their placement. Equality sites are placed at the visited tiles. -/
abbrev cells : (N.subdivide (routes N graph place walk position)).Site → G :=
  Sum.elim place (fun p => (walk p.1).getVert p.2.val)

/-- Each vertex is counted with its multiplicity in the ordered walk. -/
theorem sum_vertex_hits {s t : G} (w : graph.Walk s t) (g : G) :
    (∑ i : Fin (w.length+1), if w.getVert i.val = g then 1 else 0) = w.support.count g := by
  induction w with
  | @nil u =>
    change (∑ _ : Fin 1, if u = g then 1 else 0) = [u].count g
    rw [Fin.sum_univ_one]
    by_cases hu : u = g <;> simp [hu]
  | @cons x y z h w ih =>
    rw [Walk.length_cons, Fin.sum_univ_succ]
    change (if x = g then 1 else 0) + (∑ i : Fin (w.length+1), if w.getVert i.val = g then 1 else 0) =
      (x :: w.support).count g
    rw [ih,List.count_cons,add_comm]
    simp

/-- At a fixed cell, the crossing load omits all same-cell wires. -/
private theorem crossing_eq {C : Type} (c : N.Site → C) (v : C) :
    N.crossingLoad c v =
      ∑ e, if c (N.src e) ≠ c (N.dst e) then
        if c (N.src e) = v then N.width e else 0 else 0 := by
  unfold Network.crossingLoad
  symm
  rw [← sum_filter]
  exact sum_subtype _ (fun _ => by simp) _

private abbrev hopSrc (e : N.Edge) (i : Fin ((walk e).length+2)) :=
  cells N graph place walk position ((N.subdivide (routes N graph place walk position)).src ⟨e,i⟩)

private abbrev hopDst (e : N.Edge) (i : Fin ((walk e).length+2)) :=
  cells N graph place walk position ((N.subdivide (routes N graph place walk position)).dst ⟨e,i⟩)

private theorem src_zero (e : N.Edge) : hopSrc N graph place walk position e 0 = place (N.src e) :=
  rfl

private theorem src_succ (e : N.Edge) (i : Fin ((walk e).length+1)) :
    hopSrc N graph place walk position e i.succ = (walk e).getVert i.val := by
  change cells N graph place walk position ((N.subdivide (routes N graph place walk position)).src ⟨e,i.succ⟩) =
    cells N graph place walk position (.inr ⟨e,i⟩)
  apply congrArg
  simp only [Network.subdivide, Fin.cases_succ]

private theorem dst_cast (e : N.Edge) (i : Fin ((walk e).length+1)) :
    hopDst N graph place walk position e i.castSucc = (walk e).getVert i.val := by
  change cells N graph place walk position ((N.subdivide (routes N graph place walk position)).dst ⟨e,i.castSucc⟩) =
    cells N graph place walk position (.inr ⟨e,i⟩)
  apply congrArg
  simp only [Network.subdivide, Fin.lastCases_castSucc]

private theorem dst_last (e : N.Edge) :
    hopDst N graph place walk position e (Fin.last ((walk e).length+1)) = place (N.dst e) := by
  change cells N graph place walk position ((N.subdivide (routes N graph place walk position)).dst ⟨e,(Fin.last ((walk e).length+1))⟩) =
    cells N graph place walk position (.inl (N.dst e))
  apply congrArg
  simp only [Network.subdivide, Fin.lastCases_last]

private theorem dst_zero (e : N.Edge) : hopDst N graph place walk position e 0 = place (N.src e) :=
  (dst_cast N graph place walk position e 0).trans (walk e).getVert_zero

/-- The outgoing cross-cell width is at most the width-weighted number of actual visits. -/
theorem crossingLoad_le (g : G) :
    (N.subdivide (routes N graph place walk position)).crossingLoad
      (cells N graph place walk position) g ≤ ∑ e, N.width e * (walk e).support.count g := by
  rw [crossing_eq]
  erw [Fintype.sum_sigma]
  apply sum_le_sum
  intro e _
  rw [← sum_vertex_hits graph, mul_sum]
  change (∑ i : Fin ((walk e).length+2), if hopSrc N graph place walk position e i ≠
    hopDst N graph place walk position e i then if hopSrc N graph place walk position e i = g then N.width e else 0
    else 0) ≤ _
  rw [Fin.sum_univ_succ, src_zero, dst_zero]
  simp only [ne_self_iff_false,ite_false,zero_add,src_succ]
  apply sum_le_sum
  intro i _
  by_cases hv : (walk e).getVert i.val = g <;> simp [hv]
  split <;> omega

/-- Every actual crossing hop is one edge of the host graph. -/
theorem adjacent (e : (N.subdivide (routes N graph place walk position)).CrossingEdge
    (cells N graph place walk position)) :
    graph.Adj (cells N graph place walk position ((N.subdivide (routes N graph place walk position)).src e.val))
      (cells N graph place walk position ((N.subdivide (routes N graph place walk position)).dst e.val)) := by
  rcases e with ⟨⟨e,i⟩,hc⟩
  change hopSrc N graph place walk position e i ≠ hopDst N graph place walk position e i at hc
  change graph.Adj (hopSrc N graph place walk position e i) (hopDst N graph place walk position e i)
  revert hc
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [src_zero,dst_zero]; simp
  · rw [src_succ]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Fin.succ_last, dst_last, Fin.val_last, Walk.getVert_length]
      simp
    · rw [Fin.succ_castSucc, dst_cast]
      intro _
      exact (walk e).adj_getVert_succ k.isLt

/-- Public and expanded private equality records use the same visit bound. Every visit
costs one inserted site and two endpoint records of the original cable width. -/
theorem fine_records [Fintype P] (expanded : Bool) (prior payload : N.Site → ℕ) (g : G) :
    localRecords (N.subdivide (routes N graph place walk position)) expanded
      (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0))
        (fun v => cells N graph place walk position v = g) =
    localRecords N expanded prior payload (fun v => place v = g) +
      ∑ e, (1+2*recordCost expanded (N.width e)) * (walk e).support.count g := by
  rw [BorderVNP.Cover.subdivision_records_eq]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [← sum_vertex_hits graph, mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : (walk e).getVert i.val = g <;> simp [cells,h]

end Packing.WalkLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridPlacement
section
/-! # Routing a degree-three bit network into a fixed public grid

The integral width bound depends on the endpoint multiplicity, the host diameter
and its site count. The same intermediate choices control the private equality
descriptions and the congestion of all public cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
variable {G J : Type} [Group G] [Fintype G] (place : N.Site → G)
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (step : J → G) (invStep : ∀ j, ∃ k, step k = (step j)⁻¹) (k h : ℕ)

/-- A public integer congestion bound shared by all allowed directed neighbor cables. -/
def cableWidth (G : Type) [Fintype G] (k h : ℕ) : ℕ :=
  8*k*(h+1) + Nat.clog 2 (Fintype.card G)

/-- The host and integer parameters determine the cap using only binary lengths. -/
theorem real_bound_le_cableWidth (G : Type) [Fintype G] [Nonempty G] (k h : ℕ) :
    8*(k:ℝ)*(h+1) + Real.log (Fintype.card G) ≤ cableWidth G k h := by
  simp only [cableWidth,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  apply add_le_add_right
  let m := Nat.clog 2 (Fintype.card G)
  have hh : (Fintype.card G : ℝ) ≤ (2:ℝ)^m := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card G)
  have ht : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ Real.log ((2:ℝ)^m) := Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) hh
    _ = m * Real.log 2 := Real.log_pow ..
    _ ≤ m := by simpa using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)

/-- The actual ordered walks, with one common public upper bound on all visit totals. -/
structure Routed where
  /-- Sequence of adjacent host sites for every fine wire. -/
  walk : ∀ e : N.Edge, (CayleyPaths.graph step invStep).Walk (place (N.src e)) (place (N.dst e))
  /-- All inserted boxes at a tile, counting each visit separately. -/
  visits : ∀ g, (∑ e, (walk e).support.count g) ≤ cableWidth G k h

/-- Bounded endpoint multiplicity and the host word diameter suffice to choose all the
private routes simultaneously. The choice requires no table contents or scalar values. -/
theorem exists_routed
    (hs : ∀ g, (univ.filter fun e => place (N.src e) = g).card ≤ k)
    (hd : ∀ g, (univ.filter fun e => place (N.dst e) = g).card ≤ k)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    Nonempty (Routed N place step invStep k h) := by
  obtain ⟨walk,hw⟩ := CayleyPaths.exists_walks step invStep (fun e => place (N.src e))
    (fun e => place (N.dst e)) k h hs hd short
  refine ⟨walk,fun g => ?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum]
  exact (hw g).trans (real_bound_le_cableWidth G k h)

variable {N place step invStep k h} (r : Routed N place step invStep k h)

/-- The physical subdivision used for the exact equality factors in this placement. -/
abbrev wireRoutes := WalkLayout.routes N _ place r.walk position

/-- The private site-to-cell map on all original and inserted equality boxes. -/
abbrev cell := WalkLayout.cells N _ place r.walk position

/-- For a bit network the sum of all crossing widths leaving each cell is bounded by
its total visit count. -/
theorem outgoing_le (unit : ∀ e, N.width e ≤ 1) (g : G) :
    (N.subdivide (wireRoutes position r)).crossingLoad (cell position r) g ≤ cableWidth G k h := by
  apply (WalkLayout.crossingLoad_le N _ place r.walk position g).trans
  apply le_trans _ (r.visits g)
  exact sum_le_sum fun e _ => (Nat.mul_le_mul_right _ (unit e)).trans_eq (one_mul _)

/-- Bounds on private box descriptions can charge each retained original item and at
most five extra records/bit occurrences per route visit (one site and its two one-bit ends). -/
theorem private_records_le [Fintype P] (unit : ∀ e, N.width e ≤ 1)
    (expanded : Bool) (prior payload : N.Site → ℕ) (g : G) :
    localRecords (N.subdivide (wireRoutes position r)) expanded
      (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) (fun v => cell position r v = g) ≤
    localRecords N expanded prior payload (fun v => place v = g) + 5 * cableWidth G k h := by
  rw [WalkLayout.fine_records]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ e, 5 * (r.walk e).support.count g := by
      apply sum_le_sum
      intro e _
      apply Nat.mul_le_mul_right
      have hu := unit e
      cases expanded with
      | false => simp [recordCost]
      | true => simp [recordCost]; omega
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (r.visits g)

variable [Fintype J]
include r

/-- The fine routed network is realized on exactly the public equal-width grid. All
private choices occur inside its site tables. -/
theorem exists_tables {R : Type*} [CommSemiring R] (unit : ∀ e, N.width e ≤ 1) (table : N.Tables R) :
    ∃ t : (N.cayleyGrid place position step (cableWidth G k h)).Tables R,
      ∀ x, (N.cayleyGrid place position step (cableWidth G k h)).value t x = N.value table x := by
  have near (e : (N.subdivide (wireRoutes position r)).CrossingEdge (cell position r)) :=
    (WalkLayout.adjacent N (CayleyPaths.graph step invStep) place r.walk position e).2
  exact N.exists_grid_of_routes position step (cableWidth G k h) table (wireRoutes position r)
    (cell position r) near (outgoing_le position r unit)

/-- The bottom pack on the fixed grid computes the original `b` independent batches
on the same numbered external slots. Only the internal cable widths grow by `b`. -/
theorem exists_bottom_bundle {R : Type*} [CommSemiring R] (unit : ∀ e, N.width e ≤ 1)
    (table : N.Tables R) (b : ℕ) :
    ∃ t : (N.cayleyGrid place position step (cableWidth G k h)).Tables R,
      let M := N.cayleyGrid place position step (cableWidth G k h)
      (Pack.mk (M.repeatGrid b) (M.repeatTables b t)).tensor =
        (parallelPacks (fun _ : Fin b => (⟨N,table⟩ : ValuedPack R D bits))).tensor := by
  obtain ⟨t,ht⟩ := exists_tables position r unit table
  refine ⟨t,?_⟩
  funext x
  exact ((N.cayleyGrid place position step (cableWidth G k h)).value_repeatGrid b t x).trans
    ((prod_congr rfl fun i _ => ht (fun p => x (i,p))).trans
      (Network.parallel_value (fun _ : Fin b => N) (fun _ => table) x).symm)

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridInitial
section
/-! # Ordered initial placement of the actual bit network

Each input leaf keeps its input ordinal. Other vertices cycle through the cells.
A tile thus sees only the incidences of its two bounded blocks, and the resulting
private routing realizes the public Cayley grid without changing its port numbering.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Packing BorderVNP.Packing.GridPlacement Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)

/-- The physical fine sites other than the attached external leaves. -/
abbrev OtherSite := {v : N.Site // v ∉ Set.range N.attach}

/-- Number the distinct input leaves in the prescribed order and then the other sites. -/
noncomputable def siteOrder {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach) :
    N.Site ≃ Fin n ⊕ Fin (Fintype.card N.OtherSite) :=
  (Equiv.Set.sumCompl (Set.range N.attach)).symm.trans
    (((Equiv.ofInjective N.attach inject).symm.trans input).sumCongr (Fintype.equivFin _))

/-- The leaf numbering on each external port is exactly its specified public ordinal. -/
theorem siteOrder_attach {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach) (p : P) :
    N.siteOrder input inject (N.attach p) = Sum.inl (input p) := by
  simp [siteOrder,Equiv.Set.sumCompl_symm_apply_of_mem]

variable {G : Type} [Group G] [Fintype G]

/-- Public block placement for the fine sites after choosing the external and tile orders. -/
noncomputable def initialPlace {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach)
    (order : Fin (Fintype.card G) ≃ G) (v : N.Site) : G :=
  order ((initialAddress (Fintype.card_pos (α := G)) n (Fintype.card N.OtherSite)
    (N.siteOrder input inject v)).1)

/-- The public leaf slots are consecutive blocks in the given input order. -/
theorem initialPlace_attach {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach)
    (order : Fin (Fintype.card G) ≃ G) (p : P) :
    N.initialPlace input inject order (N.attach p) =
      order ((leafSlot (Fintype.card_pos (α := G)) n (input p)).1) := by
  rw [initialPlace,siteOrder_attach]; rfl

/-- Each endpoint multiplicity is at most three times the two block capacities at a tile. -/
noncomputable def initialLoad {n : ℕ} (_ : P ≃ Fin n) (G : Type) [Fintype G] :=
  3 * (blockWidth n (Fintype.card G) + blockWidth (Fintype.card N.OtherSite) (Fintype.card G))

/-- A bit network with distinct external leaves and internal degree at most three has
the required physical routing after the external leaf slots have been fixed. -/
theorem routed_initial {J : Type} (step : J → G) (invStep : ∀ j, ∃ k, step k = (step j)⁻¹)
    {n h : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach)
    (order : Fin (Fintype.card G) ≃ G)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    Nonempty (Routed N (N.initialPlace input inject order) step invStep (N.initialLoad input G) h) := by
  obtain ⟨p,hp⟩ := CayleyPaths.simple_paths step invStep h short
  let idx := N.siteOrder input inject
  have hd (v) : (univ.filter fun e => idx (N.src e) = v).card +
      (univ.filter fun e => idx (N.dst e) = v).card ≤ 3 := by
    simpa only [← Equiv.eq_symm_apply] using degree (idx.symm v)
  have hs (u : G) : (CayleyPaths.sites step invStep p u).card ≤ h+1 := by
    rw [CayleyPaths.sites,List.toFinset_card_of_nodup (p u).nodup_support,(p u).val.length_support]
    exact Nat.succ_le_succ (hp u)
  obtain ⟨mid,hm⟩ := exists_initial_routing order (CayleyPaths.sites step invStep p)
    (fun e => idx (N.src e)) (fun e => idx (N.dst e)) hd hs
  let cell := N.initialPlace input inject order
  let left := cell ∘ N.src
  let right := cell ∘ N.dst
  refine ⟨fun e => CayleyPaths.route step invStep p (left e) (right e) (mid e), fun g => ?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum]
  apply le_trans (Finset.sum_le_sum fun e _ => Nat.cast_le.mpr (CayleyPaths.count_route
    step invStep p left right e (mid e) g))
  apply (hm g).trans
  apply le_trans _ (real_bound_le_cableWidth G (N.initialLoad input G) h)
  simp only [initialLoad,Nat.cast_add,Nat.cast_one]
  rfl

end Crossing.Network

namespace ParseBatch.Layout

open Finset
open scoped Classical
variable {X W T : Type} [Fintype X] [Fintype W] [Fintype T] (L : Layout X W T)

/-- Distinct public input pins of the fanout network occupy distinct leaf sites. -/
theorem distinct_input_leaves : Function.Injective L.network.attach :=
  fun _ _ h => Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h))

/-- The sum of source and destination counts includes both ends of loops and is bounded
by the degree bound that also charges external pins. -/
theorem internal_degree (v : L.Site) :
    (univ.filter fun e => L.network.src e = v).card + (univ.filter fun e => L.network.dst e = v).card ≤
      (univ.filter fun e => L.incident e = v).card := by
  simp only [card_eq_sum_ones,sum_filter]
  change _ ≤ ∑ e : X ⊕ (L.Edge × Bool), if L.incident e = v then 1 else 0
  conv_rhs => rw [Fintype.sum_sum_type, Fintype.sum_prod_type_right (fun e : L.Edge × Bool => if L.incident (.inr e) = v then 1 else 0), Fintype.sum_bool]
  simp only [incident,Bool.false_eq_true,ite_false,ite_true]
  omega

end ParseBatch.Layout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalInitialGridRouted
section
/-! # The tagged grid chosen by the ordered route placement

The hidden variables belong to the routed fine network, including its inserted
equality boxes. Public vertex identifiers and channels are the Cayley placement
of Proposition 7.2, with its certified congestion width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Diagonal.CellEntries Shortening
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {G J : Type} [Group G] [Fintype G] [Fintype J]
    {place : N.Site → G} {step : J → G} {invStep : ∀ j, ∃ k, step k = (step j)⁻¹} {k h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (r : Routed N place step invStep k h) (unit : ∀ e, N.width e ≤ 1)

/-- A fine hidden assignment in each *actual routed* private box. -/
abbrev PrivateAssignments :=
  ∀ i, (N.subdivide (wireRoutes position r)).InsideAssignment (cell position r) i

/-- Channel numbering and the congestion certificate used by the placed grid. -/
noncomputable def routedPacking :
    ((N.subdivide (wireRoutes position r)).cellNetwork (cell position r) position).ChannelPacking
      (fun q : G × J => q.1) (fun q => q.1 * step q.2) (cableWidth G k h) :=
  (N.subdivide (wireRoutes position r)).cayleyPacking (cell position r) position step _
    (fun e => (WalkLayout.adjacent N (CayleyPaths.graph step invStep) place r.walk position e).2)
    (outgoing_le position r unit)

variable {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (sites : PowerSites Team Param Gadget b N tags)

/-- Each fixed private assignment gives one tagged grid table. -/
noncomputable def privateGridTags (tags : N.Tables (Entry Param Gadget)) (z : PrivateAssignments position r) :
    (N.cayleyGrid place position step (cableWidth G k h)).Tables (Entry Param Gadget) :=
  conditionedGridTags (cell position r) position (routedPacking position r unit)
    (N.subdivideTables (wireRoutes position r) tags) z

/-- The placement supplies the true coarse owners and fine selected bits. -/
noncomputable def privateGridWords (z : PrivateAssignments position r) :
    PowerWords Team Param Gadget b (N.cayleyGrid place position step (cableWidth G k h))
      (privateGridTags position r unit tags z) :=
  ((sites.subdivision (wireRoutes position r)).toWords).gridWords (cell position r) position z
    (routedPacking position r unit)

/-- The public owner of each original occurrence is precisely its selected placement cell. -/
theorem privateGridWords_site (z : PrivateAssignments position r) (w : PowerSlot Team Param b) :
    (privateGridWords position r unit sites z).site w = place (sites.site w) := rfl

variable [CommSemiring E] (values : Gadget → E)

omit [Fintype Param] in
private theorem interpret_subdivide (routes : N.WireRoutes) (v : (N.subdivide routes).Site) (a x) :
    interpret values (N.subdivideTables routes tags v a x) =
      N.subdivideTables routes (fun i z y => interpret values (tags i z y)) v a x := by
  rcases v with old | new
  · rfl
  · simp only [Network.subdivideTables]
    split <;> simp

omit [Fintype Param] in
/-- Summing the conditioned private tables on the real public grid recovers
the fine contraction, including every equality introduced along the private routes. -/
theorem sum_privateGrid_value (x : Ports bits) :
    (∑ z : PrivateAssignments position r, (N.cayleyGrid place position step (cableWidth G k h)).value
      (fun v a y => interpret values (privateGridTags position r unit tags z v a y)) x) =
      N.value (fun v a y => interpret values (tags v a y)) x := by
  have hs := sum_conditioned_grid_value (cell position r) position (routedPacking position r unit)
    (N.subdivideTables (wireRoutes position r) tags) values x
  simp_rw [interpret_subdivide] at hs
  exact hs.trans (N.value_subdivide (wireRoutes position r) _ x)

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalInitialGridBundle
section
/-! # The initial repeated public grid of the shortening history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Diagonal.CellEntries Shortening
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {G J : Type} [Group G] [Fintype G] [Fintype J]
    {place : N.Site → G} {step : J → G} {invStep : ∀ j, ∃ k, step k = (step j)⁻¹} {k h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (r : Routed N place step invStep k h) (unit : ∀ e, N.width e ≤ 1)
    {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (sites : PowerSites Team Param Gadget b N tags)
    {copies : ℕ} (z : Fin copies → PrivateAssignments position r)

/-- A separate hidden fine assignment in each slice of the repeated public grid.
Each copy retains all its original unary occurrences. -/
noncomputable def privateBundleWords :
    PowerWords (Fin copies × Team) Param Gadget b
      ((N.cayleyGrid place position step (cableWidth G k h)).repeatGrid copies)
      (repeatedTags (fun i => privateGridTags position r unit tags (z i))) :=
  PowerWords.repeated _ fun i => privateGridWords position r unit sites (z i)

/-- The public cell of a fine unary occurrence is the same on every grid slice. -/
theorem privateBundleWords_site (w : PowerSlot (Fin copies × Team) Param b) :
    (privateBundleWords position r unit sites z).site w = place (sites.site (w.1.2,w.2)) := rfl

omit [Fintype Param] in
/-- The complete bottom bundle sums one hidden assignment per copy, on top
of its public repeated-width cable words, to recover the exact product of
the fine batch tensors on all copy-indexed external ports. -/
theorem sum_privateBundle_value [CommSemiring E] (values : Gadget → E)
    (x : Ports (fun p : Fin copies × P => bits p.2)) :
    (∑ z : Fin copies → PrivateAssignments position r,
      ((N.cayleyGrid place position step (cableWidth G k h)).repeatGrid copies).value
        (fun v a y => interpret values (repeatedTags (fun i => privateGridTags position r unit tags (z i)) v a y)) x) =
      ∏ i, N.value (fun v a y => interpret values (tags v a y)) (fun p => x (i,p)) := by
  simp_rw [value_repeatedTags]
  symm
  calc
    _ = ∏ i, ∑ z : PrivateAssignments position r,
        (N.cayleyGrid place position step (cableWidth G k h)).value
          (fun v a y => interpret values (privateGridTags position r unit tags z v a y)) (fun p => x (i,p)) :=
      Finset.prod_congr rfl fun _ _ => (sum_privateGrid_value position r unit values _).symm
    _ = _ := Fintype.prod_sum _

include r unit sites in
/-- The seed of the packing history with its finite hidden term type. Its
local tags serve in every coefficient ring and for every external input. -/
theorem exists_privateBundle_terms (copies : ℕ) :
    let M := (N.cayleyGrid place position step (cableWidth G k h)).repeatGrid copies
    ∃ (Hidden : Type) (_ : Fintype Hidden) (term : Hidden → M.Tables (Entry Param Gadget)),
      (∀ z, Nonempty (PowerWords (Fin copies × Team) Param Gadget b M (term z))) ∧
      ∀ (E : Type*) [CommSemiring E] (values : Gadget → E) (x : Ports (fun p : Fin copies × P => bits p.2)),
        (∑ z, M.value (fun v a y => interpret values (term z v a y)) x) =
          ∏ i, N.value (fun v a y => interpret values (tags v a y)) (fun p => x (i,p)) := by
  refine ⟨Fin copies → PrivateAssignments position r, inferInstance,
    fun z => repeatedTags (fun i => privateGridTags position r unit tags (z i)), ?_, ?_⟩
  · exact fun z => ⟨privateBundleWords position r unit sites z⟩
  · intro E _ values x
    have hh := sum_privateBundle_value (tags := tags) position r unit values x
    exact (Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl).trans hh

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzSiteIncidence
section
/-!
# Incidence concentration for the actual geodesic catalog

The old site count charges each original active wire at both ends. The
subdivided segment count charges each oriented hop once, in the tile of its
midpoint. The normalized ℓ² concentration of these actual counts grows by at
most the size of the fixed subdivision catalog.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Crossing BorderVNP.Shortening Finset
open scoped Classical

variable {I : Type*} [Fintype I] {d D : ℕ} {L h : ℝ} {P R : Type*} {bits : P → ℕ}
  {p : Pack D P bits R} (r : SiteRoutes p I d L)

/-- The active wire indices, preserving distinct cables between the same two sites. -/
abbrev Active := {e : p.layout.Edge // r.active e}

/-- Width of the physical active wires incident at each site, counting both ends. -/
noncomputable def incidence (b : I → Deck (d+1)) : ℝ :=
  (∑ e : r.Active, if r.sourceAddress e.val = b then (p.layout.width e.val : ℝ) else 0) +
  ∑ e : r.Active, if reduceMove d (r.origin (p.layout.dst e.val)) = b then (p.layout.width e.val : ℝ) else 0

/-- The actual quotient tile of an oriented subsegment's midpoint. -/
noncomputable def segmentAddress (hh : 0 < h) (e : r.Active) (j : Fin (hopCount L h)) : I → Deck (d+1) :=
  productAddress d (productProjection (d+1) (translatePoint (r.origin (p.layout.src e.val))
    (framedHop hh (r.step e.val e.property,j)).center))

/-- Width of the subdivided segments binned by their actual geometric midpoint tiles. -/
noncomputable def midpointBits (hh : 0 < h) (b : I → Deck (d+1)) : ℝ :=
  ∑ e : r.Active, ∑ j : Fin (hopCount L h), if r.segmentAddress hh e j = b then (p.layout.width e.val : ℝ) else 0

/-- The initial `X` in the midpoint metric is bounded by the catalog size times the initial
`Xsite`. Both expressions use exactly the same level's tile-count normalization. -/
theorem initial_midpoint_concentration (hh : 0 < h) :
    Real.sqrt (Fintype.card (I → Deck (d+1))) * Real.sqrt (∑ b, (r.midpointBits hh b)^2) ≤
      Fintype.card (Hop I L h) * (Real.sqrt (Fintype.card (I → Deck (d+1))) *
        Real.sqrt (∑ b, (r.incidence b)^2)) := by
  classical
  let start (e : r.Active) := r.sourceAddress e.val
  let kind (e : r.Active) := r.step e.val e.property
  let w (e : r.Active) : ℝ := p.layout.width e.val
  let rows := sourceRows start kind w
  let offset (t : Hop I L h) := reduceMove d (centerCarry hh t)
  have hp : ∀ a s, 0 ≤ rows a s := sourceRows_nonneg start kind (fun e => Nat.cast_nonneg _)
  have hb (b : I → Deck (d+1)) : r.midpointBits hh b = slotMass rows offset b := by
    unfold midpointBits
    change _ = slotMass (sourceRows start kind w) offset b
    rw [slotMass_rows]
    apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro j _
    have haddr : r.segmentAddress hh e j = start e * offset (kind e,j) := centerAddress _ _ _ _
    rw [haddr]
  have hsrc (a : I → Deck (d+1)) : sourceMass rows a ≤ r.incidence a := by
    change sourceMass (sourceRows start kind w) a ≤ _
    rw [sourceMass_rows]
    unfold incidence
    apply le_add_of_nonneg_right
    exact sum_nonneg (fun e _ => by split_ifs <;> positivity)
  have henergy := slotMass_energy rows offset hp
  have he : (∑ a, sourceMass rows a^2) ≤ ∑ a, r.incidence a^2 :=
    sum_le_sum (fun a _ => pow_le_pow_left₀ (sum_nonneg (fun s _ => hp a s)) (hsrc a) 2)
  have hz := Real.sqrt_le_sqrt (henergy.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _)))
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] at hz
  simp_rw [hb]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzHopFrames
section
/-!
# The actual frames and modular table lookups of a subdivided cable

One real frame and one speed per factor recover both endpoints of each catalog
hop. Transporting these frames uses the same single quaternion motion throughout
a pack. The carries of a fixed catalog slot are computed by the checked modular
quaternion multiplication program at every level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix UpperHalfPlane BorderVNP.Epoch BorderVNP.Cover.Frame
open RationalHitting RationalHitting.StackLanguage

variable {I : Type*} [Fintype I] {L h : ℝ}

/-- The component speeds of a fixed oriented catalog segment. -/
noncomputable def templateSpeed (hh : 0 < h) (t : Hop I L h) (i : I) :=
  ‖(framedHop hh t).direction i‖

/-- The frame locating and orienting this segment in one factor. -/
noncomputable def templateFrame (hh : 0 < h) (t : Hop I L h) (i : I) : SL :=
  frameOfTangent ((framedHop hh t).center i) ((framedHop hh t).direction i)

/-- The fixed tuple of component speeds is normalized to product speed one. -/
theorem templateSpeed_unit (hh : 0 < h) (t : Hop I L h) : ∑ i, templateSpeed hh t i ^ 2 = 1 := by
  rw [show (∑ i, templateSpeed hh t i ^ 2) = ‖(framedHop hh t).direction‖^2 from
    (PiLp.norm_sq_eq_of_L2 _ _).symm,(framedHop hh t).unit,one_pow]

/-- The table's orientation and elapsed time reconstruct both actual segment endpoints. -/
theorem template_endpoints (hh : 0 < h) (t : Hop I L h) :
    framePoint (templateSpeed hh t) (templateFrame hh t) (-(hopLength h t.1/2)) = hopPosition t 0 ∧
    framePoint (templateSpeed hh t) (templateFrame hh t) (hopLength h t.1/2) = hopPosition t 1 := by
  constructor
  · exact (framePoint_ofTangent _ _ _).trans (framedHop hh t).first
  · exact (framePoint_ofTangent _ _ _).trans (framedHop hh t).last

/-- A whole-pack product motion sends the catalog frame tuple to the actual output
geodesic, including the selected factor permutation and the wire's initial tile. -/
theorem motion_template (hh : 0 < h) (t : Hop I L h) (k : ℝ) (b : I → gamma 1)
    {a : ℕ} (d : ℕ) (e : I ≃ I) {g : I → SL} (hg : ∀ i, Clears (g i) a) :
    productMotion d e hg (productProjection (d+2*a)
      (translatePoint b (framePoint (templateSpeed hh t) (templateFrame hh t) k))) =
      productProjection d (framePoint (templateSpeed hh t ∘ e)
        (fun i => g i * (gammaSL 1 (b (e i)) * templateFrame hh t (e i))) k) := by
  apply PiLp.ext
  intro i
  change projectPoint d (g i • (gammaSL 1 (b (e i)) •
    (templateFrame hh t (e i) • tangentLine 1 (k*templateSpeed hh t (e i))))) =
    projectPoint d ((g i * (gammaSL 1 (b (e i)) * templateFrame hh t (e i))) • _)
  rw [mul_smul,mul_smul]
  rfl

/-- For any fixed finite motion list, all relative frames of the resulting hops belong
to a single finite catalog, independently of depth, input tile and factor permutation. -/
theorem finite_moved_template_frames (hh : 0 < h) {a : ℕ} {M : Type*} [Finite M]
    (g : M → SL) (hg : ∀ m, Clears (g m) a) :
    ∃ S : Set SL, S.Finite ∧ ∀ (m : M) (t : Hop I L h) (i : I) (b : gamma 1),
      relativeFrame (g m * (gammaSL 1 b * templateFrame hh t i)) ∈ S := by
  obtain ⟨S,hS,he⟩ := finite_relative_catalog g hg
    (fun ti : Hop I L h × I => templateFrame hh ti.1 ti.2)
  exact ⟨S,hS,fun m t i b => he m (t,i) b⟩

/-- The actual tile name of a translated slot is obtained by one modular
quaternion product in each factor. -/
theorem hop_binaryAddress {t : Hop I L h} (f : ℝ) (d : ℕ) (b : I → gamma 1) (i : I) :
    binaryProduct (⟨7^(d+1),by positivity⟩,
      binaryCoords (d+1) (reduce (d+1) (b i).val.val),
      binaryCoords (d+1) (reduce (d+1) (hopCarry t f i).val.val)) =
    binaryCoords (d+1) (deckAddress (d+1) (productAddress d
      (productProjection (d+1) (translatePoint b (hopPosition t f))) i)).val := by
  rw [binaryProduct_correct,hopAddress]
  change _ = binaryCoords (d+1) (deckAddress (d+1) (reduceMove d b i * reduceMove d (hopCarry t f) i)).val
  rw [map_mul]; rfl

/-- The same single stack program computes a slot address in polynomially many bit steps
at every level; the slot displacement is one fixed entry of the catalog. -/
theorem hop_binary_steps (hh : 0 < h) :
    ∃ p : Procedure code code binaryProduct, ∀ (d : ℕ) (t : Hop I L h) (b : I → gamma 1)
      (i : I), ∃ n ≤ p.bound.eval (80*(d+2)), Eval p.program
        (single p.input (code ((⟨7^(d+1),by positivity⟩,
          binaryCoords (d+1) (reduce (d+1) (b i).val.val),
          binaryCoords (d+1) (reduce (d+1) (centerCarry hh t i).val.val)) : ProductInput)))
        (single p.output (code (binaryCoords (d+1) (deckAddress (d+1) (productAddress d
          (productProjection (d+1) (translatePoint b (framedHop hh t).center)) i)).val))) n := by
  obtain ⟨p,hp⟩ := binaryProduct_bit_steps
  refine ⟨p,?_⟩
  intro d t b i
  obtain ⟨n,hn,he⟩ := hp (d+1) (reduce (d+1) (b i).val.val) (reduce (d+1) (centerCarry hh t i).val.val)
  refine ⟨n,hn,?_⟩
  rw [centerAddress]
  change Eval _ _ (single p.output (code (binaryCoords (d+1)
    (deckAddress (d+1) (reduceMove d b i * reduceMove d (centerCarry hh t) i)).val))) n
  rw [map_mul]
  exact he

end Cover

end BorderVNP
end Computability
end OAI
end
