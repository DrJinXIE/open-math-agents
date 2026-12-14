-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0170
import OAI.Geometry.HyperbolicGroups.IndexedFillingValue
import OAI.Fused.B0172
import OAI.Fused.B0036
import OAI.Fused.B0090
import Mathlib.Data.Nat.Log
import OAI.Fused.B0082x2
import OAI.Fused.B0205
import OAI.Fused.B0189

-- SOURCE OAI.LinearAlgebra.SpectralBooks.CurvatureBlowup.Blowup
section
/-!
# Infinitesimal rays of a Busemann convex space

The rescalings at the common source of finitely many segments all use the
same ultrafilter. On the resulting rays the equal-parameter distances are
linear, with slopes given by the infima of the original distance ratios.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace CurvatureBlowup

open HyperbolicObstruction Filter Topology Set

variable {X : Type*} [MetricSpace X]

/-- The original scale corresponding to magnification by `n + 1`. -/
def scale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

abbrev ultrafilter := Ultrafilter.of (atTop : Filter ℕ)
abbrev Space (o : X) := Book.Blowup ultrafilter scale_pos o
abbrev Section (o : X) := Book.BlowupSection ultrafilter scale_pos o

private theorem tendsto_parameter (r : ℝ) :
    Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simpa only [mul_zero, mul_one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r

private theorem eventually_parameter {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ n : ℕ in atTop, r / ((n : ℝ) + 1) ∈ Icc 0 1 := by
  filter_upwards [(tendsto_parameter r).eventually_lt_const zero_lt_one] with n hn
  exact ⟨div_nonneg hr (by positivity), hn.le⟩

private def sectionOf {o x : X} {a : ℝ → X} (ha : IsSegment a o x) (r : ℝ) : Section o where
  val n := ⟨if r / ((n : ℝ) + 1) ∈ Icc (0 : ℝ) 1 then a (r / ((n : ℝ) + 1)) else o⟩
  bound := by
    refine ⟨max 0 r * dist o x, fun n ↦ ?_⟩
    rw [MetricScale.dist_eq]
    dsimp only
    split_ifs with hn
    · rw [ha.dist_from_source hn, scale, inv_inv, ← mul_assoc,
        mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    · simp [mul_nonneg (le_max_left 0 r) dist_nonneg]

/-- The ray obtained by evaluating a segment at `r / (n+1)`. -/
def ray {o x : X} {a : ℝ → X} (ha : IsSegment a o x) (r : ℝ) : Space o :=
  MetricLimit.point (sectionOf ha r)

private theorem tendsto_dist {o x y : X} {a b : ℝ → X}
    (ha : IsSegment a o x) (hb : IsSegment b o y) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * dist (a (r / ((n : ℝ) + 1))) (b (t / ((n : ℝ) + 1))))
      (ultrafilter : Filter ℕ) (𝓝 (dist (ray ha r) (ray hb t))) := by
  apply (MetricLimit.tendsto_point_dist (sectionOf ha r) (sectionOf hb t)).congr'
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_parameter hr, eventually_parameter ht] with n hn hm
  change (scale n)⁻¹ * dist _ _ = _
  simp only [sectionOf, ite_eq_left hn, ite_eq_left hm, scale, inv_inv]

/-- All the rays based at one point have the same origin. -/
theorem ray_zero {o x y : X} {a b : ℝ → X} (ha : IsSegment a o x) (hb : IsSegment b o y) :
    ray ha 0 = ray hb 0 := by
  apply dist_eq_zero.mp
  apply tendsto_nhds_unique (tendsto_dist ha hb le_rfl le_rfl)
  simp only [zero_div, ha.1, hb.1, dist_self, mul_zero]
  exact tendsto_const_nhds

/-- The original segment speed is the constant speed of its limiting ray. -/
theorem dist_same {o x : X} {a : ℝ → X} (ha : IsSegment a o x) {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) :
    dist (ray ha r) (ray ha t) = |r - t| * dist o x := by
  apply tendsto_nhds_unique (tendsto_dist ha ha hr ht)
  apply tendsto_const_nhds.congr'
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_parameter hr, eventually_parameter ht] with n hn hm
  rw [ha.2.2 _ hn _ hm, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) + 1),
    ← mul_assoc, mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]

/-- Equal-time separation laws on original segments persist on the full rays,
including the law for the two opposite halves of a segment. -/
theorem dist_opposite {o x y : X} {a b : ℝ → X}
    (ha : IsSegment a o x) (hb : IsSegment b o y) {c : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, dist (a s) (b s) = s * c) {r : ℝ} (hr : 0 ≤ r) :
    dist (ray ha r) (ray hb r) = r * c := by
  apply tendsto_nhds_unique (tendsto_dist ha hb hr hr)
  apply tendsto_const_nhds.congr'
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_parameter hr] with n hn
  rw [h _ hn, ← mul_assoc, mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]

private theorem ratio_mono {o x y : X} {a b : ℝ → X} (hB : RadialBusemann X)
    (ha : IsSegment a o x) (hb : IsSegment b o y) :
    MonotoneOn (fun s ↦ dist (a s) (b s) / s) (Ioc (0 : ℝ) 1) := by
  intro s hs t ht hst
  have rest {u : X} {d : ℝ → X} (hd : IsSegment d o u) :
      IsSegment (fun v ↦ d (v*t)) o (d t) := by
    simpa only [mul_zero, zero_add, hd.1] using
      hd.reparam (by norm_num : (0 : ℝ) ∈ Icc 0 1) ⟨ht.1.le, ht.2⟩
  have h := hB o (a t) (b t) _ _ (rest ha) (rest hb) (s / t)
    ⟨div_nonneg hs.1.le ht.1.le, (div_le_one ht.1).mpr hst⟩
  simp only [div_mul_cancel₀ _ ht.1.ne'] at h
  apply (div_le_div_iff₀ hs.1 ht.1).mpr
  calc
    _ ≤ (s / t * dist (a t) (b t)) * t := mul_le_mul_of_nonneg_right h ht.1.le
    _ = _ := by field_simp [ht.1.ne']

/-- The infinitesimal separation slope is bounded by every positive-time
quotient of the original segments. -/
theorem dist_pair {o x y : X} {a b : ℝ → X} (hB : RadialBusemann X)
    (ha : IsSegment a o x) (hb : IsSegment b o y) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ dist x y ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, c ≤ dist (a s) (b s) / s) ∧
      ∀ r : ℝ, 0 ≤ r → dist (ray ha r) (ray hb r) = r * c := by
  let f (s : ℝ) := dist (a s) (b s) / s
  let S := f '' Ioc (0 : ℝ) 1
  have h1 : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hmem {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : f s ∈ S := mem_image_of_mem f hs
  have hne : S.Nonempty := ⟨_, hmem h1⟩
  have hlow : 0 ∈ lowerBounds S := by
    rintro _ ⟨s, hs, rfl⟩
    exact div_nonneg dist_nonneg hs.1.le
  have hinf {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : sInf S ≤ f s :=
    csInf_le ⟨0, hlow⟩ (hmem hs)
  refine ⟨sInf S, le_csInf hne hlow, ?_, fun _ hs ↦ hinf hs, ?_⟩
  · simpa only [f, ha.2.1, hb.2.1, div_one] using hinf h1
  intro r hr
  rcases hr.eq_or_lt with rfl | hr
  · simp [ray_zero ha hb]
  have hp (n : ℕ) : 0 < r / ((n : ℝ) + 1) := div_pos hr (by positivity)
  have hev : ∀ᶠ n : ℕ in atTop, r / ((n : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 := by
    filter_upwards [eventually_parameter hr.le] with n hn
    exact ⟨hp n, hn.2⟩
  have hf : Tendsto (fun n : ℕ ↦ f (r / ((n : ℝ) + 1))) atTop (𝓝 (sInf S)) := by
    apply tendsto_order.mpr
    constructor
    · intro l hl
      exact hev.mono (fun n hn ↦ hl.trans_le (hinf hn))
    · intro u hu
      obtain ⟨_, ⟨s, hs, rfl⟩, hsu⟩ := exists_lt_of_csInf_lt hne hu
      filter_upwards [hev, (tendsto_parameter r).eventually_lt_const hs.1] with n hn hns
      exact ((ratio_mono hB ha hb) hn hs hns.le).trans_lt hsu
  apply tendsto_nhds_unique (tendsto_dist ha hb hr.le hr.le)
  apply ((hf.const_mul r).mono_left (Ultrafilter.of_le _)).congr
  intro n
  dsimp [f]
  field_simp
end CurvatureBlowup

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CurvatureBlowup.BlowupGeodesic
section
/-!
# Geodesics in the space of limiting rays

Coordinate segments between bounded representatives give constant-speed
segments between arbitrary points of the pointed metric ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace CurvatureBlowup

open HyperbolicObstruction MetricLimit Filter Topology Set

variable {X : Type*} [MetricSpace X]

private theorem scaled_isGeodesic (g : IsGeodesic X) {r : ℝ} (hr : 0 < r) :
    IsGeodesic (MetricScale.Space r hr X) := by
  intro x y
  obtain ⟨γ, hγ⟩ := g x.val y.val
  refine ⟨fun t ↦ ⟨γ t⟩, MetricScale.Space.ext hγ.1, MetricScale.Space.ext hγ.2.1, ?_⟩
  intro s hs t ht
  change r * dist (γ s) (γ t) = |s - t| * (r * dist x.val y.val)
  rw [hγ.2.2 _ hs _ ht]
  ring

private theorem limit_isGeodesic {Z : ℕ → Type*} [∀ n, MetricSpace (Z n)]
    {o : ∀ n, Z n} {ω : Ultrafilter ℕ} (g : ∀ n, IsGeodesic (Z n)) :
    IsGeodesic (MetricLimit.Space (U := ω) (X := Z) (o := o)) := by
  intro x y
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
  choose γ hγ using fun n ↦ g n (x.val n) (y.val n)
  let sec (t : ℝ) : Bounded ω Z o := if ht : t ∈ Icc (0 : ℝ) 1 then
    ⟨fun n ↦ γ n t, by
      obtain ⟨R, hR⟩ := x.bound
      obtain ⟨S, hS⟩ := bounded_dist x y
      refine ⟨R + S, fun n ↦ (dist_triangle _ (x.val n) _).trans ?_⟩
      rw [(hγ n).dist_from_source ht]
      exact add_le_add (hR n) ((mul_le_of_le_one_left dist_nonneg ht.2).trans (hS n).2)⟩
    else x
  have hsec {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) : (sec t).val n = γ n t := by
    simp only [sec, dite_eq_left ht]
  refine ⟨fun t ↦ point (sec t), ?_, ?_, ?_⟩
  · apply congrArg SeparationQuotient.mk
    exact Bounded.ext (funext fun n ↦ (hsec (by norm_num) n).trans (hγ n).1)
  · apply congrArg SeparationQuotient.mk
    exact Bounded.ext (funext fun n ↦ (hsec (by norm_num) n).trans (hγ n).2.1)
  · intro s hs t ht
    apply tendsto_nhds_unique (tendsto_point_dist _ _)
    apply ((tendsto_point_dist x y).const_mul |s-t|).congr
    intro n
    simp only [hsec hs, hsec ht, (hγ n).2.2 s hs t ht]

/-- The common ambient space of all limiting rays is geodesic. -/
theorem isGeodesic (g : IsGeodesic X) (o : X) : IsGeodesic (Space o) :=
  limit_isGeodesic (fun n ↦ scaled_isGeodesic g (inv_pos.mpr (scale_pos n)))

end CurvatureBlowup

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMapRelabel
section
/-! # Relabelling a rooted spherical map

Bijections of the vertex and edge names transport the whole map, including
the rotations induced by its ordered ports. In particular any finite spherical
map on arbitrary types has a representative in the finite sum.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PortGraph

variable {V E W D : Type*}

/-- Restrict bijective vertex and edge names to the ports incident to a vertex. -/
def incidentEquiv {G : PortGraph V E} {H : PortGraph W D} (a : V ≃ W) (b : E ≃ D)
    (inc : ∀ e t, a (G.vertex e t) = H.vertex (b e) t) (v : V) :
    G.Port v ≃ H.Port (a v) where
  toFun p := ⟨(b p.val.1, p.val.2), (inc _ _).symm.trans (congrArg a p.property)⟩
  invFun p := ⟨(b.symm p.val.1, p.val.2), a.injective (by simpa only [inc, b.apply_symm_apply] using p.property)⟩
  left_inv p := Subtype.ext (Prod.ext (b.symm_apply_apply _) rfl)
  right_inv p := Subtype.ext (Prod.ext (b.apply_symm_apply _) rfl)

namespace RootedMap

variable [Fintype V] [Fintype E] [DecidableEq V]
variable [Fintype W] [Fintype D] [DecidableEq W]

omit [Fintype W] in
private theorem slot_val_eq {G : PortGraph W D} (n : G.Numbering) {v w : W}
      (p : G.Port v) (q : G.Port w) (h : p.val = q.val) : (n v p).val = (n w q).val := by
    rcases p with ⟨p,rfl⟩
    rcases q with ⟨q,rfl⟩
    change p = q at h
    subst q
    rfl

namespace Iso

variable {M : RootedMap V E} {H : RootedMap W D} (f : M.Iso H)

abbrev portEquiv (v : V) : M.graph.Port v ≃ H.graph.Port (f.vertex v) :=
  incidentEquiv f.vertex f.edge f.incidence v

/-- A corresponding port retains its number. -/
theorem map_num (v : V) (p : M.graph.Port v) :
    (M.num v p).val = (H.num _ (f.portEquiv v p)).val := by
  rcases p with ⟨⟨e,t⟩,rfl⟩
  calc
    _ = H.portNumber (f.edge e) t := f.number e t
    _ = _ := slot_val_eq H.num ⟨_,rfl⟩ (f.portEquiv _ ⟨(e,t),rfl⟩) rfl
/-- The edge-name bijection commutes with cyclic successor on ports. -/
theorem turn (p : E × Bool) :
    (f.edge.prodCongr (Equiv.refl Bool)) (M.num.turn p) =
      H.num.turn ((f.edge.prodCongr (Equiv.refl Bool)) p) := by
  let v := M.graph.vertex p.1 p.2
  let q : M.graph.Port v := ⟨p,rfl⟩
  have hsucc : f.portEquiv v (M.num.successor v q) =
      H.num.successor _ (f.portEquiv v q) := by
    apply (H.num _).injective
    apply Fin.ext
    rw [← f.map_num, Numbering.successor, Numbering.successor]
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    exact rotate_eq (Fintype.card_congr (f.portEquiv v)) (f.map_num v q)
  have h := congrArg Subtype.val hsucc
  rw [M.num.turn_port q]
  exact h.trans (H.num.turn_port (f.portEquiv v q)).symm
where
  rotate_eq {n m : ℕ} (h : n = m) {i : Fin n} {j : Fin m} (hij : i.val = j.val) :
      (finRotate n i).val = (finRotate m j).val := by
    subst m
    rw [Fin.ext hij]

include f in
/-- An isomorphism intertwines both cross and turn, so it preserves genus. -/
theorem spherical_iff [DecidableEq E] [DecidableEq D] : M.Spherical ↔ H.Spherical := by
  apply HyperbolicObstruction.PictureSwitch.PictureMap.genusZero_equiv _ _
    (f.edge.prodCongr (Equiv.refl Bool))
  · intro p
    exact f.turn (cross p)
  · exact fun _ => rfl

end Iso

variable (M : RootedMap V E) (a : V ≃ W) (b : E ≃ D)

/-- Transport of the two endpoint functions along names. -/
def relabelGraph : PortGraph W D where
  tail d := a (M.graph.tail (b.symm d))
  head d := a (M.graph.head (b.symm d))

omit [Fintype W] [Fintype D] [DecidableEq W] in
theorem relabelGraph_vertex (d : D) (t : Bool) :
    (M.relabelGraph a b).vertex d t = a (M.graph.vertex (b.symm d) t) := by
  cases t <;> rfl

private def originalPorts (w : W) : (M.relabelGraph a b).Port w ≃ M.graph.Port (a.symm w) :=
  incidentEquiv a.symm b.symm (by intro d t; rw [M.relabelGraph_vertex, a.symm_apply_apply]) w

/-- Give the relabelled ports their original consecutive numbers. -/
def relabel (M : RootedMap V E) (a : V ≃ W) (b : E ≃ D) : RootedMap W D where
  graph := M.relabelGraph a b
  root := a M.root
  num w := ((M.originalPorts a b w).trans (M.num _)).trans
    (finCongr (Fintype.card_congr (M.originalPorts a b w)).symm)
  degree w := (Fintype.card_congr (M.originalPorts a b w)).trans_le (M.degree _)
  connected w := by
    rw [← a.apply_symm_apply w]
    apply Relation.ReflTransGen.lift a _ _ _ (M.connected _)
    rintro x y ⟨e,t,rfl,rfl⟩
    exact ⟨b e,t,by simp [M.relabelGraph_vertex],by simp [M.relabelGraph_vertex]⟩

/-- Relabelling is a map isomorphism. -/
def relabelIso : M.Iso (M.relabel a b) where
  vertex := a
  edge := b
  incidence e t := by
    change _ = (M.relabelGraph a b).vertex _ _
    rw [M.relabelGraph_vertex, b.symm_apply_apply]
  root := rfl
  number e t := by
    change (M.num _ ⟨(e,t),rfl⟩).val =
      (M.num _ ((M.originalPorts a b _) ⟨(b e,t),rfl⟩)).val
    exact slot_val_eq M.num _ _ (Prod.ext (b.symm_apply_apply e).symm rfl)

/-- Every finite spherical map within the vertex cap has a named representative
in the quotient. The edge cap follows by counting the two ports of each wire. -/
def toRep [DecidableEq E] {N : ℕ} (hN : Fintype.card V ≤ N) (hs : M.Spherical) : MapRep N where
  vertexCount := ⟨_, Nat.lt_succ_of_le hN⟩
  edgeCount := ⟨_, Nat.lt_succ_of_le (PlanarCertSize.card_edges_le _ hN M.degree)⟩
  map := M.relabel (Fintype.equivFin V) (Fintype.equivFin E)
  spherical := (M.relabelIso _ _).spherical_iff.mp hs

/-- The presentation on integer names is isomorphic to the original map. -/
def toRepIso [DecidableEq E] {N : ℕ} (hN : Fintype.card V ≤ N) (hs : M.Spherical) :
    M.Iso (M.toRep hN hs).map := M.relabelIso _ _

/-- The isomorphism class of an arbitrary finite spherical map. -/
def toClass [DecidableEq E] {N : ℕ} (hN : Fintype.card V ≤ N) (hs : M.Spherical) : MapClass N :=
  Quotient.mk _ (M.toRep hN hs)

variable {M}
/-- Passing to the finite set of classes identifies precisely the isomorphic
maps, even when their vertex and edge types differ. -/
theorem toClass_eq_iff [DecidableEq E] [DecidableEq D] {H : RootedMap W D} {N : ℕ}
    (hM : Fintype.card V ≤ N) (sM : M.Spherical) (hH : Fintype.card W ≤ N) (sH : H.Spherical) :
    M.toClass hM sM = H.toClass hH sH ↔ Nonempty (M.Iso H) := by
  rw [toClass, toClass, MapClass.eq_iff_iso]
  constructor
  · rintro ⟨f⟩
    exact ⟨((M.toRepIso hM sM).trans f).trans (H.toRepIso hH sH).symm⟩
  · rintro ⟨f⟩
    exact ⟨((M.toRepIso hM sM).symm.trans f).trans (H.toRepIso hH sH)⟩

end RootedMap
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.UniformDecorations.UniformDecorations
section
/-!
# Uniform local tables on numbered port graphs

A wire carries its tensor index and a header for each endpoint. Headers have
a fixed size independent of the graph. The local table sees only its root
flag and its ordered list of incident directions. The same collection of
tables therefore implements the decoration sum on every numbered map.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators Classical
noncomputable section

namespace UniformDecorations

open PortGraph

abbrev Bits (w : ℕ) := Fin (2^w)
abbrev Tag := (θ : MapType) × Fin θ.degree.val
abbrev Address (w : ℕ) := (θ : MapType) × (Fin θ.degree.val → Bits w)
abbrev Tables (K : Type*) (w : ℕ) := (θ : MapType) → (Fin θ.degree.val → Bits w) → K

/-- A table can include a zero off the allowed range at each tensor port. -/
structure Spec (K : Type*) (s h : ℕ) where
  vertexOK : MapType → Bits h → Prop
  edgeOK : (Bits h × Tag) → (Bits h × Tag) → Prop
  tensor : (θ : MapType) → Bits h → (Fin θ.degree.val → Bits s) → K

/-- Type and port information occupies a fixed number of bits at each end. -/
@[irreducible] def tagWidth := Nat.clog 2 (Fintype.card Tag)

def width (s h : ℕ) := s + 2*h + 2*tagWidth

theorem card_mapType : Fintype.card MapType = 62 := by
  let e : MapType ≃ ((n : Fin 5) × Bool × (Fin n.val → Bool)) :=
    ⟨fun t => ⟨t.degree, t.root, t.direction⟩, fun ⟨n,r,f⟩ => ⟨n,r,f⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp [Fintype.card_prod, Fin.sum_univ_succ]

/-- The type and port identifiers need only eight bits per endpoint. -/
theorem tagWidth_eq : tagWidth = 8 := by
  let e : Tag ≃ ((n : Fin 5) × Bool × (Fin n.val → Bool) × Fin n.val) :=
    ⟨fun ⟨t,i⟩ => ⟨t.degree,t.root,t.direction,i⟩, fun ⟨n,r,f,i⟩ => ⟨⟨n,r,f⟩,i⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hc : Fintype.card Tag = 196 := by
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp [Fintype.card_prod, Fin.sum_univ_succ]
  unfold tagWidth
  rw [hc]
  decide

theorem width_eq (s h : ℕ) : width s h = s + 2*h + 16 := by
  rw [width, tagWidth_eq]

private abbrev Header (h : ℕ) := Bits h × Bits tagWidth

private def encodeTag (t : Tag) : Bits tagWidth :=
  ((Fintype.equivFin Tag) t).castLE (by unfold tagWidth; exact Nat.le_pow_clog (by decide) _)

private theorem encodeTag_injective : Function.Injective encodeTag := by
  intro t u ht
  apply (Fintype.equivFin Tag).injective
  exact Fin.castLE_injective _ ht

private instance : Nonempty Tag := ⟨⟨⟨1, false, fun _ => false⟩, ⟨0, by decide⟩⟩⟩

private def writeEnd {h : ℕ} (t : Bits h × Tag) : Header h := (t.1, encodeTag t.2)

private def readEnd {h : ℕ} (x : Header h) : Bits h × Tag :=
  (x.1, Function.invFun encodeTag x.2)

@[simp] private theorem readEnd_writeEnd {h : ℕ} (t : Bits h × Tag) :
    readEnd (writeEnd t) = t := by
  simp [readEnd, writeEnd, Function.leftInverse_invFun encodeTag_injective t.2]

private abbrev Record (s h : ℕ) := Bits s × Header h × Header h

private def pack (s h : ℕ) : Record s h ≃ Bits (width s h) :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fin, width]
    simp only [← pow_add]
    congr 1
    omega)

private def own {α : Type*} (b : Bool) (t : α × α) := if b then t.2 else t.1

/-- Port slots in the type of a concrete vertex, in order. -/
structure View {V E : Type*} (G : PortGraph V E) where
  typeAt : V → MapType
  slot : (v : V) → G.Port v ≃ Fin (typeAt v).degree.val
  direction_slot : ∀ v (p : G.Port v), (typeAt v).direction (slot v p) = p.val.2

namespace View

variable {V E : Type*} {G : PortGraph V E} (M : View G)

def tag (e : E) (b : Bool) : Tag :=
  ⟨M.typeAt (G.vertex e b), M.slot _ ⟨(e,b),rfl⟩⟩

def endpoint {h : ℕ} (d : V → Bits h) (e : E) (b : Bool) : Bits h × Tag :=
  (d (G.vertex e b), M.tag e b)

def localize {K : Type*} {w : ℕ} (U : Tables K w) (v : V)
    (x : G.Port v → Bits w) : K :=
  U (M.typeAt v) (fun i => x ((M.slot v).symm i))

end View

namespace Spec

variable {K : Type*} {s h : ℕ} (S : Spec K s h)

private def pass (θ : MapType) (d : Bits h) (x : Fin θ.degree.val → Record s h) : Prop :=
  S.vertexOK θ d ∧ ∀ i, own (θ.direction i) (x i).2 = writeEnd (d, ⟨θ,i⟩) ∧
    (θ.direction i = false → S.edgeOK (readEnd (x i).2.1) (readEnd (x i).2.2))

/-- The compiled entry uses just its own type and the fixed-width incident words. -/
def compiled [CommSemiring K] : Tables K (width s h) := fun θ a =>
  let x i := (pack s h).symm (a i)
  ∑ d, if S.pass θ d x then S.tensor θ d (fun i => (x i).1) else 0

variable {V E : Type*} {G : PortGraph V E} (M : View G)

/-- Tests on the original decorated graph. -/
def Valid (d : V → Bits h) : Prop :=
  (∀ v, S.vertexOK (M.typeAt v) (d v)) ∧
    ∀ e, S.edgeOK (M.endpoint d e false) (M.endpoint d e true)

private def headers (d : V → Bits h) (e : E) : Header h × Header h :=
  (writeEnd (M.endpoint d e false), writeEnd (M.endpoint d e true))

private def atSlot {α : Type*} (a : E → α) (v : V) (i : Fin (M.typeAt v).degree.val) : α :=
  a ((M.slot v).symm i).val.1

private theorem atSlot_port {α : Type*} (a : E → α) {v : V} (p : G.Port v) :
    atSlot M a v (M.slot v p) = a p.val.1 := by simp [atSlot]

private theorem endpoint_port (d : V → Bits h) (v : V) (p : G.Port v) :
    M.endpoint d p.val.1 p.val.2 = (d v, ⟨M.typeAt v, M.slot v p⟩) := by
  rcases p with ⟨⟨e,b⟩, rfl⟩
  rfl

private theorem all_pass (d : V → Bits h) (a : E → Record s h) :
    (∀ v, S.pass (M.typeAt v) (d v) (atSlot M a v)) ↔
      (∀ e, (a e).2 = headers M d e) ∧ S.Valid M d := by
  constructor
  · intro ok
    have ownEnd (e : E) (b : Bool) :
        own b (a e).2 = writeEnd (M.endpoint d e b) := by
      let p : G.Port (G.vertex e b) := ⟨(e,b),rfl⟩
      have hp := ((ok _).2 (M.slot _ p)).1
      rwa [M.direction_slot, atSlot_port] at hp
    have hh (e : E) : (a e).2 = headers M d e :=
      Prod.ext (ownEnd e false) (ownEnd e true)
    refine ⟨hh, fun v => (ok v).1, fun e => ?_⟩
    let p : G.Port (G.vertex e false) := ⟨(e,false),rfl⟩
    have hp := ((ok _).2 (M.slot _ p)).2
    rw [M.direction_slot, atSlot_port] at hp
    have he := hp rfl
    change S.edgeOK (readEnd (a e).2.1) (readEnd (a e).2.2) at he
    simpa only [hh, headers, readEnd_writeEnd] using he
  · rintro ⟨hh,hv,he⟩ v
    refine ⟨hv v, fun i => ?_⟩
    obtain ⟨p, rfl⟩ := (M.slot v).surjective i
    rw [M.direction_slot, atSlot_port, hh]
    constructor
    · rw [← endpoint_port M d v p]
      cases hb : p.val.2 <;> rfl
    · intro _
      simpa only [headers, readEnd_writeEnd] using he p.val.1

variable [CommSemiring K] [Fintype V] [Fintype E]

/-- The sum over vertex decorations and original tensor indices. -/
def decoratedContraction (d : V → Bits h) : K :=
  G.contraction (A := fun _ => Bits s) (fun v x => S.tensor (M.typeAt v) (d v) (fun i => x ((M.slot v).symm i)))

/-- Every globally consistent header is forced by the two chosen vertex
decorations, even if the two ends of the edge lie at the same vertex. -/
theorem contraction_compiled :
    G.contraction (A := fun _ => Bits (width s h)) (M.localize S.compiled) =
      ∑ d : V → Bits h, if S.Valid M d then S.decoratedContraction M d else 0 := by
  unfold PortGraph.contraction View.localize compiled
  simp_rw [Fintype.prod_sum, Fintype.prod_ite_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  let unpack (a : E → Bits (width s h)) (e : E) := (pack s h).symm (a e)
  change (∑ a : E → Bits (width s h),
    if ∀ v, S.pass _ (d v) (atSlot M (unpack a) v) then
      ∏ v, S.tensor _ (d v) (fun i => (atSlot M (unpack a) v i).1) else 0) = _
  simp_rw [S.all_pass]
  by_cases hv : S.Valid M d
  · simp only [hv, and_true, ite_true]
    symm
    let encode (a : E → Bits s) (e : E) := pack s h (a e, headers M d e)
    apply Fintype.sum_of_injective encode
    · apply Function.LeftInverse.injective (g := fun a e => (unpack a e).1)
      intro a
      funext e
      simp [unpack, encode]
    · intro a ha
      apply ite_eq_right
      intro hh
      apply ha
      refine ⟨fun e => (unpack a e).1, funext fun e => ?_⟩
      apply (pack s h).symm.injective
      simpa only [encode, Equiv.symm_apply_apply] using
        (Prod.ext rfl (hh e).symm : ((unpack a e).1, headers M d e) = unpack a e)
    · intro a
      simp [unpack, encode, atSlot, PortGraph.atVertex]
  · simp [hv]


/-- One formula sums the allowed entries over all decoration words. -/
theorem compiled_hasFormula {F I : Type*} [Field F]
    (P : Spec (MvPolynomial I F) s h) {W : ℕ} (hW : 1 ≤ W)
    (ht : ∀ θ d x, PlanarPatch.HasFormula W (P.tensor θ d x))
    (θ : MapType) (a : Fin θ.degree.val → Bits (width s h)) :
    PlanarPatch.HasFormula ((2^h+1)*W) (P.compiled θ a) := by
  apply PlanarPatch.HasFormula.finSum hW
  intro d
  dsimp only
  split
  · exact ht ..
  · simpa using (PlanarPatch.HasFormula.const (I := I) (0 : F)).mono hW

/-- A single circuit computes the complete collection of new tables. -/
theorem compile_family {F I : Type*} [Field F]
    (P : Spec (MvPolynomial I F) s h) {W : ℕ} (hW : 1 ≤ W)
    (ht : ∀ θ d x, PlanarPatch.HasFormula W (P.tensor θ d x)) :
    ∃ p : Arithmetic.RecursiveBlock.Family F I (Address (width s h)),
      (∀ j, familyPolynomial p j = P.compiled j.1 j.2) ∧
      p.cost ≤ Fintype.card (Address (width s h)) * ((2^h+1)*W) := by
  choose E hE hC using fun j : Address (width s h) => P.compiled_hasFormula hW ht j.1 j.2
  refine ⟨.expressions E, fun j => (familyPolynomial_expressions E j).trans (hE j), ?_⟩
  rw [Arithmetic.RecursiveBlock.Family.cost_expressions]
  calc
    _ ≤ ∑ _ : Address (width s h), (2^h+1)*W :=
      Finset.sum_le_sum fun j _ => (Nat.le_succ _).trans (hC j)
    _ = _ := by simp

end Spec

/-- Each type has at most four ports, including in the presence of loops. -/
theorem card_address_le (w : ℕ) :
    Fintype.card (Address w) ≤ Fintype.card MapType * 2^(4*w) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : MapType, 2^(4*w) := by
      apply Finset.sum_le_sum
      intro θ _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm w]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right w (by have := θ.degree.isLt; omega))
    _ = _ := by simp


/-- Each decorated port may have its own tensor index alphabet within the
common width. Padded entries are zero outside these alphabets. -/
structure RangedTensor (K : Type*) (s h : ℕ) where
  dim : Bits h × Tag → ℕ
  bound : ∀ z, dim z ≤ 2^s
  entry : (θ : MapType) → (d : Bits h) → ((i : Fin θ.degree.val) → Fin (dim (d,⟨θ,i⟩))) → K

namespace RangedTensor

variable {K V E : Type*} {G : PortGraph V E} {s h : ℕ}
  [CommSemiring K] (T : RangedTensor K s h) (M : View G) (d : V → Bits h)

def padded (θ : MapType) (z : Bits h) (a : Fin θ.degree.val → Bits s) : K :=
  if h : ∀ i, (a i).val < T.dim (z,⟨θ,i⟩) then T.entry θ z (fun i => ⟨_,h i⟩) else 0

/-- The tail and head must specify the same index range on a legal edge. -/
def Agree : Prop := ∀ e, T.dim (M.endpoint d e false) = T.dim (M.endpoint d e true)

def wireDim (e : E) := T.dim (M.endpoint d e false)

omit [CommSemiring K] in
private theorem dim_port (hh : T.Agree M d) (v : V) (p : G.Port v) :
    T.wireDim M d p.val.1 = T.dim (d v, ⟨M.typeAt v, M.slot v p⟩) := by
  rw [← Spec.endpoint_port M d v p]
  cases hb : p.val.2
  · rfl
  · exact hh _

/-- Zero-padding to width `s` gives the contraction on the actual edge
alphabets, with one summand per original assignment. -/
theorem contraction_padded [Fintype V] [Fintype E] (hh : T.Agree M d) :
    G.contraction (A := fun _ => Bits s) (fun v a =>
      T.padded (M.typeAt v) (d v) (fun i => a ((M.slot v).symm i))) =
    G.contraction (A := fun e => Fin (T.wireDim M d e)) (fun v a =>
      T.entry (M.typeAt v) (d v) (fun i =>
        let p := (M.slot v).symm i
        (a p).cast (by simpa [p] using T.dim_port M d hh v p))) := by
  let emb (a : (e : E) → Fin (T.wireDim M d e)) (e : E) : Bits s :=
    (a e).castLE (T.bound _)
  symm
  apply Fintype.sum_of_injective emb
  · intro a b hab
    exact funext fun e => Fin.ext (congrArg (fun x : Bits s => x.val) (congrFun hab e))
  · intro a ha
    have bad : ¬ ∀ e, (a e).val < T.wireDim M d e := by
      intro ok
      exact ha ⟨fun e => ⟨_,ok e⟩,rfl⟩
    obtain ⟨e,he⟩ := not_forall.mp bad
    let v := G.vertex e false
    let p : G.Port v := ⟨(e,false),rfl⟩
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    apply dite_eq_right
    intro ok
    have hp := ok (M.slot v p)
    dsimp only at hp
    rw [(M.slot v).symm_apply_apply, ← T.dim_port M d hh v p] at hp
    exact he hp
  · intro a
    apply Finset.prod_congr rfl
    intro v _
    dsimp only
    unfold padded
    split
    next _ => rfl
    next hbad =>
      exfalso
      apply hbad
      intro i
      obtain ⟨p,rfl⟩ := (M.slot v).surjective i
      dsimp only
      rw [(M.slot v).symm_apply_apply, ← T.dim_port M d hh v p]
      exact (a p.val.1).isLt

end RangedTensor

section Maps

variable {V E W D : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {K : Type*} [CommSemiring K] {w : ℕ}

/-- Read the ordered ports and root flag of a rooted map. -/
def view (M : RootedMap V E) : View M.graph where
  typeAt := M.typeAt
  slot := M.num
  direction_slot v p := congrArg (fun q : M.graph.Port v => q.val.2) ((M.num v).symm_apply_apply p)

/-- Contraction with one table shared by all vertices of a type. -/
def eval (M : RootedMap V E) (U : Tables K w) : K :=
  M.graph.contraction (A := fun _ => Bits w) ((view M).localize U)

private theorem mapType_ext {θ τ : MapType}
    (hd : θ.degree.val = τ.degree.val) (hr : θ.root = τ.root)
    (hf : ∀ (i : Fin θ.degree.val) (j : Fin τ.degree.val), i.val = j.val →
      θ.direction i = τ.direction j) : θ = τ := by
  rcases θ with ⟨d,r,f⟩
  rcases τ with ⟨d',r',g⟩
  obtain rfl : d = d' := Fin.ext hd
  obtain rfl : r = r' := hr
  congr
  exact funext fun i => hf i i rfl

variable {M : RootedMap V E} {H : RootedMap W D}

private theorem slot_transport (f : M.Iso H) (v : V)
    (i : Fin (M.typeAt v).degree.val) (j : Fin (H.typeAt (f.vertex v)).degree.val)
    (he : i.val = j.val) :
    f.portEquiv v ((M.num v).symm i) = (H.num _).symm j := by
  change Fin (Fintype.card (M.graph.Port v)) at i
  change Fin (Fintype.card (H.graph.Port (f.vertex v))) at j
  apply (H.num _).injective
  apply Fin.ext
  rw [Equiv.apply_symm_apply, ← f.map_num, Equiv.apply_symm_apply]
  exact he

/-- Map isomorphisms preserve the type at every vertex. -/
theorem typeAt_iso (f : M.Iso H) (v : V) : M.typeAt v = H.typeAt (f.vertex v) := by
  apply mapType_ext
  · exact Fintype.card_congr (f.portEquiv v)
  · simp [RootedMap.typeAt, ← f.root]
  · intro i j he
    exact congrArg (fun p : H.graph.Port (f.vertex v) => p.val.2) (slot_transport f v i j he)

private theorem address_ext {w : ℕ} {θ τ : MapType} (hθ : θ = τ)
    {x : Fin θ.degree.val → Bits w} {y : Fin τ.degree.val → Bits w}
    (h : ∀ i j, i.val = j.val → x i = y j) : (⟨θ,x⟩ : Address w) = ⟨τ,y⟩ := by
  subst τ
  exact congrArg (Sigma.mk θ) (funext fun i => h i i rfl)

omit [CommSemiring K] in
/-- A local entry is preserved under simultaneous relabeling of wires and vertices. -/
theorem localize_iso (f : M.Iso H) (U : Tables K w) (a : E → Bits w) (v : V) :
    (view M).localize U v (M.graph.atVertex a v) =
      (view H).localize U (f.vertex v) (H.graph.atVertex (a ∘ f.edge.symm) _) := by
  apply congrArg (fun j : Address w => U j.1 j.2) (address_ext (typeAt_iso f v) ?_)
  intro i j he
  change a ((M.num v).symm i).val.1 = a (f.edge.symm ((H.num _).symm j).val.1)
  rw [← slot_transport f v i j he]
  exact congrArg a (f.edge.symm_apply_apply _).symm

/-- The contraction descends to rooted, oriented, numbered map classes. -/
theorem eval_iso (f : M.Iso H) (U : Tables K w) : eval M U = eval H U := by
  unfold eval PortGraph.contraction
  apply Fintype.sum_equiv (f.edge.arrowCongr (Equiv.refl (Bits w)))
  intro a
  exact Fintype.prod_equiv f.vertex _ _ (localize_iso f U a)

/-- A numbered, oriented port has the same type and slot in either presentation. -/
theorem tag_iso (f : M.Iso H) (e : E) (b : Bool) :
    (view M).tag e b = (view H).tag (f.edge e) b := by
  have tag_ext {θ τ : MapType} (hθ : θ = τ) {i : Fin θ.degree.val} {j : Fin τ.degree.val}
      (hi : i.val = j.val) : (⟨θ,i⟩ : Tag) = ⟨τ,j⟩ := by
    subst τ
    exact congrArg (Sigma.mk θ) (Fin.ext hi)
  exact tag_ext ((typeAt_iso f _).trans (congrArg H.typeAt (f.incidence e b))) (f.number e b)

omit [CommSemiring K] in
/-- Transport preserves both local and edge tests, including their endpoint order. -/
theorem Spec.valid_iso {s h : ℕ} (S : Spec K s h) (f : M.Iso H) (d : V → Bits h)
    (d' : W → Bits h) (hd : ∀ v, d' (f.vertex v) = d v) :
    S.Valid (view M) d ↔ S.Valid (view H) d' := by
  have ends (e : E) (b : Bool) :
      (view M).endpoint d e b = (view H).endpoint d' (f.edge e) b :=
    Prod.ext ((hd _).symm.trans (congrArg d' (f.incidence e b))) (tag_iso f _ _)
  constructor
  · rintro ⟨hv,he⟩
    constructor
    · intro v
      obtain ⟨v,rfl⟩ := f.vertex.surjective v
      change S.vertexOK (H.typeAt _) _
      rw [hd, ← typeAt_iso f]
      exact hv v
    · intro e
      obtain ⟨e,rfl⟩ := f.edge.surjective e
      rw [← ends, ← ends]
      exact he e
  · rintro ⟨hv,he⟩
    refine ⟨fun v => ?_, fun e => ?_⟩
    · change S.vertexOK (M.typeAt v) (d v)
      rw [← hd, typeAt_iso f]
      exact hv _
    · rw [ends, ends]
      exact he _

/-- Relabeling the decorations also preserves the underlying tensor contraction. -/
theorem Spec.decoratedContraction_iso {s h : ℕ} (S : Spec K s h) (f : M.Iso H)
    (d : V → Bits h) (d' : W → Bits h) (hd : ∀ v, d' (f.vertex v) = d v) :
    S.decoratedContraction (view M) d = S.decoratedContraction (view H) d' := by
  unfold Spec.decoratedContraction PortGraph.contraction
  apply Fintype.sum_equiv (f.edge.arrowCongr (Equiv.refl (Bits s)))
  intro a
  apply Fintype.prod_equiv f.vertex
  intro v
  dsimp only
  rw [hd]
  exact localize_iso f (fun θ => S.tensor θ (d v)) a v

/-- Evaluate one representative of an isomorphism class. -/
def classEval {N : ℕ} (C : MapClass N) (U : Tables K w) : K :=
  Quotient.liftOn C (fun G : MapRep N => eval G.map U)
    (fun _ _ ⟨f⟩ => eval_iso f U)

/-- The manuscript's sum over spherical map classes on at most `N` vertices. -/
def Z (N w : ℕ) (U : Tables K w) : K := ∑ c : MapClass N, classEval c U

@[simp] theorem classEval_mk {N : ℕ} (G : MapRep N) (U : Tables K w) :
    classEval (Quotient.mk (MapRep.isoSetoid N) G) U = eval G.map U := rfl

theorem classEval_out {N : ℕ} (c : MapClass N) (U : Tables K w) :
    classEval c U = eval c.out.map U := by
  rw [← classEval_mk c.out, Quotient.out_eq]

/-- The uniform code implements the sum over valid decorations of every
map class exactly once, with the same width and table for all classes. -/
theorem Spec.Z_compiled {s h : ℕ} (S : Spec K s h) (N : ℕ) :
    Z N (width s h) S.compiled =
      ∑ c : MapClass N, ∑ d, if S.Valid (view c.out.map) d then
        S.decoratedContraction (view c.out.map) d else 0 := by
  apply Finset.sum_congr rfl
  intro c _
  rw [classEval_out]
  convert! S.contraction_compiled (view c.out.map) using 2
  ext
  simp

end Maps

end UniformDecorations

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementReconstruction
section
/-! # The reconstructed assembly of a passing decorated map

The decoded occurrences, paired stubs, and chosen trees determine an actual
closed graph. Its vertices, edges and their numbered ends agree with the
decorated input. The same pairing can now be used to expand the occurrences
to their recorded old patches.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.ReplacementTemplate

open scoped Classical

variable {V E J I : Type} {T : J → ReplacementTemplate.{0,0,0}} {H : PortGraph V E}
    {num : H.FourPortNumbering} {slot : Numbering T} {z : V → Σ j, (T j).Role}
    {patchId : J → I} {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
    (hv : ∀ v, VertexTest T num slot z v)
    (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))

/-- Occurrences carrying equal record identifiers cannot be joined by a cut
wire. Hence the decoded ends form a pairing between distinct occurrences. -/
def decodedPairing [Fintype E] : StubPairing (fun c : Copies (T := T) z ↦ (T c.1).Stub) where
  Wire := OutsideEdge hv
  ends := endsEquiv hv he
  cross e h := (stub_tests hv he e).1 (congrArg (fun c ↦ patchId c.1) h)

variable [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]

/-- The prescribed component of an individual replacement occurrence. -/
def treePiece (c : Copies (T := T) z) : OpenPiece (T c.1).Stub where
  Vertex := (T c.1).Role
  Edge := (T c.1).Wire
  graph := (T c.1).graph
  attach := (T c.1).attach

variable [Fintype E]

/-- Reassemble all of the actual edges of the accepted smaller map: cut wires
are kept, and each internal edge is addressed by its occurrence and role. -/
def decodedEdge : E ≃ (decodedPairing hv he).Edge (treePiece (T := T) (z := z)) :=
  (edgePartition hv).symm.trans ((Equiv.refl _).sumCongr (wireEquiv hv he))

theorem decoded_incidence (e : E) (b : Bool) :
    vertexEquiv hv he (H.vertex e b) =
      ((decodedPairing hv he).assemble treePiece).vertex (decodedEdge hv he e) b := by
  obtain ⟨(q | q),rfl⟩ := (edgePartition hv).surjective e
  · have h : decodedEdge hv he (edgePartition hv (.inl q)) = Sum.inl q := by
      exact congrArg ((Equiv.refl _).sumCongr (wireEquiv hv he))
        ((edgePartition hv).symm_apply_apply (.inl q))
    rw [h]
    exact (stub_incidence hv he q b).trans
      ((decodedPairing hv he).vertex_exterior treePiece q b).symm
  · have h : decodedEdge hv he (edgePartition hv (.inr q)) = Sum.inr (wireEquiv hv he q) := by
      exact congrArg ((Equiv.refl _).sumCongr (wireEquiv hv he))
        ((edgePartition hv).symm_apply_apply (.inr q))
    rw [h]
    obtain h := wire_incidence hv he q b
    generalize hq : wireEquiv hv he q = x at *
    obtain ⟨c,d⟩ := x
    exact h.trans ((decodedPairing hv he).vertex_internal treePiece c d b).symm

/-- Expand each accepted local tree to its recorded old piece, reusing the
same external incidence at the original named stubs. No test for an old edge
depends on which internal tree role read the stub. -/
def expandedOld (old : ∀ j, OpenPiece (T j).Stub) :=
  (decodedPairing hv he).assemble (fun c ↦ old c.1)

omit [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] in
theorem all_external_old_tests (e : (decodedPairing hv he).Wire) :
    oldEdge ⟨((decodedPairing hv he).ends (e,false)).1.1,((decodedPairing hv he).ends (e,false)).2⟩
      ⟨((decodedPairing hv he).ends (e,true)).1.1,((decodedPairing hv he).ends (e,true)).2⟩ :=
  (stub_tests hv he e).2

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementExtraction
section
/-! # The original map recovered from its extracted records

The names of the two stubs of a cut wire are recovered from its two numbered
darts. Thus reassembly preserves both the original incidence and the original
port number, also for parallel edges and internal loops.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord
variable {V E A J : Type} [Fintype V] [Fintype E] [DecidableEq V] {K : ℕ}

/-- Nonempty bounded blocks indexed by an occurrence of each vertex. -/
structure Partition (V J : Type) [Fintype V] (K : ℕ) where
  part : V → J
  block : J → Finset V
  mem_block : ∀ j v, v ∈ block j ↔ part v = j
  nonempty : ∀ j, (block j).Nonempty
  bounded : ∀ j, (block j).card ≤ K

namespace Partition
variable (P : Partition V J K) (M : RootedMap V E) (z : V → A) (name : V ↪ ℕ)
include P

abbrev record (j : J) := extract M z (P.block j) name (P.nonempty j) (P.bounded j)
abbrev vertexAt (j : J) := slots (P.block j) name

omit [DecidableEq V] in
theorem owns (j : J) (i : Fin (P.block j).card) : P.part (P.vertexAt name j i) = j :=
  (P.mem_block j _).mp ((slotOrder (P.block j) name i).property)

omit [DecidableEq V] in
private theorem slot_range (j : J) (v : V) : (∃ i, P.vertexAt name j i = v) ↔ P.part v = j :=
  (mem_slots_iff (P.block j) name v).trans (P.mem_block j v)

/-- The occurrence and its sorted vertex number give every original vertex
exactly once. -/
def oldVertex : vertices (P.record M z name) ≃ V :=
  Equiv.ofBijective (fun q => P.vertexAt name q.1 q.2) <| by
    constructor
    · rintro ⟨i,u⟩ ⟨j,v⟩ h
      change P.vertexAt name i u = P.vertexAt name j v at h
      obtain rfl : i = j := ((P.owns name i u).symm.trans (congrArg P.part h)).trans (P.owns name j v)
      exact congrArg (Sigma.mk i) ((P.vertexAt name i).injective h)
    · intro v
      obtain ⟨i,hi⟩ := (P.slot_range name (P.part v) v).mpr rfl
      exact ⟨⟨_,i⟩,hi⟩

abbrev oldDart (j : J) (p : (P.record M z name j).shape.Dart) : E × Bool :=
  actual M (P.vertexAt name j) p

theorem owner_dart (j : J) (p : (P.record M z name j).shape.Dart) :
    P.part (M.graph.vertex (P.oldDart M z name j p).1 (P.oldDart M z name j p).2) = j :=
  (congrArg P.part (actual_owner M _ p)).trans (P.owns name j p.1)

theorem isStub (j : J) (p : (P.record M z name j).shape.Dart) :
    (P.record M z name j).shape.opposite p = p ↔
    P.part (M.graph.vertex (P.oldDart M z name j p).1 (!(P.oldDart M z name j p).2)) ≠ j :=
  (extract_stub_iff M z (P.block j) name _ _ p).trans (not_congr (P.mem_block j _))

omit P [Fintype V] [Fintype E] [DecidableEq V] in
private theorem cross_of_side (G : PortGraph V E) (p : V → J) (j : J) (q : E × Bool)
    (h : p (G.vertex q.1 (!q.2)) ≠ j) (ho : p (G.vertex q.1 q.2) = j) :
    p (G.tail q.1) ≠ p (G.head q.1) := by
  obtain ⟨e,(_|_)⟩ := q
  · exact fun eq => h (eq.symm.trans ho)
  · exact fun eq => h (eq.trans ho)

/-- Reading the two endpoints of the named cut edges amounts exactly to
listing all fixed ports of all canonical records. -/
def cutDarts : (Σ j, (P.record M z name j).shape.Stub) ≃ M.graph.CrossEdge P.part × Bool :=
  Equiv.ofBijective (fun ⟨j,s⟩ =>
    let q := P.oldDart M z name j s.val
    have h := (P.isStub M z name j s.val).mp s.property
    have ho := P.owner_dart M z name j s.val
    (⟨q.1,by
      exact cross_of_side M.graph P.part j q h ho⟩, q.2)) <| by
    constructor
    · rintro ⟨j,s⟩ ⟨k,t⟩ h
      have hd : P.oldDart M z name j s.val = P.oldDart M z name k t.val :=
        Prod.ext (congrArg (fun d => d.1.val) h) (congrArg (fun d : M.graph.CrossEdge P.part × Bool => d.2) h)
      obtain rfl : j = k := ((P.owner_dart M z name j s.val).symm.trans
        (congrArg (fun q : E × Bool => P.part (M.graph.vertex q.1 q.2)) hd)).trans (P.owner_dart M z name k t.val)
      exact congrArg (Sigma.mk j) (Subtype.ext (actual_injective M _ hd))
    · rintro ⟨e,b⟩
      let j := P.part (M.graph.vertex e.val b)
      obtain ⟨p,hp⟩ := (actual_range M (P.vertexAt name j) (e.val,b)).mpr ((P.slot_range name _ _).mpr rfl)
      have hs : (P.record M z name j).shape.opposite p = p := by
        apply (P.isStub M z name j p).mpr
        change P.part (M.graph.vertex (actual M _ p).1 (!(actual M _ p).2)) ≠ j
        rw [hp]
        cases b
        · exact e.property.symm
        · exact e.property
      exact ⟨⟨j,p,hs⟩,Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (congrArg (fun d : E × Bool => d.2) hp)⟩

theorem cutDarts_read (j : J) (s : (P.record M z name j).shape.Stub) :
    ((P.cutDarts M z name ⟨j,s⟩).1.val,(P.cutDarts M z name ⟨j,s⟩).2) = P.oldDart M z name j s.val := rfl

theorem stubDart (q : M.graph.CrossEdge P.part × Bool) :
    P.oldDart M z name ((P.cutDarts M z name).symm q).1 ((P.cutDarts M z name).symm q).2.val =
      (q.1.val,q.2) :=
  (P.cutDarts_read M z name _ _).symm.trans
    (congrArg (fun d : M.graph.CrossEdge P.part × Bool => (d.1.val,d.2)) ((P.cutDarts M z name).apply_symm_apply q))

/-- Pair the actual old stubs along their original wires. -/
def pairing : StubPairing (fun j => (P.record M z name j).shape.Stub) where
  Wire := M.graph.CrossEdge P.part
  ends := (P.cutDarts M z name).symm
  cross e h := e.property <| by
    have ho (b : Bool) : P.part (M.graph.vertex e.val b) = ((P.cutDarts M z name).symm (e,b)).1 :=
      (congrArg (fun q : E × Bool => P.part (M.graph.vertex q.1 q.2)) (P.stubDart M z name (e,b))).symm.trans
        (P.owner_dart M z name _ _)
    exact ((ho false).trans h).trans (ho true).symm

theorem orient (e : (P.pairing M z name).Wire) (b : Bool) : ((P.pairing M z name).ends (e,b)).2.val.side = b :=
  congrArg Prod.snd (P.stubDart M z name (e,b))

/-- A record wire is exactly one internal old wire. -/
def wireEquiv (j : J) : (P.record M z name j).shape.Wire ≃ M.graph.PatchInternal P.part j :=
  Equiv.ofBijective (fun w =>
    let f := P.vertexAt name j
    let i := (Finset.card_pos.mpr (P.nonempty j))
    let h (b : Bool) := (congrArg P.part (wire_incidence M f z i (P.bounded j) w b)).trans (P.owns name j _)
    ⟨originalEdge M f z i (P.bounded j) w, h false, h true⟩) <| by
    constructor
    · intro u v h
      have hh := congrArg Subtype.val h
      change originalEdge M (P.vertexAt name j) z _ _ u = originalEdge M _ z _ _ v at hh
      apply Subtype.ext
      apply actual_injective M (P.vertexAt name j)
      exact (wire_darts M _ z _ _ u false).trans (by rw [hh]; exact (wire_darts M _ z _ _ v false).symm)
    · rintro ⟨e,ht,hh⟩
      obtain ⟨w,hw,_⟩ := existsUnique_wire M (P.vertexAt name j) z (Finset.card_pos.mpr (P.nonempty j))
        (P.bounded j) e ((P.slot_range name j _).mpr ht) ((P.slot_range name j _).mpr hh)
      exact ⟨w, Subtype.ext hw⟩

/-- After replacing each record's original internal edge names and each
cut wire by its actual old wire, all edges of the original map occur once. -/
def oldEdge : (P.pairing M z name).Edge (pieces (P.record M z name)) ≃ E :=
  ((Equiv.refl _).sumCongr (Equiv.sigmaCongrRight (P.wireEquiv M z name))).trans
    (M.graph.originalEdgeEquiv P.part)

/-- Reading a dart through its old vertex and slot returns its original
wire and side. -/
theorem read_wire (e : (P.pairing M z name).Edge (pieces (P.record M z name))) (b : Bool) :
    let d := namedDarts (P.record M z name) (P.pairing M z name) (e,b)
    P.oldDart M z name d.1.1 ⟨d.1.2,d.2⟩ = (P.oldEdge M z name e,b) := by
  rcases e with e | ⟨i,u⟩
  · exact P.stubDart M z name (e,b)
  · exact wire_darts M (P.vertexAt name i) z _ _ u b

theorem old_incidence (e : (P.pairing M z name).Edge (pieces (P.record M z name))) (b : Bool) :
    P.oldVertex M z name ((graph (P.record M z name) (P.pairing M z name)).vertex e b) =
      M.graph.vertex (P.oldEdge M z name e) b := by
  let d := namedDarts (P.record M z name) (P.pairing M z name) (e,b)
  rw [← namedDarts_owner (P.record M z name) (P.pairing M z name) (e,b)]
  exact (actual_owner M (P.vertexAt name d.1.1) ⟨d.1.2,d.2⟩).symm.trans
    (congrArg (fun q : E × Bool => M.graph.vertex q.1 q.2) (P.read_wire M z name e b))

variable [Fintype J]

def root := (P.oldVertex M z name).symm M.root

omit [Fintype J] in
theorem connected : (graph (P.record M z name) (P.pairing M z name)).ConnectedFrom (P.root M z name) := by
  let f := P.oldVertex M z name
  let g := P.oldEdge M z name
  intro v
  rw [← f.symm_apply_apply v]
  apply Relation.ReflTransGen.lift f.symm _ _ _ (M.connected _)
  rintro x y ⟨e,b,rfl,rfl⟩
  have hv (b : Bool) : f.symm (M.graph.vertex e b) =
      (graph (P.record M z name) (P.pairing M z name)).vertex (g.symm e) b := by
    apply f.injective
    rw [f.apply_symm_apply, P.old_incidence]
    exact congrArg (M.graph.vertex · b) (g.apply_symm_apply e).symm
  exact ⟨g.symm e,b,(hv b).symm,(hv (!b)).symm⟩

/-- Gluing all canonical old records recovers the original rooted, oriented,
port-numbered map. -/
def oldIso :
    (asMap (P.record M z name) (P.pairing M z name) (P.root M z name) (P.connected M z name)).Iso M where
  vertex := P.oldVertex M z name
  edge := P.oldEdge M z name
  incidence := P.old_incidence M z name
  root := (P.oldVertex M z name).apply_symm_apply _
  number e b := by
    let d := namedDarts (P.record M z name) (P.pairing M z name) (e,b)
    have hd := P.read_wire M z name e b
    have hs := actual_slot M (P.vertexAt name d.1.1) ⟨d.1.2,d.2⟩
    rw [asMap_portNumber]
    exact hs.symm.trans (congrArg (fun q : E × Bool => M.portNumber q.1 q.2) hd)

theorem oldIso_label (v) :
    labels (P.record M z name) v = z ((P.oldIso M z name).vertex v) := rfl

end Partition
end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementOldRoot
section
/-! # Root and connectivity of the expanded old map

The unique mark on the smaller map identifies a single decoded tree occurrence.
In that copy, the saved old root flags identify one vertex. Connectivity of the
smaller map projects to the decoded occurrence graph and lifts through the
connected old records.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph

namespace StubPairing

/-- Change only the local names of the boundary stubs. This allows the decoder
and the old record to present the very same stubs by equivalent finite types. -/
def renameStubs {C : Type} {S D : C → Type} (p : StubPairing S) (stub : ∀ c, S c ≃ D c) :
    StubPairing D where
  Wire := p.Wire
  ends := p.ends.trans (Equiv.sigmaCongrRight stub)
  cross := p.cross

end StubPairing

namespace ReplacementTemplate

variable {V E J I : Type} {T : J → ReplacementTemplate.{0,0,0}} {H : PortGraph V E}
    {num : H.FourPortNumbering} {slot : Numbering T} {z : V → Σ j, (T j).Role}
    {patchId : J → I} {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
    (hv : ∀ v, VertexTest T num slot z v)
    (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))

section Connectivity
variable [Fintype E] [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]

/-- The accepted smaller map connects all decoded occurrences. -/
theorem decoded_occurrences_connected (r : V) (hconn : H.ConnectedFrom r) :
    (decodedPairing hv he).occurrenceGraph.ConnectedFrom (vertexEquiv hv he r).1 := by
  apply (decodedPairing hv he).occurrence_connected (treePiece (T := T) (z := z)) _
    (fun c => ⟨(T c.1).root⟩)
  intro y
  obtain ⟨v,rfl⟩ := (vertexEquiv hv he).surjective y
  apply Relation.ReflTransGen.lift (vertexEquiv hv he) _ _ _ (hconn v)
  rintro a b ⟨e,k,rfl,rfl⟩
  exact ⟨decodedEdge hv he e,k,(decoded_incidence hv he e k).symm,(decoded_incidence hv he e (!k)).symm⟩

end Connectivity

variable {A : Type} {K : ℕ} (record : J → PatchRecord K A)

/-- At every copy of a record containing an old root, precisely its designated
tree role carries the new root flag. A record without an old root marks no role. -/
def recordMark (chosen : ∀ j, (T j).Role) (a : Σ j, (T j).Role) : Prop :=
  (∃ i, ((record a.1).shape.typeAt i).root = true) ∧ a.2 = chosen a.1

abbrev oldRecords (c : Copies (T := T) z) := record c.1

/-- The boundary pairing for expansion, with the original stub names. -/
def recordPairing [Fintype E] (stub : ∀ j, (T j).Stub ≃ (record j).shape.Stub) :
    StubPairing (fun c : Copies (T := T) z => (oldRecords record c).shape.Stub) :=
  (decodedPairing hv he).renameStubs (fun c => stub c.1)

private theorem connectedFrom_of_underlying {W D : Type*} (G : PortGraph W D)
    (h : (PlanarPatch.underlying G.tail G.head).Connected) (w : W) : G.ConnectedFrom w := by
  intro u
  have walk := (SimpleGraph.reachable_iff_reflTransGen w u).mp (h.preconnected w u)
  induction walk with
  | refl => exact .refl
  | tail _ hadj ih =>
    obtain ⟨_, e, ⟨ht,hh⟩ | ⟨hh,ht⟩⟩ := hadj
    · exact ih.tail ⟨e,false,ht,hh⟩
    · exact ih.tail ⟨e,true,ht,hh⟩

variable (chosen : ∀ j, (T j).Role) (r : V)
  (checked : ∀ v, recordMark record chosen (z v) ↔ v = r)

include checked in
private theorem marked_iff_at_decoded (x : (c : Copies (T := T) z) × (T c.1).Role) :
    recordMark record chosen ⟨x.1.1,x.2⟩ ↔ x = vertexEquiv hv he r := by
  obtain ⟨v,rfl⟩ := (vertexEquiv hv he).surjective x
  rw [vertexEquiv_role, checked, (vertexEquiv hv he).injective.eq_iff]

variable {L : Type*} {readName : A → ℕ} {id : A → L}
    {vertex : MapType → A → Prop} {edge : Fin 4 → Fin 4 → A → A → Prop}
    (valid : ∀ c : Copies (T := T) z, (record c.1).Valid readName id vertex edge)

include checked valid in
/-- The old root is recovered from the type test of the smaller root and the
at-most-one-root test on each old record. Its occurrence is the occurrence
of the smaller root, a fact used when lifting paths. -/
theorem exists_old_root :
    ∃ old : StubPairing.Vertex (fun c : Copies (T := T) z => (record c.1).toPiece),
      old.1 = (vertexEquiv hv he r).1 ∧
      ∀ v : StubPairing.Vertex (fun c : Copies (T := T) z => (record c.1).toPiece),
        ((record v.1.1).shape.typeAt v.2).root = true ↔ v = old := by
  let a := vertexEquiv hv he r
  have mark := (marked_iff_at_decoded hv he record chosen r checked a).mpr rfl
  obtain ⟨i, hi⟩ := mark.1
  refine ⟨⟨a.1,i⟩,rfl,?_⟩
  rintro ⟨c,k⟩
  refine ⟨fun hk => ?_, fun h => ?_⟩
  · have marked : recordMark record chosen ⟨c.1,chosen c.1⟩ := ⟨⟨k,hk⟩,rfl⟩
    have equal := (marked_iff_at_decoded hv he record chosen r checked ⟨c,chosen c.1⟩).mp marked
    obtain rfl : c = a.1 := congrArg Sigma.fst equal
    exact congrArg (Sigma.mk a.1) ((valid a.1).uniqueRoot k i hk hi)
  · exact h.symm ▸ hi

private local instance (priority := high) : DecidableEq (Copies (T := T) z) := Classical.decEq _

variable (stub : ∀ j, (T j).Stub ≃ (record j).shape.Stub)

variable [Fintype E] [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]

include checked valid in
/-- The decoded old graph has exactly one choice of root consistent with all
of the saved root flags, and all its vertices are connected to that root.
These are the two hypotheses consumed by `PatchRecord.asMap` and its type
and certificate checks. -/
theorem unique_old_root_connected (hconn : H.ConnectedFrom r) :
    ∃! old : StubPairing.Vertex (fun c : Copies (T := T) z => (record c.1).toPiece),
      ((recordPairing hv he record stub).assemble (fun c => (record c.1).toPiece)).ConnectedFrom old ∧
      ∀ v : StubPairing.Vertex (fun c : Copies (T := T) z => (record c.1).toPiece),
        ((record v.1.1).shape.typeAt v.2).root = decide (v = old) := by
  obtain ⟨⟨c,i⟩,hc,flag⟩ := exists_old_root hv he record chosen r checked valid
  let C := recordPairing hv he record stub
  change c = (vertexEquiv hv he r).1 at hc
  have hocc : C.occurrenceGraph.ConnectedFrom c := by
    rw [hc]
    exact decoded_occurrences_connected hv he r hconn
  have pieces (c : Copies (T := T) z) : ∃ v, (record c.1).toPiece.graph.ConnectedFrom v :=
    ⟨⟨0,(record c.1).shape.positive⟩,connectedFrom_of_underlying _ (valid c).connected _⟩
  refine ⟨⟨c,i⟩, ⟨C.assemble_connected _ i hocc pieces, fun v => ?_⟩, ?_⟩
  · exact Bool.eq_iff_iff.mpr ((flag v).trans decide_eq_true_iff.symm)
  · intro old hold
    apply (flag old).mp
    simp [hold.2 old]

/-- Replace the tree template stub name by the corresponding old recorded name. -/
def recordedStub (s : Σ j, (T j).Stub) : Σ j, (record j).shape.Stub :=
  ⟨s.1,stub s.1 s.2⟩

include checked in
/-- Expanding an accepted smaller map yields a rooted old map passing the saved
map-label verifier. The hypotheses relating the catalogue stubs to the old
ones are local direction and old edge tests. -/
theorem exists_passing_old_map [Fintype (Copies (T := T) z)]
    (hconn : H.ConnectedFrom r) (tests : MapLabelTests A)
    (oldValid : ∀ c : Copies (T := T) z, (record c.1).Valid readName id tests.vertex tests.edge)
    (directed : ∀ j (s : (T j).Stub), (stub j s).val.side = (T j).direction s)
    (oldCheck : ∀ a b, oldEdge a b →
      PatchRecord.stubTest record tests (recordedStub record stub a) (recordedStub record stub b)) :
    let R := oldRecords (z := z) record
    let C := recordPairing hv he record stub
    ∃ (old : PatchRecord.vertices R) (conn : (PatchRecord.graph R C).ConnectedFrom old),
      tests.Pass (PatchRecord.asMap R C old conn) (PatchRecord.labels R) ∧
        ∀ v, (PatchRecord.asMap R C old conn).typeAt v = (R v.1).shape.typeAt v.2 := by
  let R := oldRecords (z := z) record
  let C := recordPairing hv he record stub
  obtain ⟨old, ⟨conn, hr⟩, _⟩ :=
    unique_old_root_connected hv he record chosen r checked oldValid stub hconn
  have orient (e : C.Wire) (b : Bool) : (C.ends (e,b)).2.val.side = b := by
    let s := endsEquiv hv he (e,b)
    exact (directed s.1.1 s.2).trans (stub_direction hv he e b)
  refine ⟨old,conn,PatchRecord.asMap_pass R C orient old conn hr tests readName id oldValid ?_,
    PatchRecord.asMap_typeAt R C orient old conn hr⟩
  intro e
  exact oldCheck _ _ (all_external_old_tests hv he e)

end ReplacementTemplate
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarPatchRecordIso
section
/-! # Equality of canonically sorted patch records -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {A : Type*} {K : ℕ}

/-- Sorted slots remove the freedom to rename vertices. The recorded type,
label and actual mate at each numbered port therefore determine the entire
record. The argument also applies when a compared pair of records has
a priori different dependent dart types. -/
theorem eq_of_congr (R S : PatchRecord K A) (v : R.shape.Vertex ≃ S.shape.Vertex)
    (hv : StrictMono v) (t : ∀ i, R.shape.typeAt i = S.shape.typeAt (v i))
    (l : ∀ i, R.label i = S.label (v i)) (d : R.shape.Dart → S.shape.Dart)
    (owner : ∀ p, (d p).1 = v p.1) (number : ∀ p, (d p).2.val = p.2.val)
    (opposite : ∀ p, d (R.shape.opposite p) = S.shape.opposite (d p)) : R = S := by
  rcases R with ⟨⟨n,hn,θ,o,_,_⟩,z⟩
  rcases S with ⟨⟨m,hm,θ',o',_,_⟩,z'⟩
  have hnm : n = m := Fin.ext (by simpa only [PatchShape.Vertex, Fintype.card_fin] using Fintype.card_congr v)
  subst m
  have hi : ∀ i, v i = i := congrFun hv.eq_id
  have ht : θ = θ' := funext fun i => (t i).trans (congrArg θ' (hi i))
  subst θ'
  have hd (p : PatchDart θ) : d p = p := by
    obtain ⟨i,j⟩ := p
    have h₁ := (owner ⟨i,j⟩).trans (hi i)
    have h₂ := number ⟨i,j⟩
    generalize hh : d ⟨i,j⟩ = q at h₁ h₂ ⊢
    obtain ⟨i',j'⟩ := q
    change i' = i at h₁
    subst i'
    exact congrArg (Sigma.mk i) (Fin.ext h₂)
  have hO : o = o' := Equiv.ext fun p => (hd (o p)).symm.trans ((opposite p).trans (congrArg o' (hd p)))
  have hZ : z = z' := funext fun i => (l i).trans (congrArg z' (hi i))
  subst o'
  subst z'
  rfl

variable {V E W D : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {M : RootedMap V E} {H : RootedMap W D}

/-- The incident vertex and its local number determine an oriented dart,
including in the presence of loops. -/
theorem dart_ext (M : RootedMap V E) (p q : E × Bool)
    (hv : M.graph.vertex p.1 p.2 = M.graph.vertex q.1 q.2)
    (hs : M.portNumber p.1 p.2 = M.portNumber q.1 q.2) : p = q :=
  port_ext ⟨p,rfl⟩ ⟨q,rfl⟩ hv hs
where
  port_ext {v w : V} (p : M.graph.Port v) (q : M.graph.Port w) (hv : v = w)
      (hs : (M.num _ p).val = (M.num _ q).val) : p.val = q.val := by
    subst w
    exact congrArg Subtype.val ((M.num _).injective (Fin.ext hs))

/-- Transport a record to another named presentation of the same labelled
patch. The two canonically sorted records agree literally. -/
theorem extract_iso (f : M.Iso H) {P : Finset V} {Q : Finset W}
    (hPQ : ∀ x, x ∈ P ↔ f.vertex x ∈ Q) (name : V ↪ ℕ) (name' : W ↪ ℕ)
    (hnm : ∀ x, name x = name' (f.vertex x)) (z : V → A) (z' : W → A)
    (hl : ∀ x, z x = z' (f.vertex x))
    (hp : P.Nonempty) (hpK : P.card ≤ K) (hq : Q.Nonempty) (hqK : Q.card ≤ K) :
    extract M z P name hp hpK = extract H z' Q name' hq hqK := by
  let s := slots P name
  let t := slots Q name'
  let v := (slotOrder P name).trans ((f.vertex.subtypeEquiv hPQ).trans (slotOrder Q name').symm)
  have ho (i) : t (v i) = f.vertex (s i) :=
    congrArg Subtype.val ((slotOrder Q name').apply_symm_apply _)
  have hm : StrictMono v := by
    intro i j hij
    apply (slotOrder_strict Q name').lt_iff_lt.mp
    change name' (t (v i)) < name' (t (v j))
    rw [ho,ho,← hnm,← hnm]
    exact slotOrder_strict P name hij
  have ht (i) : M.typeAt (s i) = H.typeAt (t (v i)) := (UniformDecorations.typeAt_iso f _).trans (congrArg H.typeAt (ho i).symm)
  let d : PatchDart (fun i => M.typeAt (s i)) ≃ PatchDart (fun i => H.typeAt (t i)) :=
    Equiv.sigmaCongr v (fun i => finCongr (congrArg (fun a : MapType => a.degree.val) (ht i)))
  let a := f.edge.prodCongr (Equiv.refl Bool)
  have ha (p) : actual H t (d p) = a (actual M s p) := by
    apply dart_ext H
    · exact (actual_owner H t (d p)).trans ((ho p.1).trans
        ((congrArg f.vertex (actual_owner M s p).symm).trans (f.incidence _ _)))
    · have h₁ := actual_slot H t (d p)
      have h₂ := actual_slot M s p
      exact h₁.trans (h₂.symm.trans (f.number _ _))
  have hcross (p) : a (cross p) = cross (a p) := rfl
  apply eq_of_congr _ _ v hm ht (fun i => (hl _).trans (congrArg z' (ho i).symm)) d (fun _ => rfl) (fun _ => rfl)
  intro p
  change PatchDart (fun i => M.typeAt (s i)) at p
  change d (partner M s p) = partner H t (d p)
  by_cases hp : partner M s p = p
  · rw [hp]
    apply Eq.symm
    apply (partner_fixed_iff H t _).mpr
    rintro ⟨q,hq⟩
    apply (partner_fixed_iff M s _).mp hp
    refine ⟨d.symm q, a.injective ?_⟩
    rw [← ha, d.apply_symm_apply, hcross, ← ha, hq]
  · apply Eq.symm
    apply partner_of_internal
    rw [ha, actual_partner M s hp, hcross, ← ha]

/-- Reading a labelled presentation of the internal pairs and stubs gives
the original record. The hypotheses refer to actual darts in the ambient map.
-/
theorem extract_presented (M : RootedMap V E) (z : V → A) (R : PatchRecord K A)
    (P : Finset V) (name : V ↪ ℕ) (hn : P.Nonempty) (hk : P.card ≤ K)
    (x : R.shape.Vertex ≃ ↥P) (sorted : StrictMono (fun i => name (x i).val))
    (types : ∀ i, M.typeAt (x i).val = R.shape.typeAt i)
    (labels : ∀ i, z (x i).val = R.label i) (port : R.shape.Dart → E × Bool)
    (owner : ∀ p, M.graph.vertex (port p).1 (port p).2 = (x p.1).val)
    (number : ∀ p, M.portNumber (port p).1 (port p).2 = p.2.val)
    (stub : ∀ p, R.shape.opposite p = p →
      M.graph.vertex (cross (port p)).1 (cross (port p)).2 ∉ P)
    (inside : ∀ p, R.shape.opposite p ≠ p → port (R.shape.opposite p) = cross (port p)) :
    extract M z P name hn hk = R := by
  let s := slots P name
  let v := x.trans (slotOrder P name).symm
  have ho (i) : s (v i) = (x i).val := congrArg Subtype.val ((slotOrder P name).apply_symm_apply _)
  have hm : StrictMono v := by
    intro i j hij
    apply (slotOrder_strict P name).lt_iff_lt.mp
    change name (s (v i)) < name (s (v j))
    rw [ho,ho]
    exact sorted hij
  have ht (i) : R.shape.typeAt i = M.typeAt (s (v i)) := (types i).symm.trans (congrArg M.typeAt (ho i).symm)
  let d : R.shape.Dart ≃ PatchDart (fun i => M.typeAt (s i)) :=
    Equiv.sigmaCongr v (fun i => finCongr (congrArg (fun a : MapType => a.degree.val) (ht i)))
  have ha (p) : actual M s (d p) = port p := dart_ext M _ _
    ((actual_owner M s (d p)).trans ((ho p.1).trans (owner p).symm))
    ((actual_slot M s (d p)).trans (number p).symm)
  symm
  apply eq_of_congr _ _ v hm ht (fun i => (labels i).symm.trans (congrArg z (ho i).symm))
    d (fun _ => rfl) (fun _ => rfl)
  intro p
  change d (R.shape.opposite p) = partner M s (d p)
  by_cases hp : R.shape.opposite p = p
  · rw [hp]
    apply Eq.symm
    apply (partner_fixed_iff M s _).mpr
    intro h
    apply stub p hp
    rw [← ha p]
    exact (mem_slots_iff P name _).mp ((actual_range M s _).mp h)
  · apply Eq.symm
    exact partner_of_internal M s ((ha _).trans ((inside _ hp).trans (congrArg cross (ha p).symm)))

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.DecoratedMapClass
section
/-!
# Decorations on isomorphism classes of rooted maps

A presentation can carry a decoration of its vertices, or a choice of one
list index per certified patch. Transport along numbered rooted isomorphisms
makes either kind of choice into a family over maps. Rigidity identifies
isomorphism classes of decorated presentations with actual choices on one
representative of each underlying class.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace DecoratedMaps

open PortGraph
open scoped Classical BigOperators

universe u v

/-- Decorations and their transport under a change of names of the map. -/
structure Family (N : ℕ) where
  Label : MapRep N → Type u
  move : {A B : MapRep N} → A.map.Iso B.map → Label A ≃ Label B
  move_refl : ∀ (A) (a : Label A), move (.refl A.map) a = a
  move_trans : ∀ {A B C : MapRep N} (f : A.map.Iso B.map) (g : B.map.Iso C.map) (a : Label A),
    move (f.trans g) a = move g (move f a)

namespace Family

variable {N : ℕ} (L : Family.{u} N)

/-- A fully decorated named map. -/
abbrev Rep := (A : MapRep N) × L.Label A

/-- A decoration on the chosen representative of a bare map class. -/
abbrev Choices := (c : MapClass N) × L.Label c.out

/-- A map isomorphism also has to carry the decoration to the other one. -/
def IsIso (a b : L.Rep) : Prop := ∃ f : a.1.map.Iso b.1.map, L.move f a.2 = b.2

protected theorem IsIso.refl (a : L.Rep) : L.IsIso a a :=
  ⟨.refl a.1.map, L.move_refl a.1 a.2⟩

protected theorem IsIso.symm {a b : L.Rep} : L.IsIso a b → L.IsIso b a := by
  rintro ⟨f, he⟩
  refine ⟨f.symm, ?_⟩
  rw [← he, ← L.move_trans, Subsingleton.elim (f.trans f.symm) (.refl _)]
  exact L.move_refl _ _

protected theorem IsIso.trans {a b c : L.Rep} : L.IsIso a b → L.IsIso b c → L.IsIso a c := by
  rintro ⟨f,hf⟩ ⟨g,hg⟩
  exact ⟨f.trans g, (L.move_trans f g _).trans ((congrArg _ hf).trans hg)⟩

def isoSetoid : Setoid L.Rep where
  r := L.IsIso
  iseqv := ⟨IsIso.refl L, IsIso.symm L, IsIso.trans L⟩

abbrev Class := Quotient L.isoSetoid

def classOf (a : L.Rep) : L.Class := Quotient.mk L.isoSetoid a

private def forget : L.Class → MapClass N := Quotient.lift
  (fun a : L.Rep => Quotient.mk (MapRep.isoSetoid N) a.1)
  (fun _ _ ⟨f,_⟩ => Quotient.sound ⟨f⟩)

private def ofChoices (x : L.Choices) : L.Class := L.classOf ⟨x.1.out,x.2⟩

private theorem ofChoices_injective : Function.Injective L.ofChoices := by
  rintro ⟨c,a⟩ ⟨d,b⟩ he
  have hc : c = d := by
    have := congrArg L.forget he
    change Quotient.mk (MapRep.isoSetoid N) c.out = Quotient.mk _ d.out at this
    simpa only [Quotient.out_eq] using this
  subst d
  obtain ⟨f,hf⟩ := (Quotient.exact he : L.IsIso ⟨c.out,a⟩ ⟨c.out,b⟩)
  have ef : f = .refl _ := Subsingleton.elim _ _
  rw [ef, L.move_refl] at hf
  exact congrArg (Sigma.mk c) hf

private theorem ofChoices_surjective : Function.Surjective L.ofChoices := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    let c := Quotient.mk (MapRep.isoSetoid N) x.1
    obtain ⟨f⟩ := (MapClass.eq_iff_iso c.out x.1).mp c.out_eq
    refine ⟨⟨c,L.move f.symm x.2⟩, Quotient.sound ⟨f,?_⟩⟩
    rw [← L.move_trans, Subsingleton.elim (f.symm.trans f) (.refl _)]
    exact L.move_refl _ _

/-- Rigidity leaves one separate summand for every possible decoration of the
chosen representative. Different list indices are distinct choices. -/
def choicesEquivClass : L.Choices ≃ L.Class :=
  Equiv.ofBijective L.ofChoices ⟨L.ofChoices_injective,L.ofChoices_surjective⟩

@[simp] theorem choicesEquivClass_apply (x : L.Choices) :
    L.choicesEquivClass x = L.classOf ⟨x.1.out,x.2⟩ := rfl

instance [∀ A, Fintype (L.Label A)] : Fintype L.Class :=
  Fintype.ofEquiv _ L.choicesEquivClass

/-- Summation over decorated isomorphism classes counts the labels of each
bare representative with multiplicity one. -/
theorem sum_valid_classes {K : Type*} [AddCommMonoid K] [∀ A, Fintype (L.Label A)]
    (weight : L.Class → K) :
    (∑ c : MapClass N, ∑ a : L.Label c.out, weight (L.classOf ⟨c.out,a⟩)) =
      ∑ x : L.Class, weight x := by
  rw [← Fintype.sum_sigma']
  exact L.choicesEquivClass.sum_comp weight

variable {N' : ℕ} (T : Family.{v} N')

/-- Inverse constructions on named presentations descend as soon as they
respect isomorphisms and their two composites have the required
decoration-preserving isomorphisms. -/
def equivOfIsoForwardInverse (forward : L.Rep → T.Rep) (reverse : T.Rep → L.Rep)
    (hf : ∀ a b, L.IsIso a b → T.IsIso (forward a) (forward b))
    (hr : ∀ a b, T.IsIso a b → L.IsIso (reverse a) (reverse b))
    (left : ∀ a, L.IsIso (reverse (forward a)) a)
    (right : ∀ b, T.IsIso (forward (reverse b)) b) :
    L.Class ≃ T.Class where
  toFun := Quotient.map forward hf
  invFun := Quotient.map reverse hr
  left_inv x := Quotient.inductionOn x (fun a => Quotient.sound (left a))
  right_inv y := Quotient.inductionOn y (fun b => Quotient.sound (right b))

/-- Reindex the actual finite sums over map classes and choices, using
pointwise contraction preservation on named presentations. -/
theorem sum_forward_reverse {K : Type*} [AddCommMonoid K]
    [∀ A, Fintype (L.Label A)] [∀ B, Fintype (T.Label B)]
    (forward : L.Rep → T.Rep) (reverse : T.Rep → L.Rep)
    (hf : ∀ a b, L.IsIso a b → T.IsIso (forward a) (forward b))
    (hr : ∀ a b, T.IsIso a b → L.IsIso (reverse a) (reverse b))
    (left : ∀ a, L.IsIso (reverse (forward a)) a)
    (right : ∀ b, T.IsIso (forward (reverse b)) b)
    (u : L.Class → K) (v : T.Class → K)
    (preserve : ∀ a, u (L.classOf a) = v (T.classOf (forward a))) :
    (∑ c : MapClass N, ∑ a : L.Label c.out, u (L.classOf ⟨c.out,a⟩)) =
    ∑ c : MapClass N', ∑ b : T.Label c.out, v (T.classOf ⟨c.out,b⟩) := by
  rw [L.sum_valid_classes, T.sum_valid_classes]
  apply Fintype.sum_equiv (L.equivOfIsoForwardInverse T forward reverse hf hr left right)
  intro x
  induction x using Quotient.inductionOn with
  | _ a => exact preserve a

end Family

open UniformDecorations

variable {K : Type*} {s h : ℕ}

/-- The concrete family of vertex decorations that pass the local tests.
The vertex numbering is transported along the map isomorphism. -/
def validFamily (S : Spec K s h) (N : ℕ) : Family N where
  Label A := {d : Fin A.vertexCount.val → Bits h // S.Valid (view A.map) d}
  move {A B} f :=
    { toFun d := ⟨d.val ∘ f.vertex.symm, (S.valid_iso f d.val _ (by simp)).mp d.property⟩
      invFun d := ⟨d.val ∘ f.vertex, (S.valid_iso f _ d.val (fun _ => rfl)).mpr d.property⟩
      left_inv := fun d => Subtype.ext (by funext v; simp)
      right_inv := fun d => Subtype.ext (by funext v; simp) }
  move_refl _ _ := rfl
  move_trans _ _ _ := rfl

instance (S : Spec K s h) (N : ℕ) (A : MapRep N) :
    Fintype ((validFamily S N).Label A) :=
  inferInstanceAs (Fintype {d : Fin A.vertexCount.val → Bits h // S.Valid (view A.map) d})

variable [CommSemiring K] (S : Spec K s h)

/-- The scalar attached to a decorated isomorphism class. -/
def weight {N : ℕ} : (validFamily S N).Class → K :=
  Quotient.lift (fun x : (validFamily S N).Rep =>
    S.decoratedContraction (view x.1.map) x.2.val) (by
      rintro a b ⟨f,hf⟩
      apply S.decoratedContraction_iso f
      intro v
      have := congrFun (congrArg Subtype.val hf) (f.vertex v)
      change (a.2.val ∘ f.vertex.symm) (f.vertex v) = b.2.val (f.vertex v) at this
      simpa using this.symm)

/-- The encoded table functional is exactly the sum over decorated map classes. -/
theorem Z_eq_sum_valid_classes (N : ℕ) :
    Z N (width s h) S.compiled = ∑ q : (validFamily S N).Class, weight S q := by
  rw [S.Z_compiled, ← Family.sum_valid_classes]
  apply Finset.sum_congr rfl
  intro c _
  symm
  let incl : (validFamily S N).Label c.out → (Fin c.out.vertexCount.val → Bits h) := Subtype.val
  apply Fintype.sum_of_injective incl Subtype.val_injective
  · intro d hd
    apply ite_eq_right
    exact fun hv => hd ⟨⟨d,hv⟩,rfl⟩
  · intro d
    change S.decoratedContraction (view c.out.map) d.val = _
    simp only [incl, d.property, ite_true]

end DecoratedMaps

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.MapLabelTestsIso
section
/-! # Invariance of local label tests under map isomorphisms -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PortGraph.MapLabelTests

variable {A V E W D : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {M : RootedMap V E} {H : RootedMap W D}

/-- Transporting the vertex labels through a rooted map isomorphism preserves
the vertex tests and both ordered ports of every edge test. -/
theorem pass_iso (T : MapLabelTests A) (f : M.Iso H) (z : V → A) (z' : W → A)
    (same : ∀ v, z v = z' (f.vertex v)) : T.Pass M z ↔ T.Pass H z' := by
  have slot (e : E) (b : Bool) :
      M.slots _ ⟨(e,b),rfl⟩ = H.slots _ ⟨(f.edge e,b),rfl⟩ :=
    Fin.ext (f.number e b)
  have tail (e : E) : f.vertex (M.graph.tail e) = H.graph.tail (f.edge e) :=
    f.incidence e false
  have head (e : E) : f.vertex (M.graph.head e) = H.graph.head (f.edge e) :=
    f.incidence e true
  unfold Pass
  rw [← f.vertex.forall_congr_right, ← f.edge.forall_congr_right]
  simp only [UniformDecorations.typeAt_iso f, same, slot, tail, head]

end PortGraph.MapLabelTests

end SpectralBooks
end LinearAlgebra
end OAI
end
