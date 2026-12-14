-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib

-- SOURCE OAI.Geometry.HyperbolicGroups.IntegralCellularBoundary
section
namespace OAI

section


/-!
Integral chains for a polygon incidence system, with all lifted edges independent.
This is the algebraic cellular boundary needed for the source's cycle producer.
It does not identify these chains with a topological homology theory.
-/
noncomputable section
namespace HyperbolicObstruction
namespace IntegralIncidence

variable {E V G C : Type*} [Group G]

/-- Formal dart reversal. Loop edges and parallel indexed edges remain distinct. -/
def reverse (e : E × Bool) : E × Bool := (e.1, !e.2)

@[simp] theorem reverse_reverse (e : E × Bool) : reverse (reverse e) = e := by
  rcases e with ⟨e,b⟩; cases b <;> rfl

variable (start : E × Bool → V) (voltage : E × Bool → G)

def liftedStart (e : G × (E × Bool)) : G × V := (e.1, start e.2)
def liftedReverse (e : G × (E × Bool)) : G × (E × Bool) :=
  (e.1 * voltage e.2, reverse e.2)

variable (hv : ∀ e, voltage (reverse e) = (voltage e)⁻¹)

include hv in
@[simp] theorem liftedReverse_reverse (e : G × (E × Bool)) :
    liftedReverse voltage (liftedReverse voltage e) = e := by
  apply Prod.ext
  · simp [liftedReverse, hv]
  · exact reverse_reverse e.2

/-- Signed contribution of a lifted dart to the free integral edge module.
A negative dart is indexed at the start of its *positive* reverse. -/
def edgeChain (e : G × (E × Bool)) : (G × E) →₀ ℤ :=
  if e.2.2 then Finsupp.single (e.1,e.2.1) 1
  else -Finsupp.single (e.1 * voltage e.2,e.2.1) 1

include hv in
@[simp] theorem edgeChain_reverse (e : G × (E × Bool)) :
    edgeChain voltage (liftedReverse voltage e) = -edgeChain voltage e := by
  rcases e with ⟨g,e,b⟩
  have ht : voltage (e,false) = (voltage (e,true))⁻¹ := hv (e,true)
  cases b <;> simp [edgeChain,liftedReverse,reverse,ht]

/-- The boundary of a positive lifted edge. -/
def edgeBoundary (e : G × E) : (G × V) →₀ ℤ :=
  Finsupp.single (e.1 * voltage (e.2,true),start (e.2,false)) 1 -
    Finsupp.single (e.1,start (e.2,true)) 1

def d₁ : ((G × E) →₀ ℤ) →ₗ[ℤ] ((G × V) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (edgeBoundary start voltage)

include hv in
lemma boundary_edgeChain (e : G × (E × Bool)) :
    d₁ start voltage (edgeChain voltage e) =
      Finsupp.single (liftedStart start (liftedReverse voltage e)) 1 -
        Finsupp.single (liftedStart start e) 1 := by
  rcases e with ⟨g,e,b⟩
  have hf : voltage (e,true) = (voltage (e,false))⁻¹ := hv (e,false)
  cases b <;>
    simp [d₁,edgeChain,edgeBoundary,liftedStart,liftedReverse,reverse,hf]

/-- An indexed polygonal attaching system, before topological realization. -/
structure Polygons (E V C : Type*) where
  start : E × Bool → V
  size : C → ℕ
  positive : ∀ c, 0 < size c
  side : (c : C) → Fin (size c) → E × Bool
  closed : ∀ c i, start (side c (finRotate _ i)) = start (reverse (side c i))

lemma group_prefix_rotate {G : Type*} [Group G] {m : ℕ} (p : Fin m → G)
    (hp : (List.ofFn p).prod = 1) (i : Fin m) :
    ((List.ofFn p).take ((finRotate m i).val)).prod =
      ((List.ofFn p).take i.val).prod * p i := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hs := List.prod_take_succ (List.ofFn p) i.val (by simpa only [List.length_ofFn] using i.isLt)
    have he : (List.ofFn p)[i.val] = p i := List.getElem_ofFn (by simpa only [List.length_ofFn] using i.isLt)
    rw [he] at hs
    by_cases hi : i = Fin.last m
    · subst i
      rw [finRotate_apply,Fin.val_add_one,ite_eq_left rfl]
      have hlen : (Fin.last m).val + 1 = (List.ofFn p).length := by simp only [Fin.val_last,List.length_ofFn]
      rw [hlen,List.take_length,hp] at hs
      simpa only [List.take_zero,List.prod_nil] using hs
    · rw [finRotate_apply,Fin.val_add_one,ite_eq_right hi]
      exact hs


end IntegralIncidence
end HyperbolicObstruction
end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Polygons
section
namespace OAI

section
noncomputable section
namespace HyperbolicObstruction
namespace IntegralIncidence
variable {E V G C : Type*} [Group G]
variable (start : E × Bool → V) (voltage : E × Bool → G)
variable (hv : ∀ e, voltage (reverse e) = (voltage e)⁻¹)

namespace Polygons
variable (B : Polygons E V C)

/-- Basing a lift at the first boundary vertex fixes every corner lift. -/
def offset (c : C) (i : Fin (B.size c)) : G :=
  ((List.ofFn (fun j => voltage (B.side c j))).take i.val).prod

def liftedSide (c : G × C) (i : Fin (B.size c.2)) : G × (E × Bool) :=
  (c.1 * B.offset voltage c.2 i, B.side c.2 i)

def faceBoundary (c : G × C) : (G × E) →₀ ℤ :=
  ∑ i, edgeChain voltage (B.liftedSide voltage c i)

def d₂ : ((G × C) →₀ ℤ) →ₗ[ℤ] ((G × E) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (B.faceBoundary voltage)

variable (hc : ∀ c, (List.ofFn (fun i => voltage (B.side c i))).prod = 1)

include hc in
lemma offset_next (c : C) (i : Fin (B.size c)) :
    B.offset voltage c (finRotate _ i) = B.offset voltage c i * voltage (B.side c i) :=
  group_prefix_rotate _ (hc c) i

include hc in
lemma liftedSide_closed (c : G × C) (i : Fin (B.size c.2)) :
    liftedStart B.start (B.liftedSide voltage c (finRotate _ i)) =
      liftedStart B.start (liftedReverse voltage (B.liftedSide voltage c i)) := by
  apply Prod.ext
  · exact (congrArg (c.1 * ·) (B.offset_next voltage hc c.2 i)).trans
      (mul_assoc _ _ _).symm
  · exact B.closed c.2 i

include hv hc in
lemma boundary_faceBoundary (c : G × C) :
    d₁ B.start voltage (B.faceBoundary voltage c) = 0 := by
  simp only [faceBoundary,map_sum,boundary_edgeChain _ _ hv]
  have he (i : Fin (B.size c.2)) := B.liftedSide_closed voltage hc c i
  simp_rw [← he]
  rw [Finset.sum_sub_distrib]
  have hsum := Equiv.sum_comp (finRotate (B.size c.2))
    (fun i => Finsupp.single (liftedStart B.start (B.liftedSide voltage c i)) (1 : ℤ))
  rw [hsum,sub_self]

include hv hc in
/-- The independently indexed lifted integral incidence is a chain complex. -/
theorem boundary_boundary (z : (G × C) →₀ ℤ) :
    d₁ B.start voltage (B.d₂ voltage z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single c a =>
      simp only [d₂,Finsupp.linearCombination_single,map_smul]
      rw [B.boundary_faceBoundary voltage hv hc,smul_zero]

include hv hc in
lemma d₁_comp_d₂ : (d₁ B.start voltage).comp (B.d₂ voltage) = 0 := by
  apply LinearMap.ext
  intro z
  exact B.boundary_boundary voltage hv hc z

end Polygons
end IntegralIncidence
end HyperbolicObstruction
end
end

section

end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ClosedCoverGluing
section
namespace OAI

section


/-! Literal continuous gluing on locally finite closed covers. This is used for
cell-by-cell homotopies; it does not assume cell extensions exist. -/
noncomputable section
open scoped Topology unitInterval
namespace HyperbolicObstruction.ClosedCoverGluing
variable {J X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (S : J → Set X) (φ : ∀ j, C(S j,Y))
  (agree : ∀ i j x (hi : x ∈ S i) (hj : x ∈ S j), φ i ⟨x,hi⟩ = φ j ⟨x,hj⟩)
  (cover : ⋃ j, S j = Set.univ) (closed : ∀ j, IsClosed (S j))
  (finite : LocallyFinite S)

/-- Gluing is with the actual source topology, not a replacement quotient. -/
def glue : C(X,Y) where
  toFun := Set.liftCover S (fun j => φ j) agree cover
  continuous_toFun := by
    apply finite.continuous cover closed
    intro j
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (S j).domRestrict (Set.liftCover S (fun j => φ j) agree cover) = φ j := by
      funext x
      exact Set.liftCover_coe x
    rw [he]
    exact (φ j).continuous

@[simp] lemma glue_apply (j : J) (x : S j) :
    glue S φ agree cover closed finite x = φ j x := by
  change Set.liftCover S (fun j => φ j) agree cover x = φ j x
  exact Set.liftCover_coe x

lemma glue_eq (j : J) (x : X) (hx : x ∈ S j) :
    glue S φ agree cover closed finite x = φ j ⟨x,hx⟩ :=
  glue_apply S φ agree cover closed finite j ⟨x,hx⟩

/-- A homotopy prescribed continuously on each closed cell glues once the
literal formulas coincide on intersections. -/
def gluePrism (H : ∀ j, C(I × S j,Y))
    (ha : ∀ i j (t : I) x (hi : x ∈ S i) (hj : x ∈ S j),
      H i (t,⟨x,hi⟩) = H j (t,⟨x,hj⟩)) : C(I × X,Y) := by
  let T : J → Set (I × X) := fun j => Prod.snd ⁻¹' S j
  let ψ : ∀ j, C(T j,Y) := fun j =>
    { toFun tx := H j (tx.val.1,⟨tx.val.2,tx.property⟩)
      continuous_toFun := (H j).continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)) }
  have ht : ⋃ j, T j = Set.univ := by
    ext tx
    simpa only [Set.mem_iUnion,Set.mem_preimage,T,Set.mem_univ,iff_true] using
      Set.iUnion_eq_univ_iff.mp cover tx.2
  have hf : LocallyFinite T := finite.preimage_continuous continuous_snd
  exact glue T ψ (fun i j tx hi hj => ha i j tx.1 tx.2 hi hj) ht
    (fun j => (closed j).preimage continuous_snd) hf

lemma gluePrism_apply (H : ∀ j, C(I × S j,Y))
    (ha : ∀ i j (t : I) x (hi : x ∈ S i) (hj : x ∈ S j),
      H i (t,⟨x,hi⟩) = H j (t,⟨x,hj⟩)) (j : J) (t : I) (x : S j) :
    gluePrism S cover closed finite H ha (t,x) = H j (t,x) := by
  dsimp only [gluePrism]
  exact glue_eq _ _ _ _ _ _ j (t,(x : X)) x.property

end HyperbolicObstruction.ClosedCoverGluing
end
end

section

end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.CyclicTriangleBoundary
section
namespace OAI

section


/-! Integral boundary elimination for a collared fan triangulation of a
polygon. Independent lifted polygons may index `C`; there is no finite-cover
or coefficient-identification assumption. This is chain algebra, not a claim
of topological Hurewicz or cellular approximation. -/
noncomputable section
namespace HyperbolicObstruction.CyclicTriangleBoundary
attribute [local instance] Classical.propDecidable
variable {C A : Type*} (size : C → ℕ) (pos : ∀ c, 0 < size c)
abbrev Corner := (c : C) × Fin (size c)
abbrev Triangle := Corner size × Fin 3

def next (q : Corner size) : Corner size := ⟨q.1,finRotate _ q.2⟩
def first (c : C) : Triangle size := (⟨c,⟨0,pos c⟩⟩,0)
lemma first_injective : Function.Injective (first size pos) := by
  intro c d h
  exact congrArg (fun t : Triangle size => t.1.1) h

def collapse (z : Triangle size →₀ ℤ) : C →₀ ℤ :=
  Finsupp.comapDomain (first size pos) z (first_injective size pos).injOn

def expansionColumn (c : C) : Triangle size →₀ ℤ :=
  ∑ i : Fin (size c), ∑ j : Fin 3, Finsupp.single (⟨c,i⟩,j) 1

def expand : (C →₀ ℤ) →ₗ[ℤ] (Triangle size →₀ ℤ) :=
  Finsupp.linearCombination ℤ (expansionColumn size)

lemma expansionColumn_apply (c : C) (q : Corner size) (j : Fin 3) :
    expansionColumn size c (q,j) = if c = q.1 then 1 else 0 := by
  classical
  rcases q with ⟨d,i⟩
  by_cases h : c = d
  · subst d
    simp only [expansionColumn, Finsupp.finsetSum_apply, ite_true]
    change (∑ x : Fin (size c), ∑ k : Fin 3,
      (Finsupp.single ((⟨c,x⟩ : Corner size),k) (1 : ℤ)) (⟨c,i⟩,j)) = 1
    rw [Finset.sum_eq_single i]
    · simp [Finsupp.single_apply]
    · intro k hk hki
      simp [hki]
    · simp
  · simp only [expansionColumn,Finsupp.finsetSum_apply]
    have he (k : Fin (size c)) (l : Fin 3) : ((⟨c,k⟩ : Corner size),l) ≠ (⟨d,i⟩,j) :=
      fun hh => h (congrArg (fun t : Triangle size => t.1.1) hh)
    simp [he,h]

lemma expand_apply (x : C →₀ ℤ) (q : Corner size) (j : Fin 3) :
    expand size x (q,j) = x q.1 := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single c a =>
    simp only [expand,Finsupp.linearCombination_single,Finsupp.smul_apply,
      expansionColumn_apply,smul_eq_mul,Finsupp.single_apply]
    split_ifs <;> simp_all

lemma rotate_invariant_constant {m : ℕ} (hm : 0 < m) {B : Type*}
    (f : Fin m → B) (hf : ∀ i, f (finRotate m i) = f i) (i : Fin m) :
    f i = f ⟨0,hm⟩ := by
  cases m with
  | zero => omega
  | succ m =>
    induction i using Fin.induction with
    | zero => rfl
    | succ i hi =>
      have he : finRotate (m+1) i.castSucc = i.succ := by
        exact finRotate_of_lt i.isLt
      rw [←he,hf,hi]

/-- The three internal edge coordinates force every triangle in a lifted
polygon to have one common coefficient. -/
lemma expand_collapse (z : Triangle size →₀ ℤ)
    (diag : ∀ q, z (q,1) = z (q,0))
    (outer : ∀ q, z (q,2) = z (q,1))
    (radial : ∀ q, z (next size q,2) = z (q,2)) :
    expand size (collapse size pos z) = z := by
  apply Finsupp.ext
  rintro ⟨⟨c,i⟩,j⟩
  rw [expand_apply]
  change z (first size pos c) = z ((⟨c,i⟩ : Corner size),j)
  have hconstant := rotate_invariant_constant (pos c)
    (fun i => z ((⟨c,i⟩ : Corner size),2)) (fun i => radial ⟨c,i⟩) i
  have hj (q : Corner size) (k : Fin 3) : z (q,k) = z (q,2) := by
    fin_cases k
    · exact ((outer q).trans (diag q)).symm
    · exact (outer q).symm
    · rfl
  exact (hj _ 0).trans (hconstant.symm.trans (hj _ j).symm)

variable (edge : Corner size → A →₀ ℤ)

def polygonBoundary (c : C) : A →₀ ℤ := ∑ i, edge ⟨c,i⟩
def polygonD₂ : (C →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ) :=
  Finsupp.linearCombination ℤ (polygonBoundary size edge)
def graphPart : (Triangle size →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun t => if t.2 = 0 then edge t.1 else 0)

lemma graphPart_expand (x : C →₀ ℤ) :
    graphPart size edge (expand size x) = polygonD₂ size edge x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single c a =>
    simp [expand,Finsupp.linearCombination_single,expansionColumn,
      graphPart,map_sum,polygonD₂,polygonBoundary]

include pos in
/-- Full independent cycle elimination, not a scalar augmentation test. -/
lemma cycle_zero (hinj : Function.Injective (polygonD₂ size edge))
    (z : Triangle size →₀ ℤ)
    (graph : graphPart size edge z = 0)
    (diag : ∀ q, z (q,1) = z (q,0))
    (outer : ∀ q, z (q,2) = z (q,1))
    (radial : ∀ q, z (next size q,2) = z (q,2)) : z = 0 := by
  have hz := expand_collapse size pos z diag outer radial
  have hx : collapse size pos z = 0 := by
    apply hinj
    rw [map_zero,←graphPart_expand, hz,graph]
  rw [hx,map_zero] at hz
  exact hz.symm

/-- The previous boundary occurrence, within the same independent polygon. -/
def prev (q : Corner size) : Corner size := ⟨q.1,(finRotate _).symm q.2⟩

@[simp] lemma prev_next (q : Corner size) : prev size (next size q) = q := by
  rcases q with ⟨c,i⟩
  exact congrArg (fun j : Fin (size c) => (⟨c,j⟩ : Corner size))
    ((finRotate (size c)).symm_apply_apply i)
@[simp] lemma next_prev (q : Corner size) : next size (prev size q) = q := by
  rcases q with ⟨c,i⟩
  exact congrArg (fun j : Fin (size c) => (⟨c,j⟩ : Corner size))
    ((finRotate (size c)).apply_symm_apply i)

/-- Full oriented boundary in edge coordinates. The internal factors are,
respectively, radial, collar diagonal, outer and apex edges. Their indices
include the entire independent polygon index; no deck augmentation occurs.
The graph factor can itself be an arbitrary lifted-edge module. -/
def fullD₂ : (Triangle size →₀ ℤ) →ₗ[ℤ]
    ((A →₀ ℤ) × (Corner size → ℤ) × (Corner size → ℤ) ×
      (Corner size → ℤ) × (Corner size → ℤ)) where
  toFun z := (graphPart size edge z,
    (fun q => z (q,0) - z (prev size q,1)),
    (fun q => z (q,1) - z (q,0)),
    (fun q => z (q,2) - z (q,1)),
    (fun q => z (q,2) - z (prev size q,2)))
  map_add' z w := by
    ext <;> simp only [map_add,Finsupp.add_apply,Prod.fst_add,Prod.snd_add,Pi.add_apply] <;> ring
  map_smul' a z := by
    simp only [RingHom.id_apply]
    ext <;> simp [mul_sub]

include pos in
/-- Elimination of the actual collared-fan boundary equations. -/
lemma fullD₂_injective (hinj : Function.Injective (polygonD₂ size edge)) :
    Function.Injective (fullD₂ size edge) := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  have graph : graphPart size edge z = 0 := congrArg Prod.fst hz
  have diag (q) : z (q,1) = z (q,0) := by
    have h := congrArg (fun x => x.2.2.1 q) hz
    exact sub_eq_zero.mp h
  have outer (q) : z (q,2) = z (q,1) := by
    have h := congrArg (fun x => x.2.2.2.1 q) hz
    exact sub_eq_zero.mp h
  have radial (q) : z (next size q,2) = z (q,2) := by
    have h := congrArg (fun x => x.2.2.2.2 (next size q)) hz
    simpa only [fullD₂,LinearMap.coe_mk,AddHom.coe_mk,Prod.snd_zero,Pi.zero_apply,
      prev_next,sub_eq_zero] using h
  exact cycle_zero size pos edge hinj z graph diag outer radial

end HyperbolicObstruction.CyclicTriangleBoundary
end
end

section

end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.CyclicTriangleCochains
section
namespace OAI

section


/-! Explicit obstruction cochains for every individual collared-fan triangle. -/
noncomputable section
namespace HyperbolicObstruction.CyclicTriangleBoundary
attribute [local instance] Classical.propDecidable
variable {B : Type*} [AddCommGroup B]

def cyclePrimitive {m : ℕ} (f : Fin m → B) (i : Fin m) : B :=
  -(∑ j ∈ Finset.Iio i, f j)

lemma cyclePrimitive_difference {m : ℕ} (f : Fin m → B) (hf : ∑ i, f i = 0)
    (i : Fin m) : cyclePrimitive f i - cyclePrimitive f (finRotate m i) = f i := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    by_cases hi : i.val < m
    · have hn : (finRotate (m+1) i).val = i.val+1 := by
        simpa only using congrArg Fin.val (finRotate_of_lt hi)
      have he : Finset.Iio (finRotate (m+1) i) = insert i (Finset.Iio i) := by
        ext j
        simp only [Finset.mem_Iio,Finset.mem_insert,Fin.lt_def,Fin.ext_iff,hn]
        omega
      have hii : i ∉ Finset.Iio i := by simp
      simp only [cyclePrimitive,he,Finset.sum_insert hii]
      abel
    · have hil : i = Fin.last m := Fin.ext (by simp; omega)
      have he : Finset.univ = insert i (Finset.Iio i) := by
        ext j
        simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_Iio,Fin.lt_def,
          Fin.ext_iff,true_iff]
        have hj := j.isLt
        have hii := i.isLt
        omega
      have hh : f i + ∑ j ∈ Finset.Iio i, f j = 0 := by
        rw [he,Finset.sum_insert (by simp)] at hf
        exact hf
      have hz : finRotate (m+1) i = 0 := by rw [hil,finRotate_last]
      have he0 : Finset.Iio (0 : Fin (m+1)) = ∅ := by
        ext j; simp [Finset.mem_Iio]
      simp only [cyclePrimitive,hz,he0,Finset.sum_empty,neg_zero,sub_zero]
      exact (eq_neg_of_add_eq_zero_left hh).symm

variable {C E : Type*} (size : C → ℕ) (pos : ∀ c, 0 < size c)
  (edge : Corner size → E →₀ ℤ) (weight : Triangle size → B)
  (L : (E →₀ ℤ) →ₗ[ℤ] B)
  (hL : ∀ c, L (polygonBoundary size edge c) = ∑ i : Fin (size c), ∑ j : Fin 3, weight (⟨c,i⟩,j))

def triangleDiagonal (q : Corner size) : B := L (edge q) - weight (q,0)
def triangleOuter (q : Corner size) : B := triangleDiagonal size edge weight L q - weight (q,1)
def triangleIncrement (q : Corner size) : B :=
  weight (q,0) + weight (q,1) + weight (q,2) - L (edge q)
def triangleApex (q : Corner size) : B :=
  cyclePrimitive (fun i => triangleIncrement size edge weight L ⟨q.1,i⟩) q.2

include hL in
lemma triangleIncrement_sum (c : C) :
    ∑ i : Fin (size c), triangleIncrement size edge weight L ⟨c,i⟩ = 0 := by
  have hh := hL c
  simp only [polygonBoundary,map_sum] at hh
  simp only [triangleIncrement,Finset.sum_sub_distrib]
  rw [hh]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro i hi
  simp [Fin.sum_univ_succ,add_assoc]

include hL in
lemma triangleApex_difference (q : Corner size) :
    triangleApex size edge weight L q - triangleApex size edge weight L (next size q) =
      triangleIncrement size edge weight L q :=
  cyclePrimitive_difference _ (triangleIncrement_sum size edge weight L hL q.1) q.2

include hL in
/-- The literal oriented edge cochain has the given value on every triangle
boundary. Radial edges have zero value; all other edges are explicit. -/
theorem triangle_cochain_extension (q : Corner size) :
    L (edge q) - triangleDiagonal size edge weight L q = weight (q,0) ∧
    triangleDiagonal size edge weight L q - triangleOuter size edge weight L q = weight (q,1) ∧
    triangleOuter size edge weight L q + triangleApex size edge weight L q -
      triangleApex size edge weight L (next size q) = weight (q,2) := by
  constructor
  · simp only [triangleDiagonal]; abel
  constructor
  · simp only [triangleOuter]; abel
  · rw [add_sub_assoc,triangleApex_difference size edge weight L hL]
    simp only [triangleOuter,triangleDiagonal,triangleIncrement]
    abel

end HyperbolicObstruction.CyclicTriangleBoundary
end
end

section

end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.TriangleSquare
section
namespace OAI

section


/-! A literal closed triangle is the compact quotient of a square collapsing
only its upper edge. Continuous face homotopies therefore descend with their
three prescribed edge tracks. -/
noncomputable section
open scoped Topology unitInterval
open Topology
namespace HyperbolicObstruction.TriangleSquare
abbrev Triangle := { coords : Fin 3 → ℝ | (∀ index, 0 ≤ coords index) ∧ ∑ index, coords index = 1 }

lemma sum_coords (z : Triangle) : z.val 0 + z.val 1 + z.val 2 = 1 := by
  simpa [Fin.sum_univ_succ,add_assoc] using z.property.2
lemma coord_le_one (z : Triangle) (i : Fin 3) : z.val i ≤ 1 := by
  have h := sum_coords z
  have h0 := z.property.1 0
  have h1 := z.property.1 1
  have h2 := z.property.1 2
  fin_cases i <;> dsimp <;> linarith

instance : CompactSpace Triangle := by
  refine isCompact_iff_compactSpace.mp
    (IsCompact.of_isClosed_subset
      (isCompact_Icc : IsCompact (Set.Icc (0 : Fin 3 → ℝ) 1)) ?_ ?_)
  · change IsClosed ({ coords : Fin 3 → ℝ | ∀ index, 0 ≤ coords index } ∩
      { coords | ∑ index, coords index = 1 })
    apply IsClosed.inter
    · rw [Set.ofPred_forall]
      exact isClosed_iInter (fun index => isClosed_le continuous_const (continuous_apply index))
    · exact isClosed_eq (by fun_prop) continuous_const
  · intro coords property
    exact ⟨property.1, fun index => coord_le_one ⟨coords, property⟩ index⟩

def quotient : C(I × I,Triangle) where
  toFun z := ⟨![(1-(z.2:ℝ))*(1-(z.1:ℝ)),(1-(z.2:ℝ))*(z.1:ℝ),(z.2:ℝ)],by
    constructor
    · intro i; fin_cases i <;> dsimp
      · exact mul_nonneg (sub_nonneg.mpr z.2.property.2) (sub_nonneg.mpr z.1.property.2)
      · exact mul_nonneg (sub_nonneg.mpr z.2.property.2) z.1.property.1
      · exact z.2.property.1
    · simp [Fin.sum_univ_succ]; ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop

@[simp] lemma quotient_zero (x : I) : (quotient (x,0)).val = ![1-(x:ℝ),(x:ℝ),0] := by
  ext i; fin_cases i <;> simp [quotient]
@[simp] lemma quotient_left (y : I) : (quotient (0,y)).val = ![1-(y:ℝ),0,(y:ℝ)] := by
  ext i; fin_cases i <;> simp [quotient]
@[simp] lemma quotient_right (y : I) : (quotient (1,y)).val = ![0,1-(y:ℝ),(y:ℝ)] := by
  ext i; fin_cases i <;> simp [quotient]
@[simp] lemma quotient_one (x : I) : quotient (x,1) = quotient (0,1) := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [quotient]

lemma quotient_surjective : Function.Surjective quotient := by
  intro z
  let y : I := ⟨z.val 2,z.property.1 2,coord_le_one z 2⟩
  have hs := sum_coords z
  by_cases hy : z.val 2 = 1
  · have hz0 : z.val 0 = 0 := by linarith [z.property.1 0,z.property.1 1]
    have hz1 : z.val 1 = 0 := by linarith [z.property.1 0,z.property.1 1]
    refine ⟨(0,1),?_⟩
    apply Subtype.ext; ext i; fin_cases i <;> simp [quotient,hz0,hz1,hy]
  · have hp : 0 < 1-z.val 2 := sub_pos.mpr (lt_of_le_of_ne (coord_le_one z 2) hy)
    let x : I := ⟨z.val 1/(1-z.val 2),div_nonneg (z.property.1 1) hp.le,
      (div_le_one hp).mpr (by linarith [z.property.1 0])⟩
    have hx : (1-z.val 2)*(x:ℝ) = z.val 1 := by
      dsimp [x]; field_simp
    refine ⟨(x,y),?_⟩
    apply Subtype.ext
    ext i; fin_cases i <;> dsimp [quotient,y]
    · nlinarith
    · exact hx

lemma quotient_fiber {z z' : I × I} (h : quotient z = quotient z') :
    z.2 = z'.2 ∧ (z.1 = z'.1 ∨ z.2 = 1) := by
  have hy : z.2 = z'.2 := Subtype.ext (congrArg (fun p : Triangle => p.val 2) h)
  refine ⟨hy,?_⟩
  by_cases h1 : z.2 = 1
  · exact Or.inr h1
  left
  have hh := congrArg (fun p : Triangle => p.val 1) h
  change (1-(z.2:ℝ))*(z.1:ℝ) = (1-(z'.2:ℝ))*(z'.1:ℝ) at hh
  rw [←hy] at hh
  apply Subtype.ext
  exact (mul_left_cancel₀ (by intro he; exact h1 (Subtype.ext (by change (z.2:ℝ) = 1; linarith)))) hh

lemma quotient_isQuotientMap : IsQuotientMap quotient :=
  quotient.continuous.isClosedMap.isQuotientMap quotient.continuous quotient_surjective

variable {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
def paramQuotient : C(T × (I × I),T × Triangle) := (ContinuousMap.id T).prodMap quotient
lemma paramQuotient_surjective : Function.Surjective (paramQuotient (T := T)) := by
  rintro ⟨t,z⟩
  obtain ⟨w,rfl⟩ := quotient_surjective z
  exact ⟨(t,w),rfl⟩
lemma paramQuotient_isQuotientMap [CompactSpace T] [T2Space T] :
    IsQuotientMap (paramQuotient (T := T)) :=
  paramQuotient.continuous.isClosedMap.isQuotientMap paramQuotient.continuous paramQuotient_surjective

variable (F : C(T × (I × I),X)) (ht : ∀ t x, F (t,(x,1)) = F (t,(0,1)))
include ht in
lemma fiber_constant (t : T) {z z' : I × I} (h : quotient z = quotient z') : F (t,z) = F (t,z') := by
  obtain ⟨hy,hx|h1⟩ := quotient_fiber h
  · exact congrArg F (Prod.ext rfl (Prod.ext hx hy))
  · have h1' : z'.2 = 1 := hy.symm.trans h1
    calc F (t,z) = F (t,(z.1,1)) := by rw [←h1]
         _ = F (t,(0,1)) := ht _ _
         _ = F (t,(z'.1,1)) := (ht _ _).symm
         _ = F (t,z') := by rw [←h1']

variable [CompactSpace T] [T2Space T]

def descend : C(T × Triangle,X) where
  toFun tz := F (tz.1,(quotient_surjective tz.2).choose)
  continuous_toFun := by
    apply paramQuotient_isQuotientMap.continuous_iff.mpr
    convert F.continuous using 1
    funext tz
    exact fiber_constant F ht tz.1 (quotient_surjective (quotient tz.2)).choose_spec

@[simp] lemma descend_quotient (t : T) (z : I × I) : descend F ht (t,quotient z) = F (t,z) :=
  fiber_constant F ht t (quotient_surjective (quotient z)).choose_spec

end HyperbolicObstruction.TriangleSquare
end
end

section

end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.TriangleSquareFurther
section
namespace OAI

noncomputable section

open scoped Topology unitInterval

namespace HyperbolicObstruction.TriangleSquare

lemma eq_bottom_of_zero (z : Triangle) (hz : z.val 2 = 0) :
    z = quotient (⟨z.val 1,z.property.1 1,coord_le_one z 1⟩,0) := by
  have hh := sum_coords z
  apply Subtype.ext
  rw [quotient_zero]
  apply funext; intro i; fin_cases i <;> dsimp
  all_goals first | exact hz | rfl | linarith
lemma eq_left_of_zero (z : Triangle) (hz : z.val 1 = 0) :
    z = quotient (0,⟨z.val 2,z.property.1 2,coord_le_one z 2⟩) := by
  have hh := sum_coords z
  apply Subtype.ext
  rw [quotient_left]
  apply funext; intro i; fin_cases i <;> dsimp
  all_goals first | exact hz | rfl | linarith
lemma eq_right_of_zero (z : Triangle) (hz : z.val 0 = 0) :
    z = quotient (1,⟨z.val 2,z.property.1 2,coord_le_one z 2⟩) := by
  have hh := sum_coords z
  apply Subtype.ext
  rw [quotient_right]
  apply funext; intro i; fin_cases i <;> dsimp
  all_goals first | exact hz | rfl | linarith

end HyperbolicObstruction.TriangleSquare
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FiniteFlatFacets
section
namespace OAI

section


noncomputable section
namespace HyperbolicObstruction
variable {V G : Type*} [DecidableEq V] [Group G]
variable (f : V → V → G) (hs : ∀ a, f a a = 1)
  (hr : ∀ a b, f b a = (f a b)⁻¹)

include hs hr

lemma flat_three_potential {a b c : V} (h : f a b * f b c = f a c)
    {x y : V} (hx : x ∈ ({a,b,c} : Finset V)) (hy : y ∈ ({a,b,c} : Finset V)) :
    f x y = (f a x)⁻¹ * f a y := by
  have hbc : f b c = (f a b)⁻¹ * f a c := by rw [← h]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> subst x <;> subst y
  · simp [hs]
  · simp [hs]
  · simp [hs]
  · simp [hs,hr a b]
  · simp [hs]
  · exact hbc
  · simp [hs,hr a c]
  · rw [hr b c,hbc,mul_inv_rev,inv_inv]
  · simp [hs]

lemma flat_three {a b c : V} (h : f a b * f b c = f a c)
    {x y z : V} (hx : x ∈ ({a,b,c} : Finset V)) (hy : y ∈ ({a,b,c} : Finset V))
    (hz : z ∈ ({a,b,c} : Finset V)) : f x y * f y z = f x z := by
  rw [flat_three_potential f hs hr h hx hy,flat_three_potential f hs hr h hy hz,
    flat_three_potential f hs hr h hx hz]
  simp [mul_assoc]

lemma flat_two {a b x y z : V} (hx : x ∈ ({a,b} : Finset V))
    (hy : y ∈ ({a,b} : Finset V)) (hz : z ∈ ({a,b} : Finset V)) :
    f x y * f y z = f x z := by
  exact flat_three f hs hr (a := a) (b := b) (c := b) (by simp [hs])
    (by simpa using hx) (by simpa using hy) (by simpa using hz)
end HyperbolicObstruction
end
end

section

end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PrismConcat
section
namespace OAI

section


/-! Continuous concatenation of literal prisms, with pointwise restriction
identities. No change in the endpoint maps is hidden by homotopy classes. -/
noncomputable section
open scoped Topology unitInterval
namespace HyperbolicObstruction.PrismConcat
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def endpoint (F : C(I × Y,X)) (t : I) : C(Y,X) := F.comp ⟨fun y => (t,y),by fun_prop⟩
def homotopy (F : C(I × Y,X)) : (endpoint F 0).Homotopy (endpoint F 1) where
  toContinuousMap := F
  map_zero_left _ := rfl
  map_one_left _ := rfl

def continuation (F G : C(I × Y,X)) (h : ∀ y, F (1,y) = G (0,y)) :
    (endpoint F 1).Homotopy (endpoint G 1) where
  toContinuousMap := G
  map_zero_left y := (h y).symm
  map_one_left _ := rfl

def concat (F G : C(I × Y,X)) (h : ∀ y, F (1,y) = G (0,y)) : C(I × Y,X) :=
  ((homotopy F).trans (continuation F G h)).toContinuousMap

lemma initial (F G : C(I × Y,X)) (h : ∀ y, F (1,y) = G (0,y)) (y : Y) :
    concat F G h (0,y) = F (0,y) := by
  unfold concat
  exact ContinuousMap.Homotopy.map_zero_left _ y
lemma final (F G : C(I × Y,X)) (h : ∀ y, F (1,y) = G (0,y)) (y : Y) :
    concat F G h (1,y) = G (1,y) := by
  unfold concat
  exact ContinuousMap.Homotopy.map_one_left _ y

lemma agree (F G : C(I × Y,X)) (h : ∀ y, F (1,y) = G (0,y))
    (F' G' : C(I × Z,X)) (h' : ∀ y, F' (1,y) = G' (0,y))
    (y : Y) (z : Z) (hF : ∀ t, F (t,y) = F' (t,z)) (hG : ∀ t, G (t,y) = G' (t,z)) (t : I) :
    concat F G h (t,y) = concat F' G' h' (t,z) := by
  unfold concat
  simp only [ContinuousMap.Homotopy.coe_toContinuousMap,ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hF _
  · exact hG _

lemma constant_at (F G : C(I × Y,X)) (h : ∀ y, F (1,y) = G (0,y))
    (y : Y) (x : X) (hF : ∀ t, F (t,y) = x) (hG : ∀ t, G (t,y) = x) (t : I) :
    concat F G h (t,y) = x := by
  unfold concat
  simp only [ContinuousMap.Homotopy.coe_toContinuousMap,ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hF _
  · exact hG _

end HyperbolicObstruction.PrismConcat
end
end

section

end

end OAI
end
