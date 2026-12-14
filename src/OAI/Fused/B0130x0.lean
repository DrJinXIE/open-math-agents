-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0018
import OAI.Fused.B0110x2
import OAI.Fused.B0099x5
import OAI.Fused.B0034x0
import OAI.Fused.B0115
import OAI.Computability.BorderVNP.ModelSpecialization
import OAI.Fused.B0102x1
import OAI.Fused.B0099x9
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Spectrum.Prime.Topology

-- SOURCE OAI.Computability.BorderVNP.CrossingThreeJunction
section
/-!
# Local tables for the split crossing tensor

Each terminal cable copies its external word. The opposite junction reads the opposite
terminals and every bridge. The two split junctions read only their respective terminals
and bridges, and both read the same rank word. Unused rank words contribute zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped BigOperators Classical
open VPVNP

/-- A fixed labeling of the possible words on one cable. -/
noncomputable def cableLabels (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Extend a rank factor to all words of the minimal integral bit width, assigning zero to
unused words. -/
noncomputable def rankEntry {K : Type*} [Zero K] {r : ℕ} (f : Fin r → K)
    (w : Fin (Nat.clog 2 r) → Bool) : K :=
  if h : (cableLabels _ w).val < r then f ⟨(cableLabels _ w).val, h⟩ else 0

/-- Summing the product of two padded rank factors preserves the original rank contraction. -/
theorem sum_rankEntry_mul {K : Type*} [CommSemiring K] {r : ℕ} (f g : Fin r → K) :
    ∑ w, rankEntry f w * rankEntry g w = ∑ i, f i * g i := by
  classical
  let e := (Fin.castLEEmb (Nat.le_pow_clog (by decide : 1 < 2) r)).trans
    (cableLabels _).symm.toEmbedding
  let t (w : Fin (Nat.clog 2 r) → Bool) := rankEntry f w * rankEntry g w
  change ∑ w, t w = _
  calc
    _ = ∑ w ∈ Finset.univ.map e, t w := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ hw
      have h : ¬ (cableLabels _ w).val < r := by
        intro hin
        apply hw
        apply Finset.mem_map.mpr
        refine ⟨⟨(cableLabels _ w).val, hin⟩, Finset.mem_univ _, ?_⟩
        apply (cableLabels _).injective
        simp [e]
      simp [t, rankEntry, h]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      simp [t, rankEntry, e, i.isLt]

/-- The index assigned to each terminal or bridge on a side of the crossing. -/
def sideLabels {D p q : ℕ} (x : Fin D → Fin q) (bridge : Fin p → Fin q) :
    (Fin D ⊕ Fin p) → Fin q := Sum.elim x bridge

variable {D p m r : ℕ} (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1)

local notation "N" => junctionNetwork m r negative I moveLeft z hz
local notation "Word" => Fin m → Bool
local notation "RankWord" => Fin (Nat.clog 2 r) → Bool

private abbrev Visible (side : Bool) :=
  ∀ e : {e : (N).Edge // (N).src e = .inr (.inr side) ∨ (N).dst e = .inr (.inr side)},
    Fin ((N).width e.val) → Bool

private def cutWord {side : Bool}
    (a : Visible (m := m) (r := r) negative I moveLeft z hz side) :
    (i : Fin D ⊕ Fin p) → decide (i ∈ I) = side → Word
  | .inl j, hj => a ⟨.inl (j, negative j), Or.inr (by simp [junctionNetwork, hj])⟩
  | .inr j, hj => a ⟨.inr (.inl j), Or.inr (by simp [junctionNetwork, hj])⟩

/-- All local tensors in the three-junction representation. A terminal equality table
forces a unique copy on its cable, and the cut uses zero-padded left and right factors. -/
noncomputable def junctionTables {K : Type*} [Field K]
    (F : CutFactors I (Fin r) (Fin (2 ^ m)) K)
    (opposite : ((Fin D ⊕ Fin p) → Fin (2 ^ m)) → K) : (N).Tables K
  | .inl port, a, x => if a ⟨.inl port, Or.inl rfl⟩ = x ⟨port, rfl⟩ then 1 else 0
  | .inr (.inl ()), a, _ => opposite (sideLabels
      (fun i => cableLabels _ (a ⟨.inl (i, !negative i), Or.inr (by cases h : negative i <;> simp [junctionNetwork, h])⟩))
      (fun j => cableLabels _ (a ⟨.inr (.inl j), Or.inl rfl⟩)))
  | .inr (.inr true), a, _ => rankEntry (fun k => F.left (fun i => cableLabels _
      (cutWord negative I moveLeft z hz a i.val (decide_eq_true i.property))) k)
      (a ⟨.inr (.inr ()), Or.inl rfl⟩)
  | .inr (.inr false), a, _ => rankEntry (fun k => F.right k (fun i => cableLabels _
      (cutWord negative I moveLeft z hz a i.val (decide_eq_false (Finset.mem_compl.mp i.property)))))
      (a ⟨.inr (.inr ()), Or.inr rfl⟩)

private def assembleAssignment (x : (Fin D × Bool) → Word) (j : Fin p → Word) (k : RankWord) :
    (N).Assignment
  | .inl t => x t
  | .inr (.inl b) => j b
  | .inr (.inr ()) => k

private def junctionAssignmentEquiv :
    (((Fin D × Bool) → Word) × (Fin p → Word) × RankWord) ≃ (N).Assignment where
  toFun a := assembleAssignment negative I moveLeft z hz a.1 a.2.1 a.2.2
  invFun a := (fun i => a (.inl i), fun b => a (.inr (.inl b)), a (.inr (.inr ())))
  left_inv _ := rfl
  right_inv a := by funext e; rcases e with t | ⟨b | ⟨⟩⟩ <;> rfl

private theorem cutWord_assemble {side : Bool} (x : (Fin D × Bool) → Word) (j : Fin p → Word)
    (k : RankWord) (i : Fin D ⊕ Fin p) (hi : decide (i ∈ I) = side) :
    cutWord negative I moveLeft z hz
      (fun e => assembleAssignment negative I moveLeft z hz x j k e.val) i hi =
      Sum.elim (fun t => x (t, negative t)) j i := by
  cases i <;> rfl

/-- Decode the selected terminals and a bridge assignment into the party labels of a side. -/
noncomputable def junctionLabels (m : ℕ) (negative : Fin D → Bool) (x : Ports (fun _ : Fin D × Bool => m))
    (j : Fin p → Fin (2 ^ m)) : (Fin D ⊕ Fin p) → Fin (2 ^ m) :=
  sideLabels (fun i => cableLabels m (x (i, negative i))) j

set_option backward.isDefEq.respectTransparency false in
private theorem assignment_product {K : Type*} [Field K]
    (F : CutFactors I (Fin r) (Fin (2 ^ m)) K)
    (opposite : ((Fin D ⊕ Fin p) → Fin (2 ^ m)) → K)
    (x x' : (Fin D × Bool) → Word) (j : Fin p → Word) (k : RankWord) :
    ∏ v : (N).Site, (N).read (junctionTables negative I moveLeft z hz F opposite)
      (assembleAssignment negative I moveLeft z hz x' j k) x v =
      (if x' = x then 1 else 0) * (opposite (junctionLabels m (fun i => !negative i) x' (fun b => cableLabels m (j b))) *
        (rankEntry (fun a => F.left (fun i => junctionLabels m negative x' (fun b => cableLabels m (j b)) i.val) a) k *
         rankEntry (fun a => F.right a (fun i => junctionLabels m negative x' (fun b => cableLabels m (j b)) i.val)) k)) := by
  classical
  change (∏ v : (Fin D × Bool) ⊕ (Unit ⊕ Bool), (N).read _ _ x v) = _
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_bool]
  have hcut (i : Fin D ⊕ Fin p) : cableLabels m (Sum.elim (fun t => x' (t, negative t)) j i) =
      junctionLabels m negative x' (fun b => cableLabels m (j b)) i := by cases i <;> rfl
  simp only [Network.read, junctionTables, Fintype.prod_unique]
  simp_rw [cutWord_assemble, hcut]
  have hterm : (∏ t : Fin D × Bool, (if x' t = x t then (1 : K) else 0)) =
      (if x' = x then 1 else 0) := by
    rw [Fintype.prod_boole]
    congr 1
    exact propext funext_iff.symm
  rw [← hterm]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  by_cases ht : x' t = x t <;> simp [assembleAssignment, ht]

set_option backward.isDefEq.respectTransparency false in
/-- Contracting the three junctions first sums over the shared rank label and then
sums over all bridges. Each valid terminal assignment contributes exactly once. -/
theorem junctionNetwork_value {K : Type*} [Field K]
    (F : CutFactors I (Fin r) (Fin (2 ^ m)) K)
    (opposite : ((Fin D ⊕ Fin p) → Fin (2 ^ m)) → K) (x : Ports (fun _ : Fin D × Bool => m)) :
    (N).value (junctionTables negative I moveLeft z hz F opposite) x =
      ∑ j, opposite (junctionLabels m (fun i => !negative i) x j) *
        F.matrix (fun i => junctionLabels m negative x j i.val)
          (fun i => junctionLabels m negative x j i.val) := by
  classical
  unfold Network.value
  rw [← (junctionAssignmentEquiv (m := m) (r := r) negative I moveLeft z hz).sum_comp]
  change (∑ a : (((Fin D × Bool) → Word) × (Fin p → Word) × RankWord), ∏ v : (N).Site, (N).read _ (assembleAssignment negative I moveLeft z hz a.1 a.2.1 a.2.2) x v) = _
  simp only [Fintype.sum_prod_type, assignment_product,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [← Finset.mul_sum, sum_rankEntry_mul]
  let e := Equiv.piCongrRight (fun _ : Fin p => cableLabels m)
  exact e.sum_comp (fun j => opposite (junctionLabels m (fun i => !negative i) x j) *
    F.matrix (fun i => junctionLabels m negative x j i.val) (fun i => junctionLabels m negative x j i.val))

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingSplit
section
/-!
# Balanced cut factorizations at the border

For each balanced subset of the parties, §4.3 uses two local tables coupled by one
rank index. Equation (4.3) puts the target in the Zariski closure of the *sums* of
these contractions. Selecting the set-multilinear coefficients is a polynomial map
on the degree component, so the balanced expansion of actual circuits passes to this
closure even when the tables themselves have no limits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial VPVNP

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Field K]

/-- The attainable coefficient arrays obtained by summing one contraction on each balanced
party cut. The rank wire is padded to the same `r` labels on every cut. -/
def balancedCutSums (I J K : Type*) [Fintype I] [DecidableEq I] [Field K]
    (r : ℕ) : Set ((I → J) → K) :=
  {A | ∃ F : (S : Finset I) → CutFactors S (Fin r) J K,
    ∀ a : I → J, A a = ∑ S : Finset I with
      Fintype.card I ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * Fintype.card I,
        (F S).matrix (fun i ↦ a i.val) (fun i ↦ a i.val)}

/-- Padded rank wires retain the specified rank bound on every flattening. -/
theorem mem_balancedCutSums_rank {r : ℕ} {A : (I → J) → K}
    (h : A ∈ balancedCutSums I J K r) :
    ∃ M : (S : Finset I) → Matrix (S → J) (↥(Sᶜ : Finset I) → J) K,
      (∀ a : I → J, A a = ∑ S : Finset I with
        Fintype.card I ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * Fintype.card I,
          M S (fun i ↦ a i.val) (fun i ↦ a i.val)) ∧ ∀ S, (M S).rank ≤ r := by
  obtain ⟨F, hF⟩ := h
  exact ⟨fun S => (F S).matrix, hF, fun S => by simpa using (F S).rank_le⟩

private noncomputable def pad {B : Type*} [Fintype B] (r : ℕ)
    {S : Finset I} (F : CutFactors S B J K) : CutFactors S (Fin r) J K :=
  ⟨.of fun x z => if hz : z.val < Fintype.card B then
      F.left x ((Fintype.equivFin B).symm ⟨z, hz⟩) else 0,
   .of fun z y => if hz : z.val < Fintype.card B then
      F.right ((Fintype.equivFin B).symm ⟨z, hz⟩) y else 0⟩

omit [Fintype J] in
private theorem pad_matrix {B : Type*} [Fintype B] {r : ℕ} (h : Fintype.card B ≤ r)
    {S : Finset I} (F : CutFactors S B J K) : (pad r F).matrix = F.matrix := by
  classical
  ext x y
  let e : B ↪ Fin r := (Fintype.equivFin B).toEmbedding.trans (Fin.castLEEmb h)
  let f (i : Fin r) := (pad r F).left x i * (pad r F).right i y
  change ∑ i, f i = ∑ b, F.left x b * F.right b y
  calc
    ∑ i, f i = ∑ i ∈ Finset.univ.map e, f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hout : ¬ i.val < Fintype.card B := by
        intro hin
        apply hi
        apply Finset.mem_map.mpr
        refine ⟨(Fintype.equivFin B).symm ⟨i, hin⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        simp [e]
      simp [f, pad, hout]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro b _
      simp [f, e, pad, (Fintype.equivFin B b).isLt]

/-- Exact circuits contribute arrays of the factored form in (4.3). The number of graded
states gives the explicit common bound on all rank wires. -/
theorem circuit_mem_balancedCutSums {s r : ℕ} (c : Circuit K (I × J) s)
    (hI : 3 ≤ Fintype.card I)
    (hr : Fintype.card I * (Fintype.card I * Fintype.card J + s + 1) ≤ r) :
    (fun a : I → J => c.polynomial.coeff (partyExponent Finset.univ a)) ∈
      balancedCutSums I J K r := by
  classical
  obtain ⟨F, hF, hzero⟩ := c.exists_balanced_cutFactors hI
  have h := (Circuit.card_balancedStates_le I J s).trans hr
  refine ⟨fun S => pad r (F S), fun a => ?_⟩
  simp_rw [pad_matrix h]
  rw [hF]
  symm
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro S hS hnot
  rw [hzero S (fun hbal => hnot (Finset.mem_filter.mpr ⟨hS, hbal⟩))]
  rfl

/-- Selecting the set-multilinear coefficients in a degree-component approximation gives
the closure of balanced, rank-bounded contractions, over the very same ambient field. -/
theorem geometricApprox_balancedCutSums {s r : ℕ} {p : MvPolynomial (I × J) K}
    (hI : 3 ≤ Fintype.card I)
    (h : geometricApprox (Fintype.card I) s p)
    (hr : Fintype.card I * (Fintype.card I * Fintype.card J + s + 1) ≤ r) :
    (fun a : I → J => p.coeff (partyExponent Finset.univ a)) ∈
      imageClosure (balancedCutSums I J K r) := by
  classical
  let idx (a : I → J) : DegreeMonomial (I × J) (Fintype.card I) :=
    ⟨partyExponent Finset.univ a, by simp⟩
  have hmap := imageClosure_polynomial h (fun a => X (idx a))
  simp only [eval_X] at hmap
  apply imageClosure_mono _ hmap
  rintro A ⟨v, ⟨m, hm, c, rfl⟩, rfl⟩
  apply circuit_mem_balancedCutSums c hI
  exact le_trans (Nat.mul_le_mul_left _ (by omega)) hr

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingSplitProjection
section
/-!
# Equation (4.3) for the signed source polynomial

The degree-`n` coefficient vector is approximated over the specified ambient field.
The substitution is applied to the exact degree-`n` component. The selected degree-`ℓ`
coefficients then have a balanced factorization in closure with a common rank bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial VPVNP

variable {K I J : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype J] {n s : ℕ}

/-- The balanced split of a projected side of the signed polynomial, with explicit
gate and rank overhead. The target is the closure of the sums, prior to any choice
of approximating tables at a boundary point. -/
theorem Pstar_projection_balancedCutSums (A : (I → J) → K)
    (φ : Projection K (Fin n × Bool) (I × J))
    (hφ : φ.hom (map (Int.castRingHom K) (Pstar n)) = sidePolynomial A)
    (hI : 3 ≤ Fintype.card I)
    (approx : geometricApprox n s (map (Int.castRingHom K) (Pstar n))) :
    A ∈ imageClosure (balancedCutSums I J K (splitWidth n (Fintype.card I) (Fintype.card J) s)) := by
  have hh := geometricApprox_projection φ (Fintype.card I) approx
  rw [homogeneousComponent_eq_self ((Pstar_isHomogeneous n).map (Int.castRingHom K)), hφ] at hh
  simpa only [coeff_sidePolynomial] using geometricApprox_balancedCutSums hI hh
    (r := splitWidth n (Fintype.card I) (Fintype.card J) s) le_rfl

/-- Pinning the program and taking its one-hot choices gives the complete splitting
step of §4.3 for a verified signed side program, including rejection of malformed rows. -/
theorem oneHot_balancedCutSums {P : Type*} [Fintype P]
    (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool) (A : (I → J) → ℤ)
    (correct : ∀ a, signedCount (oneHotWord layout pins a) = A a)
    (reject : ∀ x : Fin n → Bool, (∀ u, x (layout.symm (.inl u)) = pins u) →
      (¬ ∀ i, ∃! j, x (layout.symm (.inr (i,j))) = true) → signedCount x = 0)
    (hI : 3 ≤ Fintype.card I)
    (approx : geometricApprox n s (map (Int.castRingHom K) (Pstar n))) :
    (fun a => (A a : K)) ∈
      imageClosure (balancedCutSums I J K (splitWidth n (Fintype.card I) (Fintype.card J) s)) :=
  Pstar_projection_balancedCutSums _ _ (oneHotProjection_Pstar K layout pins A correct reject) hI approx

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingNetworkSplit
section
/-!
# Closure of the three-junction layouts

The parameters of each first-side split vary independently in (4.3). Contracting
against the fixed opposite sides and summing is polynomial in all those parameters.
Each actual split gives genuine local tables on the same fixed layouts, so this
polynomial map puts the full tensor in the closure of sums of these networks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial VPVNP
open scoped BigOperators

/-- The two-side contraction at the external ports. The same bridge label is read on
both sides, while opposite terminals enter the two side tables. -/
noncomputable def sidesContraction {D p m : ℕ} {K : Type*} [CommSemiring K]
    (A opposite : (Fin D → Bool) → ((Fin D ⊕ Fin p) → Fin (2 ^ m)) → K)
    (x : Ports (fun _ : Fin D × Bool => m)) : K :=
  ∑ o, ∑ j, opposite o (junctionLabels m (fun i => !o i) x j) * A o (junctionLabels m o x j)

variable {D p m r : ℕ} {K : Type*} [Field K]

/-- Replacing each approximated side by an actual balanced split gives tables on
these same finite network layouts. Only the tensor entries vary inside the closure. -/
theorem split_contraction_mem_closure
    (A opposite : (Fin D → Bool) → ((Fin D ⊕ Fin p) → Fin (2 ^ m)) → K)
    (hA : ∀ o, A o ∈ imageClosure (balancedCutSums (Fin D ⊕ Fin p) (Fin (2 ^ m)) K r))
    (g : BalancedPlacements D p) :
    sidesContraction A opposite ∈ imageClosure
      (Set.range fun tab : ∀ t, (g.net m r t).Tables K => fun x => ∑ t, (g.net m r t).value (tab t) x) := by
  classical
  let S := balancedCutSums (Fin D ⊕ Fin p) (Fin (2 ^ m)) K r
  have hRange : Set.range (fun u : S => u.val) = S := Set.Subset.antisymm
    (fun _ ⟨u, hu⟩ => hu ▸ u.property) (fun u hu => ⟨⟨u, hu⟩, rfl⟩)
  let Q (x : Ports (fun _ : Fin D × Bool => m)) :
      MvPolynomial ((_ : Fin D → Bool) × ((Fin D ⊕ Fin p) → Fin (2 ^ m))) K :=
    ∑ o, ∑ j, C (opposite o (junctionLabels m (fun i => !o i) x j)) * X ⟨o, junctionLabels m o x j⟩
  have h := imageClosure_joint_contraction (fun (_ : Fin D → Bool) (u : S) => u.val) A
    (fun o => hRange.symm ▸ hA o) Q
  simp only [Q, map_sum, map_mul, eval_C, eval_X, Sigma.uncurry] at h
  apply imageClosure_mono _ h
  rintro y ⟨u, rfl⟩
  have hu (o : Fin D → Bool) := (u o).property
  choose F hF using hu
  refine ⟨fun t : LayoutIndex D p => junctionTables t.1 t.2.val (g.moved t) (g.point t) (g.in_ball t)
    (F t.1 t.2.val) (opposite t.1), ?_⟩
  funext x
  simp only [BalancedPlacements.net, Fintype.sum_prod_type, junctionNetwork_value]
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, hF o (junctionLabels m o x j)]
  congr 1
  simp only [Fintype.card_sum, Fintype.card_fin]
  exact (Finset.sum_coe_sort (balancedCuts D p) (fun I => (F o I).matrix
    (fun i => junctionLabels m o x j i.val) (fun i => junctionLabels m o x j i.val)))

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeneratorGeneric
section
/-!
# Generic truth of Boolean combinations under polynomial maps

For an infinite scalar field, a truth set contains a dense Zariski open set precisely when
it contains the nonvanishing locus of a nonzero polynomial. If the image of a polynomial
map escapes every proper closed set in a finite collection, all their membership tests have
the same generic values before and after substitution. This is the finite-union step of
Corollary 15.6 and places no bound on the number of tests.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Generator

open MvPolynomial Set

/-- Zariski topology on the actual affine points, induced from the prime spectrum. -/
noncomputable abbrev affineTopology (ι K : Type*) [Field K] : TopologicalSpace (ι → K) :=
  TopologicalSpace.induced (pointToPoint (k := K) (K := K)) inferInstance

variable {ι κ K : Type*} [Field K]

/-- Use the affine Zariski topology for the point-set statements in this module. -/
noncomputable local instance pointTopologyGeneric : TopologicalSpace (ι → K) := affineTopology ι K

/-- The coefficient-identity closure used for border circuits is affine topological closure. -/
theorem affine_closure (S : Set (ι → K)) : closure S = imageClosure S := by
  ext x
  rw [closure_induced (f := pointToPoint (k := K) (K := K)), ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    vanishingIdeal_pointToPoint]
  change (∀ q ∈ vanishingIdeal K S, q ∈ vanishingIdeal K {x}) ↔ _
  simp only [mem_vanishingIdeal_iff, forall_mem_singleton]
  rfl

/-- A property holding throughout a dense open subset of affine space. -/
def Generic (S : Set (ι → K)) : Prop := ∃ U : Set (ι → K), IsOpen U ∧ Dense U ∧ U ⊆ S

/-- The basic open set where `p` is nonzero. -/
def principalOpen (p : MvPolynomial ι K) : Set (ι → K) := {x | eval x p ≠ 0}

private theorem principalOpen_isOpen (p : MvPolynomial ι K) : IsOpen (principalOpen p) := by
  apply isClosed_compl_iff.mp
  rw [← closure_subset_iff_isClosed, affine_closure]
  intro x hx
  exact fun hn => hn (hx p (fun _ hy => not_ne_iff.mp hy))

/-- The nonvanishing locus of any nonzero polynomial is Zariski dense. -/
theorem principalOpen_dense [Infinite K] {p : MvPolynomial ι K} (hp : p ≠ 0) :
    Dense (principalOpen p) := by
  rw [dense_iff_closure_eq, affine_closure, eq_univ_iff_forall]
  intro x q hq
  have hprod : q * p = 0 := MvPolynomial.funext fun y => by
    by_cases h : eval y p = 0
    · simp [h]
    · simp [hq y h]
  simp [(mul_eq_zero.mp hprod).resolve_right hp]

/-- Every nonempty affine open contains a nonempty principal open. -/
theorem principalOpen_inside {U : Set (ι → K)} (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ p : MvPolynomial ι K, p ≠ 0 ∧ principalOpen p ⊆ U := by
  obtain ⟨x, hx⟩ := hne
  have hcx : x ∉ imageClosure Uᶜ := by
    rwa [← affine_closure, hu.isClosed_compl.closure_eq, notMem_compl_iff]
  change ¬ ∀ p : MvPolynomial ι K, (∀ y ∈ Uᶜ, eval y p = 0) → eval x p = 0 at hcx
  push Not at hcx
  obtain ⟨p, hpu, hpx⟩ := hcx
  refine ⟨p, fun e => hpx (e ▸ map_zero _), fun y hy => ?_⟩
  by_contra hyn
  exact hy (hpu y hyn)

/-- Over an infinite field, a generic property holds on a nonempty principal open, and conversely. -/
theorem generic_iff [Infinite K] (S : Set (ι → K)) :
    Generic S ↔ ∃ p : MvPolynomial ι K, p ≠ 0 ∧ principalOpen p ⊆ S := by
  constructor
  · rintro ⟨U, hu, hd, hus⟩
    obtain ⟨p, hp, hpu⟩ := principalOpen_inside hu hd.nonempty
    exact ⟨p, hp, hpu.trans hus⟩
  · rintro ⟨p, hp, hsub⟩
    exact ⟨_, principalOpen_isOpen p, principalOpen_dense hp, hsub⟩

private theorem generic_congr_on [Infinite K] {S T U : Set (ι → K)}
    (hu : Generic U) (h : ∀ x ∈ U, (x ∈ S ↔ x ∈ T)) : Generic S ↔ Generic T := by
  obtain ⟨p, hp, hpu⟩ := (generic_iff U).mp hu
  have forward (A B : Set (ι → K)) (e : ∀ x ∈ U, x ∈ A → x ∈ B) :
      Generic A → Generic B := by
    intro ha
    obtain ⟨q, hq, hqa⟩ := (generic_iff A).mp ha
    refine (generic_iff B).mpr ⟨p * q, mul_ne_zero hp hq, fun x hx => ?_⟩
    change eval x (p * q) ≠ 0 at hx
    rw [map_mul, mul_ne_zero_iff] at hx
    exact e x (hpu hx.1) (hqa hx.2)
  exact ⟨forward S T fun x hx => (h x hx).mp, forward T S fun x hx => (h x hx).mpr⟩

/-- A proper algebraic set missed by one image point has a polynomial equation whose
pullback along the map is a nonzero polynomial. -/
theorem exists_pulled_equation {Z : Set (ι → K)} (hz : IsClosed Z)
    (G : ι → MvPolynomial κ K) (hes : ¬ range (fun t i => eval t (G i)) ⊆ Z) :
    ∃ p : MvPolynomial ι K, (∀ x ∈ Z, eval x p = 0) ∧ eval₂ C G p ≠ 0 := by
  rw [Set.not_subset] at hes
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hes
  rw [← hz.closure_eq, affine_closure] at ht
  change ¬ ∀ p : MvPolynomial ι K, (∀ x ∈ Z, eval x p = 0) → eval _ p = 0 at ht
  push Not at ht
  obtain ⟨p, hp, hpt⟩ := ht
  refine ⟨p, hp, fun e => hpt ?_⟩
  have pull : eval t (eval₂ C G p) = eval (fun i => eval t (G i)) p := by
    rw [eval_eval₂]
    have : (eval t).comp C = RingHom.id K := by ext; simp
    rw [this, eval₂_id]
  rw [← pull, e, map_zero]

private theorem generic_constant {α : Type*} (c : Prop) : Generic {_x : α → K | c} ↔ c := by
  constructor
  · rintro ⟨U, _, hd, hU⟩
    obtain ⟨x, hx⟩ := hd.nonempty
    exact hU hx
  · intro hc
    exact ⟨univ, isOpen_univ, dense_univ, fun _ _ => hc⟩

/-- Every finite Boolean combination of closed-set tests preserves its generic truth value
under a polynomial map escaping each proper test set. The Boolean truth table is arbitrary. -/
theorem generic_boolean_pullback [Infinite K] {j : Type*} [Fintype j] (Z : j → Set (ι → K))
    (closed : ∀ i, IsClosed (Z i)) (G : ι → MvPolynomial κ K)
    (escapes : ∀ i, Z i ≠ univ → ¬ range (fun t k => eval t (G k)) ⊆ Z i)
    (test : (j → Prop) → Prop) :
    Generic {x | test (fun i => x ∈ Z i)} ↔
      Generic {t | test (fun i => (fun k => eval t (G k)) ∈ Z i)} := by
  classical
  have hchoose (i : j) : ∃ p : MvPolynomial ι K, eval₂ C G p ≠ 0 ∧
      (Z i ≠ univ → ∀ x ∈ Z i, eval x p = 0) := by
    by_cases hi : Z i = univ
    · exact ⟨1, by simp, fun h => (h hi).elim⟩
    obtain ⟨p, hp, hG⟩ := exists_pulled_equation (closed i) G (escapes i hi)
    exact ⟨p, hG, fun _ => hp⟩
  choose p hGp hz using hchoose
  let q := ∏ i, p i
  have hGq : eval₂ C G q ≠ 0 := by
    change eval₂Hom C G (∏ i, p i) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hGp i
  have hq : q ≠ 0 := fun e => hGq (e ▸ map_zero (eval₂Hom C G))
  have value (x : ι → K) (hx : eval x q ≠ 0) :
      (fun i => x ∈ Z i) = (fun i => Z i = univ) := by
    change eval x (∏ i, p i) ≠ 0 at hx
    rw [map_prod, Finset.prod_ne_zero_iff] at hx
    funext i
    apply propext
    exact ⟨fun hi => by_contra fun h => hx i (Finset.mem_univ i) (hz i h x hi), fun h => h ▸ mem_univ x⟩
  let c := test (fun i => Z i = univ)
  trans c
  · rw [← generic_constant (K := K) (α := ι) c]
    apply generic_congr_on (U := principalOpen q)
      ((generic_iff _).mpr ⟨q, hq, subset_rfl⟩)
    intro x hx
    change test (fun i => x ∈ Z i) ↔ c
    rw [value x hx]
  · symm
    rw [← generic_constant (K := K) (α := κ) c]
    apply generic_congr_on (U := principalOpen (eval₂ C G q))
      ((generic_iff _).mpr ⟨_, hGq, subset_rfl⟩)
    intro t ht
    change eval t (eval₂ C G q) ≠ 0 at ht
    rw [eval_eval₂] at ht
    have : (eval t).comp C = RingHom.id K := by ext; simp
    rw [this, eval₂_id] at ht
    change test (fun i => (fun k => eval t (G k)) ∈ Z i) ↔ c
    rw [value _ ht]

end Generator

end BorderVNP
end Computability
end OAI
end
