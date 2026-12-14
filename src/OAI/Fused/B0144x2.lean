-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0114x5
import OAI.Fused.B0036
import OAI.Fused.B0090
import OAI.Fused.B0093x0
import OAI.Fused.B0114x3
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.FiniteIntervalPoint
import OAI.Fused.B0052

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentOpenNetwork
section
/-! # The open tensor network of a trivalent tree

Slots zero, one, and two read the output, left input, and right input of the
original coefficient tensor. Interior edges share a padded alphabet. Each
external stub may have its own alphabet and supplies its index via `read`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PlanarPatch.TrivalentTree

open PortGraph

variable {V K : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)
variable (h : [] ∈ t.branchAddresses) (D : ℕ) {A : t.Stub → Type}
variable (read : (s : t.Stub) → A s → ℕ)

/-- Natural indices on the three ordered slots of one actual table. -/
def localCoordinate (v : t.Role) (a : t.internalGraph.Port v → Fin D)
    (s : (e : {s : t.Stub // t.attach h s = v}) → A e.val) (i : Fin 3) : ℕ :=
  Sum.elim (fun p => (a p).val) (fun p => read p.val (s p)) ((t.openSlotEquiv h v).symm i)

/-- The original tensor zero-extended to arbitrary slot indices. -/
def slotTensor [CommSemiring K] (v : t.Role) (z : Fin 3 → ℕ) : K :=
  (t.branchAt v).paddedCoeff (z 0) (z 1) (z 2)

/-- A genuine open network with the incidence graph and local order of the tree. -/
def openNetwork [CommSemiring K] : OpenNetwork t.Stub A K where
  Vertex := t.Role
  Wire := t.InternalWire
  graph := t.internalGraph
  Index _ := Fin D
  attach := t.attach h
  table v a s := t.slotTensor v (t.localCoordinate h D read v a s)

private def globalRead (y : t.InternalWire → Fin D) (z : (s : t.Stub) → A s) : t.TreeEnd → ℕ
  | .inl (w,_) => (y w).val
  | .inr s => read s (z s)

private theorem localCoordinate_end (v : t.Role) (e : t.TreeEnd) (he : t.endOwner h e = v)
    (y : t.InternalWire → Fin D) (z : (s : t.Stub) → A s) :
    t.localCoordinate h D read v (t.internalGraph.atVertex y v) (fun p => z p.val)
      (slotOfPosition (t.endPosition h e)) = t.globalRead D read y z e := by
  let p := (t.openDartEquiv h v).symm ⟨e,he⟩
  have hp : t.openSlotEquiv h v p = slotOfPosition (t.endPosition h e) := by
    rw [openSlotEquiv_apply, Equiv.apply_symm_apply]
  rw [← hp, localCoordinate, Equiv.symm_apply_apply]
  cases e with
  | inl => rfl
  | inr => rfl

private theorem localCoordinate_eq_fixedRead (v : t.Role) (x : ∀ v, Fin (d v)) (c : Fin q)
    (y : t.InternalWire → Fin D) (z : (s : t.Stub) → A s)
    (hout : read none (z none) = c.val)
    (hleaf : ∀ p : t.Leaf, read (some p) (z (some p)) = t.leafRead x p.val)
    (pos : Option Bool) :
    t.localCoordinate h D read v (t.internalGraph.atVertex y v) (fun p => z p.val)
      (slotOfPosition pos) =
      t.fixedRead x c y (match pos with | none => v.val | some b => v.val ++ [b]) := by
  cases pos with
  | none =>
    have he := t.localCoordinate_end h D read v (t.openOutputEnd v) (t.owner_openOutputEnd h v) y z
    rw [position_openOutputEnd] at he
    rw [he]
    by_cases hv : v.val = []
    · simp [openOutputEnd, fixedRead, hv, globalRead, hout]
    · simp [openOutputEnd, fixedRead, hv, globalRead, v.property]
  | some b =>
    have he := t.localCoordinate_end h D read v (t.openChildEnd v b) (t.owner_openChildEnd h v b) y z
    rw [position_openChildEnd] at he
    rw [he]
    by_cases hv : v.val ++ [b] ∈ t.branchAddresses
    · simp [openChildEnd, fixedRead, hv, globalRead]
    · simp [openChildEnd, fixedRead, hv, globalRead, hleaf]

/-- Direct expansion of the open network as a sum of products over shared wires. -/
theorem openNetwork_expansion [CommSemiring K] (x : ∀ v, Fin (d v)) (c : Fin q)
    (z : (s : t.Stub) → A s) (hout : read none (z none) = c.val)
    (hleaf : ∀ p : t.Leaf, read (some p) (z (some p)) = t.leafRead x p.val) :
    (t.openNetwork h D read).eval z = ∑ y : t.InternalWire → Fin D, ∏ v : t.Role,
      (t.branchAt v).paddedCoeff (t.fixedRead x c y v.val)
        (t.fixedRead x c y (v.val ++ [false])) (t.fixedRead x c y (v.val ++ [true])) := by
  unfold OpenNetwork.eval
  refine Finset.sum_congr ?_ ?_
  · exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

  intro y _
  apply Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
  intro v _
  simp only [openNetwork, slotTensor]
  congr 1
  · exact t.localCoordinate_eq_fixedRead h D read v x c y z hout hleaf none
  · exact t.localCoordinate_eq_fixedRead h D read v x c y z hout hleaf (some false)
  · exact t.localCoordinate_eq_fixedRead h D read v x c y z hout hleaf (some true)

/-- Contracting the actual graph with its root and leaf stubs fixed computes the tree. -/
theorem eval_openNetwork [CommSemiring K] (hb : t.Bounded D) (x : ∀ v, Fin (d v)) (c : Fin q)
    (z : (s : t.Stub) → A s) (hout : read none (z none) = c.val)
    (hleaf : ∀ p : t.Leaf, read (some p) (z (some p)) = t.leafRead x p.val) :
    (t.openNetwork h D read).eval z = t.eval x c :=
  (t.openNetwork_expansion h D read x c z hout hleaf).trans (t.eval_eq_sum_internal hb h x c).symm

section Formula

variable {F I : Type*} [Field F]

/-- Every in-range coefficient at an internal address is an actual tree entry. -/
theorem exists_entry_at (u : TrivalentTree K d q) (v : u.Role)
    (a : Fin (u.branchAt v).q) (b : Fin (u.branchAt v).i) (c : Fin (u.branchAt v).j) :
    ∃ e : u.Entry, u.entry e = (u.branchAt v).coeff a b c := by
  induction u with
  | port => exact False.elim (Finset.notMem_empty _ v.property)
  | branch B l r hl hr =>
    obtain ⟨_ | (v | v), rfl⟩ := (branchRoleEquiv B l r).symm.surjective v
    · exact ⟨.inl (a,b,c), rfl⟩
    · obtain ⟨e,he⟩ := hl v a b c
      exact ⟨.inr (.inl e), he⟩
    · obtain ⟨e,he⟩ := hr v a b c
      exact ⟨.inr (.inr e), he⟩

/-- Every padded table entry is zero or an original tree entry. -/
theorem slotTensor_eq_zero_or_entry [CommSemiring K] (v : t.Role) (z : Fin 3 → ℕ) :
    t.slotTensor v z = 0 ∨ ∃ e : t.Entry, t.slotTensor v z = t.entry e := by
  unfold slotTensor BranchData.paddedCoeff
  split_ifs with ha hb hc
  · obtain ⟨e,he⟩ := t.exists_entry_at v ⟨_,ha⟩ ⟨_,hb⟩ ⟨_,hc⟩
    exact .inr ⟨e, he.symm⟩
  all_goals exact .inl rfl

/-- Padding at the three ports preserves the common formula bound. -/
theorem hasFormula_slotTensor (u : TrivalentTree (MvPolynomial I F) d q) {W : ℕ}
    (hW : 1 ≤ W) (hf : u.FormulaBound W) (v : u.Role) (z : Fin 3 → ℕ) :
    HasFormula W (u.slotTensor v z) := by
  obtain hz | ⟨e,he⟩ := u.slotTensor_eq_zero_or_entry v z
  · rw [hz]
    simpa using (HasFormula.const (I := I) (0 : F)).mono hW
  · exact he ▸ hf e

end Formula

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ChordGraph.BoundedPatchReplacementClass
section
/-! # The coordinate representative of a width-weighted chord graph -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace ChordGraph

open SiteTensor
open scoped BigOperators Classical

/-- The coordinate test on the individual ports represents the chord graph
class used by spectral straightening. Width-zero chords have a unique label. -/
theorem ofRaw_raw {k : ℕ} [Nonempty (Fin k)] (F : Type*) [Field F] (g : Widths k) :
    ofRaw (raw F g) = graphClass F g := by
  have he : ofRaw (raw F g) = ofRaw ((portGraph k).rawWiring F (Index g)) :=
    ofRaw_eq_iff.mpr (Raw.reindex_equivalent (X := raw F g) (Y := (portGraph k).rawWiring F (Index g))
      (fun _ => Equiv.refl _) fun _ => rfl)
  rw [he]
  rw [PortGraph.ofRaw_rawWiring]
  change (∏ e : Chord k, ofRaw ((Raw.diagonal (Fin 2) F (Fin (2 ^ g e))).group
    ![e.val.1, e.val.2])) = _
  simp_rw [ofRaw_group_diagonal_fin_pow]
  symm
  exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

end ChordGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PortChordWidths
section
/-! # Collecting parallel port-graph wires into chord widths -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PortGraph

noncomputable section

open SiteTensor ChordGraph
open scoped BigOperators Classical

variable {k : ℕ} {E : Type} [Fintype E] (G : PortGraph (Fin k) E)

/-- Sort the two endpoints of a non-loop edge. A loop has both ends at one
site, so its entire tensor is a local vector. -/
def chordWidth (e : E) (w : ℕ) : Widths k :=
  if h : G.tail e < G.head e then Finsupp.single ⟨(G.tail e, G.head e),h⟩ w
  else if h' : G.head e < G.tail e then Finsupp.single ⟨(G.head e, G.tail e),h'⟩ w
  else 0

/-- The integer width of each unoriented chord, summed over parallel edges. -/
def chordWidths (w : E → ℕ) : Widths k := ∑ e, G.chordWidth e (w e)

theorem total_chordWidths_le (w : E → ℕ) : total (G.chordWidths w) ≤ ∑ e, w e := by
  simp only [chordWidths, map_sum]
  apply Finset.sum_le_sum
  intro e _
  unfold chordWidth
  split_ifs <;> simp

theorem load_chordWidths_le (w : E → ℕ) (i : Fin k) :
    load i (G.chordWidths w) ≤ ∑ p : G.Port i, w p.1.1 := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun p : E × Bool => G.vertex p.1 p.2 = i))
    (by simp) (fun p => w p.1), Finset.sum_filter, Fintype.sum_prod_type]
  simp only [chordWidths, map_sum]
  apply Finset.sum_le_sum
  intro e _
  simp only [Fintype.sum_bool, vertex, chordWidth]
  split_ifs <;> simp_all [load_single, add_mul, eq_comm]
  omega

variable [Nonempty (Fin k)] (F : Type*) [Field F]

private theorem wireClass_loop (i : Fin k) :
    ofRaw ((Raw.diagonal (Fin 2) F (Fin 2)).group ![i,i]) = 1 := by
  let T := Raw.diagonal (Fin 2) F (Fin 2)
  have he : (![i,i] : Fin 2 → _) = fun _ => i := by funext j; fin_cases j <;> rfl
  rw [he]
  apply le_antisymm (ofRaw_le_iff.mpr (T.group_const_restricts_one _))
  apply one_le_of_ne_zero
  rw [ne_eq, ofRaw_eq_zero_iff]
  apply (T.group_ne_zero_iff _).mpr
  intro hz
  have h := congrFun hz (fun _ => (0 : Fin 2))
  change (Raw.diagonal (Fin 2) F (Fin 2)).coeff (fun _ => (0 : Fin 2)) = 0 at h
  simp only [Raw.diagonal_coeff_at (0 : Fin 2), forall_const, ↓reduceIte, one_ne_zero] at h

omit [Fintype E] in
private theorem edgeRaw_chordWidth (e : E) (w : E → ℕ) :
    graphClass F (G.chordWidth e (w e)) = ofRaw (G.edgeRaw F (fun j => Fin (2 ^ w j)) e) := by
  rw [edgeRaw, ofRaw_group_diagonal_fin_pow]
  unfold chordWidth
  split_ifs with h h'
  · rw [graphClass_single]; rfl
  · rw [graphClass_single]
    exact congrArg (· ^ w e) (ofRaw_eq_iff.mpr (Raw.grouped_wire_symm F (Fin 2) (G.head e) (G.tail e)))
  · have he : G.tail e = G.head e := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
    rw [he, wireClass_loop, graphClass_zero, one_pow]

/-- Reorienting edges, packing parallel wire words together, and removing
self-loops gives exactly the class of the original equality tensor. -/
theorem ofRaw_rawWiring_eq_graphClass (w : E → ℕ) :
    ofRaw (G.rawWiring F (fun e => Fin (2 ^ w e))) = graphClass F (G.chordWidths w) := by
  rw [ofRaw_rawWiring, chordWidths]
  have h (s : Finset E) :
      graphClass F (∑ e ∈ s, G.chordWidth e (w e)) = ∏ e ∈ s, ofRaw (G.edgeRaw F (fun j => Fin (2 ^ w j)) e) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert e s he ih =>
      simp only [Finset.sum_insert he, graphClass_add, Finset.prod_insert he, ih, edgeRaw_chordWidth]
  exact (h Finset.univ).symm

end
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FiniteIntervalExtension
section
/-! # A metric midpoint extension preserving all finite tensor prices

Normalize the prices on the old sites by their common binary diagonal, adjoin
the interpolating site, and use the same scale when taking the metric quotient.
The quotient preserves every placed price, even when tensor indices coincide.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open SiteTensor

variable {K : Type*} [Field K]

/-- A midpoint in the normalized spectral point gives a metric midpoint
extension of any finite realization of the prices. -/
theorem SpectralPlacementPrices.exists_finite_midpoint_extension : HasFiniteMidpointExtensions K := by
  classical
  intro A a b
  by_cases hab : a = b
  · subst b
    exact ⟨A, PriceEmbedding.refl _, a, by simp [IsWireMidpoint, PriceEmbedding.refl]⟩
  have : Nontrivial A.carrier := ⟨⟨a, b, hab⟩⟩
  let := Fintype.ofFinite A.carrier
  let e := Function.Embedding.refl A.carrier
  let c := A.prices.price (Raw.diagonal A.carrier K (Fin 2)) e
  obtain ⟨φ, hc, normalized⟩ := A.prices.normalized_group e
  obtain ⟨ψ, old, hma, hmb⟩ := exists_midpoint_spectral_point φ a b
  obtain ⟨Y, met, Q, j, hj, hDist, hPrice⟩ := exists_metric_price_realization ψ c hc.le
  let B : FinitePriceSpace K := ⟨Y, met, Finite.of_surjective j hj, Q⟩
  let f := j ∘ some
  have hprice {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → A.carrier) :
      Q.price T (f ∘ p) = A.prices.price T p := by
    by_cases hT : T.coeff = 0
    · exact (Q.zero_tensor T hT _).trans (A.prices.zero_tensor T hT _).symm
    change Q.price T (j ∘ (some ∘ p)) = _
    rw [hPrice, show A.prices.price T p = _ from normalized p T hT]
    have heq := ofRaw_eq_iff.mpr (Raw.group_group_equivalent T p (some : A.carrier → Option _))
    have hg := old (T.group p)
    simp only [rawLogPrice, one_mul, heq] at hg
    change c * Real.logb 2 (ψ.val _) = c * Real.logb 2 (φ.val _)
    exact congrArg (c * ·) hg
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    have h := hprice (Raw.diagonal (Fin 2) K (Fin 2)) ![x,y]
    simpa [Q.wire, A.prices.wire] using h
  let emb : PriceEmbedding A.prices B.prices := ⟨f, hf, hprice⟩
  have oldDist : dist a b = c * rawWireDistance φ 1 a b := by
    let W := Raw.diagonal (Fin 2) K (Fin 2)
    have hn : W.coeff ≠ 0 := by
      intro hz
      have h := (A.prices.zero_tensor W hz ![a,b])
      rw [show A.prices.price W ![a,b] = dist a b from A.prices.wire _] at h
      exact hab (dist_eq_zero.mp h)
    have h := normalized ![a, b] W hn
    change A.prices.price W ![a,b] = _ at h
    simpa only [W, A.prices.wire, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, rawWireDistance, rawLogPrice, one_mul] using h
  have halfway (s : A.carrier)
      (hs : rawWireDistance ψ 1 none (some s) = rawWireDistance φ 1 a b / 2) :
      dist (f s) (j none) = dist a b / 2 := by
    change dist (j (some s)) (j none) = _
    rw [dist_comm, hDist, oldDist]
    have hp : rawWireDistance ψ c none (some s) = c * rawWireDistance ψ 1 none (some s) := by
      simp [rawWireDistance, rawLogPrice]
    rw [hp, hs]
    ring
  exact ⟨B, emb, j none, by
    change dist (f a) (j none) = dist (f a) (f b) / 2 ∧
      dist (f b) (j none) = dist (f a) (f b) / 2
    rw [hf.dist_eq]
    exact ⟨halfway _ hma, halfway _ hmb⟩⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end
