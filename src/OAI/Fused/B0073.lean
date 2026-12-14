-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0013x4
import Mathlib.Algebra.MvPolynomial.Equiv
import OAI.Fused.B0047
import OAI.Fused.B0007x2
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import OAI.Computability.VPVNP.Circuits
import OAI.Fused.B0033x4
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import OAI.Fused.B0010
import OAI.Fused.B0009x0
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.Perm

-- SOURCE OAI.Computability.VPVNP.PermanentGraph
section
/-!
# The cycle-cover graph for exact-one clauses

For each occurrence `g` there are three internal vertices. Its first port meets the
arc of the variable ring corresponding to the satisfying literal. Its second port
meets the loop of its clause. Separate occurrence gadgets distinguish all parallel
clause loops. One unmarked row on each ring carries the weight of a true assignment.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

/-- Vertices outside the equality gadgets, consisting of variable-ring rows and clause
vertices. -/
abbrev Exterior (k m c : ℕ) := RingRow k m ⊕ Fin c
/-- The three internal vertices of each literal occurrence's equality gadget. -/
abbrev Interior (m : ℕ) := Fin m × Fin 3
/-- The full index set of the permanent matrix, including the equality gadgets, rings, and
clauses. -/
abbrev Vertex (k m c : ℕ) := Interior m ⊕ Exterior k m c

variable {k m c : ℕ} (occ : Fin m → Fin k × Fin c × Bool)

/-- The ring row assigned to an occurrence, on the ring of that occurrence's variable. -/
def markedPosition (g : Fin m) : RingRow k m := ((occ g).1, ⟨g.val, by omega⟩)

/-- The marked arc exists only on the ring of the occurrence's variable and only in
its satisfying direction. -/
def markedPort (u : RingRow k m) (choice : Bool) : Option (Fin m) :=
  if h : u.2.val < m then
    let g : Fin m := ⟨u.2.val, h⟩
    if (occ g).1 = u.1 ∧ choice = (occ g).2.2 then some g else none
  else none

theorem markedPort_eq_some (u : RingRow k m) (a : Bool) (g : Fin m) :
    markedPort occ u a = some g ↔ u = markedPosition occ g ∧ a = (occ g).2.2 := by
  rcases u with ⟨v, j⟩
  by_cases h : j.val < m
  · let z : Fin m := ⟨j.val, h⟩
    simp only [markedPort, h, dite_true]
    change (if (occ z).1 = v ∧ a = (occ z).2.2 then some z else none) = some g ↔ _
    split_ifs with hz
    · constructor
      · rintro hg
        obtain rfl := Option.some.inj hg
        exact ⟨Prod.ext hz.1.symm (Fin.ext rfl), hz.2⟩
      · rintro ⟨hpos, _⟩
        congr 1
        exact Fin.ext (congrArg (fun u : RingRow k m => u.2.val) hpos)
    · simp
      intro hpos hbit
      have he : z = g := Fin.ext (congrArg (fun u : RingRow k m => u.2.val) hpos)
      exact hz ⟨he ▸ (congrArg Prod.fst hpos).symm, he ▸ hbit⟩
  · simp [markedPort, h]
    intro hpos _
    have := congrArg (fun u : RingRow k m => u.2.val) hpos
    change j.val = g.val at this
    omega

/-- Destination of a ring arc, before the gadget's internal rows are expanded. -/
def ringEntry (u : RingRow k m) (a : Bool) : Vertex k m c :=
  (markedPort occ u a).elim (.inr (.inl (ringTarget u a))) (fun g => .inl (g, 0))

/-- The exterior ring vertex reached when an occurrence gadget takes the satisfying ring
direction. -/
def ringExit (g : Fin m) : Exterior k m c := .inl (ringTarget (markedPosition occ g) (occ g).2.2)

/-- The clause vertex connected to the outgoing clause port of this occurrence. -/
def clauseExit (g : Fin m) : Exterior k m c := .inr (occ g).2.1

/-- A true ring direction uses a variable label only on the dedicated row `m`. -/
def ringLabel {F : Type*} [One F] (u : RingRow k m) (a : Bool) : Fin k ⊕ F :=
  if a = true ∧ u.2.val = m then .inl u.1 else .inr 1

/-- Evaluate a ring arc at the supplied weights. Only the true direction on the dedicated row
`m` contributes the variable weight. -/
def ringWeight {R : Type*} [One R] (w : Fin k → R) (u : RingRow k m) (a : Bool) : R :=
  (ringLabel u a).elim w id

/-- The two ring arcs have distinct endpoints, including at a marked occurrence. -/
theorem ringEntry_ne (u : RingRow k m) : ringEntry occ u false ≠ ringEntry occ u true := by
  intro he
  cases h₀ : markedPort occ u false with
  | none =>
    cases h₁ : markedPort occ u true with
    | none =>
      simp [ringEntry, h₀, h₁, ringTarget] at he
      have hz : (0 : Fin (m + 2)) = 1 := add_left_cancel (a := u.2)
        (by simpa using congrArg Prod.snd he)
      exact zero_ne_one hz
    | some g => simp [ringEntry, h₀, h₁] at he
  | some g =>
    cases h₁ : markedPort occ u true with
    | none => simp [ringEntry, h₀, h₁] at he
    | some z =>
      have eq : g = z := by simpa [ringEntry, h₀, h₁] using he
      subst z
      have ha := (markedPort_eq_some occ _ _ _).mp h₀
      have hb := (markedPort_eq_some occ _ _ _).mp h₁
      exact Bool.false_ne_true (ha.2.trans hb.2.symm)

/-- Every adjacency entry is a single variable or a single scalar. -/
def graphLabels {F : Type*} [CommRing F] (b : F) : Vertex k m c → Vertex k m c → Fin k ⊕ F
  | .inl (g, i), .inl (h, j) => .inr (if g = h then equalityMatrix b i j else 0)
  | .inl (g, i), .inr v => .inr (if (i = 0 ∧ v = ringExit occ g) ∨
      (i = 1 ∧ v = clauseExit occ g) then 1 else 0)
  | .inr (.inl u), v => if v = ringEntry occ u false then ringLabel u false else
      if v = ringEntry occ u true then ringLabel u true else .inr 0
  | .inr (.inr a), .inl (g, j) => .inr (if (occ g).2.1 = a ∧ j = 1 then 1 else 0)
  | .inr (.inr _), .inr _ => .inr 0

/-- The matrix obtained by evaluating all arc labels of the permanent gadget at the specified
weights and equality-gadget parameter. -/
def graphMatrix {R : Type*} [CommRing R] (w : Fin k → R) (b : R) : Matrix (Vertex k m c) (Vertex k m c) R :=
  fun u v => (graphLabels occ b u v).elim w id

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentGraphRows
section
/-!
# Row factors of the exact-one cycle-cover graph

Regard the exterior columns as variables of the coefficient ring. Each occurrence
then supplies its three internal row factors, with the two exits contributing
exterior column variables. Each variable-ring row chooses one of two directions,
and each clause row chooses an occurrence in that clause.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {k m c : ℕ} {R : Type*} [CommRing R]
variable (occ : Fin m → Fin k × Fin c × Bool) (w : Fin k → R) (b : R)

private theorem equalityMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (i j : Fin 3) :
    f (equalityMatrix b i j) = equalityMatrix (f b) i j := by
  fin_cases i <;> fin_cases j <;> simp [equalityMatrix]

private theorem interiorRow (g : Fin m) (i : Fin 3) :
    sumAlgEquiv R (Interior m) (Exterior k m c)
      (∑ v, C (graphMatrix occ w b (.inl (g, i)) v) * X v) =
      rename (Prod.mk g)
        ((∑ j : Fin 3, C (equalityMatrix (C b) i j) * X j) +
          C (![X (ringExit occ g), X (clauseExit occ g), 0] i)) := by
  rw [Fintype.sum_sum_type]
  simp only [map_add, map_sum, map_mul, rename_C, rename_X,
    sumAlgEquiv_X_inl, sumAlgEquiv_X_inr, sumAlgEquiv_C_inl]
  congr 1
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [graphMatrix, graphLabels, apply_ite, ite_mul, equalityMatrix_map]
  · fin_cases i <;> simp [graphMatrix, graphLabels, apply_ite, ite_mul]

private theorem ringRow (u : RingRow k m) :
    sumAlgEquiv R (Interior m) (Exterior k m c)
      (∑ v, C (graphMatrix occ w b (.inr (.inl u)) v) * X v) =
      ∑ a : Bool, C (C (ringWeight w u a)) *
        sumAlgEquiv R (Interior m) (Exterior k m c) (X (ringEntry occ u a)) := by
  have e (v : Vertex k m c) :
      graphMatrix occ w b (.inr (.inl u)) v =
        (if v = ringEntry occ u true then ringWeight w u true else 0) +
        (if v = ringEntry occ u false then ringWeight w u false else 0) := by
    by_cases h : v = ringEntry occ u false
    · subst v
      simp [graphMatrix, graphLabels, ringWeight, ringEntry_ne]
    · by_cases ht : v = ringEntry occ u true <;>
        simp [graphMatrix, graphLabels, h, ht, ringWeight, (ringEntry_ne occ u).symm]
  simp only [e, Fintype.sum_bool, map_add, add_mul, Finset.sum_add_distrib, apply_ite C,
    map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_mul,
    sumAlgEquiv_C_inl]

private theorem clauseRow (a : Fin c) :
    sumAlgEquiv R (Interior m) (Exterior k m c)
      (∑ v, C (graphMatrix occ w b (.inr (.inr a)) v) * X v) =
      ∑ g : Fin m, if (occ g).2.1 = a then X (g, 1) else 0 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, map_add, map_sum, map_mul,
    sumAlgEquiv_X_inl, sumAlgEquiv_X_inr, sumAlgEquiv_C_inl]
  simp only [graphMatrix, graphLabels, Sum.elim_inr, id_eq, map_zero, zero_mul, Finset.sum_const_zero,
    add_zero]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : (occ g).2.1 = a <;> simp [hg, apply_ite, ite_mul]

/-- Decomposition into one equality factor per occurrence and one choice factor per
exterior row. The coefficients of the internal polynomials are exterior polynomials. -/
theorem rowProduct_split :
    sumAlgEquiv R (Interior m) (Exterior k m c) (rowProduct (graphMatrix occ w b)) =
      (∏ g, rename (Prod.mk g)
        (equalityRows (C b) (X (ringExit occ g)) (X (clauseExit occ g)))) *
      (∏ u : RingRow k m, ∑ a : Bool, C (C (ringWeight w u a)) *
        sumAlgEquiv R (Interior m) (Exterior k m c) (X (ringEntry occ u a))) *
      (∏ a : Fin c, ∑ g, if (occ g).2.1 = a then X (g, 1) else 0) := by
  rw [rowProduct, map_prod]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, interiorRow, ringRow,
    clauseRow, equalityRows_eq_prod, map_prod, mul_assoc]

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentDirect
section
/-!
# Direct ring edges

An unmarked edge contributes its destination column immediately. A marked edge
acquires its exterior column when the occurrence gadget uses its ring exit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

/-- Product of the exterior column variables contributed by direct ring edges. -/
noncomputable def directProduct {k m c : ℕ} {R : Type*} [CommSemiring R]
    (occ : Fin m → Fin k × Fin c × Bool) (a : RingRow k m → Bool) :
    MvPolynomial (Exterior k m c) R :=
  ∏ u, if (markedPort occ u (a u)).isSome then 1 else X (.inl (ringTarget u (a u)))

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentExpandedTerm
section
/-!
# Expanding the rows outside the equality gadgets

A term chooses a direction in each variable-ring row and an occurrence in
each clause row. The internal gadget rows are kept together until their
three squarefree column coefficients are extracted.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {k m c : ℕ} {R : Type*} [CommRing R]

/-- The summand associated to the choices in all exterior rows. -/
noncomputable def expandedTerm (occ : Fin m → Fin k × Fin c × Bool) (w : Fin k → R)
    (b : R) (a : RingRow k m → Bool) (y : Fin c → Fin m) :
    MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R) :=
  (∏ g, rename (Prod.mk g) (equalityRows (C b) (X (ringExit occ g)) (X (clauseExit occ g)))) *
    (∏ u, C (C (ringWeight w u (a u))) *
      sumAlgEquiv R (Interior m) (Exterior k m c) (X (ringEntry occ u (a u)))) *
    (∏ i, if (occ (y i)).2.1 = i then X (y i, 1) else 0)

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentExteriorDegree
section
/-!
# The exterior column coefficient of the exact-one graph

After the internal gadgets have supplied their exits, each clause contributes its
own column and each ring row contributes the column of its chosen direction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped BigOperators Classical

/-- The squarefree exterior monomial occurs exactly when every variable ring has
a single common orientation. -/
theorem coeff_ring_clause_columns {k m c : ℕ} {R : Type*} [CommSemiring R]
    (a : RingRow k m → Bool) :
    ((∏ u : RingRow k m, (X (.inl (ringTarget u (a u))) : MvPolynomial (Exterior k m c) R)) *
      ∏ z : Fin c, (X (Sum.inr z) : MvPolynomial (Exterior k m c) R)).coeff
        (fullDegree (Exterior k m c)) =
      if ∀ v j, a (v, j) = a (v, 0) then 1 else 0 := by
  let f : Exterior k m c → Exterior k m c := Sum.map (fun u => ringTarget u (a u)) id
  erw [← Fintype.prod_sum_type (fun u => (X (f u) : MvPolynomial (Exterior k m c) R))]
  simp only [X, prod_monomials, Finset.prod_const_one, coeff_monomial,
    degrees_eq_full_iff, f, Sum.map_bijective, Function.bijective_id, and_true,
    ringTarget_bijective_iff]

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentRingWeight
section
/-!
# Weight of a consistent variable ring

Only position `m` of each ring carries the variable weight. Multiplying the
row weights for a consistent choice therefore contributes one factor for
each variable assigned true.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

/-- For consistent ring orientations the product of all row weights is the
weight of the corresponding Boolean assignment. -/
theorem prod_ringWeight {k m : ℕ} {R : Type*} [CommMonoid R] (w : Fin k → R)
    (a : RingRow k m → Bool) (x : Fin k → Bool) (hx : ∀ v j, a (v, j) = x v) :
    (∏ u, ringWeight w u (a u)) = ∏ v, if x v then w v else 1 := by
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro v _
  let j₀ : Fin (m + 2) := ⟨m, by omega⟩
  rw [Finset.prod_eq_single_of_mem j₀ (Finset.mem_univ _)]
  · cases hv : x v <;> simp [ringWeight, ringLabel, hx, hv, j₀]
  · intro j _ hj
    have hval : j.val ≠ m := fun he => hj (Fin.ext he)
    simp [ringWeight, ringLabel, hval]

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentLabels
section
/-!
# Literal projections of the generic permanent

A weighted directed graph whose edges carry constants or variables gives a
projection of the permanent. A simultaneous reindexing of both matrix axes
lets us use any finite vertex type.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

/-- Relabeling the vertices bijectively preserves all cycle-cover weights. -/
theorem permanent_submatrix_equiv_self {I J R : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommSemiring R] (e : I ≃ J) (M : Matrix J J R) :
    (M.submatrix e e).permanent = M.permanent := by
  unfold Matrix.permanent
  apply Fintype.sum_equiv (Equiv.permCongr e)
  intro π
  apply Fintype.prod_equiv e
  intro i
  simp

/-- A finite matrix with literal labels is obtained by a projection of the
generic square matrix of the same order. -/
theorem exists_permanent_label_projection {V σ F : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring F] {n : ℕ} (hn : Fintype.card V = n) (label : V → V → σ ⊕ F) :
    ∃ φ : Projection F (Fin n × Fin n) σ, φ.hom (permanentPolynomial F n) =
      (Matrix.of fun i j => (label i j).elim X C).permanent := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  let φ : Projection F (Fin n × Fin n) σ := fun ij => label (e ij.1) (e ij.2)
  refine ⟨φ, ?_⟩
  let M : Matrix V V (MvPolynomial σ F) := Matrix.of fun i j => (label i j).elim X C
  calc
    φ.hom (permanentPolynomial F n) = (M.submatrix e e).permanent := by
      simp [permanentPolynomial, Matrix.permanent, Projection.hom, φ, M]
    _ = M.permanent := permanent_submatrix_equiv_self e M

variable {k m c : ℕ}

private theorem map_equalityMatrix {F R : Type*} [CommRing F] [CommRing R] (h : F →+* R)
    (b : F) (i j : Fin 3) : h (equalityMatrix b i j) = equalityMatrix (h b) i j := by
  fin_cases i <;> fin_cases j <;> simp [equalityMatrix]

private theorem map_ringLabel {F R : Type*} [CommRing F] [CommRing R] (h : F →+* R)
    (u : RingRow k m) (a : Bool) :
    (ringLabel (F := F) u a).map id h = ringLabel u a := by
  unfold ringLabel
  split <;> simp

/-- Scalar specialization of the graph acts entrywise on its scalar labels. -/
theorem map_graphLabels {F R : Type*} [CommRing F] [CommRing R] (h : F →+* R)
    (occ : Fin m → Fin k × Fin c × Bool) (b : F) (u v : Vertex k m c) :
    (graphLabels occ b u v).map id h = graphLabels occ (h b) u v := by
  rcases u with ⟨g, i⟩ | (x | a)
  · rcases v with ⟨g', j⟩ | y
    · simp [graphLabels, apply_ite h, map_equalityMatrix]
    · simp [graphLabels, apply_ite h]
  · simp only [graphLabels]
    split
    · exact map_ringLabel h x false
    · split
      · exact map_ringLabel h x true
      · simp
  · rcases v with ⟨g, j⟩ | y <;> simp [graphLabels, apply_ite h]

theorem card_graphVertex (k m c : ℕ) :
    Fintype.card (Vertex k m c) = 3 * m + k * (m + 2) + c := by
  simp only [Vertex, Interior, Exterior, RingRow, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  omega

/-- Reindex the gadget graph and use each entry as a literal variable or constant
of the generic permanent. This uses exactly three internal vertices per occurrence,
one ring of length `m + 2` per variable, and one vertex per clause. -/
theorem weightedLabelsProjection {F σ : Type*} [CommRing F]
    (occ : Fin m → Fin k × Fin c × Bool) (w : Projection F (Fin k) σ) (b : F) :
    ∃ φ : Projection F
        (Fin (3 * m + k * (m + 2) + c) × Fin (3 * m + k * (m + 2) + c)) σ,
      φ.hom (permanentPolynomial F (3 * m + k * (m + 2) + c)) =
        (graphMatrix occ (fun i => (w i).elim X C) (C b)).permanent := by
  let label (u v : Vertex k m c) : σ ⊕ F := (graphLabels occ b u v).elim w Sum.inr
  obtain ⟨φ, hp⟩ := exists_permanent_label_projection (card_graphVertex k m c) label
  refine ⟨φ, hp.trans ?_⟩
  congr 1
  ext u v
  simp only [Matrix.of_apply, graphMatrix, ← map_graphLabels (C : F →+* MvPolynomial σ F),
    label]
  cases graphLabels occ b u v <;> rfl

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentEntryProduct
section
/-!
# Separating exterior ring edges from occurrence ports

A ring row chooses either a direct edge to the next exterior column or an
edge to the first interior column of its occurrence gadget. Multiplying the
row choices uses each active occurrence port exactly once.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {R : Type*} [CommSemiring R] {k m c : ℕ}

/-- Under the variable-splitting equivalence, ring inputs factor into the
direct exterior product and one interior variable for each active occurrence. -/
theorem ringEntry_product (occ : Fin m → Fin k × Fin c × Bool) (a : RingRow k m → Bool) :
    (∏ u, sumAlgEquiv R (Interior m) (Exterior k m c) (X (ringEntry occ u (a u)))) =
      C (directProduct (R := R) occ a) *
        ∏ g, if a (markedPosition occ g) = (occ g).2.2 then X (g, (0 : Fin 3)) else 1 := by
  let pick (u : RingRow k m) := markedPort occ u (a u)
  let direct (u : RingRow k m) : MvPolynomial (Exterior k m c) R :=
    if (pick u).isSome then 1 else X (.inl (ringTarget u (a u)))
  let port (g : Fin m) : MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R) := X (g, 0)
  have entry (u : RingRow k m) :
      sumAlgEquiv R (Interior m) (Exterior k m c) (X (ringEntry occ u (a u))) =
        C (direct u) * (pick u).elim 1 port := by
    cases hp : markedPort occ u (a u) <;> simp [pick, direct, port, ringEntry, hp]
  have hpick (u : RingRow k m) (g : Fin m) :
      pick u = some g ↔ u = markedPosition occ g ∧ decide (a (markedPosition occ g) = (occ g).2.2) = true := by
    simp only [pick, decide_eq_true_eq, markedPort_eq_some]
    exact and_congr_right fun he => he ▸ Iff.rfl
  rw [Finset.prod_congr rfl (fun u _ => entry u), Finset.prod_mul_distrib, ← map_prod]
  congr 1
  simpa [port] using prod_optional_ports pick (markedPosition occ)
    (fun g => decide (a (markedPosition occ g) = (occ g).2.2)) hpick port

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentExterior
section
/-!
# Exterior columns after matching the two gadget ports

In a compatible choice, each occurrence used by its variable ring is also chosen
by its clause. Its two exits supply the missing ring and clause columns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped Classical

variable {k m c : ℕ} {R : Type*} [CommSemiring R]
variable (occ : Fin m → Fin k × Fin c × Bool) (a : RingRow k m → Bool)

/-- The exits of the active gadgets replace exactly the ring columns omitted
by the direct edges. -/
private theorem restore_ring_columns :
    directProduct (R := R) occ a *
        (∏ g, if a (markedPosition occ g) = (occ g).2.2 then X (ringExit occ g) else 1) =
      ∏ u, X (.inl (ringTarget u (a u))) := by
  let active (g : Fin m) := decide (a (markedPosition occ g) = (occ g).2.2)
  have hp (u : RingRow k m) (g : Fin m) :
      markedPort occ u (a u) = some g ↔ u = markedPosition occ g ∧ active g = true := by
    rw [markedPort_eq_some]
    simp only [active, decide_eq_true_eq]
    exact and_congr_right (fun h => h ▸ Iff.rfl)
  have hr := prod_optional_ports (fun u => markedPort occ u (a u)) (markedPosition occ)
    active hp (fun g => (X (ringExit occ g) : MvPolynomial (Exterior k m c) R))
  simp only [active, decide_eq_true_eq] at hr
  rw [← hr, directProduct, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro u _
  cases h : markedPort occ u (a u) with
  | none => simp
  | some g =>
    obtain ⟨hpos, hbit⟩ := (markedPort_eq_some occ u (a u) g).mp h
    simp [ringExit, ← hpos, ← hbit]

/-- A matched term uses every clause column once and the same ring columns as
the original ring assignment. -/
theorem matched_exterior_columns (y : Fin c → Fin m)
    (hy : ∀ z, (occ (y z)).2.1 = z)
    (hmatch : ∀ g, a (markedPosition occ g) = (occ g).2.2 ↔ y (occ g).2.1 = g) :
    directProduct (R := R) occ a *
      (∏ g, if a (markedPosition occ g) = (occ g).2.2
        then X (ringExit occ g) * X (clauseExit occ g) else 1) =
      (∏ u, X (.inl (ringTarget u (a u)))) * ∏ z : Fin c, X (.inr z) := by
  have hsplit :
      (∏ g, if a (markedPosition occ g) = (occ g).2.2
        then X (ringExit occ g) * X (clauseExit occ g) else 1) =
      (∏ g, if a (markedPosition occ g) = (occ g).2.2 then X (ringExit occ g) else 1) *
        (∏ g, if y (occ g).2.1 = g then (X (clauseExit occ g) : MvPolynomial (Exterior k m c) R)
          else 1) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    by_cases h : a (markedPosition occ g) = (occ g).2.2
    · simp [h, (hmatch g).mp h]
    · simp [h, mt (hmatch g).mpr h]
  have hc := prod_clause_ports y (fun g => (occ g).2.1) hy
    (fun g => (X (clauseExit occ g) : MvPolynomial (Exterior k m c) R))
  rw [hsplit, ← mul_assoc, restore_ring_columns, ← hc]
  simp [clauseExit, hy]

/-- A matched term supplies the full exterior degree exactly for consistent rings. -/
theorem coeff_exterior_matched (y : Fin c → Fin m)
    (hy : ∀ z, (occ (y z)).2.1 = z)
    (hmatch : ∀ g, a (markedPosition occ g) = (occ g).2.2 ↔ y (occ g).2.1 = g) :
    (directProduct (R := R) occ a *
      (∏ g, if a (markedPosition occ g) = (occ g).2.2
        then X (ringExit occ g) * X (clauseExit occ g) else 1)).coeff
      (fullDegree (Exterior k m c)) = if ∀ v j, a (v, j) = a (v, 0) then 1 else 0 := by
  rw [matched_exterior_columns occ a y hy hmatch, coeff_ring_clause_columns]

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentFactors
section
/-!
# Coefficient extraction on disjoint variable blocks

When a product has one factor for each block of variables, each choice of monomials
in the factors contributes to a different monomial of the product.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped BigOperators

variable {G J V R : Type*} [CommSemiring R]

private theorem blockDegrees_apply [Fintype G] (d : G → J →₀ ℕ) (g : G) (j : J) :
    (∑ i, (d i).mapDomain (Prod.mk i)) (g, j) = d g j := by
  classical
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single g]
  · exact Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective g) _ _
  · intro i _ hi
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨_, he⟩
    exact hi (congrArg Prod.fst he)
  · simp

private theorem blockDegrees_eq_full_iff [Fintype G] [DecidableEq G]
    [Fintype J] [DecidableEq J] (d : G → J →₀ ℕ) :
    (∑ i, (d i).mapDomain (Prod.mk i)) = fullDegree (G × J) ↔ d = fun _ => fullDegree J := by
  constructor
  · intro h
    funext g
    ext j
    simpa only [blockDegrees_apply, fullDegree_apply] using DFunLike.congr_fun h (g, j)
  · rintro rfl
    ext ⟨g, j⟩
    simp only [blockDegrees_apply, fullDegree_apply]

/-- Each block must supply exactly its own squarefree monomial. -/
theorem coeff_fullDegree_prod_rename [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J]
    (f : G → MvPolynomial J R) :
    (∏ g, rename (Prod.mk g) (f g)).coeff (fullDegree (G × J)) =
      ∏ g, (f g).coeff (fullDegree J) := by
  classical
  have hexp (g : G) : rename (Prod.mk g) (f g) =
      ∑ d ∈ (f g).support, monomial (d.mapDomain (Prod.mk g)) ((f g).coeff d) := by
    conv_lhs => rw [(f g).as_sum, map_sum]
    simp only [rename_monomial]
  simp only [hexp, Finset.prod_univ_sum, prod_monomials, coeff_sum, coeff_monomial,
    blockDegrees_eq_full_iff, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Fintype.mem_piFinset, mem_support_iff, not_forall, not_not] at h
    obtain ⟨g, hg⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ g) hg).symm

/-- Squarefree coefficient extraction across a sum of variable types can be performed
in two steps, first in the left block and then in the right block. -/
theorem coeff_fullDegree_sum [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
    (p : MvPolynomial (J ⊕ V) R) :
    p.coeff (fullDegree (J ⊕ V)) =
      ((sumAlgEquiv R J V p).coeff (fullDegree J)).coeff (fullDegree V) := by
  change p.coeff (fullDegree (J ⊕ V)) =
    (AddMonoidAlgebra.domCongr R R Finsupp.sumFinsuppAddEquivProdFinsupp p).coeff
      (fullDegree J, fullDegree V)
  rw [AddMonoidAlgebra.coeff_domCongr]
  congr 1
  ext (j | v) <;> simp only [fullDegree_apply, Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl,
    Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inr]

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentPortProduct
section
/-!
# Coefficient of a product of equality gadgets

Each copy has three private columns. Once the incoming port choices have been
fixed, the squarefree coefficient factors across copies. A disagreement in a
single copy makes the entire coefficient vanish.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- All incoming port pairs must agree, and each used pair contributes both
of its exit weights. -/
theorem coeff_portProduct {m : ℕ} (b : R) (hb : -2 * b = 1) (A B : Fin m → R)
    (active picked : Fin m → Bool) :
    ((∏ g, rename (Prod.mk g) (equalityRows b (A g) (B g))) *
      (∏ g, if active g then X (g, (0 : Fin 3)) else 1) *
      (∏ g, if picked g then X (g, (1 : Fin 3)) else 1)).coeff
        (fullDegree (Fin m × Fin 3)) =
      if ∀ g, active g = picked g then ∏ g, if active g then A g * B g else 1 else 0 := by
  let localRows (g : Fin m) : MvPolynomial (Fin 3) R :=
    (if active g then X 0 else 1) * (if picked g then X 1 else 1) * equalityRows b (A g) (B g)
  have hprod :
      (∏ g, rename (Prod.mk g) (equalityRows b (A g) (B g))) *
        (∏ g, if active g then X (g, (0 : Fin 3)) else 1) *
        (∏ g, if picked g then X (g, (1 : Fin 3)) else 1) =
      ∏ g, rename (Prod.mk g) (localRows g) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    cases ha : active g <;> cases hp : picked g <;> simp [localRows, ha, hp, mul_comm, mul_left_comm, mul_assoc]
  rw [hprod, coeff_fullDegree_prod_rename]
  simp only [localRows, coeff_equalityRows b _ _ hb]
  by_cases h : ∀ g, active g = picked g
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro g _
    rw [h g]
    cases picked g <;> rfl
  · rw [ite_eq_right h]
    obtain ⟨g, hg⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ g)
    cases ha : active g <;> cases hp : picked g <;> simp_all

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineSimulation
section
/-!
# Finite tape windows for the coefficient verifier

For a run of at most `r` steps, keep `2*r+1` cells of each tape centered at its
current head. A move shifts this array by one, reading a blank at the outside
edge. The cells with distance at most the remaining running time continue to
agree with the unbounded two-way tapes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

/-- A cell of the finite tape window of radius `r`, numbered from the left edge. -/
abbrev WindowCell (r : ℕ) := Fin (2 * r + 1)
/-- The symbol stored at each cell of a finite head-centered tape window. -/
abbrev WindowTape (r : ℕ) := WindowCell r → Symbol

/-- The cell scanned by the head in a radius-`r` window. -/
def windowCenter (r : ℕ) : WindowCell r := ⟨r, by omega⟩

/-- The old cell which moves into a given position after a head motion. -/
def shiftSource {r : ℕ} (move : Fin 3) (i : WindowCell r) : Option (WindowCell r) :=
  match move.val with
  | 0 => some i
  | 1 => if i.val = 0 then none else some ⟨i.val - 1, by have := i.isLt; omega⟩
  | _ => if h : i.val + 1 < 2 * r + 1 then some ⟨i.val + 1, h⟩ else none

/-- Write the head cell, then move the head and shift the whole window. -/
def windowUpdate {r : ℕ} (old : WindowTape r) (write move : Fin 3) (i : WindowCell r) : Symbol :=
  match shiftSource move i with
  | none => 0
  | some j => if j = windowCenter r then write else old j

/-- A machine configuration restricted to the two tape windows used by the bounded verifier. -/
structure WindowConfig (extra r : ℕ) where
  /-- Current running or halting state in the window simulation. -/
  state : Fin (extra + 2)
  /-- The head-centered window of the input tape. -/
  firstTape : WindowTape r
  /-- The head-centered window of the work tape. -/
  secondTape : WindowTape r

/-- State bits, followed by the symbol bits of the two finite tape windows. -/
abbrev WindowRegister (n r : ℕ) := Fin (n + 2) ⊕ (Bool × WindowCell r × Symbol)

/-- Boolean tests for the current state at each candidate state index and for each candidate
symbol at every represented cell of either tape. -/
def registerEncoding {n e r : ℕ} (c : WindowConfig e r) : WindowRegister n r → Bool
  | .inl q => decide (c.state.val = q.val)
  | .inr (false, i, s) => decide (c.firstTape i = s)
  | .inr (true, i, s) => decide (c.secondTape i = s)

/-- Look up the literal transition row using the current state and the symbols at both window
centers. -/
def windowBranches {r : ℕ} (p : Program) (c : WindowConfig p.extra r) : Branches p.extra :=
  p.rows[(c.state.val - 2) * 9 + (c.firstTape (windowCenter r)).val * 3 +
    (c.secondTape (windowCenter r)).val]?.getD .stop

/-- Select a branch using the path bit. A deterministic row accepts only the false choice bit. -/
def chosenInstruction {extra : ℕ} (row : Branches extra) (bit : Bool) :
    Option (Instruction extra) :=
  match row with
  | .stop => none
  | .one a => if bit then none else some a
  | .two a b => some (if bit then b else a)

/-- Select the next instruction of a running configuration from the literal table and path bit. -/
def windowInstruction {r : ℕ} (p : Program) (c : WindowConfig p.extra r) (bit : Bool) :
    Option (Instruction p.extra) :=
  if 2 ≤ c.state.val then chosenInstruction (windowBranches p c) bit else none

/-- Apply one instruction, updating the state and recentering both finite tape windows after
their head moves. -/
def windowAdvance {extra r : ℕ} (c : WindowConfig extra r) (a : Instruction extra) :
    WindowConfig extra r where
  state := a.target
  firstTape := windowUpdate c.firstTape a.firstSymbol a.firstMove
  secondTape := windowUpdate c.secondTape a.secondSymbol a.secondMove

/-- One deterministic step, including rejection of invalid choices and nonzero padding. -/
def windowStep {r : ℕ} (p : Program) (c : WindowConfig p.extra r) (bit : Bool) :
    WindowConfig p.extra r :=
  match windowInstruction p c bit with
  | some a => windowAdvance c a
  | none => { c with state := if c.state.val = 1 ∧ bit = false then 1 else 0 }

/-- Signed displacement of a window cell from the head. -/
def windowOffset {r : ℕ} (i : WindowCell r) : ℤ := (i.val : ℤ) - r

/-- Agreement on all cells reachable in the remaining `t` transitions. -/
def TapeAgrees {r : ℕ} (t : ℕ) (w : WindowTape r) (c : Turing.Tape Symbol) : Prop :=
  ∀ i, -(t : ℤ) ≤ windowOffset i → windowOffset i ≤ t → w i = c.nth (windowOffset i)

/-- The finite and unbounded configurations have the same state, and their two tapes agree at
every represented offset between minus t and t, inclusive. -/
structure WindowAgrees {extra r : ℕ} (t : ℕ) (w : WindowConfig extra r) (c : Config extra) :
    Prop where
  state : w.state = c.state
  first : TapeAgrees t w.firstTape c.firstTape
  second : TapeAgrees t w.secondTape c.secondTape

private theorem TapeAgrees.head {r t : ℕ} {w : WindowTape r} {c : Turing.Tape Symbol}
    (h : TapeAgrees t w c) : w (windowCenter r) = c.head := by
  simpa [windowOffset, windowCenter] using h (windowCenter r) (by simp [windowOffset, windowCenter])
    (by simp [windowOffset, windowCenter])

private theorem TapeAgrees.mono {r t : ℕ} {w : WindowTape r} {c : Turing.Tape Symbol}
    (h : TapeAgrees (t + 1) w c) : TapeAgrees t w c :=
  fun i hlo hhi => h i (by omega) (by omega)

private theorem shiftSource_inside {r t : ℕ} (hr : t + 1 ≤ r) (m : Fin 3) (i : WindowCell r)
    (hlo : -(t : ℤ) ≤ windowOffset i) (hhi : windowOffset i ≤ t) :
    ∃ j, shiftSource m i = some j ∧
      windowOffset j = windowOffset i + (if m.val = 0 then 0 else if m.val = 1 then -1 else 1) := by
  unfold windowOffset at *
  have hi := i.isLt
  rcases m with ⟨m, hm⟩
  match m with
  | 0 => exact ⟨i, rfl, by simp⟩
  | 1 =>
    have hpos : i.val ≠ 0 := by omega
    exact ⟨⟨i.val - 1, by omega⟩, by simp [shiftSource, hpos], by simp; omega⟩
  | m + 2 =>
    have hlt : i.val + 1 < 2 * r + 1 := by omega
    exact ⟨⟨i.val + 1, hlt⟩, by simp [shiftSource, hlt], by simp; omega⟩

private theorem windowBranches_eq {r t : ℕ} (p : Program) {w : WindowConfig p.extra r}
    {c : Config p.extra} (h : WindowAgrees t w c) : windowBranches p w = branches p c := by
  simp [windowBranches, branches, h.state, h.first.head, h.second.head]


private theorem updateTape_nth (c : Turing.Tape Symbol) (b m : Fin 3) (i : ℤ) :
    (updateTape c b m).nth i =
      (c.write b).nth (i + (if m.val = 0 then 0 else if m.val = 1 then -1 else 1)) := by
  rcases m with ⟨m, hm⟩
  match m with
  | 0 => simp [updateTape]
  | 1 => simp [updateTape, sub_eq_add_neg]
  | m + 2 => simp [updateTape]

private theorem TapeAgrees.update {r t : ℕ} {w : WindowTape r} {c : Turing.Tape Symbol}
    (h : TapeAgrees (t + 1) w c) (hr : t + 1 ≤ r) (b m : Fin 3) :
    TapeAgrees t (windowUpdate w b m) (updateTape c b m) := by
  intro i hlo hhi
  obtain ⟨j, hj, hoff⟩ := shiftSource_inside hr m i hlo hhi
  have hlo' : -(↑(t + 1 : ℕ) : ℤ) ≤ windowOffset j := by
    rw [hoff]
    split_ifs <;> omega
  have hhi' : windowOffset j ≤ (t + 1 : ℕ) := by
    rw [hoff]
    split_ifs <;> omega
  have hc : j = windowCenter r ↔ windowOffset j = 0 := by
    rw [Fin.ext_iff]
    simp only [windowCenter, windowOffset]
    omega
  rw [updateTape_nth, ← hoff, Turing.Tape.write_nth]
  simp only [windowUpdate, hj, hc, h j hlo' hhi']

private theorem WindowAgrees.advance {r t extra : ℕ}
    {w : WindowConfig extra r} {c : Config extra}
    (h : WindowAgrees (t + 1) w c) (hr : t + 1 ≤ r) (a : Instruction extra) :
    WindowAgrees t (windowAdvance w a) (advance c a) :=
  ⟨rfl, h.first.update hr _ _, h.second.update hr _ _⟩

/-- One tick preserves agreement on the portion of the tape reachable by future ticks. -/
theorem windowStep_agrees {r t : ℕ} (p : Program) {w : WindowConfig p.extra r}
    {c : Config p.extra} (h : WindowAgrees (t + 1) w c) (hr : t + 1 ≤ r) (bit : Bool) :
    WindowAgrees t (windowStep p w bit) (choiceStep p c bit) := by
  have hw := windowBranches_eq p h
  by_cases ha : c.state.val = 1
  · cases bit <;> simp [windowStep, windowInstruction, choiceStep, h.state, ha] <;>
      exact ⟨by apply Fin.ext; simp [reject, ha], h.first.mono, h.second.mono⟩
  by_cases hz : c.state.val = 0
  · simp [windowStep, windowInstruction, choiceStep, h.state, hz]
    exact ⟨by apply Fin.ext; simp [hz], h.first.mono, h.second.mono⟩
  have hrun : 2 ≤ c.state.val := by omega
  simp only [windowStep, windowInstruction, choiceStep, h.state, hw, hrun, ha, hz, ite_true,
    ite_false, false_and]
  cases hb : branches p c with
  | stop => exact ⟨rfl, h.first.mono, h.second.mono⟩
  | one a =>
    cases bit
    · exact h.advance hr a
    · exact ⟨rfl, h.first.mono, h.second.mono⟩
  | two a b => exact h.advance hr _

/-- Run the machine on a finite window, consuming one bit per step. -/
def windowRun {r : ℕ} (p : Program) (c : WindowConfig p.extra r) (bits : List Bool) :
    WindowConfig p.extra r :=
  bits.foldl (windowStep p) c

theorem windowRun_agrees {r : ℕ} (p : Program) (bits : List Bool) (hr : bits.length ≤ r)
    (w : WindowConfig p.extra r) (c : Config p.extra) (h : WindowAgrees bits.length w c) :
    WindowAgrees 0 (windowRun p w bits) (bits.foldl (choiceStep p) c) := by
  induction bits generalizing w c with
  | nil => exact h
  | cons b bs ih =>
    exact ih (by simp at hr; omega) _ _ (windowStep_agrees p h hr b)

/-- Load input bits on and to the right of the first tape head. -/
def windowInitial {n : ℕ} (p : Program) (r : ℕ) (x : Fin n → Bool) :
    WindowConfig p.extra r where
  state := if h : p.extra = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩
  firstTape := fun i =>
    if h : r ≤ i.val ∧ i.val - r < n then if x ⟨i.val - r, h.2⟩ then 2 else 1 else 0
  secondTape := fun _ => 0

private theorem tape_nth_mk₁ (xs : List Symbol) (i : ℤ) :
    (Turing.Tape.mk₁ xs).nth i = if 0 ≤ i then xs[i.toNat]?.getD 0 else 0 := by
  cases i with
  | ofNat k =>
    change (Turing.Tape.mk' (Turing.ListBlank.mk []) (Turing.ListBlank.mk xs)).nth (k : ℤ) = _
    simp [Turing.ListBlank.nth_mk]
    rw [← List.getD_default_eq_getI, List.getD_eq_getElem?_getD]
    rfl
  | negSucc k =>
    change (Turing.ListBlank.mk ([] : List Symbol)).nth k = _
    simp [Turing.ListBlank.nth_mk]

theorem windowInitial_agrees {n : ℕ} (p : Program) (r t : ℕ) (x : Fin n → Bool) :
    WindowAgrees t (windowInitial p r x) (initial p (List.ofFn x)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i _ _
    change (if h : r ≤ i.val ∧ i.val - r < n then if x ⟨i.val - r, h.2⟩ then 2 else 1 else 0)
      = (Turing.Tape.mk₁ ((List.ofFn x).map fun b => if b then (2 : Symbol) else 1)).nth (windowOffset i)
    rw [tape_nth_mk₁]
    have hto : (windowOffset i).toNat = i.val - r := by unfold windowOffset; omega
    have hnonneg : 0 ≤ windowOffset i ↔ r ≤ i.val := by unfold windowOffset; omega
    simp only [hto, hnonneg]
    by_cases hlo : r ≤ i.val
    · by_cases hhi : i.val - r < n
      · simp [hlo, hhi]
      · simp [hlo, hhi]
    · simp [hlo]
  · intro i _ _
    change 0 = (Turing.Tape.mk₁ []).nth (windowOffset i)
    simp [tape_nth_mk₁]

/-- The bounded register machine computes the canonical witness predicate for the actual
two-way-tape program, including both halting states and all branch counts. -/
theorem windowRun_acceptsChoices {n : ℕ} (p : Program) (t r : ℕ) (ht : t ≤ r)
    (x : Fin n → Bool) (w : Fin t → Bool) :
    decide ((windowRun p (windowInitial p r x) (List.ofFn w)).state.val = 1) =
      acceptsChoices p t (initial p (List.ofFn x)) w := by
  rw [acceptsChoices_eq_foldl]
  have h := windowRun_agrees p (List.ofFn w) (by simpa using ht) _ _
    (windowInitial_agrees p r (List.ofFn w).length x)
  rw [h.state]

end UniversalMachine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PairedFamily
section
/-!
# Paired variables for the universal counting polynomial

In equation (1.1) of *VP and VNP differ over every field*, the monomial for a word
`x` takes precisely one variable from each pair, with the second index recording its bit.
The coefficient and degree calculations hold for every coefficient function over a
commutative semiring.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- The exponent vector for the word `x` in the paired variables. -/
noncomputable def pairedExponent (x : Fin n → Bool) : (Fin n × Bool) →₀ ℕ :=
  ∑ j, Finsupp.single (j, x j) 1

@[simp] theorem pairedExponent_apply (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    pairedExponent x (i, b) = if x i = b then 1 else 0 := by
  classical
  rw [pairedExponent, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp [Finsupp.single_apply]
  · intro j _ hji
    simp [hji]
  · simp

theorem pairedExponent_injective : Function.Injective (@pairedExponent n) := by
  intro x y h
  funext i
  have e := DFunLike.congr_fun h (i, y i)
  simpa [pairedExponent_apply] using e

/-- The polynomial in (1.1), with `u` providing its coefficients. -/
noncomputable def pairedPolynomial (u : (Fin n → Bool) → R) : MvPolynomial (Fin n × Bool) R :=
  ∑ x, C (u x) * ∏ j, X (j, x j)

theorem pairedPolynomial_eq_sum_monomial (u : (Fin n → Bool) → R) :
    pairedPolynomial u = ∑ x, monomial (pairedExponent x) (u x) := by
  simp only [pairedPolynomial, pairedExponent, monomial_sum_index, X]

/-- The coefficient of the monomial indexed by `x` recovers the value at `x`. -/
@[simp] theorem coeff_pairedPolynomial (u : (Fin n → Bool) → R) (x : Fin n → Bool) :
    (pairedPolynomial u).coeff (pairedExponent x) = u x := by
  classical
  simp [pairedPolynomial_eq_sum_monomial, coeff_monomial,
    pairedExponent_injective.eq_iff]

theorem pairedPolynomial_isHomogeneous (u : (Fin n → Bool) → R) :
    (pairedPolynomial u).IsHomogeneous n := by
  rw [pairedPolynomial_eq_sum_monomial]
  apply IsHomogeneous.sum
  intro x _
  apply isHomogeneous_monomial
  simp [pairedExponent, Finsupp.degree_single]

/-- Each individual variable has degree at most one, including in positive characteristic. -/
theorem pairedPolynomial_multilinear (u : (Fin n → Bool) → R) (z : Fin n × Bool) :
    (pairedPolynomial u).degreeOf z ≤ 1 := by
  classical
  rw [pairedPolynomial_eq_sum_monomial]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun x _ ↦ ?_)
  by_cases h : u x = 0
  · simp [h]
  · rcases z with ⟨i, b⟩
    rw [degreeOf_monomial_eq _ _ h, pairedExponent_apply]
    split <;> decide

theorem map_pairedPolynomial {S : Type*} [CommSemiring S] (f : R →+* S)
    (u : (Fin n → Bool) → R) :
    MvPolynomial.map f (pairedPolynomial u) = pairedPolynomial (f ∘ u) := by
  simp [pairedPolynomial]

theorem pairedPolynomial_totalDegree (u : (Fin n → Bool) → R) (x : Fin n → Bool)
    (hx : u x ≠ 0) : (pairedPolynomial u).totalDegree = n := by
  apply (pairedPolynomial_isHomogeneous u).totalDegree
  intro h
  apply hx
  rw [← coeff_pairedPolynomial u x, h]
  rfl

/-- Equation (1.1) over the integers, using the clocked table encoding from §1.1. -/
noncomputable def P (n : ℕ) : MvPolynomial (Fin n × Bool) ℤ :=
  pairedPolynomial (fun x ↦ (acceptingCount x : ℤ))

/-- Interpretation of the integer polynomial in a commutative ring. -/
theorem map_P {S : Type*} [CommRing S] (n : ℕ) :
    MvPolynomial.map (Int.castRingHom S) (P n) =
      pairedPolynomial (fun x ↦ (acceptingCount x : S)) := by
  rw [P, map_pairedPolynomial]
  simp [Function.comp_def]

/-- Expansion over input words and their canonical machine-choice strings. The verifier
in this identity is the deterministic Boolean function `verifiesInput`. -/
theorem map_P_eq_sum_witnesses {S : Type*} [CommRing S] (n : ℕ) :
    MvPolynomial.map (Int.castRingHom S) (P n) =
      ∑ x : Fin n → Bool, ∑ w : Fin (n ^ clockExponent) → Bool,
        (if verifiesInput x w then 1 else 0) *
          ∏ j, (X (j, x j) : MvPolynomial (Fin n × Bool) S) := by
  rw [map_P, pairedPolynomial]
  apply Finset.sum_congr rfl
  intro x _
  rw [acceptingCount_eq_sum_witnesses, map_sum, Finset.sum_mul]
  simp [apply_ite C]

@[simp] theorem coeff_P (x : Fin n → Bool) :
    (P n).coeff (pairedExponent x) = (acceptingCount x : ℤ) :=
  coeff_pairedPolynomial _ _

theorem P_isHomogeneous (n : ℕ) : (P n).IsHomogeneous n :=
  pairedPolynomial_isHomogeneous _

theorem P_multilinear (n : ℕ) (z : Fin n × Bool) : (P n).degreeOf z ≤ 1 :=
  pairedPolynomial_multilinear _ _

/-- The formal total degree remains exactly `n` after base change, including in positive
characteristic. For positive lengths, the all-zero input has exactly one accepting path. -/
theorem totalDegree_map_P {S : Type*} [CommRing S] [Nontrivial S] (n : ℕ) :
    (MvPolynomial.map (Int.castRingHom S) (P n)).totalDegree = n := by
  rw [map_P]
  by_cases hn : n = 0
  · subst n
    exact Nat.le_zero.mp (pairedPolynomial_isHomogeneous _).totalDegree_le
  · apply pairedPolynomial_totalDegree _ (fun _ ↦ false)
    simp [acceptingCount_allFalse (Nat.pos_of_ne_zero hn)]

theorem P_totalDegree (n : ℕ) : (P n).totalDegree = n := by
  by_cases hn : n = 0
  · subst n
    exact Nat.le_zero.mp (P_isHomogeneous 0).totalDegree_le
  · apply pairedPolynomial_totalDegree _ (fun _ ↦ false)
    simp [acceptingCount_allFalse (Nat.pos_of_ne_zero hn)]

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.Pinning
section
/-!
# Pinning the program bits

In §1.1 of *VP and VNP differ over every field*, a fixed prefix selects a
program, and the remaining bits encode a directed graph. Pinning a prefix
removes every monomial belonging to a different program. The Hamiltonian
cycle projection follows whenever the selected program counts each spanning
cycle once and rejects all other adjacency matrices within the clock.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped BigOperators
open MvPolynomial

section

variable {E R : Type*} [CommSemiring R] {p k : ℕ}

/-- The projection pins the prefix. Each suffix bit selects either one or its edge variable. -/
def pinVariables (bits : Fin p → Bool) (edge : Fin k ≃ E) : Projection R (Fin (p + k) × Bool) E :=
  fun v => Fin.append (fun i ↦ Sum.inr (if v.2 = bits i then 1 else 0))
    (fun j ↦ if v.2 then Sum.inl (edge j) else Sum.inr 1) v.1

private def appendEdgeBits (edge : Fin k ≃ E) :
    ((Fin p → Bool) × (E → Bool)) ≃ (Fin (p + k) → Bool) where
  toFun w := Fin.append w.1 (w.2 ∘ edge)
  invFun w := (w ∘ Fin.castAdd k, fun e ↦ w (Fin.natAdd p (edge.symm e)))
  left_inv := by
    intro w
    ext i <;> simp [Function.comp_def]
  right_inv := by
    intro w
    simpa [Function.comp_def] using (Fin.append_castAdd_natAdd (f := w))

private theorem pinVariables_product [Fintype E] (bits actual : Fin p → Bool)
    (edge : Fin k ≃ E) (x : E → Bool) :
    (∏ j, (pinVariables (R := R) bits edge (j, Fin.append actual (x ∘ edge) j)).elim X C) =
      if actual = bits then ∏ e, if x e then X e else 1 else 0 := by
  rw [Fin.prod_univ_add]
  simp only [pinVariables, Fin.append_left, Fin.append_right, Function.comp_apply,
    Sum.elim_inr, apply_ite C, map_one, map_zero,
    apply_ite (fun z : E ⊕ R => z.elim X C), Sum.elim_inl]
  simp only [Fintype.prod_boole, ← funext_iff]
  split_ifs
  · simpa using edge.prod_comp (fun e ↦ (if x e then X e else 1 : MvPolynomial E R))
  · exact zero_mul _

/-- The coefficient hypothesis concerns only words beginning with the chosen prefix. -/
theorem pairedPolynomial_pin [Fintype E] [DecidableEq E] (bits : Fin p → Bool)
    (edge : Fin k ≃ E) (u : (Fin (p + k) → Bool) → R) (w : (E → Bool) → R)
    (agree : ∀ x, u (Fin.append bits (x ∘ edge)) = w x) :
    (pinVariables bits edge).hom (pairedPolynomial u) = booleanPolynomial w := by
  classical
  simp only [Projection.hom, pairedPolynomial, map_sum, map_mul, eval₂Hom_C, map_prod, eval₂Hom_X']
  rw [← (appendEdgeBits (p := p) edge).sum_comp, Fintype.sum_prod_type]
  change (∑ a : Fin p → Bool, ∑ x : E → Bool, C (u (Fin.append a (x ∘ edge))) *
    ∏ j, (pinVariables bits edge (j, Fin.append a (x ∘ edge) j)).elim X C) = _
  simp only [pinVariables_product]
  rw [Finset.sum_eq_single bits]
  · simp [booleanPolynomial, agree]
  · intro a _ ha
    simp [ha]
  · simp

/-- Pinning a prefix whose coefficients recognize Hamiltonian adjacency matrices
projects the family member at length `p + m * m` to the directed cycle polynomial. -/
theorem pairedPolynomial_pin_hamiltonian (bits : Fin p → Bool) (m : ℕ)
    (u : (Fin (p + m * m) → Bool) → R)
    (agree : ∀ x : Fin m × Fin m → Bool,
      u (Fin.append bits (x ∘ finProdFinEquiv.symm)) = cycleIndicator R m x) :
    (pinVariables bits finProdFinEquiv.symm).hom (pairedPolynomial u) =
      hamiltonianCyclePolynomial R m :=
  (pairedPolynomial_pin bits finProdFinEquiv.symm u (cycleIndicator R m) agree).trans
    (booleanPolynomial_cycleIndicator R m)

/-- The selected integer counts may be recognized before base change to the field. -/
theorem P_pin_hamiltonian {p : ℕ} (bits : Fin p → Bool) (m : ℕ)
    (agree : ∀ x : Fin m × Fin m → Bool,
      acceptingCount (Fin.append bits (x ∘ finProdFinEquiv.symm)) = cycleIndicator ℕ m x)
    (S : Type*) [CommRing S] :
    (pinVariables bits finProdFinEquiv.symm).hom
      (MvPolynomial.map (Int.castRingHom S) (P (p + m * m))) =
      hamiltonianCyclePolynomial S m := by
  rw [map_P]
  apply pairedPolynomial_pin_hamiltonian
  intro x
  rw [agree]
  classical
  simp [cycleIndicator, Nat.cast_ite]

end

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseQuery
section
/-!
# Querying a grammar coefficient by leaf assignments

In equation (8.1) of *VP and VNP differ over every field*, the queried monomial
contains one distinct variable for each bit position. Its coefficient is the sum of
the parse weights, counting each bijective assignment of terminal occurrences to
matching query positions once.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open MvPolynomial
variable {V R H : Type*} {n m : ℕ} [CommSemiring R]

/-- A list of terminals contributes one copy of each listed variable. -/
theorem list_prod_X_eq_monomial (l : List V) :
    (l.map (X (R := R))).prod =
      monomial ((l.map (fun v ↦ Finsupp.single v 1)).sum) 1 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, X, monomial_mul_monomial, one_mul]

private theorem terminalExponents_eq_multiset [DecidableEq V] (l : List V) :
    (l.map (fun v ↦ Finsupp.single v (1 : ℕ))).sum = (l : Multiset V).toFinsupp := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← Multiset.toFinsupp_singleton, ← map_add]
    rfl

/-- The terminal exponent vector matches the queried monomial exactly when the two
words have the same multiset of variables. -/
theorem terminalExponents_eq_query_iff (l : List V) (q : Fin m → V) :
    (l.map (fun v ↦ Finsupp.single v (1 : ℕ))).sum = ∑ i, Finsupp.single (q i) 1 ↔
      (l : Multiset V) = (List.ofFn q : Multiset V) := by
  classical
  have he : ∑ i, Finsupp.single (q i) 1 =
      ((List.ofFn q).map (fun v ↦ Finsupp.single v (1 : ℕ))).sum := by
    simp [List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rw [he]
  rw [terminalExponents_eq_multiset, terminalExponents_eq_multiset]
  exact Multiset.toFinsupp.injective.eq_iff

variable [Fintype V] [Fintype H]
open scoped Classical

/-- Extract the coefficient by comparing multisets of terminal variables. -/
theorem coeff_eval_query_multiset (G : ParseGrammar R V H n) (d : Fin n) (h : H)
    (q : Fin m → V) :
    (G.eval d h).coeff (∑ i, Finsupp.single (q i) 1) =
      ∑ p : OrderedParse V H d.val,
        if (p.leaves : Multiset V) = (List.ofFn q : Multiset V) then G.weight d h p else 0 := by
  rw [G.eval_eq_sum, coeff_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [list_prod_X_eq_monomial, C_mul_monomial, coeff_monomial]
  simp [terminalExponents_eq_query_iff]

/-- For an injective query this coefficient counts one weight for each parse and each
bijective, label-preserving assignment of its leaves to the queried positions. -/
theorem coeff_eval_query_bijections (G : ParseGrammar R V H n) (d : Fin n) (h : H)
    (q : Fin m → V) (hq : Function.Injective q) :
    (G.eval d h).coeff (∑ i, Finsupp.single (q i) 1) =
      ∑ p : OrderedParse V H d.val, ∑ _ : LeafBijection p.leaves q, G.weight d h p := by
  rw [G.coeff_eval_query_multiset]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let := LeafBijection.subsingleton_of_injective p.leaves hq
  by_cases hmatch : (p.leaves : Multiset V) = (List.ofFn q : Multiset V)
  · obtain ⟨e⟩ := (LeafBijection.nonempty_iff _ _).mpr hmatch
    let : Unique (LeafBijection p.leaves q) := ⟨⟨e⟩, fun _ ↦ Subsingleton.elim _ _⟩
    simp [hmatch]
  · have : IsEmpty (LeafBijection p.leaves q) :=
      not_nonempty_iff.mp (fun he ↦ hmatch ((LeafBijection.nonempty_iff _ _).mp he))
    simp [hmatch]

/-- The query of (8.1) pairs the position index with the requested bit.
Distinct first coordinates make the query injective over every coefficient semiring. -/
theorem coeff_eval_paired_bijections (G : ParseGrammar R (Fin m × Bool) H n)
    (d : Fin n) (h : H) (x : Fin m → Bool) :
    (G.eval d h).coeff (pairedExponent x) =
      ∑ p : OrderedParse (Fin m × Bool) H d.val,
        ∑ _ : LeafBijection p.leaves (fun i ↦ (i, x i)), G.weight d h p := by
  refine (G.coeff_eval_query_bijections d h (fun i ↦ (i, x i)) fun _ _ e ↦
    congrArg Prod.fst e).trans ?_
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext
  simp

end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.GrammarLabels
section
/-!
# Integer polynomials in the grammar labels

In §8.1 of *VP and VNP differ over every field*, the label equations (8.1) use
one indeterminate per terminal or ordered binary production. Here `labelQuery`
is the polynomial `Bₓ` read at a specified state. Every parse with `a` leaves
contributes exactly `2a - 1` label factors.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial ParseGrammar

/-- A terminal production is indexed by its state and variable. A binary production
records the parent layer and state, the split, and the two ordered child states. -/
abbrev GrammarLabel (V H : Type*) (n : ℕ) := (H × V) ⊕ (Σ d : Fin n, H × Fin d.val × H × H)

/-- The state table over the integer polynomial ring with distinct indeterminate labels. -/
noncomputable def universalGrammar (V H : Type*) (n : ℕ) :
    ParseGrammar (MvPolynomial (GrammarLabel V H n) ℤ) V H n where
  terminal h v := X (.inl (h, v))
  binary d h b i j := X (.inr ⟨d, h, b, i, j⟩)

variable {V H R : Type*} {n m : ℕ}

/-- The scalar assigned to each production label by a given grammar. -/
def ParseGrammar.labelValue (G : ParseGrammar R V H n) : GrammarLabel V H n → R
  | .inl (h, v) => G.terminal h v
  | .inr ⟨d, h, b, i, j⟩ => G.binary d h b i j

/-- Specialize the universal integer labels to the entries of `G`. -/
noncomputable def ParseGrammar.specializeLabels [CommRing R] (G : ParseGrammar R V H n) :
    MvPolynomial (GrammarLabel V H n) ℤ →+* R := eval₂Hom (Int.castRingHom R) G.labelValue

variable [Fintype V] [Fintype H]

/-- Count all scalar labels, keeping the split index of each layer explicit. -/
theorem card_grammarLabel (n : ℕ) : Fintype.card (GrammarLabel V H n) =
    Fintype.card H * Fintype.card V + (∑ d : Fin n, d.val) * Fintype.card H ^ 3 := by
  simp only [GrammarLabel, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_fin, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- Substituting the scalar labels commutes with evaluation at each state. -/
theorem ParseGrammar.specialize_universalGrammar [CommRing R] (G : ParseGrammar R V H n)
    (d : Fin n) (h : H) :
    MvPolynomial.map G.specializeLabels ((universalGrammar V H n).eval d h) = G.eval d h := by
  symm
  apply G.eval_eq_of_recurrence
    (fun d h ↦ MvPolynomial.map G.specializeLabels ((universalGrammar V H n).eval d h))
  · intro d h hd
    rw [eval_terminal _ hd]
    simp [universalGrammar, specializeLabels, labelValue]
  · intro d h hd
    rw [eval_binary _ hd]
    simp [universalGrammar, specializeLabels, labelValue]

/-- Specialization of every formal coefficient of the universal grammar. -/
theorem ParseGrammar.specialize_coefficient [CommRing R] (G : ParseGrammar R V H n)
    (d : Fin n) (h : H) (e : V →₀ ℕ) :
    G.specializeLabels (((universalGrammar V H n).eval d h).coeff e) = (G.eval d h).coeff e := by
  rw [← coeff_map, G.specialize_universalGrammar]

/-- The integer coefficient query `Bₓ` of (8.1). At the start state the layer has
value `m - 1`, and the queried polynomial has degree `m` in the paired variables. -/
noncomputable def labelQuery (d : Fin n) (h : H) (x : Fin m → Bool) :
    MvPolynomial (GrammarLabel (Fin m × Bool) H n) ℤ :=
  ((universalGrammar (Fin m × Bool) H n).eval d h).coeff (pairedExponent x)

theorem ParseGrammar.specialize_labelQuery [CommRing R] (G : ParseGrammar R (Fin m × Bool) H n)
    (d : Fin n) (h : H) (x : Fin m → Bool) :
    G.specializeLabels (labelQuery d h x) = (G.eval d h).coeff (pairedExponent x) :=
  G.specialize_coefficient d h (pairedExponent x)

omit [Fintype V] [Fintype H] in
/-- Each tree uses one label per terminal leaf and one per binary internal vertex. -/
theorem universalGrammar_weight_isHomogeneous (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    ((universalGrammar V H n).weight d h p).IsHomogeneous (2 * d.val + 1) := by
  induction d using (measure (fun d : Fin n ↦ d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      cases p with
      | leaf v =>
        rw [weight_leaf]
        exact isHomogeneous_X ℤ (.inl (h, v) : GrammarLabel V H n)
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k + 1, hk⟩
        rw [weight_node]
        have hl := ih (leftDegree d b) (leftDegree_lt d b) i l
        have hr := ih (rightDegree d b) (rightDegree_lt d b) j r
        have hb := isHomogeneous_X ℤ (.inr ⟨d, h, b, i, j⟩ : GrammarLabel V H n)
        convert (hb.mul hl).mul hr using 1
        · rfl
        · have := split_degrees d b
          change 2 * d.val + 1 = _
          omega

/-- Reading any coefficient in the input variables leaves a homogeneous polynomial
in the production labels. -/
theorem universalGrammar_coeff_isHomogeneous (d : Fin n) (h : H) (e : V →₀ ℕ) :
    (((universalGrammar V H n).eval d h).coeff e).IsHomogeneous (2 * d.val + 1) := by
  rw [eval_eq_sum, coeff_sum]
  refine IsHomogeneous.sum _ _ _ fun p _ ↦ ?_
  rw [coeff_C_mul]
  let P : MvPolynomial V ℤ := (p.leaves.map X).prod
  have hcoeff : ((p.leaves.map (X (R := MvPolynomial (GrammarLabel V H n) ℤ))).prod).coeff e =
      C (P.coeff e) := by
    rw [← coeff_map]
    simp only [P, map_list_prod, List.map_map, Function.comp_def, MvPolynomial.map_X]
  rw [hcoeff]
  simpa using (universalGrammar_weight_isHomogeneous d h p).mul
    (isHomogeneous_C (GrammarLabel V H n) (P.coeff e))

theorem labelQuery_isHomogeneous (d : Fin n) (h : H) (x : Fin m → Bool) :
    (labelQuery d h x).IsHomogeneous (2 * d.val + 1) :=
  universalGrammar_coeff_isHomogeneous d h (pairedExponent x)

end VPVNP
end Computability
end OAI
end
