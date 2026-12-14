-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0061x1
import OAI.Fused.B0018

-- SOURCE OAI.Computability.BorderVNP.PrivatePlacementSupplied
section
/-! # The supplied prefix in the actual packed network's cell-bank addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.PrivateBank

open Crossing CellAddresses Function
open private endRow from OAI.Fused.B0061x1
open scoped Classical

variable {D C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin C)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- All supplied words of all cells, including each oriented crossing incidence and
each actual attached external port. -/
abbrev SuppliedWord := (c : Fin C) × Supplied N cell c

private noncomputable def rowBounded (c : Fin C) : Supplied N cell c ↪ Fin ((m+m)+n) :=
  (((endRow N cell c edgeID).trans finSumFinEquiv.toEmbedding).sumMap
    ((Embedding.subtype _).trans portID)).trans finSumFinEquiv.toEmbedding

/-- Number supplied words first by their cell and then by the native sparse cable and
port row inside that cell. -/
noncomputable def suppliedID : SuppliedWord N cell ↪ Fin (C*((m+m)+n)) where
  toFun x := finProdFinEquiv (x.1,rowBounded N cell edgeID portID x.1 x.2)
  inj' := by
    rintro ⟨c,a⟩ ⟨c',b⟩ eq
    have parts := finProdFinEquiv.injective eq
    obtain rfl : c = c' := congrArg Prod.fst parts
    exact congrArg (Sigma.mk c) ((rowBounded N cell edgeID portID c).injective (congrArg Prod.snd parts))

/-- Width of a supplied network word, on its actual owning cell. -/
def supplyWidth (x : SuppliedWord N cell) := suppliedWidth N cell x.1 x.2

/-- In the original network's physical supplied bank, the cell-keyed total is the
sum of its true crossing and argument widths. -/
theorem dataSlabs_size (c : Fin C) :
    DataSlabs.size (fun x : SuppliedWord N cell => x.1) (supplyWidth N cell) c = suppliedSize N cell c := by
  rw [DataSlabs.size, Fintype.sum_sigma]
  rw [Finset.sum_eq_single c]
  · simp only [supplyWidth,suppliedSize,ite_true]
    apply Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
    exact fun _ _ => rfl
  · intro c' _ ne; simp [ne]
  · simp

/-- The within-cell prefix in the global supplied-word table agrees exactly with the
cell-local ordinal used by the native packet-scatter and private-cell compiler. -/
theorem dataSlabs_base (c : Fin C) (a : Supplied N cell c) :
    DataSlabs.base (fun x : SuppliedWord N cell => x.1)
      ((suppliedID N cell edgeID portID).trans Fin.valEmbedding) (supplyWidth N cell) ⟨c,a⟩ =
      CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) a := by
  rw [DataSlabs.base, CellSlabs.start, Fintype.sum_sigma]
  rw [Finset.sum_eq_single c]
  · apply Finset.sum_congr rfl
    intro b _
    have ib : (rowBounded N cell edgeID portID c b).val = suppliedRow N cell c edgeID portID b := rfl
    have ia : (rowBounded N cell edgeID portID c a).val = suppliedRow N cell c edgeID portID a := rfl
    change (if (finProdFinEquiv (c,rowBounded N cell edgeID portID c b)).val <
      (finProdFinEquiv (c,rowBounded N cell edgeID portID c a)).val then
      (if c = c then suppliedWidth N cell c b else 0) else 0) = _
    simp only [finProdFinEquiv_apply_val, ib, ia, Nat.add_lt_add_iff_right,ite_true]
  · intro c' _ ne
    apply Finset.sum_eq_zero; intro b _
    change (if _ then (if c' = c then _ else 0) else 0) = 0
    simp [ne]
  · simp

/-- The attached external port is an actual supplied word. Distinct port indices
remain distinct even when their sites are packed into the same cell. -/
def suppliedPort : P ↪ SuppliedWord N cell where
  toFun p := ⟨cell (N.attach p),.inr ⟨p,rfl⟩⟩
  inj' := by
    intro p q h
    let port? : SuppliedWord N cell → Option P := fun x => x.2.elim (fun _ => none) (fun a => some a.val)
    exact Option.some.inj (congrArg port? h)

end Packing.Directory.PrivateBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingJunctionCost
section
/-!
# Cost of a realized crossing network

The layout sum of Section 4.4 agrees with the edge-by-edge cost of the
network that implements its two cut factors and the opposite side tensor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p : ℕ}

private noncomputable def edgeCost {P : Type*} {bits : P → ℕ}
    (N : Network D P bits) (e : N.Edge) : ℝ :=
  N.width e * dist (N.position (N.src e)) (N.position (N.dst e))

private theorem antipode_costs (m R : ℕ) (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) (i : Fin D) :
    (∑ sign : Bool, edgeCost (junctionNetwork m R negative I moveLeft z hz) (.inl (i,sign))) =
      m * (dist (-crossingTerminal negative i) 0 +
        if i ∈ (if moveLeft then I else Iᶜ).toLeft then dist (crossingTerminal negative i) z
        else dist (crossingTerminal negative i) 0) := by
  rw [Fintype.sum_bool]
  by_cases hi : Sum.inl i ∈ I <;> cases hn : negative i <;> cases moveLeft <;>
    simp [edgeCost, junctionNetwork, antipodalPosition, crossingTerminal, hi, hn] <;> ring

private theorem bridge_cost (m R : ℕ) (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) (j : Fin p) :
    edgeCost (junctionNetwork m R negative I moveLeft z hz) (.inr (.inl j)) =
      if j ∈ (if moveLeft then I else Iᶜ).toRight then m * dist z 0 else 0 := by
  by_cases hj : Sum.inr j ∈ I <;> cases moveLeft <;>
    simp [edgeCost, junctionNetwork, hj, dist_comm]

private theorem split_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (f g : ι → ℝ) :
    (∑ i, if i ∈ S then f i else g i) = (∑ i ∈ S, f i) + ∑ i ∈ Sᶜ, g i := by
  rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sdiff_eq_filter]
  rfl

/-- The three-junction network charges exactly the physical layout cost, including
all rank bits, for either direction of displacement. -/
theorem junctionNetwork_cost (m R : ℕ) (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) :
    (junctionNetwork m R negative I moveLeft z hz).cost =
      layoutCost negative (if moveLeft then I else Iᶜ) z m (Nat.clog 2 R) := by
  let N := junctionNetwork m R negative I moveLeft z hz
  let S := if moveLeft then I else Iᶜ
  let f (e : (Fin D × Bool) ⊕ (Fin p ⊕ Unit)) := edgeCost N e
  change (∑ e, f e) = layoutCost negative S z _ _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_unique (f := fun a : Unit ↦ f (.inr (.inr a)))]
  simp_rw [show ∀ i, (∑ sign : Bool, f (.inl (i,sign))) = _ from
    antipode_costs m R negative I moveLeft z hz]
  simp_rw [show ∀ j, f (.inr (.inl j)) = _ from bridge_cost m R negative I moveLeft z hz]
  have hr : f (.inr (.inr ())) = Nat.clog 2 R * dist z 0 := by
    cases moveLeft <;> simp [f, edgeCost, N, junctionNetwork, dist_comm]
  rw [hr, ← Finset.mul_sum, Finset.sum_add_distrib, split_sum, Finset.sum_ite_mem, Finset.univ_inter]
  unfold layoutCost
  simp only [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  dsimp only [S]
  ring

/-- A balanced cut yields a concrete network with the prescribed antipodal ports
and cost at most `2Dm − 0.002m`. The original cut stays fixed and only its moved
factor changes. -/
theorem exists_junctionNetwork_saving (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    {m R : ℕ} (hD : 441 ≤ D) (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D)
    (hlo : D + p ≤ 3 * I.card) (hhi : 3 * I.card ≤ 2 * (D + p))
    (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (R : ℝ) ≤ (2 : ℝ) ^ (1 / 50 * m * Real.sqrt D)) :
    ∃ (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1),
      (junctionNetwork m R negative I moveLeft z hz).cost ≤ 2 * D * m - m/500 := by
  obtain ⟨S, hs, z, hz, hcost⟩ := balanced_layout_saving negative I hD hp hlo hhi hlarge hrank
  rcases hs with rfl | rfl
  · exact ⟨true, z, hz, (junctionNetwork_cost m R negative S true z hz).le.trans hcost⟩
  · exact ⟨false, z, hz, (junctionNetwork_cost m R negative I false z hz).le.trans hcost⟩

end Crossing

end BorderVNP
end Computability
end OAI
end
