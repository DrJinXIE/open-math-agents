-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0042x3
import OAI.LinearAlgebra.SpectralBooks.Crossing
import OAI.Fused.B0044
import OAI.Fused.B0039

-- SOURCE OAI.LinearAlgebra.SpectralBooks.CrossingShortening
section
/-!
# A fixed-format shortening from strict spectral comparison

The terminals and pair costs here are concrete. The only spectral inputs to the
final theorem are the price gap and its implication, by strict spectral comparison,
for restrictions of tensor powers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace Crossing

noncomputable section

/-- The center's coordinate is trivial; each signed endpoint carries a bit string. -/
def AxisLeg {D : ℕ} (m : ℕ) : AxisSite D → Type
  | none => Unit
  | some _ => BitString m

/-- `C_{D,m}` as a tensor with a separate coordinate at every site. -/
def crossingTensor (F : Type*) [CommSemiring F] (D m : ℕ)
    (x : ∀ i : AxisSite D, AxisLeg m i) : F :=
  crossingEntry F (x none) (fun i => x (some (i, false))) (fun i => x (some (i, true)))

/-- A wire on the given pair. Its order only names its two ends. -/
def axisWire {D : ℕ} (e : AxisPair D) (width : ℕ) : Wire (AxisSite D) :=
  ⟨e.val.out.1, e.val.out.2, endpoints_ne e, width⟩

/-- The fixed-format hypothesis of the shortening criterion, witnessed by networks all
of whose wires join marked positions. Arbitrary local tables are allowed. -/
def ShortenedCrossing (F : Type*) [CommSemiring F] (D m : ℕ) : Prop :=
  ∃ (A : ℕ) (budget : ℝ) (count : Fin A → ℕ)
      (wires : (a : Fin A) → Fin (count a) → Wire (AxisSite D))
      (T : (a : Fin A) → LocalTables (B := AxisLeg m) (wires a) F),
    0 < A ∧
    (∀ x, crossingTensor F D m x = ∑ a, network (wires a) (T a) x) ∧
    (∀ a, ∑ t, wireCost (fun p q => dist (axisPoint p) (axisPoint q)) (wires a t) ≤ budget) ∧
    budget + 2 * D * Real.logb 2 A < 2 * D * m

/-- A strict spectral comparison giving the stated repeated restrictions supplies
a concrete shortening, after paying for selection among all powers of the wires. -/
theorem exists_shortenedCrossing {F X : Type*} [CommSemiring F] [TopologicalSpace X]
    [CompactSpace X] {D : ℕ} (hD : 2 ≤ D)
    (price : AxisPair D → X → ℝ) (crossing : X → ℝ)
    (hprice : ∀ e, Continuous (price e)) (hcrossing : Continuous crossing)
    (hnonneg : ∀ e x, 0 ≤ price e x)
    (hstrict : ∀ x, ∃ e, crossing x < (2 * D / axisLength e) * price e x)
    (comparison : ∀ (m : ℕ), 0 < m → ∀ b : AxisPair D → ℕ, (∀ e, 0 < b e) →
      (∀ x, ∃ e, (m : ℝ) * crossing x < b e * price e x) →
      ∃ K : ℕ, 0 < K ∧ ∀ j : ℕ, 0 < j → RestrictsWirePower (crossingTensor F D (m * j))
        (fun e => axisWire e (b e)) K j) :
    ∃ n : ℕ, 0 < n ∧ ShortenedCrossing F D n := by
  classical
  let i : Fin D := ⟨0, by omega⟩
  have : Nonempty (AxisPair D) := ⟨⟨Sym2.mk none (some (i, true)), by simp⟩⟩
  obtain ⟨m, hm, b, hb, hcover, hbudget⟩ := exists_shorter_wire_products (by omega : 0 < D)
    axisLength axisLength_pos price crossing hprice hcrossing hnonneg hstrict
  obtain ⟨K, hK, hres⟩ := comparison m hm b hb hcover
  obtain ⟨j, hj, v, hcost, hsave⟩ := hbudget K hK
  let wire e := axisWire e (b e)
  obtain ⟨T, hT⟩ := restriction_copiesOfWirePower wire (crossingTensor F D (m * j)) (hres j hj)
  let W := Fin K × (Fin j → AxisPair D)
  let ord := Fintype.equivFin W
  refine ⟨m * j, Nat.mul_pos hm hj, Fintype.card W, v, fun _ => j,
    fun a => wire ∘ (ord.symm a).2, fun a => T (ord.symm a).1 (ord.symm a).2, ?_, ?_, ?_, ?_⟩
  · have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    exact Fintype.card_pos
  · intro x
    rw [hT, ← Fintype.sum_prod_type']
    exact (ord.symm.sum_comp _).symm
  · exact fun a => hcost (ord.symm a).2
  · simpa [W, mul_assoc] using hsave

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ProfileAmplification
section
/-!
# Amplifying a fixed-format sum of crossing networks

Expanding a tensor power assigns one network to each word of summand indices. Concatenating
the wires of that word and multiplying its local tables realizes its summand. A common block
of copies amortizes the cost of rounding selector tags to an integral bit width.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

open scoped BigOperators Classical

noncomputable section

/-- An exact sum of networks with a common bound on their individual costs. -/
structure CrossingNetworkSum (F : Type*) [CommSemiring F] (D m A : ℕ) (budget : ℝ) where
  count : Fin A → ℕ
  wires : (a : Fin A) → Fin (count a) → Wire (AxisSite D)
  tables : (a : Fin A) → LocalTables (B := AxisLeg m) (wires a) F
  realizes : ∀ x, crossingTensor F D m x = ∑ a, network (wires a) (tables a) x
  cost_le : ∀ a, ∑ i, wireCost (fun p q => dist (axisPoint p) (axisPoint q)) (wires a i) ≤ budget

variable {F : Type*} [CommSemiring F] {A D m : ℕ} {budget : ℝ}

private def axisLegBlock {t : ℕ} (i : AxisSite D) (x : AxisLeg (m * t) i) (r : Fin t) :
    AxisLeg m i := match i with
  | none => ()
  | some _ => fun s => x (finProdFinEquiv (s, r))

private theorem crossingTensor_blocks (t : ℕ) (x : ∀ i : AxisSite D, AxisLeg (m * t) i) :
    crossingTensor F D (m * t) x =
      ∏ r : Fin t, crossingTensor F D m (fun i => axisLegBlock i (x i) r) := by
  exact crossingEntry_tensorPower F () (fun i => x (some (i, false))) (fun i => x (some (i, true)))

/-- A tensor power of an exact sum has one network for every word of summands. Its wires
are the concatenation of the chosen networks' wires and their costs add. -/
def CrossingNetworkSum.amplify (S : CrossingNetworkSum F D m A budget) (t : ℕ) :
    CrossingNetworkSum F D (t * m) (A ^ t) (t * budget) := by
  rw [Nat.mul_comm t m]
  let ord : (Fin t → Fin A) ≃ Fin (A ^ t) := Fintype.equivFinOfCardEq (by simp)
  let block := @axisLegBlock D m t
  have hprod (w : Fin t → Fin A) := exists_parallelNetwork
    (fun r => S.count (w r)) (fun r => S.wires (w r)) (fun r => S.tables (w r)) block
  choose c W T hentry hcost using hprod
  refine ⟨c ∘ ord.symm, W ∘' ord.symm, T ∘' ord.symm, ?_, ?_⟩
  · intro x
    rw [crossingTensor_blocks]
    simp_rw [S.realizes, Fintype.prod_sum]
    calc
      _ = ∑ w : Fin t → Fin A, network (W w) (T w) x :=
        Finset.sum_congr rfl fun w _ => (hentry w x).symm
      _ = _ := (ord.symm.sum_comp _).symm
  · intro a
    change ∑ i, wireCost _ (W (ord.symm a) i) ≤ _
    rw [hcost]
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ)
      (fun r _ => S.cost_le (ord.symm a r))

/-- Blocking a shortened crossing gives fixed binary tags and a positive relative saving,
including their broadcast from the origin to all endpoints. -/
theorem ShortenedCrossing.exists_profile_block (hs : ShortenedCrossing F D m) (hD : 0 < D)
    (hm : 0 < m) : ∃ (M A b : ℕ) (budget ν : ℝ),
      0 < M ∧ 0 < A ∧ 0 < ν ∧ ν < 1 ∧ budget + 2 * D * b ≤ (1 - ν) * 2 * D * M ∧
      Nonempty (Fin A ↪ (Fin b → Bool)) ∧ Nonempty (CrossingNetworkSum F D M A budget) := by
  obtain ⟨A, w, c, W, T, hA, hentry, hcost, hshort⟩ := hs
  let S : CrossingNetworkSum F D m A w := ⟨c, W, T, hentry, hcost⟩
  obtain ⟨t, b, ν, ht, hb, hν, hν', hbudget⟩ := exists_profile_selector_block hA hD hm hshort
  exact ⟨t * m, A ^ t, b, t * w, ν, Nat.mul_pos ht hm, pow_pos hA t, hν, hν', hbudget,
    ⟨profileSelectorTag hb⟩, ⟨S.amplify t⟩⟩

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end
