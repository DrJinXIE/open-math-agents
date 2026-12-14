-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib

-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetCubic.IndependentSetSignedPath
section
/-! # The signed length-three paths in the cubic independent-set reduction

Summing the two internal occupation bits on a path forces equal endpoint
occupations. The negative sign for vacant endpoints occurs an even number
of times in each vertex chain.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetCubic
open scoped BigOperators Classical

abbrev Copies {V : Type*} (d : V → ℕ) := (v : V) × Fin (2 * d v + 1)
abbrev Links {V : Type*} (d : V → ℕ) := (v : V) × Fin (2 * d v)

variable {V R : Type*} {d : V → ℕ}

def prev (j : Links d) : Copies d := ⟨j.1, j.2.castSucc⟩
def nextCopy (j : Links d) : Copies d := ⟨j.1, j.2.succ⟩

def pathCompatible (a l r b : Bool) : Prop :=
  (a = true → l ≠ true) ∧ (l = true → r ≠ true) ∧ (r = true → b ≠ true)

variable [CommRing R]

def signWeight (b : Bool) : R := if b then -1 else 1

theorem signed_path (a b : Bool) :
    (∑ l : Bool, ∑ r : Bool, if pathCompatible a l r b then
      signWeight (R := R) l * signWeight r else 0) =
      if a = b then (if a then 1 else -1) else 0 := by
  cases a <;> cases b <;> simp [pathCompatible, signWeight]

private theorem contraction_at_copy [Fintype V] (c : Copies d → Bool) (v : R) :
    (∑ l : Links d → Bool, ∑ r : Links d → Bool,
      if ∀ j, pathCompatible (c (prev j)) (l j) (r j) (c (nextCopy j)) then
        v * (∏ j, signWeight (l j)) * ∏ j, signWeight (r j) else 0) =
    v * ∏ j : Links d, (if c (prev j) = c (nextCopy j) then
      (if c (prev j) then 1 else -1) else 0) := by
  let table (j : Links d) (a b : Bool) : R :=
    if pathCompatible (c (prev j)) a b (c (nextCopy j))
    then signWeight a * signWeight b else 0
  have factor (l r : Links d → Bool) :
      (if ∀ j, pathCompatible (c (prev j)) (l j) (r j) (c (nextCopy j)) then
        v * (∏ j, signWeight (l j)) * ∏ j, signWeight (r j) else 0) =
      v * ∏ j, table j (l j) (r j) := by
    by_cases h : ∀ j, pathCompatible (c (prev j)) (l j) (r j) (c (nextCopy j))
    · simp [table, h, Finset.prod_mul_distrib, mul_assoc]
    · obtain ⟨j, hj⟩ := not_forall.mp h
      rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [table, hj]), mul_zero]
  simp_rw [factor, ← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ l : Links d → Bool, ∏ j, ∑ b : Bool, table j (l j) b := by
      apply Finset.sum_congr rfl
      intro l _
      exact (Fintype.prod_sum (fun j b => table j (l j) b)).symm
    _ = ∏ j : Links d, ∑ a : Bool, ∑ b : Bool, table j a b :=
      (Fintype.prod_sum (fun j a => ∑ b : Bool, table j a b)).symm
    _ = _ := Finset.prod_congr rfl fun j _ => signed_path _ _

/-- The signed internal vertices contract every even path chain to a single
bit, leaving an arbitrary remaining factor on the copies. -/
theorem contract_paths [Fintype V] (d : V → ℕ) (F : (Copies d → Bool) → R) :
    (∑ c : Copies d → Bool, ∑ l : Links d → Bool, ∑ r : Links d → Bool,
      if ∀ j, pathCompatible (c (prev j)) (l j) (r j) (c (nextCopy j)) then
        F c * (∏ j, signWeight (l j)) * ∏ j, signWeight (r j) else 0) =
    ∑ x : V → Bool, F (fun j => x j.1) := by
  simp_rw [contraction_at_copy]
  let fill (x : V → Bool) (j : Copies d) := x j.1
  symm
  apply Fintype.sum_of_injective fill
  · intro x y he
    funext v
    exact congrFun he ⟨v, 0⟩
  · intro c hc
    have hbad : ¬ ∀ j : Links d, c (prev j) = c (nextCopy j) := by
      intro hagree
      apply hc
      refine ⟨fun v => c ⟨v, 0⟩, ?_⟩
      funext ⟨v, i⟩
      exact Fin.inductionOn i rfl fun j ih => ih.trans (hagree ⟨v,j⟩)
    obtain ⟨j, hj⟩ := not_forall.mp hbad
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]
  · intro x
    simp only [fill, prev, nextCopy, ite_true]
    rw [Fintype.prod_sigma]
    have heven (v : V) : (∏ _i : Fin (2 * d v), if x v then (1 : R) else -1) = 1 := by
      cases hx : x v <;> simp [pow_mul]
    change _ = F (fun j => x j.1) * ∏ v : V, ∏ _i : Fin (2 * d v), if x v then (1 : R) else -1
    rw [Finset.prod_eq_one (fun i _ => heven i), mul_one]

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetCubic.IndependentSetCubicPorts
section
/-! # Ports for the cubic independent-set reduction

Enumerating the incident ends at each vertex assigns every end to a different
copy in that vertex's chain.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace IndependentSetCubic

open scoped Classical BigOperators

variable {V E : Type*} {d : V → ℕ}

theorem prev_injective : Function.Injective (prev (d := d)) :=
  (Function.Embedding.sigmaMap (β := fun v => Fin (2 * d v)) (β' := fun v => Fin (2 * d v + 1))
    (Function.Embedding.refl V) (fun v => Fin.castSuccEmb (n := 2 * d v))).injective

theorem nextCopy_injective : Function.Injective (nextCopy (d := d)) :=
  (Function.Embedding.sigmaMap (β := fun v => Fin (2 * d v)) (β' := fun v => Fin (2 * d v + 1))
    (Function.Embedding.refl V) (fun v => Fin.succEmb (2 * d v))).injective

def flagVertex (l r : E → V) : E ⊕ E → V := Sum.elim l r

variable [Fintype E]

def incidenceDegree (l r : E → V) (v : V) : ℕ :=
  Fintype.card {p : E ⊕ E // flagVertex l r p = v}

/-- Number the ends at each vertex, then embed their numbers into its copy chain. -/
def port (l r : E → V) : E ⊕ E ↪ Copies (incidenceDegree l r) :=
  (Equiv.sigmaFiberEquiv (flagVertex l r)).symm.toEmbedding.trans <|
    Function.Embedding.sigmaMap (Function.Embedding.refl V) fun v =>
      (Fintype.equivFin {p : E ⊕ E // flagVertex l r p = v}).toEmbedding.trans
        (Fin.castLEEmb (show incidenceDegree l r v ≤ 2 * incidenceDegree l r v + 1 by omega))

@[simp] theorem port_fst (l r : E → V) (p : E ⊕ E) :
    (port l r p).1 = flagVertex l r p := rfl

theorem sum_incidenceDegree [Fintype V] (l r : E → V) :
    ∑ v, incidenceDegree l r v = 2 * Fintype.card E := by
  simpa [Fintype.card_sigma, Fintype.card_sum, two_mul, incidenceDegree] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv (flagVertex l r))

theorem incidenceDegree_eq_card_incident (l r : E → V) (hloop : ∀ e, l e ≠ r e) (v : V) :
    incidenceDegree l r v = Fintype.card {e : E // l e = v ∨ r e = v} := by
  have hd : Disjoint (fun e => l e = v) (fun e => r e = v) := by
    intro t hl hr e he
    exact hloop e ((hl e he).trans (hr e he).symm)
  exact Fintype.card_congr (Equiv.subtypeSum.trans <| (subtypeOrEquiv _ _ hd).symm)

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetCubic.IndependentSetCubicShape
section
/-! # The graph of degree at most three obtained by splitting every vertex -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetCubic
open scoped Classical BigOperators

variable {V E : Type*} [Fintype E] (l r : E → V)

abbrev Vertex := Copies (incidenceDegree l r) ⊕ (Links (incidenceDegree l r) ⊕ Links (incidenceDegree l r))
abbrev Edge := E ⊕ (Links (incidenceDegree l r) ⊕ (Links (incidenceDegree l r) ⊕ Links (incidenceDegree l r)))

/-- Keep the original edges at distinct ports and insert three edges on each link. -/
def left : Edge l r → Vertex l r :=
  Sum.elim (fun e => .inl (port l r (.inl e))) <|
    Sum.elim (fun j => .inl (prev j)) (Sum.elim (fun j => .inr (.inl j)) (fun j => .inr (.inr j)))

def right : Edge l r → Vertex l r :=
  Sum.elim (fun e => .inl (port l r (.inr e))) <|
    Sum.elim (fun j => .inr (.inl j)) (Sum.elim (fun j => .inr (.inr j)) (fun j => .inl (nextCopy j)))

theorem loopless (e : Edge l r) : left l r e ≠ right l r e := by
  rcases e with e | j | j | j <;> simp [left, right]

/-- Color the old edges and all middle edges alike. The two outer edges of each
link have their own colors. Incident edges have distinct colors. -/
private def color : Edge l r → Fin 3 :=
  Sum.elim (fun _ => 0) <| Sum.elim (fun _ => 1) <| Sum.elim (fun _ => 0) (fun _ => 2)

variable [Fintype V]

theorem degree_le_three (v : Vertex l r) :
    Fintype.card {e : Edge l r // left l r e = v ∨ right l r e = v} ≤ 3 := by
  let f (e : {e : Edge l r // left l r e = v ∨ right l r e = v}) := color l r e.1
  suffices hf : Function.Injective f by simpa using Fintype.card_le_of_injective f hf
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  apply Subtype.ext
  change color l r a = color l r b at h
  rcases v with v | v | v <;> rcases a with a | a | a | a <;> rcases b with b | b | b | b <;>
    simp [color, left, right] at h ha hb ⊢
  all_goals first
    | exact prev_injective (ha.trans hb.symm)
    | exact nextCopy_injective (ha.trans hb.symm)
    | exact ha.trans hb.symm
    | rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simpa using (port l r).injective (ha.trans hb.symm)

private theorem card_links : Fintype.card (Links (incidenceDegree l r)) = 4 * Fintype.card E := by
  simp only [Links, Fintype.card_sigma, Fintype.card_fin, ← Finset.mul_sum, sum_incidenceDegree]
  omega

private theorem card_copies : Fintype.card (Copies (incidenceDegree l r)) =
    Fintype.card V + 4 * Fintype.card E := by
  simp only [Copies, Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_incidenceDegree, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  omega

theorem card_vertex : Fintype.card (Vertex l r) = Fintype.card V + 12 * Fintype.card E := by
  simp only [Vertex, Fintype.card_sum, card_copies, card_links]
  omega

theorem card_edge : Fintype.card (Edge l r) = 13 * Fintype.card E := by
  simp only [Edge, Fintype.card_sum, card_links]
  omega

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI
end
