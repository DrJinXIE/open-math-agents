-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.IndependentSetPolynomial
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import OAI.Fused.B0044
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators

-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.TourOptions
section
/-! # The option rows of the Hamiltonian tour graph

A row records a position, a tail, and a distinct head. At position zero only
tail zero is allowed. Lexicographically orienting conflicting triples
gives each forbidden pair a single edge.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

abbrev TourOption (m : ℕ) :=
  {v : Fin m × Fin m × Fin m // v.2.1 ≠ v.2.2 ∧ ((v.1 : ℕ) = 0 → (v.2.1 : ℕ) = 0)}

namespace TourOption

variable {m : ℕ}
abbrev pos (a : TourOption m) := a.val.1
abbrev src (a : TourOption m) := a.val.2.1
abbrev dst (a : TourOption m) := a.val.2.2

@[ext] theorem ext {a b : TourOption m} (hp : pos a = pos b) (hs : src a = src b)
    (hd : dst a = dst b) : a = b := Subtype.ext (Prod.ext hp (Prod.ext hs hd))

def conflict (a b : TourOption m) : Prop :=
  a ≠ b ∧ (pos a = pos b ∨ src a = src b ∨
    (finRotate m (pos a) = pos b ∧ dst a ≠ src b) ∨
    (finRotate m (pos b) = pos a ∧ dst b ≠ src a))

theorem conflict_symm {a b : TourOption m} (hc : conflict a b) : conflict b a := by
  unfold conflict at *
  grind

/-- The lexicographic index of a position, tail, and head. -/
def code (a : TourOption m) : Fin (m * (m * m)) :=
  finProdFinEquiv (pos a, finProdFinEquiv (src a, dst a))

theorem code_injective : Function.Injective (code : TourOption m → _) := by
  intro a b h
  have he := finProdFinEquiv.injective h
  have hsd := finProdFinEquiv.injective (Prod.mk.inj he).2
  exact TourOption.ext (Prod.mk.inj he).1 (Prod.mk.inj hsd).1 (Prod.mk.inj hsd).2

abbrev Edge (m : ℕ) := {e : TourOption m × TourOption m //
  code e.1 < code e.2 ∧ conflict e.1 e.2}

abbrev left (e : Edge m) := e.val.1
abbrev right (e : Edge m) := e.val.2

theorem independent_iff (x : TourOption m → Bool) :
    independent left right x ↔
      ∀ a b, x a = true → x b = true → ¬ conflict a b := by
  constructor
  · intro hi a b ha hb hc
    have hne := code_injective.ne hc.1
    rcases lt_or_gt_of_ne hne with h | h
    · exact hi ⟨(a,b), h, hc⟩ ha hb
    · exact hi ⟨(b,a), h, conflict_symm hc⟩ hb ha
  · intro h e ha hb
    exact h _ _ ha hb e.property.2

end TourOption

variable {m : ℕ} [NeZero m]

/-- Rooted tours list their successive vertices, beginning at zero. -/
abbrev RootedTour (m : ℕ) [NeZero m] := {π : Equiv.Perm (Fin m) // π 0 = 0}

omit [NeZero m] in
private theorem next_ne (hm : 2 ≤ m) (t : Fin m) : finRotate m t ≠ t :=
  Equiv.Perm.mem_support.mp ((support_finRotate_of_le hm).symm ▸ Finset.mem_univ t)

open TourOption

/-- The arc at a position in a rooted enumeration. -/
def tourArc (hm : 2 ≤ m) (π : RootedTour m) (t : Fin m) : TourOption m :=
  ⟨(t, π.val t, π.val (finRotate m t)), π.val.injective.ne (Ne.symm (next_ne hm t)),
    fun ht => by have ht' : t = 0 := Fin.ext ht; simp [ht', π.property]⟩

def tourBits (π : RootedTour m) (a : TourOption m) : Bool :=
  decide (src a = π.val (pos a) ∧ dst a = π.val (finRotate m (pos a)))

private theorem bits_on_iff (π : RootedTour m) (a : TourOption m) :
    tourBits π a = true ↔ src a = π.val (pos a) ∧ dst a = π.val (finRotate m (pos a)) := by
  simp [tourBits]

private theorem bits_at (hm : 2 ≤ m) (π : RootedTour m) (t : Fin m) :
    tourBits π (tourArc hm π t) = true := (bits_on_iff ..).2 ⟨rfl, rfl⟩

private theorem bits_injective (hm : 2 ≤ m) :
    Function.Injective (tourBits : RootedTour m → TourOption m → Bool) := by
  intro π ρ h
  apply Subtype.ext
  apply Equiv.ext
  intro t
  have hbit := bits_at hm π t
  rw [h] at hbit
  exact ((bits_on_iff ..).1 hbit).1

def coveringOptions (x : TourOption m → Bool) : Prop :=
  ∀ t, ∃ a, pos a = t ∧ x a = true

private theorem bits_valid (hm : 2 ≤ m) (π : RootedTour m) :
    independent left right (tourBits π) ∧ coveringOptions (tourBits π) := by
  refine ⟨(independent_iff _).2 ?_, fun t => ⟨tourArc hm π t, rfl, bits_at hm π t⟩⟩
  intro a b ha hb hconf
  obtain ⟨has,had⟩ := (bits_on_iff ..).1 ha
  obtain ⟨hbs,hbd⟩ := (bits_on_iff ..).1 hb
  have heq (hp : pos a = pos b) : a = b := TourOption.ext hp (by rw [has,hbs,hp]) (by rw [had,hbd,hp])
  obtain ⟨hne, hc | hc | ⟨hp, he⟩ | ⟨hp, he⟩⟩ := hconf
  · exact hne (heq hc)
  · exact hne (heq (π.val.injective (has.symm.trans (hc.trans hbs))))
  · exact he (by rw [had,hbs,hp])
  · exact he (by rw [hbd,has,hp])

private theorem bits_surject_onto_valid (hm : 2 ≤ m) (x : TourOption m → Bool)
    (hi : independent left right x) (hc : coveringOptions x) :
    ∃ π : RootedTour m, tourBits π = x := by
  choose s hs hsx using hc
  have hconf := (independent_iff x).1 hi
  have huniq {t : Fin m} {a : TourOption m} (ht : pos a = t) (ha : x a = true) : a = s t := by
    by_contra hne
    exact hconf a (s t) ha (hsx t) ⟨hne, Or.inl (ht.trans (hs t).symm)⟩
  have hinj : Function.Injective (fun t => src (s t)) := by
    intro t u h
    by_contra hne
    have hsu : s t ≠ s u := fun he => hne ((hs t).symm.trans ((congrArg pos he).trans (hs u)))
    exact hconf (s t) (s u) (hsx t) (hsx u) ⟨hsu, Or.inr (Or.inl h)⟩
  let π := Equiv.ofBijective (fun t => src (s t)) ⟨hinj, Finite.surjective_of_injective hinj⟩
  have hroot : π 0 = 0 := Fin.ext ((s 0).property.2 (by rw [show (s 0).val.1 = 0 from hs 0]; rfl))
  have hhead (t : Fin m) : dst (s t) = src (s (finRotate m t)) := by
    by_contra hbad
    have hne : s t ≠ s (finRotate m t) := fun he =>
      next_ne hm t ((hs _).symm.trans ((congrArg pos he.symm).trans (hs t)))
    exact hconf _ _ (hsx t) (hsx _) ⟨hne, Or.inr (Or.inr (Or.inl ⟨by rw [hs,hs],hbad⟩))⟩
  refine ⟨⟨π,hroot⟩, ?_⟩
  funext a
  apply Bool.eq_iff_iff.mpr
  rw [bits_on_iff]
  constructor
  · rintro ⟨hs',hd'⟩
    have he := TourOption.ext (hs (pos a)).symm hs' (hd'.trans (hhead _).symm)
    exact he ▸ hsx (pos a)
  · intro ha
    have he := huniq (t := pos a) rfl ha
    exact ⟨congrArg src he, (congrArg dst he).trans (hhead _)⟩

/-- The occupied options contribute exactly the product of the tour's arc weights. -/
private theorem bits_weight {R : Type*} [CommMonoid R] (hm : 2 ≤ m) (π : RootedTour m)
    (w : Fin m → Fin m → R) :
    (∏ a : TourOption m, if tourBits π a then w (src a) (dst a) else 1) =
      ∏ t, w (π.val t) (π.val (finRotate m t)) := by
  symm
  apply Fintype.prod_of_injective (tourArc hm π)
  · exact fun _ _ he => congrArg pos he
  · intro a ha
    have hbits : tourBits π a ≠ true := by
      intro h
      obtain ⟨hs,hd⟩ := (bits_on_iff ..).1 h
      exact ha ⟨pos a, TourOption.ext rfl hs.symm hd.symm⟩
    simp [hbits]
  · intro t
    rw [bits_at hm π t]
    rfl

/-- Summing the independent choices that cover all positions gives the rooted
tour enumerator, with no factorial or characteristic-dependent multiplicity. -/
theorem sum_coveringOptions {R : Type*} [CommSemiring R] (hm : 2 ≤ m) (w : Fin m → Fin m → R) :
    (∑ x : TourOption m → Bool, if independent left right x ∧ coveringOptions x then
      ∏ a, (if x a then w (src a) (dst a) else 1) else 0) =
      ∑ π : RootedTour m, ∏ t, w (π.val t) (π.val (finRotate m t)) := by
  symm
  apply Fintype.sum_of_injective tourBits (bits_injective hm)
  · intro x hx
    split_ifs with h
    · exact (hx (bits_surject_onto_valid hm x h.1 h.2)).elim
    · rfl
  · intro π
    rw [ite_eq_left (bits_valid hm π), bits_weight hm]

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.TourMarkerCancellation
section
/-! # Forcing an occupied option at each position by signed markers -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

variable {O T E R : Type*} [Fintype O] [Fintype T] [CommRing R]

abbrev markedLeft (left : E → O) : E ⊕ O → O ⊕ T :=
  Sum.elim (Sum.inl ∘ left) Sum.inl

abbrev markedRight (right : E → O) (pos : O → T) : E ⊕ O → O ⊕ T :=
  Sum.elim (Sum.inl ∘ right) (Sum.inr ∘ pos)

def markedWeight (w : O → R) : O ⊕ T → Bool → R :=
  Sum.elim (fun o b => if b then w o else 1) (fun _ b => if b then -1 else 1)

/-- After summing the marker bits, a covered position contributes one and
an uncovered position contributes zero, in every characteristic. -/
theorem marked_weightedSum (left right : E → O) (pos : O → T) (w : O → R) :
    weightedSum (markedLeft left) (markedRight right pos) (markedWeight w) =
      ∑ x : O → Bool, if independent left right x ∧ (∀ t, ∃ o, pos o = t ∧ x o = true) then
        ∏ o, (if x o then w o else 1) else 0 := by
  let occ (x : O → Bool) (t : T) : Prop := ∃ o, pos o = t ∧ x o = true
  let v (x : O → Bool) (t : T) (y : Bool) : R :=
    if occ x t → y ≠ true then (if y then -1 else 1) else 0
  have hmark (x : O → Bool) : (∑ y : T → Bool, ∏ t, v x t (y t)) = if ∀ t, occ x t then 1 else 0 := by
    rw [← Fintype.prod_sum]
    have hf (t : T) : (∑ y, v x t y) = if occ x t then 1 else 0 := by
      by_cases ht : occ x t <;> simp [v, ht]
    simp only [hf]
    exact Fintype.prod_boole
  let eqv := (Equiv.sumArrowEquivProdArrow O T Bool).symm
  let F (b : O ⊕ T → Bool) := if independent (markedLeft left) (markedRight right pos) b then
    ∏ i, markedWeight w i (b i) else 0
  trans (∑ b, F b)
  · unfold weightedSum F
    congr 1
    ext b
    simp
  rw [← eqv.sum_comp F, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  have hi (y : T → Bool) :
      independent (markedLeft left) (markedRight right pos) (eqv (x,y)) ↔
        independent left right x ∧ ∀ t, occ x t → y t ≠ true := by
    change (∀ e : E ⊕ O, _) ↔ _
    rw [Sum.forall]
    change (_ ∧ ∀ o, x o = true → y (pos o) ≠ true) ↔ _
    apply and_congr_right
    intro _
    exact ⟨fun h t ⟨o, he, hx⟩ => he ▸ h o hx, fun h o ho => h _ ⟨o,rfl,ho⟩⟩
  let W := ∏ o, (if x o then w o else 1)
  have hterm (y : T → Bool) :
      F (eqv (x,y)) = if independent left right x then W * ∏ t, v x t (y t) else 0 := by
    simp only [F, hi, Fintype.prod_sum_type, markedWeight, Sum.elim_inl, Sum.elim_inr,
      eqv, Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr]
    rw [show (∏ t, v x t (y t)) = if ∀ t, occ x t → y t ≠ true then
        ∏ t, (if y t then (-1:R) else 1) else 0 from Fintype.prod_ite_zero ..]
    split_ifs <;> simp_all [W]
    congr 1
  simp only [hterm]
  by_cases h : independent left right x
  · simp only [h, ite_true, true_and, ← Finset.mul_sum, hmark]
    by_cases hz : ∀ t, occ x t <;> simp [occ] at hz ⊢ <;> simp_all [occ, W]
  · simp [h]

/-- Occupied options carry the prescribed projection atoms, and a selected
marker has weight minus one. -/
def markedProjection {σ : Type*} (w : O → ProjectionAtom R σ) :
    (O ⊕ T) × Bool → ProjectionAtom R σ
  | (.inl o, true) => w o
  | (.inr _, true) => .inr (-1)
  | (_, false) => .inr 1

theorem project_markedPolynomial {σ : Type*} (left right : E → O)
    (pos : O → T) (w : O → ProjectionAtom R σ) :
    project (markedProjection w) (polynomial R (markedLeft left) (markedRight right pos)) =
      ∑ x : O → Bool, if independent left right x ∧ (∀ t, ∃ o, pos o = t ∧ x o = true) then
        ∏ o, (if x o then atomPolynomial (w o) else 1) else 0 := by
  rw [project_polynomial]
  have hw : (fun (v : O ⊕ T) b => atomPolynomial (markedProjection w (v,b))) =
      markedWeight (fun o => atomPolynomial (w o)) := by
    funext v b
    cases v <;> cases b <;> simp [markedProjection, markedWeight, atomPolynomial]
  rw [hw, marked_weightedSum]


end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.IndependentSetChoices
section
/-! # A finite table of local options as an independent-set projection

Each row has a clique of options and a signed marker. Distinct rows may
forbid any directed pair of options. The surviving choices select one
option in every row, with exactly the weights assigned to those options.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

variable {I : Type*} {A : I → Type*}

abbrev ChoiceVertex (A : I → Type*) := (Σ i, A i) ⊕ I

abbrev OptionPair (conflict : (Σ i, A i) → (Σ i, A i) → Prop) :=
  {e : (Σ i, A i) × (Σ i, A i) //
    e.1 ≠ e.2 ∧ (e.1.1 = e.2.1 ∨ conflict e.1 e.2)}

abbrev ChoiceEdge (conflict : (Σ i, A i) → (Σ i, A i) → Prop) :=
  OptionPair conflict ⊕ (Σ i, A i)

variable (conflict : (Σ i, A i) → (Σ i, A i) → Prop)

def choiceLeft : ChoiceEdge conflict → ChoiceVertex A := markedLeft (fun e => e.val.1)

def choiceRight : ChoiceEdge conflict → ChoiceVertex A := markedRight (fun e => e.val.2) Sigma.fst

theorem choice_no_loops (e : ChoiceEdge conflict) : choiceLeft conflict e ≠ choiceRight conflict e := by
  cases e with
  | inl e => exact fun h => e.property.1 (Sum.inl.inj h)
  | inr _ => exact Sum.inl_ne_inr

/-- A selector specifies one option in every row. -/
def selectorBits (s : ∀ i, A i) (a : Σ i, A i) : Bool := decide (a.2 = s a.1)

@[simp] private theorem selectorBits_on (s : ∀ i, A i) (a : Σ i, A i) :
    selectorBits s a = true ↔ a.2 = s a.1 := by simp [selectorBits]

private theorem selectorBits_injective : Function.Injective (selectorBits (A := A)) := by
  intro s t h
  funext i
  have hs := (selectorBits_on s ⟨i, s i⟩).2 rfl
  rw [h] at hs
  exact (selectorBits_on t _).1 hs

def compatibleSelector (s : ∀ i, A i) : Prop :=
  ∀ i j, i ≠ j → ¬conflict ⟨i, s i⟩ ⟨j, s j⟩

private abbrev pairLeft (e : OptionPair conflict) := e.val.1
private abbrev pairRight (e : OptionPair conflict) := e.val.2

private theorem independent_selectorBits (s : ∀ i, A i) :
    independent (pairLeft conflict) (pairRight conflict) (selectorBits s) ↔ compatibleSelector conflict s := by
  constructor
  · intro hi i j hij hc
    have hne : (⟨i,s i⟩ : Sigma A) ≠ ⟨j,s j⟩ := fun h => hij (congrArg Sigma.fst h)
    exact hi ⟨(⟨i,s i⟩, ⟨j,s j⟩), hne, Or.inr hc⟩ ((selectorBits_on s ⟨i,s i⟩).2 rfl)
      ((selectorBits_on s ⟨j,s j⟩).2 rfl)
  · rintro h ⟨⟨⟨i,a⟩, ⟨j,b⟩⟩, hne, hbad⟩ ha hb
    have ha' : a = s i := (selectorBits_on s ⟨i,a⟩).1 ha
    have hb' : b = s j := (selectorBits_on s ⟨j,b⟩).1 hb
    subst a b
    have hij : i ≠ j := by rintro rfl; exact hne rfl
    exact hbad.elim hij (h i j hij)

private theorem covering_selector {x : (Σ i, A i) → Bool}
    (hi : independent (pairLeft conflict) (pairRight conflict) x)
    (hc : ∀ i, ∃ a : Sigma A, a.1 = i ∧ x a = true) :
    ∃ s, selectorBits s = x := by
  have hs (i : I) : ∃ a : A i, x ⟨i,a⟩ = true := by
    obtain ⟨⟨j,a⟩, he, hx⟩ := hc i
    cases he
    exact ⟨a,hx⟩
  choose s hs using hs
  refine ⟨s, ?_⟩
  funext a
  obtain ⟨i,a⟩ := a
  apply Bool.eq_iff_iff.mpr
  rw [selectorBits_on]
  change a = s i ↔ x ⟨i,a⟩ = true
  constructor
  · rintro rfl; exact hs i
  · intro ha
    by_contra hne
    have hne' : (⟨i,a⟩ : Sigma A) ≠ ⟨i,s i⟩ := fun h => hne (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    exact hi ⟨(⟨i,a⟩, ⟨i,s i⟩), hne', Or.inl rfl⟩ ha (hs i)

variable [Fintype I] [∀ i, Fintype (A i)]

private theorem selector_weight {R : Type*} [CommMonoid R] (s : ∀ i, A i) (w : Sigma A → R) :
    (∏ a, if selectorBits s a then w a else 1) = ∏ i, w ⟨i,s i⟩ := by
  symm
  apply Fintype.prod_of_injective (fun i => (⟨i,s i⟩ : Sigma A))
  · exact fun _ _ h => congrArg Sigma.fst h
  · rintro ⟨i,a⟩ ha
    have hne : a ≠ s i := by rintro rfl; exact ha ⟨i,rfl⟩
    simp [selectorBits, hne]
  · intro i
    simp [selectorBits]

/-- The graph projection enumerates all compatible tuples of local options. -/
theorem choice_projection {R σ : Type*} [CommRing R] (w : Sigma A → ProjectionAtom R σ) :
    project (markedProjection w) (polynomial R (choiceLeft conflict) (choiceRight conflict)) =
      ∑ s : ∀ i, A i, if compatibleSelector conflict s then
        ∏ i, atomPolynomial (w ⟨i,s i⟩) else 0 := by
  let : DecidableEq (Sigma A) := Classical.decEq _
  rw [choiceLeft, choiceRight, project_markedPolynomial]
  symm
  apply Fintype.sum_of_injective selectorBits selectorBits_injective
  · intro x hx
    split_ifs with h
    · exact (hx (covering_selector conflict h.1 h.2)).elim
    · rfl
  · intro s
    have hc (i : I) : ∃ a : Sigma A, a.1 = i ∧ selectorBits s a = true :=
      ⟨⟨i,s i⟩, rfl, (selectorBits_on s _).2 rfl⟩
    change _ = if independent (pairLeft conflict) (pairRight conflict) (selectorBits s) ∧ _ then _ else _
    simp only [hc, implies_true, and_true, independent_selectorBits, selector_weight]

theorem choice_vertex_card : Fintype.card (ChoiceVertex A) = Fintype.card (Sigma A) + Fintype.card I :=
  Fintype.card_sum

theorem choice_edge_card_le : Fintype.card (ChoiceEdge conflict) ≤
    Fintype.card (Sigma A)^2 + Fintype.card (Sigma A) := by
  have he := Fintype.card_le_of_injective (Subtype.val : OptionPair conflict → _) Subtype.val_injective
  rw [Fintype.card_sum, sq]
  exact Nat.add_le_add_right (he.trans_eq (Fintype.card_prod _ _)) _

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.RootedHamiltonian
section
/-! # Rooted lists and full-cycle successor permutations -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

abbrev HamiltonianPerm (m : ℕ) := {p : Equiv.Perm (Fin m) // p.IsCycleOn Set.univ}

/-- The directed Hamiltonian-cycle polynomial in its successor-permutation convention. -/
def hamiltonianCyclePolynomial (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPolynomial (Fin m × Fin m) R :=
  ∑ p : HamiltonianPerm m, ∏ a : Fin m, MvPolynomial.X (a, p.val a)

variable {m : ℕ} [NeZero m]

private theorem rotate_pow_zero (t : Fin m) : (finRotate m ^ t.val) 0 = t := by
  rw [Equiv.Perm.coe_pow, ← finCycle_eq_finRotate_iterate]
  simp [finCycle]

private def successorPerm (hm : 2 ≤ m) (π : RootedTour m) : HamiltonianPerm m := by
  let p := π.val * finRotate m * π.val⁻¹
  refine ⟨p, ?_⟩
  have hr : (finRotate m).IsCycleOn Set.univ := by
    have hs := (isCycle_finRotate_of_le hm).isCycleOn
    convert hs using 1
    ext a
    change True ↔ finRotate m a ≠ a
    exact iff_of_true trivial (Equiv.Perm.mem_support.mp ((support_finRotate_of_le hm).symm ▸ Finset.mem_univ a))
  simpa [p] using hr.conj (g := π.val)

private theorem successorPerm_apply (hm : 2 ≤ m) (π : RootedTour m) (t : Fin m) :
    (successorPerm hm π).val (π.val t) = π.val (finRotate m t) := by
  change (π.val * finRotate m * π.val⁻¹) (π.val t) = _
  simp [Equiv.Perm.mul_apply]

private theorem successorPerm_injective (hm : 2 ≤ m) : Function.Injective (successorPerm hm) := by
  intro π ρ he
  apply Subtype.ext
  apply Equiv.ext
  intro t
  have hav (τ : RootedTour m) : ((successorPerm hm τ).val ^ t.val) 0 = τ.val t := by
    change ((τ.val * finRotate m * τ.val⁻¹) ^ t.val) 0 = _
    have hzero : τ.val⁻¹ 0 = 0 := τ.val.injective (by simp [τ.property])
    rw [conj_pow, Equiv.Perm.mul_apply, hzero, Equiv.Perm.mul_apply, rotate_pow_zero]
  rw [← hav π, he, hav]

private theorem successorPerm_surjective (hm : 2 ≤ m) : Function.Surjective (successorPerm hm) := by
  intro p
  let orbit (t : Fin m) := (p.val ^ t.val) 0
  have hf : p.val.IsCycleOn (Finset.univ : Finset (Fin m)) := by simpa using p.property
  have hsur : Function.Surjective orbit := by
    intro a
    obtain ⟨n, hn, ha⟩ := hf.exists_pow_eq (Finset.mem_univ 0) (Finset.mem_univ a)
    exact ⟨⟨n, by simpa using hn⟩, ha⟩
  let e := Equiv.ofBijective orbit ⟨Finite.injective_iff_surjective.mpr hsur, hsur⟩
  let π : RootedTour m := ⟨e, by change (p.val ^ (0 : Fin m).val) 0 = 0; simp⟩
  refine ⟨π, Subtype.ext (Equiv.ext fun a => ?_)⟩
  obtain ⟨t, rfl⟩ := π.val.surjective a
  rw [successorPerm_apply]
  change (p.val ^ (finRotate m t).val) 0 = p.val ((p.val ^ t.val) 0)
  rw [← Equiv.Perm.mul_apply, ← pow_succ']
  apply (hf.pow_apply_eq_pow_apply (Finset.mem_univ 0)).mpr
  simpa [finRotate_apply, Fin.val_add, Fin.val_one, Nat.add_mod_mod] using Nat.mod_modEq (t.val + 1) m

theorem rootedTour_sum_eq_cycles {R : Type*} [CommMonoid R] [AddCommMonoid R] (hm : 2 ≤ m)
    (w : Fin m → Fin m → R) :
    (∑ π : RootedTour m, ∏ t, w (π.val t) (π.val (finRotate m t))) =
      ∑ p : HamiltonianPerm m, ∏ i, w i (p.val i) := by
  let e := Equiv.ofBijective (successorPerm hm) ⟨successorPerm_injective hm, successorPerm_surjective hm⟩
  rw [← e.sum_comp (fun p => ∏ i, w i (p.val i))]
  apply Finset.sum_congr rfl
  intro π _
  rw [← Equiv.prod_comp π.val (fun i => w i ((e π).val i))]
  apply Finset.prod_congr rfl
  intro t _
  exact congrArg (w (π.val t)) (successorPerm_apply hm π t).symm

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.IndependentSetTours
section
/-! # The option-and-marker graph projects onto Hamiltonian cycle

This is the initial graph of the binary-witness construction. Its two
weights distinguish absence and presence. The signed marker cancellation
takes place integrally, before any field specialization.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

abbrev TourVertex (m : ℕ) := TourOption m ⊕ Fin m
abbrev TourEdge (m : ℕ) := TourOption.Edge m ⊕ TourOption m

def tourLeft (m : ℕ) : TourEdge m → TourVertex m := markedLeft TourOption.left

def tourRight (m : ℕ) : TourEdge m → TourVertex m := markedRight TourOption.right TourOption.pos

theorem tour_no_loops (m : ℕ) (e : TourEdge m) : tourLeft m e ≠ tourRight m e := by
  cases e with
  | inl e => exact fun h => e.property.2.1 (Sum.inl.inj h)
  | inr a => exact Sum.inl_ne_inr

/-- Occupied options keep their edge variable. All other substitutions are
constants, with a minus sign on an occupied marker. -/
def tourProjection (R : Type*) [CommRing R] (m : ℕ) :
    TourVertex m × Bool → ProjectionAtom R (Fin m × Fin m) :=
  markedProjection (fun a => .inl (a.src, a.dst))

/-- The option-and-marker homogeneous independent-set polynomial
projects to the directed Hamiltonian-cycle polynomial. -/
theorem tour_projection (R : Type*) [CommRing R] {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    project (tourProjection R m) (polynomial R (tourLeft m) (tourRight m)) =
      hamiltonianCyclePolynomial R m := by
  rw [tourProjection, tourLeft, tourRight, project_markedPolynomial]
  refine Eq.trans ?_ ((sum_coveringOptions hm (fun a b => MvPolynomial.X (R := R) (a,b))).trans
    (rootedTour_sum_eq_cycles hm (fun a b => MvPolynomial.X (R := R) (a,b))))
  congr 1
  · ext x
    simp
  · funext x
    by_cases h : independent TourOption.left TourOption.right x ∧ coveringOptions x <;>
      simp_all [coveringOptions, atomPolynomial]


theorem tour_option_card_le (m : ℕ) : Fintype.card (TourOption m) ≤ m^3 := by
  have h := Fintype.card_le_of_injective (Subtype.val : TourOption m → _) Subtype.val_injective
  simpa [Fintype.card_prod, pow_succ, Nat.mul_assoc] using h

theorem tour_vertex_card_ge (m : ℕ) : m ≤ Fintype.card (TourVertex m) := by
  simp [TourVertex]

theorem tour_vertex_card_le (m : ℕ) : Fintype.card (TourVertex m) ≤ m^3 + m := by
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Nat.add_le_add_right (tour_option_card_le m) _

theorem tour_edge_card_le (m : ℕ) : Fintype.card (TourEdge m) ≤ m^6 + m^3 := by
  have he := Fintype.card_le_of_injective (Subtype.val : TourOption.Edge m → _) Subtype.val_injective
  rw [Fintype.card_prod] at he
  rw [Fintype.card_sum]
  have h := tour_option_card_le m
  apply Nat.add_le_add _ h
  exact he.trans ((Nat.mul_le_mul h h).trans_eq (by ring))

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.ChoiceTable
section
/-! # Polynomial-size local choices for a weighted verifier

A compatible selector takes one option in each block. Its product contains
the public input variables and the signed scalar readout of the verifier.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetGraph
open scoped BigOperators Classical
open Filter

structure ChoiceTable (R σ : Type*) where
  Block : Type
  Option : Block → Type
  [blockFintype : Fintype Block]
  [optionFintype : ∀ i, Fintype (Option i)]
  conflict : Sigma Option → Sigma Option → Prop
  w : Sigma Option → ProjectionAtom R σ

attribute [instance] ChoiceTable.blockFintype ChoiceTable.optionFintype

/-- Total number of local choices and their blocks. -/
def ChoiceTable.size {R σ : Type*} (t : ChoiceTable R σ) : ℕ :=
  Fintype.card t.Block + Fintype.card (Sigma t.Option)

def ChoiceTable.polynomial {R σ : Type*} [CommRing R] (t : ChoiceTable R σ) : MvPolynomial σ R :=
  ∑ s : ∀ i, t.Option i, if compatibleSelector t.conflict s then
    ∏ i, atomPolynomial (t.w ⟨i, s i⟩) else 0

/-- Local options for the family use at most polynomially many entries. -/
def HasPolynomialChoicePresentation {σ : ℕ → Type*} (R : Type*) [CommRing R]
    (f : (n : ℕ) → MvPolynomial (σ n) R) : Prop :=
  ∃ C b : ℕ, 0 < C ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
    ∃ t : ChoiceTable R (σ n), t.polynomial = f n ∧ t.size ≤ C * n ^ b

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ProfileNetworkGrouping
section
/-! # Grouping contraction assignments by a fixed profile

The copies of each summand occupy one block. Within that block they appear in the order of
their positions in the word. This gives the same assignment type for all words of a fixed
profile while retaining the original position for each local table.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace WordsOfContent

variable {A : Type*} [DecidableEq A] {j : ℕ} {π : A → ℕ}

/-- The positions bearing letter `a`, enumerated in increasing order. -/
def occurrence (w : WordsOfContent (Fin j) A π) (a : A) :
    Fin (π a) ≃o {i : Fin j // w.1 i = a} :=
  Fintype.orderIsoFinOfCardEq _ (w.2 a)

/-- Reorder assignments within a word into a block for each summand. -/
def assignmentEquiv (w : WordsOfContent (Fin j) A π) (S : A → Type*) :
    ((i : Fin j) → S (w.1 i)) ≃ ((a : A) → Fin (π a) → S a) :=
  Equiv.piCongrFiberwise (f := w.1) fun a ↦
    (Equiv.piCongrRight fun i : {i : Fin j // w.1 i = a} ↦ Equiv.cast (congrArg S i.2)).trans
      (Equiv.arrowCongr (w.occurrence a).toEquiv.symm (Equiv.refl _))

/-- The `k`-th entry of a block is the assignment at the `k`-th occurrence of its letter. -/
theorem assignmentEquiv_apply (w : WordsOfContent (Fin j) A π) (S : A → Type*)
    (v : (i : Fin j) → S (w.1 i)) (a : A) (k : Fin (π a)) :
    w.assignmentEquiv S v a k =
      cast (congrArg S (w.occurrence a k).2) (v (w.occurrence a k).1) := rfl

/-- A word and its ordered assignments, with all assignment blocks now independent of the word. -/
def profileAssignmentEquiv (π : A → ℕ) (j : ℕ) (S : A → Type*) :
    (Σ w : WordsOfContent (Fin j) A π, (i : Fin j) → S (w.1 i)) ≃
      WordsOfContent (Fin j) A π × ((a : A) → Fin (π a) → S a) :=
  (Equiv.sigmaCongrRight (fun w ↦ assignmentEquiv w S)).trans (Equiv.sigmaEquivProd _ _)

variable {R : Type*}

private theorem prod_occurrences [Fintype A] [CommMonoid R]
    (w : WordsOfContent (Fin j) A π) (f : Fin j → R) :
    ∏ i, f i = ∏ a, ∏ k, f (w.occurrence a k).1 := by
  let e : (Σ a, Fin (π a)) ≃ Fin j :=
    (Equiv.sigmaCongrRight fun a ↦ (w.occurrence a).toEquiv).trans (Equiv.sigmaFiberEquiv w.1)
  exact (e.prod_comp f).symm.trans (Fintype.prod_sigma (fun i ↦ f (e i)))

/-- The product of position-dependent local table entries after sorting assignments by label. -/
theorem contraction_prod_blocks [Fintype A] [CommMonoid R]
    (w : WordsOfContent (Fin j) A π) {S : A → Type*}
    (entry : (a : A) → Fin j → S a → R) (v : (i : Fin j) → S (w.1 i)) :
    ∏ i, entry (w.1 i) i (v i) =
      ∏ a, ∏ k, entry a (w.occurrence a k).1 (w.assignmentEquiv S v a k) := by
  rw [prod_occurrences w]
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro k _
  rw [assignmentEquiv_apply]
  generalize w.occurrence a k = p
  rcases p with ⟨i, rfl⟩
  rfl

/-- Regroup the fixed-profile contraction into a sum over words and one common ordered
block-assignment space. Local entries may depend on the word and the original position. -/
theorem contraction_sum_blocks [Fintype A] [CommSemiring R]
    (π : A → ℕ) (j : ℕ) {S : A → Type*} [∀ a, Fintype (S a)]
    (entry : WordsOfContent (Fin j) A π → (a : A) → Fin j → S a → R) :
    (∑ v : (Σ w : WordsOfContent (Fin j) A π, (i : Fin j) → S (w.1 i)),
      ∏ i, entry v.1 (v.1.1 i) i (v.2 i)) =
      ∑ w : WordsOfContent (Fin j) A π, ∑ v : ((a : A) → Fin (π a) → S a),
        ∏ a, ∏ k, entry w a (w.occurrence a k).1 (v a k) := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  apply Fintype.sum_equiv (w.assignmentEquiv S)
  exact contraction_prod_blocks w (entry w)

end WordsOfContent

end SpectralBooks
end LinearAlgebra
end OAI
end
