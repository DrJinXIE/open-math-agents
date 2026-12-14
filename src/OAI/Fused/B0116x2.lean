-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0116x0
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Split
import OAI.Fused.B0052
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.TensorGrouping
import OAI.Fused.B0059
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.WireProduct
import OAI.Fused.B0041
import OAI.Fused.B0053

-- SOURCE OAI.LinearAlgebra.SpectralBooks.MarkedPower
section
/-! # A finite marked basis for tensor powers

Writing the powered marked leg as a single finite type supplies precisely
the basis labels used by the exterior operators.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

variable {I J Q : Type} {A : I → Type} [Fintype I] [Fintype J] [Fintype Q]
variable [∀ i, Fintype (A i)] {K : Type*} [Field K]

/-- Coefficients of a tensor power in background and marked coordinates. -/
def powerCoeff (n : ℕ) (T : (∀ i, A i) → Q → K) (x : ∀ i, Fin n → A i) (q : Fin n → Q) : K :=
  ∏ k, T (fun i => x i k) (q k)

/-- Enumerate the powered marked basis. -/
def powerMarkEquiv (Q : Type) [Fintype Q] (n : ℕ) : Fin ((Fintype.card Q)^n) ≃ (Fin n → Q) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- Coefficients of the marked power with its marked basis enumerated. -/
def finPowerCoeff (n : ℕ) (T : (∀ i, A i) → Q → K) (x : ∀ i, Fin n → A i)
    (q : Fin ((Fintype.card Q)^n)) : K :=
  powerCoeff n T x (powerMarkEquiv Q n q)

variable (n : ℕ) (T : (∀ i, A i) → Q → K)

/-- The marked power with any equivalent marking basis has the tensor power's class. -/
theorem marked_power_equivalent {D : Type} [Fintype D] (e : D ≃ (Fin n → Q)) :
    (marked (fun i => Fin n → A i) D (fun x q => powerCoeff n T x (e q))).Equivalent
      ((marked A Q T).powerTensor n) := by
  let f (i : I ⊕ Unit) :
      (marked (fun i => Fin n → A i) D (fun x q => powerCoeff n T x (e q))).Leg i ≃
        ((marked A Q T).powerTensor n).Leg i := by
    rcases i with i | ⟨⟩
    · exact Equiv.refl _
    · exact e
  apply Raw.reindex_equivalent f
  intro x
  rfl

variable [Nonempty J] (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)

private theorem price_power_basis {D : Type} [Fintype D] (e : D ≃ (Fin n → Q)) (σ : I ⊕ Unit → J) :
    rawLogPrice φ c ((marked (fun i => Fin n → A i) D (fun x q => powerCoeff n T x (e q))).group σ) =
      n * rawLogPrice φ c ((marked A Q T).group σ) := by
  have h := congrArg (groupClass (K := K) σ) (ofRaw_eq_iff.mpr (marked_power_equivalent n T e))
  change ofRaw _ = ofRaw _ at h
  rw [← rawLogPrice_group_powerTensor φ c (marked A Q T) σ n]
  exact congrArg (fun S => c * Real.logb 2 (φ.val S : ℝ)) h

/-- The price of the powered coefficient array at any placement. -/
theorem rawLogPrice_marked_power (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (n : ℕ) (T : (∀ i, A i) → Q → K) (σ : I ⊕ Unit → J) :
    rawLogPrice φ c ((marked (fun i => Fin n → A i) (Fin n → Q) (powerCoeff n T)).group σ) =
      n * rawLogPrice φ c ((marked A Q T).group σ) :=
  price_power_basis n T φ c (Equiv.refl _) σ

/-- Enumerating the powered marked basis preserves the price at every placement. -/
theorem rawLogPrice_marked_finPower (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (n : ℕ) (T : (∀ i, A i) → Q → K) (σ : I ⊕ Unit → J) :
    rawLogPrice φ c ((marked (fun i => Fin n → A i) (Fin ((Fintype.card Q)^n))
      (finPowerCoeff n T)).group σ) = n * rawLogPrice φ c ((marked A Q T).group σ) :=
  price_power_basis n T φ c (powerMarkEquiv Q n) σ

/-- The enumerated marked power of a nonzero tensor is nonzero. -/
theorem marked_finPower_ne_zero (hT : (marked A Q T).coeff ≠ 0) :
    (marked (fun i => Fin n → A i) (Fin ((Fintype.card Q)^n)) (finPowerCoeff n T)).coeff ≠ 0 := by
  have h := ofRaw_eq_iff.mpr (marked_power_equivalent n T (powerMarkEquiv Q n))
  intro hz
  have he := (ofRaw_eq_zero_iff _).mpr hz
  exact (Raw.powerTensor_ne_zero _ hT n) ((ofRaw_eq_zero_iff _).mp (h.symm.trans he))

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.MarkedRelocation
section
/-! # Separating a distinguished factor of a placed tensor

Splitting off an arbitrary index preserves the restriction class after grouping
at the occupied sites. This allows the exterior factorizations to apply to an
update of any single index in a placement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

variable {I J : Type} {K : Type*} [Fintype I] [Fintype J]

/-- Coefficients of the tensor with factor `i` separated from its complement. -/
def markCoeff (T : Raw.{0} I K) (i : I)
    (x : ∀ j : {j // j ≠ i}, T.Leg j.1) (q : T.Leg i) : K :=
  T.coeff (fun j => if h : j = i then h.symm ▸ q else x ⟨j,h⟩)

/-- Placing the separated factor back at its original index restores the tensor. -/
theorem marked_group_equivalent [DecidableEq I] [CommSemiring K] (T : Raw.{0} I K) (i : I) :
    ((marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)).group
      (placeMark Subtype.val i)).Equivalent T := by
  classical
  let U := marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)
  let p := placeMark (Subtype.val : {j // j ≠ i} → I) i
  let e (j : I) : (U.group p).Leg j ≃ T.Leg j := {
    toFun := fun z => if h : j = i then h.symm ▸ z ⟨.inr (), h.symm⟩
      else z ⟨.inl ⟨j,h⟩, rfl⟩
    invFun := fun x t => match t with
      | ⟨.inl ⟨k,_⟩,h⟩ => cast (congrArg T.Leg (show j = k from h.symm)) x
      | ⟨.inr (),h⟩ => cast (congrArg T.Leg (show j = i from h.symm)) x
    left_inv := by
      intro z
      funext t
      rcases t with ⟨⟨k,hk⟩ | ⟨⟩,h⟩
      · change k = j at h
        subst j
        simp [hk]
        rfl
      · change i = j at h
        subst j
        simp
        rfl
    right_inv := by
      intro x
      by_cases h : j = i
      · subst j
        simp
        rfl
      · simp [h]
        rfl }
  apply Raw.reindex_equivalent (X := U.group p) (Y := T) e
  intro x
  apply congrArg T.coeff
  funext j
  by_cases h : j = i
  · subst j
    simp [e]
    rfl
  · simp [e,h]
    rfl

/-- The two groupings have the same class at any update of the marked index. -/
theorem ofRaw_update_eq_mark [DecidableEq I] [Field K] (T : Raw.{0} I K) (i : I)
    (σ : I → J) (p : J) :
    ofRaw (T.group (Function.update σ i p)) =
      ofRaw ((marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)).group
        (placeMark (σ ∘ Subtype.val) p)) := by
  classical
  let U := marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)
  let q := placeMark (Subtype.val : {j // j ≠ i} → I) i
  have hp : (Function.update σ i p) ∘ q = placeMark (σ ∘ Subtype.val) p := by
    funext j
    rcases j with ⟨j,h⟩ | ⟨⟩
    · exact Function.update_of_ne h _ _
    · exact Function.update_self ..
  let f := groupClass (K := K) (Function.update σ i p)
  have h : f (ofRaw (U.group q)) = f (ofRaw T) := congrArg f
    (ofRaw_eq_iff.mpr (marked_group_equivalent T i))
  calc
    _ = f (ofRaw (U.group q)) := h.symm
    _ = ofRaw (U.group ((Function.update σ i p) ∘ q)) :=
      ofRaw_eq_iff.mpr (Raw.group_group_equivalent U q (Function.update σ i p))
    _ = _ := congrArg (fun s => ofRaw (U.group s)) hp

/-- Log price at an updated placement, expressed using a separate marked leg. -/
theorem rawLogPrice_update_eq_mark [DecidableEq I] [Nonempty J] [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)
    (T : Raw.{0} I K) (i : I) (σ : I → J) (p : J) :
    rawLogPrice φ c (T.group (Function.update σ i p)) =
      rawLogPrice φ c ((marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i)
        (markCoeff T i)).group (placeMark (σ ∘ Subtype.val) p)) := by
  simp only [rawLogPrice, ofRaw_update_eq_mark T i σ p]

/-- Changing the basis of the marked leg alone preserves mutual restriction. -/
theorem marked_reindex {A : I → Type} [∀ j, Fintype (A j)] {Q D : Type}
    [Fintype Q] [Fintype D] [CommSemiring K] (T : (∀ j, A j) → Q → K) (e : Q ≃ D) :
    (marked A Q T).Equivalent (marked A D (fun x d => T x (e.symm d))) := by
  let f (k : I ⊕ Unit) : (marked A Q T).Leg k ≃ (marked A D (fun x d => T x (e.symm d))).Leg k := by
    rcases k with k | ⟨⟩
    · exact Equiv.refl _
    · exact e
  apply Raw.reindex_equivalent f
  intro x
  exact congrArg (T (fun j => x (.inl j))) (e.symm_apply_apply _).symm

/-- For any placement, enumerate the selected factor with a finite ordinal. -/
theorem ofRaw_group_eq_markFin [DecidableEq I] [Field K] (T : Raw.{0} I K) (i : I)
    {n : ℕ} (e : T.Leg i ≃ Fin n) (σ : I → J) :
    ofRaw (T.group σ) =
      ofRaw ((marked (fun j : {j // j ≠ i} => T.Leg j.1) (Fin n)
        (fun x q => markCoeff T i x (e.symm q))).group (placeMark (σ ∘ Subtype.val) (σ i))) := by
  have h := ofRaw_update_eq_mark T i σ (σ i)
  rw [Function.update_eq_self] at h
  exact h.trans (congrArg (groupClass (K := K) (placeMark (σ ∘ Subtype.val) (σ i)))
    (ofRaw_eq_iff.mpr (marked_reindex (markCoeff T i) e)))

/-- Separating the marked leg preserves nonvanishing. -/
theorem marked_ne_zero [DecidableEq I] [Field K] (T : Raw.{0} I K) (i : I) (hT : T.coeff ≠ 0) :
    (marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)).coeff ≠ 0 := by
  let : Nonempty I := ⟨i⟩
  let U := marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)
  let q := placeMark (Subtype.val : {j // j ≠ i} → I) i
  apply (U.group_ne_zero_iff q).mp
  intro hz
  exact hT ((ofRaw_eq_zero_iff T).mp ((ofRaw_eq_iff.mpr (marked_group_equivalent T i)).symm.trans
    ((ofRaw_eq_zero_iff _).mpr hz)))

/-- Enumerating a marked factor preserves nonvanishing. -/
theorem marked_fin_ne_zero [DecidableEq I] [Field K] (T : Raw.{0} I K) (i : I) {n : ℕ}
    (e : T.Leg i ≃ Fin n) (hT : T.coeff ≠ 0) :
    (marked (fun j : {j // j ≠ i} => T.Leg j.1) (Fin n)
      (fun x q => markCoeff T i x (e.symm q))).coeff ≠ 0 := by
  intro hz
  exact marked_ne_zero T i hT ((ofRaw_eq_zero_iff _).mp
    ((ofRaw_eq_iff.mpr (marked_reindex (markCoeff T i) e)).trans ((ofRaw_eq_zero_iff _).mpr hz)))

/-- One enumerated marked power gives the powered prices for all placements of
the selected leg, while the background placement stays fixed. -/
theorem exists_finPower_update [DecidableEq I] [Nonempty J] [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)
    (T : Raw.{0} I K) (hT : T.coeff ≠ 0) (i : I) (x : I → J) (n : ℕ) :
    ∃ S : (∀ j : {j // j ≠ i}, Fin n → T.Leg j.1) → Fin ((Fintype.card (T.Leg i))^n) → K,
      (marked _ _ S).coeff ≠ 0 ∧ ∀ p : J,
        rawLogPrice φ c ((marked _ _ S).group (placeMark (x ∘ Subtype.val) p)) =
          n * rawLogPrice φ c (T.group (Function.update x i p)) := by
  refine ⟨finPowerCoeff n (markCoeff T i), marked_finPower_ne_zero n _ (marked_ne_zero T i hT), ?_⟩
  intro p
  rw [rawLogPrice_marked_finPower, rawLogPrice_update_eq_mark φ c T i x p]

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.MovingTensor
section
/-! # Fixed movable indices in an exterior splitting tree

Each mark occupies one tensor index. Every other index has a fixed placement.
Splitting one marked index creates a new copy of that mark and two fixed
exterior indices. The other marks keep their original coordinate dimensions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

/-- A tensor with `r` movable indices of prescribed dimensions and any number of
fixed auxiliary indices. The total index type may change at each exterior split. -/
structure MovingTensor (J : Type) (K : Type*) {r : ℕ} (q : Fin r → ℕ) where
  I : Type
  finiteI : Fintype I
  T : Raw.{0} I K
  mark : Fin r → I
  slot : I → Fin r ⊕ J
  slot_mark : ∀ i, slot (mark i) = .inl i
  eq_mark : ∀ k i, slot k = .inl i → k = mark i
  markEquiv : ∀ i, T.Leg (mark i) ≃ Fin (q i)

attribute [instance] MovingTensor.finiteI

namespace MovingTensor

variable {r : ℕ} {q : Fin r → ℕ} {J : Type} {K : Type*}

/-- Begin with the given movable raw tensor and no auxiliary indices. -/
def ofRaw (T : Raw.{0} (Fin r) K) (e : ∀ i, T.Leg i ≃ Fin (q i)) : MovingTensor J K q where
  I := Fin r
  finiteI := inferInstance
  T := T
  mark := id
  slot := Sum.inl
  slot_mark _ := rfl
  eq_mark _ _ h := Sum.inl.inj h
  markEquiv := e

/-- The root for an `n`th tensor power. Its moving dimensions are the powers
of the original dimensions. -/
def ofPower [Field K] (T : Raw.{0} (Fin r) K) (n : ℕ) :
    MovingTensor J K (fun i ↦ Fintype.card (T.Leg i) ^ n) :=
  ofRaw (T.powerTensor n) fun i ↦ Fintype.equivFinOfCardEq (by
    change Fintype.card (Fin n → T.Leg i) = _
    simp)

variable (s : MovingTensor J K q)

theorem mark_injective : Function.Injective s.mark := by
  intro i j hij
  exact Sum.inl.inj ((s.slot_mark i).symm.trans ((congrArg s.slot hij).trans (s.slot_mark j)))

/-- Fill the movable slots of a state with their new sites. -/
def placement (p : Fin r → J) (k : s.I) : J := (s.slot k).elim p id

@[simp] theorem placement_mark (p : Fin r → J) (i : Fin r) : s.placement p (s.mark i) = p i := by
  simp [placement, s.slot_mark]

/-- Tensor evaluated at a movable placement, including all fixed auxiliary sites. -/
def grouped (p : Fin r → J) : Raw.{0} J K := s.T.group (s.placement p)

@[simp] theorem ofRaw_grouped (T : Raw.{0} (Fin r) K) (e : ∀ i, T.Leg i ≃ Fin (q i))
    (p : Fin r → J) : (ofRaw T e).grouped p = T.group p := rfl

@[simp] theorem ofPower_grouped [Field K] (T : Raw.{0} (Fin r) K) (n : ℕ)
    (p : Fin r → J) : (ofPower T n).grouped p = (T.powerTensor n).group p := rfl

/-- Placement of all indices except the particular mark being split. -/
def background (i : Fin r) (p : Fin r → J) : {k // k ≠ s.mark i} → J :=
  s.placement p ∘ Subtype.val

@[simp] theorem background_update_same (i : Fin r) (p : Fin r → J) (a : J) :
    s.background i (Function.update p i a) = s.background i p := by
  funext k
  change (s.slot k.val).elim _ _ = (s.slot k.val).elim _ _
  cases hs : s.slot k.val with
  | inl j =>
    have hji : j ≠ i := fun heq ↦ k.property (s.eq_mark k.val i (heq ▸ hs))
    exact Function.update_of_ne hji _ _
  | inr _ => rfl

/-- Basis family at the complementary indices of a marked split. -/
abbrev backgroundLeg (i : Fin r) (k : {k // k ≠ s.mark i}) := s.T.Leg k.val

/-- Original coefficients with the chosen mark separated and labeled by its
fixed set of indices `Fin (q i)`. -/
def markedCoeff (i : Fin r) (x : ∀ k, s.backgroundLeg i k) (t : Fin (q i)) : K :=
  markCoeff s.T (s.mark i) x ((s.markEquiv i).symm t)

/-- Splitting off the marked index preserves the grouped restriction class. -/
theorem ofRaw_grouped_eq_marked [Fintype J] [Field K] (i : Fin r) (p : Fin r → J) :
    SiteTensor.ofRaw (s.grouped p) =
      SiteTensor.ofRaw ((marked (s.backgroundLeg i) (Fin (q i)) (s.markedCoeff i)).group
        (placeMark (s.background i p) (p i))) := by
  rw [← s.placement_mark p i]
  exact ofRaw_group_eq_markFin s.T (s.mark i) (s.markEquiv i) (s.placement p)

/-- Nonzero states stay nonzero when the distinguished index is pulled out. -/
theorem marked_ne_zero [Field K] (i : Fin r) (hs : s.T.coeff ≠ 0) :
    (marked (s.backgroundLeg i) (Fin (q i)) (s.markedCoeff i)).coeff ≠ 0 :=
  marked_fin_ne_zero s.T (s.mark i) (s.markEquiv i) hs

private def childMark (i j : Fin r) : {k // k ≠ s.mark i} ⊕ Fin 3 :=
  if h : j = i then .inr 0 else .inl ⟨s.mark j, fun hk ↦ h (s.mark_injective hk)⟩

private def childSlot (i : Fin r) (a b : J) : {k // k ≠ s.mark i} ⊕ Fin 3 → Fin r ⊕ J :=
  Sum.elim (s.slot ∘ Subtype.val) ![Sum.inl i, Sum.inr a, Sum.inr b]

/-- Make a new state from either exterior factorization. The first new index is
the replacement mark and the column and row remain at fixed sites `a` and `b`. -/
def child (i : Fin r) (H : Type) [Fintype H] (a b : J)
    (S : (∀ k, s.backgroundLeg i k) → Fin (q i) → H → H → K) : MovingTensor J K q where
  I := {k // k ≠ s.mark i} ⊕ Fin 3
  finiteI := inferInstance
  T := split (s.backgroundLeg i) (Fin (q i)) H S
  mark := s.childMark i
  slot := s.childSlot i a b
  slot_mark j := by
    by_cases h : j = i
    · subst j
      simp [childMark, childSlot]
    · simp [childMark, childSlot, h, s.slot_mark]
  eq_mark k j hk := by
    rcases k with k | k
    · change s.slot k.val = .inl j at hk
      have heq := s.eq_mark k.val j hk
      have hji : j ≠ i := fun h ↦ k.property (heq.trans (congrArg s.mark h))
      simp only [childMark, dite_eq_right hji, Sum.inl.injEq]
      exact Subtype.ext heq
    · fin_cases k <;> simp [childSlot] at hk
      subst j
      simp [childMark]
  markEquiv j := by
    by_cases h : j = i
    · subst j
      simp only [childMark]
      exact Equiv.refl _
    · simp only [childMark, dite_eq_right h]
      exact s.markEquiv j

/-- Evaluation of a child is precisely evaluation of the exterior split at its
moving mark and its two fixed exterior sites, for every placement of every mark. -/
theorem grouped_child (i : Fin r) (H : Type) [Fintype H] (a b : J)
    (S : (∀ k, s.backgroundLeg i k) → Fin (q i) → H → H → K) (p : Fin r → J) :
    (s.child i H a b S).grouped p =
      (split (s.backgroundLeg i) (Fin (q i)) H S).group (placeSplit (s.background i p) (p i) a b) := by
  apply congrArg ((split (s.backgroundLeg i) (Fin (q i)) H S).group)
  funext k
  rcases k with _ | k
  · rfl
  · fin_cases k <;> rfl

end MovingTensor
end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.Select
section
/-! # Following a nonzero child of an exterior split

At a chosen placement, ordinary addition selects a nonzero child within one
scale factor of the parent tensored with the exterior-level wire.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace SiteTensor.Relocation

open Exterior

variable {I J : Type} {K : Type*} {A : I → Type} [Fintype I] [Fintype J]
  [Nonempty J] [∀ i, Fintype (A i)] [Field K] {Q b : ℕ}

/-- A winning child is nonzero before grouping, so it may be used at any
subsequent placement in the splitting recursion. -/
theorem select_split (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    {scale : ℝ} (hscale : 0 ≤ scale) (T : (∀ i, A i) → Fin Q → K)
    (hT : (marked A (Fin Q) T).coeff ≠ 0) [Nonempty (Level Q (b + 1))]
    (σ : I → J) (c a d : J) :
    let parent := (marked A (Fin Q) T).group (placeMark σ c)
    let W := wire K (Level Q (b + 1)) a d
    let upper := split A (Fin Q) (Level Q (b + 1)) (plusCoeff T (create K) (contract K))
    let lower := split A (Fin Q) (Level Q (b + 1)) (minusCoeff T (contract K) (create K))
    (upper.coeff ≠ 0 ∧ rawLogPrice φ scale parent + rawLogPrice φ scale W ≤
      rawLogPrice φ scale (upper.group (placeSplit σ c a d)) + scale) ∨
    (lower.coeff ≠ 0 ∧ rawLogPrice φ scale parent + rawLogPrice φ scale W ≤
      rawLogPrice φ scale (lower.group (placeSplit σ c a d)) + scale) := by
  let H := Level Q (b + 1)
  let f := placeSplit σ c a d
  let V (v : (∀ i, A i) → Fin Q → H → H → K) := (split A (Fin Q) H v).group f
  let P := V (fun x i α β => T x i * if α = β then 1 else 0)
  let U := (marked A (Fin Q) T).group (placeMark σ c)
  let W := wire K H a d
  have hw : W.coeff ≠ 0 := by
    apply (Raw.group_ne_zero_iff ..).mpr
    intro h
    have hz := congrFun h (fun _ => Classical.arbitrary H)
    change (Raw.diagonal (Fin 2) K H).coeff (fun _ => Classical.arbitrary H) = 0 at hz
    simp [Raw.diagonal_coeff_at (0 : Fin 2)] at hz
  have hu : U.coeff ≠ 0 := (Raw.group_ne_zero_iff ..).mpr hT
  have hp : ofRaw P = ofRaw U * ofRaw W := grouped_split_eq_mul T H σ c a d
  have hpn : P.coeff ≠ 0 := by
    apply (ofRaw_eq_zero_iff P).not.mp
    rw [hp]
    exact mul_ne_zero ((ofRaw_eq_zero_iff U).not.mpr hu) ((ofRaw_eq_zero_iff W).not.mpr hw)
  have hpprice : rawLogPrice φ scale P = rawLogPrice φ scale U + rawLogPrice φ scale W := by
    rw [← rawLogPrice_mul φ scale U W hu hw]
    simp only [rawLogPrice, ofRaw_mul, hp]
  let s : (∀ j, P.Leg j) → K := (V (plusCoeff T (create K) (contract K))).coeff
  let t : (∀ j, P.Leg j) → K := (V (minusCoeff T (contract K) (create K))).coeff
  have he : P.coeff = s + t := funext fun _ => (plus_add_minus_eq T _ _ _ _).symm
  have hval : rawLogPrice φ scale ⟨P.Leg, P.finiteLeg, s + t⟩ = rawLogPrice φ scale P := by
    rw [← he]
  rcases rawLogPrice_add_select φ scale hscale s t (he ▸ hpn) with ⟨hs, hb⟩ | ⟨ht, hb⟩
  · rw [hval, hpprice] at hb
    exact Or.inl ⟨(Raw.group_ne_zero_iff ..).mp hs, hb⟩
  · rw [hval, hpprice] at hb
    exact Or.inr ⟨(Raw.group_ne_zero_iff ..).mp ht, hb⟩

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.OneIndexRelocation
section
/-! # Relocating one tensor index along a spectral interval

Powers of a marked tensor factor through the neighboring exterior levels. The
transport estimates bound the difference of endpoint prices and thereby select
the exterior degree for which the two branches have equal limiting cost.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Topology Classical
open Real Filter

namespace SiteTensor

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty J] [DecidableEq I] {K : Type*} [Field K]

/-- The one-index relocation inequality over any field, including degenerate
intervals, coincident sites and one-dimensional marked legs. -/
theorem rawLogPrice_relocate
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c)
    (T : Raw.{0} I K) (x : I → J) (i : I) (a z b : J) (u : ℝ) (hu : u ∈ Set.Icc 0 1)
    (hza : rawWireDistance φ c z a = u * rawWireDistance φ c a b)
    (hzb : rawWireDistance φ c z b = (1 - u) * rawWireDistance φ c a b) :
    rawLogPrice φ c (T.group (Function.update x i z)) ≤
      (1 - u) * rawLogPrice φ c (T.group (Function.update x i a)) +
      u * rawLogPrice φ c (T.group (Function.update x i b)) := by
  let w (p : J) := rawLogPrice φ c (T.group (Function.update x i p))
  let d := rawWireDistance φ c a b
  let q := Fintype.card (T.Leg i)
  change w z ≤ (1 - u) * w a + u * w b
  by_cases hT : T.coeff = 0
  · have hw (p : J) : w p = 0 := rawLogPrice_zero φ c _ (funext fun _ => congrFun hT _)
    simp [hw]
  have hm (p r : J) : w p ≤ w r + rawWireDistance φ c p r * logb 2 q := by
    have h := rawLogPrice_move_le φ c hc T hT (Function.update x i r) (Function.update x i p) i
      (fun j hj => by simp [Function.update_of_ne hj])
    simpa only [Function.update_self, rawWireDistance_symm φ c r p] using h
  have ha := hm z a
  have hb := hm z b
  rw [hza] at ha
  rw [hzb] at hb
  change w z ≤ w a + (u * d) * logb 2 q at ha
  change w z ≤ w b + ((1 - u) * d) * logb 2 q at hb
  have hdeg (hdl : d * logb 2 q = 0) : w z ≤ (1 - u) * w a + u * w b := by
    rw [mul_assoc, hdl, mul_zero, add_zero] at ha hb
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu.2),
      mul_le_mul_of_nonneg_left hb hu.1]
  by_cases hd : 0 < d
  · by_cases hq : 2 ≤ q
    · apply relocation_le_of_two_bounds (d := d) (q := q) (c := c) hd hq
      · have hab := hm a b
        have hba := hm b a
        rw [rawWireDistance_symm φ c b a] at hba
        exact abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
      · intro s hs
        obtain ⟨l, hl, hp, hm⟩ := relocation_level_limits hq hs
        refine ⟨_, _, hp, hm, ?_⟩
        filter_upwards [hl] with n hn
        obtain ⟨S, hS, hw⟩ := Relocation.exists_finPower_update φ c T hT i x n
        have h := Relocation.marked_finite_price_bound φ hn S hS (x ∘ Subtype.val) a z b u d c
          hc rfl hza hzb
        dsimp only [w]
        rw [← hw z, ← hw b, ← hw a]
        exact h
    · have he : q = 0 ∨ q = 1 := by omega
      rcases he with hz | ho <;> apply hdeg <;> simp [*]
  · exact hdeg (by have hz : d = 0 := le_antisymm (le_of_not_gt hd) (rawLogPrice_nonneg φ hc _); rw [hz, zero_mul])

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.NodeChild
section
/-! # Reindexing an exterior child as a new two-mark node -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation
namespace WireNode

variable {K : Type*} [Field K] {J : Type} [Fintype J] [Nonempty J] {Q : ℕ}

/-- Treat the exterior row and column of a split array as new background
coordinates, fixing their sites. The fresh mark replaces the old one. -/
def child {H : Type} [Fintype H] (N : WireNode K J Q)
    (S : (∀ i, N.A i) → Fin Q → H → H → K)
    (hS : (split N.A (Fin Q) H S).coeff ≠ 0) (a b : J) (loss : ℝ) :
    WireNode K J Q := by
  let W := split N.A (Fin Q) H S
  let m : N.I ⊕ Fin 3 := .inr 0
  let σ := placeSplit N.site a a b
  let A' := fun i : {i : N.I ⊕ Fin 3 // i ≠ m} => W.Leg i.1
  let S' := markCoeff W m
  refine { I := {i : N.I ⊕ Fin 3 // i ≠ m}, A := A', other := ⟨.inl N.other, by simp [m]⟩,
           site := σ ∘ Subtype.val, T := S', nonzero := ?_, offset := N.offset + loss }
  exact marked_ne_zero W m hS

theorem cost_child {H : Type} [Fintype H]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)
    (N : WireNode K J Q) (S : (∀ i, N.A i) → Fin Q → H → H → K)
    (hS : (split N.A (Fin Q) H S).coeff ≠ 0) (a b : J) (loss : ℝ) (p v : J) :
    cost φ c (N.child S hS a b loss) p v =
      rawLogPrice φ c ((split N.A (Fin Q) H S).group
        (placeSplit (Function.update N.site N.other v) p a b)) - (N.offset + loss) := by
  classical
  let W := split N.A (Fin Q) H S
  let m : N.I ⊕ Fin 3 := .inr 0
  let σ := placeSplit (Function.update N.site N.other v) p a b
  have hp : Function.update σ m p = σ := by
    apply Function.update_eq_self_iff.mpr
    rfl
  have h := rawLogPrice_update_eq_mark φ c W m σ p
  rw [hp] at h
  unfold cost
  apply congrArg (· - (N.offset + loss))
  refine Eq.trans ?_ h.symm
  apply congrArg (fun s => rawLogPrice φ c ((marked _ _ (markCoeff W m)).group (placeMark s p)))
  let o : {i : N.I ⊕ Fin 3 // i ≠ m} := ⟨.inl N.other, by simp [m]⟩
  let : DecidableEq {i : N.I ⊕ Fin 3 // i ≠ m} := fun _ _ => Classical.propDecidable _
  change Function.update (placeSplit N.site a a b ∘ Subtype.val) o v = σ ∘ Subtype.val
  funext i
  rcases i with ⟨i | k, hi⟩
  · by_cases he : i = N.other
    · subst i
      change Function.update (placeSplit N.site a a b ∘ Subtype.val) o v o = Function.update N.site N.other v N.other
      simp
    · have hne : (⟨Sum.inl i, hi⟩ : {i : N.I ⊕ Fin 3 // i ≠ m}) ≠ o :=
        fun h => he (Sum.inl.inj (congrArg Subtype.val h))
      rw [Function.update_of_ne hne]
      exact (Function.update_of_ne he _ _).symm
  · have hne : (⟨Sum.inr k, hi⟩ : {i : N.I ⊕ Fin 3 // i ≠ m}) ≠ o := by
      intro h
      have hv := congrArg Subtype.val h
      cases hv
    rw [Function.update_of_ne hne]
    fin_cases k
    · exact (hi rfl).elim
    all_goals rfl

end WireNode
end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.NodeSplit
section
/-! # A splitting step for actual spectral prices

A single selected exterior summand works for both placements of the second
mark. At each crossed endpoint its extra cost is bounded by the chosen
threshold. The middle wire's cost is included in the new node offset.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation.WireNode

open Exterior

variable {K : Type*} [Field K] {J : Type} [Fintype J] [Nonempty J]

private theorem sub_wire_offset {x y h o : ℝ} (hx : x ≤ y + h) :
    x - (o + h) ≤ y - o := by linarith

/-- The finite branching estimate with a dimension-independent loss, for
every actual spectral point and all placements of the two marked indices. -/
theorem hasSplit (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (hn : 1 ≤ n) (A B : Fin 2 → J) (z w : J) :
    EndpointTable.HasSplit (fun (N : WireNode K J (2^n)) i j => cost φ c N (A i) (B j))
      (fun N => cost φ c N z w) (n * rawWireDistance φ c (A 0) (A 1)) c := by
  intro N s hs
  let t := rawWireDistance φ c (A 0) (A 1)
  have ht : 0 ≤ t := rawLogPrice_nonneg φ hc _
  obtain ⟨b, hb, hplus, hminus⟩ := relocation_level_bounds_for_threshold hn ht hs
  let Q := 2^n
  let σ (v : J) := Function.update N.site N.other v
  let H := Level Q (b + 1)
  have ex (k : ℕ) (hk : k ≤ Q) : Nonempty (Level Q k) := by
    apply Fintype.card_pos_iff.mp
    rw [card_level]
    exact Nat.choose_pos hk
  let : Nonempty (Level Q b) := ex b (by dsimp [Q]; omega)
  let : Nonempty (Level Q (b + 1)) := ex (b+1) (by dsimp [Q]; omega)
  let : Nonempty (Level Q (b + 2)) := ex (b+2) hb
  let loss := t * Real.logb 2 (Fintype.card H)
  have wire_eq : rawLogPrice φ c (wire K H (A 0) (A 1)) = loss :=
    rawLogPrice_group_diagonal φ ![A 0,A 1] c
  let U := plusCoeff N.T (create K) (contract K) (H := H)
  let V := minusCoeff N.T (contract K) (create K) (H := H)
  have up (j : Fin 2) := plus_endpoint_prices φ hc N.T (create (b := b+1) K) (contract K)
    (σ (B j)) (A 0) (A 1)
  have down (j : Fin 2) := minus_endpoint_prices φ hc N.T (contract (b := b) K) (create K)
    (σ (B j)) (A 0) (A 1)
  have hp : t * Real.logb 2 (Fintype.card (Level Q (b+2))) - loss ≤ s := by
    simpa only [loss, H, card_level, ← mul_sub] using hplus
  have hm : t * Real.logb 2 (Fintype.card (Level Q b)) - loss ≤ -s := by
    simpa only [loss, H, card_level, ← mul_sub] using hminus
  have selected := select_split (b := b) φ hc N.T N.nonzero (σ w) z (A 0) (A 1)
  rcases selected with ⟨hne, hcost⟩ | ⟨hne, hcost⟩
  · refine ⟨N.child U hne (A 0) (A 1) loss, ?_, ?_, Or.inl ?_⟩
    · simp only [cost_child]
      change rawLogPrice φ c ((marked N.A (Fin Q) N.T).group (placeMark (σ w) z)) - N.offset ≤ _
      rw [wire_eq] at hcost
      linarith only [hcost]
    · intro i j
      simp only [cost_child]
      fin_cases i
      · have h := (up j).1
        change _ ≤ _ + loss at h
        exact sub_wire_offset h
      · have h := (up j).2.1
        change _ ≤ _ + loss at h
        exact sub_wire_offset h
    · intro j
      simp only [cost_child]
      have h := (up j).2.2
      unfold cost
      linarith only [h, hp, hc]
  · refine ⟨N.child V hne (A 0) (A 1) loss, ?_, ?_, Or.inr ?_⟩
    · simp only [cost_child]
      change rawLogPrice φ c ((marked N.A (Fin Q) N.T).group (placeMark (σ w) z)) - N.offset ≤ _
      rw [wire_eq] at hcost
      linarith only [hcost]
    · intro i j
      simp only [cost_child]
      fin_cases i
      · have h := (down j).1
        change _ ≤ _ + loss at h
        exact sub_wire_offset h
      · have h := (down j).2.1
        change _ ≤ _ + loss at h
        exact sub_wire_offset h
    · intro j
      simp only [cost_child]
      have h := (down j).2.2
      unfold cost
      linarith only [h, hm, hc]

end SiteTensor.Relocation.WireNode

end

end SpectralBooks
end LinearAlgebra
end OAI
end
