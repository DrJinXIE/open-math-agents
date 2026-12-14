-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib

-- SOURCE OAI.Geometry.HyperbolicGroups.InvolutionPairs
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D]

lemma involution_swap_sq (p : Perm D) (hp : p * p = 1) (a : D) :
    (swap a (p a) * p) * (swap a (p a) * p) = 1 := by
  have haa : p (p a) = a := congrArg (fun q : Perm D => q a) hp
  have hc : p * swap a (p a) = swap a (p a) * p := by
    rw [mul_swap_eq_swap_mul,haa,swap_comm (p a) a]
  calc
    _ = swap a (p a) * (p * swap a (p a)) * p := by group
    _ = swap a (p a) * (swap a (p a) * p) * p := by rw [hc]
    _ = 1 := by rw [← mul_assoc,swap_mul_self,one_mul,hp]

variable [Fintype D]

lemma involution_swap_support (p : Perm D) (hp : p * p = 1) (a : D) :
    (swap a (p a) * p).support = p.support \ {a,p a} := by
  have hh : ∀ x, p (p x) = x := fun x => congrArg (fun q : Perm D => q x) hp
  ext x
  by_cases ha : x = a
  · subst x; simp
  by_cases hb : x = p a
  · subst x; simp [hh]
  have hpa : p x ≠ a := fun he => hb (by rw [← hh x,he])
  have hpb : p x ≠ p a := p.injective.ne ha
  simp [mem_support,mul_apply,swap_apply_of_ne_of_ne hpa hpb,ha,hb]

lemma involution_swap_card (p : Perm D) (hp : p * p = 1) {a : D} (ha : p a ≠ a) :
    (swap a (p a) * p).support.card + 2 = p.support.card := by
  rw [involution_swap_support p hp]
  have hs : ({a,p a} : Finset D) ⊆ p.support := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · subst x; exact mem_support.mpr ha
    · have he := Finset.mem_singleton.mp hx
      subst x
      have hh : p (p a) = a := congrArg (fun q : Perm D => q a) hp
      exact mem_support.mpr (by rw [hh]; exact ha.symm)
  have hc := Finset.card_sdiff_add_card_eq_card hs
  simpa [ha,ha.symm] using hc

/-- Every finite involution is a product of its actual paired points, with
exactly half the support cardinal many transpositions. -/
theorem involution_pairs (p : Perm D) (hp : p * p = 1) :
    ∃ l : List (D × D),
      (l.map (fun ab => swap ab.1 ab.2)).prod = p ∧
      2 * l.length = p.support.card ∧
      ∀ ab ∈ l, ab.1 ≠ ab.2 ∧ p ab.1 = ab.2 := by
  generalize hn : p.support.card = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases he : p = 1
    · subst p
      exact ⟨[],by simp,by simpa using hn,by simp⟩
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr (fun hh => he (support_eq_empty_iff.mp hh))
    have hpa : p a ≠ a := mem_support.mp ha
    let q := swap a (p a) * p
    have hq : q * q = 1 := involution_swap_sq p hp a
    have hlt : q.support.card < n := by
      rw [← hn]
      exact card_support_swap_mul hpa
    obtain ⟨l,hl,hcard,hpairs⟩ := ih q.support.card hlt q hq rfl
    refine ⟨(a,p a)::l,?_,?_,?_⟩
    · simp only [List.map_cons,List.prod_cons]
      rw [hl]
      simp [q,← mul_assoc]
    · have hc := involution_swap_card p hp hpa
      simp only [List.length_cons]
      dsimp only [q] at hcard
      omega
    · intro ab hab
      rcases List.mem_cons.mp hab with rfl | hab
      · exact ⟨hpa.symm,rfl⟩
      obtain ⟨hnab,heab⟩ := hpairs ab hab
      have hmem : ab.1 ∈ q.support := mem_support.mpr (by rw [heab]; exact hnab.symm)
      have houtside : ab.1 ≠ a ∧ ab.1 ≠ p a := by
        change ab.1 ∈ (swap a (p a) * p).support at hmem
        rw [involution_swap_support p hp] at hmem
        simpa only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,not_or] using (Finset.mem_sdiff.mp hmem).2
      have hpp : p (p ab.1) = ab.1 := congrArg (fun q : Perm D => q ab.1) hp
      have hza : p ab.1 ≠ a := fun he => houtside.2 (by rw [← hpp,he])
      have hzb : p ab.1 ≠ p a := p.injective.ne houtside.1
      exact ⟨hnab,by simpa [q,mul_apply,swap_apply_of_ne_of_ne hza hzb] using heab⟩

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SetoidRestrict
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv
attribute [local instance] Classical.propDecidable
variable {D : Type*}

/-- Restricting an equivalence relation to an invariant part and its complement
partitions its actual quotient, not merely its representatives. -/
theorem card_quotient_split [Finite D] (s : Setoid D) (P : D → Prop)
    (hP : ∀ {x y}, s x y → (P x ↔ P y)) :
    Nat.card (Quotient s) =
      Nat.card (Quotient (s.comap (Subtype.val : Subtype P → D))) +
      Nat.card (Quotient (s.comap (Subtype.val : {x : D // ¬ P x} → D))) := by
  classical
  let qP : Quotient s → Prop := Quotient.lift P (fun _ _ h => propext (hP h))
  let e₁ := Equiv.subtypeQuotientEquivQuotientSubtype P (s₁ := s)
    (s₂ := s.comap Subtype.val) qP (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  let e₂ := Equiv.subtypeQuotientEquivQuotientSubtype (fun x => ¬ P x) (s₁ := s)
    (s₂ := s.comap Subtype.val) (fun q => ¬ qP q) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  have hc := Nat.card_congr (Equiv.Set.sumCompl {q : Quotient s | qP q})
  rw [Nat.card_sum] at hc
  rw [← Nat.card_congr e₁,← Nat.card_congr e₂]
  exact hc.symm

/-- For invariant subsets, taking the join of equivalence relations commutes
with restriction. The invariant hypothesis is essential. -/
theorem comap_sup_of_invariant (r s : Setoid D) (P : D → Prop)
    (hr : ∀ {x y}, r x y → (P x ↔ P y))
    (hs : ∀ {x y}, s x y → (P x ↔ P y)) :
    (r ⊔ s).comap (Subtype.val : Subtype P → D) =
      r.comap Subtype.val ⊔ s.comap Subtype.val := by
  classical
  let t : Setoid (Subtype P) := r.comap Subtype.val ⊔ s.comap Subtype.val
  let f : D → Option (Quotient t) := fun x => if h : P x then some (Quotient.mk t ⟨x,h⟩) else none
  have hf : ∀ (u : Setoid D), (∀ {x y}, u x y → (P x ↔ P y)) →
      u.comap (Subtype.val : Subtype P → D) ≤ t → u ≤ Setoid.ker f := by
    intro u hu ht x y hxy
    change f x = f y
    by_cases hx : P x
    · have hy := (hu hxy).mp hx
      simp only [f,dite_eq_left hx,dite_eq_left hy]
      exact congrArg some (Quotient.sound (ht hxy))
    · have hy : ¬ P y := fun hy => hx ((hu hxy).mpr hy)
      simp only [f,dite_eq_right hx,dite_eq_right hy]
  have hjoin : r ⊔ s ≤ Setoid.ker f := sup_le (hf r hr le_sup_left) (hf s hs le_sup_right)
  apply le_antisymm
  · intro x y hxy
    have he := hjoin hxy
    change f x.val = f y.val at he
    simp only [f,dite_eq_left x.property,dite_eq_left y.property,Option.some.injEq] at he
    exact Quotient.exact he
  · apply sup_le
    · intro x y hxy; exact (le_sup_left : r ≤ r ⊔ s) hxy
    · intro x y hxy; exact (le_sup_right : s ≤ r ⊔ s) hxy

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.QuotientSum
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv
attribute [local instance] Classical.propDecidable
variable {D A : Type*}

/-- Exact class decomposition under an invariant predicate. -/
def quotientSplitEquiv (s : Setoid D) (P : D → Prop)
    (hP : ∀ {x y}, s x y → (P x ↔ P y)) :
    Quotient (s.comap (Subtype.val : Subtype P → D)) ⊕
      Quotient (s.comap (Subtype.val : {x : D // ¬ P x} → D)) ≃ Quotient s := by
  classical
  let qP : Quotient s → Prop := Quotient.lift P (fun _ _ h => propext (hP h))
  let e₁ := Equiv.subtypeQuotientEquivQuotientSubtype P (s₁ := s)
    (s₂ := s.comap Subtype.val) qP (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  let e₂ := Equiv.subtypeQuotientEquivQuotientSubtype (fun x => ¬ P x) (s₁ := s)
    (s₂ := s.comap Subtype.val) (fun q => ¬ qP q) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  exact (e₁.symm.sumCongr e₂.symm).trans (Equiv.sumCompl qP)

@[simp] lemma quotientSplitEquiv_inl (s : Setoid D) (P : D → Prop)
    (hP : ∀ {x y}, s x y → (P x ↔ P y)) (x : Subtype P) :
    quotientSplitEquiv s P hP (Sum.inl (Quotient.mk _ x)) = Quotient.mk s x.val := rfl

@[simp] lemma quotientSplitEquiv_inr (s : Setoid D) (P : D → Prop)
    (hP : ∀ {x y}, s x y → (P x ↔ P y)) (x : {x : D // ¬ P x}) :
    quotientSplitEquiv s P hP (Sum.inr (Quotient.mk _ x)) = Quotient.mk s x.val := rfl

variable [Fintype D] [AddCommMonoid A]

/-- Sum of a weight ONCE per actual equivalence class. -/
def classSum (s : Setoid D) (w : D → A) (hw : s ≤ Setoid.ker w) : A := by
  classical
  exact ∑ q : Quotient s, Quotient.lift w (fun _ _ h => hw h) q

/-- Restriction partitions the exact sum of class weights. -/
theorem classSum_split (s : Setoid D) (w : D → A) (hw : s ≤ Setoid.ker w)
    (P : D → Prop) (hP : ∀ {x y}, s x y → (P x ↔ P y)) :
    classSum s w hw =
      classSum (s.comap (Subtype.val : Subtype P → D)) (w ∘ Subtype.val) (fun _ _ h => hw h) +
      classSum (s.comap (Subtype.val : {x : D // ¬ P x} → D)) (w ∘ Subtype.val) (fun _ _ h => hw h) := by
  classical
  let e := quotientSplitEquiv s P hP
  let v : Quotient s → A := Quotient.lift w (fun _ _ h => hw h)
  let v₁ : Quotient (s.comap (Subtype.val : Subtype P → D)) → A :=
    Quotient.lift (w ∘ Subtype.val) (fun _ _ h => hw h)
  let v₂ : Quotient (s.comap (Subtype.val : {x : D // ¬ P x} → D)) → A :=
    Quotient.lift (w ∘ Subtype.val) (fun _ _ h => hw h)
  have he : ∀ x, Sum.elim v₁ v₂ x = v (e x) := by
    intro x
    cases x with
    | inl x => induction x using Quotient.inductionOn; rfl
    | inr x => induction x using Quotient.inductionOn; rfl
  have hh := Fintype.sum_equiv e (Sum.elim v₁ v₂) v he
  rw [Fintype.sum_sum_type] at hh
  exact hh.symm

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordDisk
section
namespace OAI

section
section


/-! Algebraic van Kampen existence, with actual words and area-counted local
moves (not a finiteness or isoperimetric assumption). Free cancellation has
zero cost; each orientation of a listed relator disk has cost one. -/
noncomputable section
namespace HyperbolicObstruction.WordPictures

variable {A : Type*}
abbrev Word (A : Type*) := List (A × Bool)

inductive Move (R : Set (Word A)) : Word A → Word A → ℕ → Prop
  | free {u v} : FreeGroup.Red.Step u v → Move R u v 0
  | face (l r w) (h : w ∈ R) : Move R (l ++ w ++ r) (l ++ r) 1
  | reverseFace (l r w) (h : w ∈ R) :
      Move R (l ++ FreeGroup.invRev w ++ r) (l ++ r) 1

inductive Homotopy (R : Set (Word A)) : Word A → Word A → ℕ → Prop
  | refl (w) : Homotopy R w w 0
  | move {u v n} : Move R u v n → Homotopy R u v n
  | symm {u v n} : Homotopy R u v n → Homotopy R v u n
  | trans {u v w m n} : Homotopy R u v m → Homotopy R v w n → Homotopy R u w (m+n)

namespace Move
variable {R : Set (Word A)} {u v : Word A} {n : ℕ}
lemma contextual (h : Move R u v n) (l r : Word A) :
    Move R (l ++ u ++ r) (l ++ v ++ r) n := by
  cases h with
  | free h => exact free (h.append_left.append_right)
  | face l' r' w h => simpa only [List.append_assoc] using face (l++l') (r'++r) w h
  | reverseFace l' r' w h =>
      simpa only [List.append_assoc] using reverseFace (l++l') (r'++r) w h

lemma reverse (h : Move R u v n) : Move R (FreeGroup.invRev u) (FreeGroup.invRev v) n := by
  cases h with
  | free h => exact free h.invRev
  | face l r w h =>
    simpa only [FreeGroup.invRev_append,List.append_assoc] using
      reverseFace (FreeGroup.invRev r) (FreeGroup.invRev l) w h
  | reverseFace l r w h =>
    simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc] using
      face (FreeGroup.invRev r) (FreeGroup.invRev l) w h
end Move

namespace Homotopy
variable {R : Set (Word A)} {u v w : Word A} {n : ℕ}
lemma contextual (h : Homotopy R u v n) (l r : Word A) :
    Homotopy R (l ++ u ++ r) (l ++ v ++ r) n := by
  induction h with
  | refl => exact refl _
  | move h => exact move (h.contextual l r)
  | symm h ih => exact ih.symm
  | trans h h' ih ih' => exact ih.trans ih'
lemma reverse (h : Homotopy R u v n) :
    Homotopy R (FreeGroup.invRev u) (FreeGroup.invRev v) n := by
  induction h with
  | refl => exact refl _
  | move h => exact move h.reverse
  | symm h ih => exact ih.symm
  | trans h h' ih ih' => exact ih.trans ih'

lemma of_reduction (h : FreeGroup.Red u v) : Homotopy R u v 0 := by
  induction h with
  | refl => exact refl _
  | tail h h' ih => simpa using ih.trans (move (.free h'))

/-- Equality in the free group uses only free folds, not a face relator. -/
lemma free (h : FreeGroup.mk u = FreeGroup.mk v) : Homotopy R u v 0 := by
  obtain ⟨z,hz,hz'⟩ := FreeGroup.Red.exact.mp h
  simpa using (of_reduction hz).trans (of_reduction hz').symm

lemma append {m : ℕ} (h : Homotopy R u v n) (h' : Homotopy R w [] m) :
    Homotopy R (u++w) v (n+m) := by
  have h1 : Homotopy R (u++w) (v++w) n := by
    simpa using h.contextual [] w
  have h2 : Homotopy R (v++w) v m := by
    simpa using h'.contextual v []
  exact h1.trans h2

lemma append_null {v : Word A} {m : ℕ} (h : Homotopy R u [] n)
    (h' : Homotopy R v [] m) : Homotopy R (u++v) [] (n+m) := h.append h'

lemma conjugate (h : Homotopy R u [] n) (q : Word A) :
    Homotopy R (q++u++FreeGroup.invRev q) [] n := by
  have h1 : Homotopy R (q++u++FreeGroup.invRev q) (q++FreeGroup.invRev q) n := by
    simpa using h.contextual q (FreeGroup.invRev q)
  have h2 : Homotopy R (q++FreeGroup.invRev q) [] 0 := free (by
    rw [← FreeGroup.mul_mk,← FreeGroup.inv_mk,← FreeGroup.one_eq_mk,mul_inv_cancel])
  simpa using h1.trans h2
end Homotopy

/-- Freely represented words admitting a finite disk construction. -/
def nullSubgroup (R : Set (Word A)) : Subgroup (FreeGroup A) where
  carrier g := ∃ w, FreeGroup.mk w = g ∧ ∃ n, Homotopy R w [] n
  one_mem' := ⟨[],rfl,0,.refl _⟩
  mul_mem' := by
    rintro _ _ ⟨u,rfl,m,hu⟩ ⟨v,rfl,n,hv⟩
    exact ⟨u++v,rfl,m+n,hu.append_null hv⟩
  inv_mem' := by
    rintro _ ⟨u,rfl,n,hu⟩
    exact ⟨FreeGroup.invRev u,rfl,n,by simpa using hu.reverse⟩

instance (R : Set (Word A)) : (nullSubgroup R).Normal where
  conj_mem := by
    rintro _ ⟨u,rfl,n,hu⟩ g
    obtain ⟨q,rfl⟩ := Quot.exists_rep g
    exact ⟨q++u++FreeGroup.invRev q,rfl,n,hu.conjugate q⟩

lemma relators_in_null (R : Set (Word A)) : FreeGroup.mk '' R ⊆ nullSubgroup R := by
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,rfl,1,by simpa using (Homotopy.move (Move.face [] [] w hw))⟩

/-- Null words in the ordinary presented group have a finite area-counted
word disk. No boundedness, reducedness or planarity premise is required. -/
theorem existence {R : Set (Word A)} (w : Word A)
    (h : PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1) :
    ∃ n, Homotopy R w [] n := by
  have hg := PresentedGroup.mk_eq_one_iff.mp h
  have hh := (Subgroup.normalClosure_le_normal (relators_in_null R)) hg
  obtain ⟨v,he,n,hv⟩ := hh
  exact ⟨n,by simpa using (Homotopy.free he.symm).trans hv⟩

lemma move_sound {R : Set (Word A)} {u v : Word A} {n : ℕ} (h : Move R u v n) :
    PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk u) =
      PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk v) := by
  let f := PresentedGroup.mk (FreeGroup.mk '' R)
  cases h with
  | free h => exact congrArg f (Quot.sound h)
  | face l r w h =>
    have hw : f (FreeGroup.mk w) = 1 := PresentedGroup.one_of_mem ⟨w,h,rfl⟩
    change f _ = f _
    simp only [← FreeGroup.mul_mk,map_mul,hw,mul_one]
  | reverseFace l r w h =>
    have hw : f (FreeGroup.mk w) = 1 := PresentedGroup.one_of_mem ⟨w,h,rfl⟩
    change f _ = f _
    simp only [← FreeGroup.mul_mk,← FreeGroup.inv_mk,map_mul,map_inv,hw,inv_one,mul_one]

lemma sound {R : Set (Word A)} {u v : Word A} {n : ℕ} (h : Homotopy R u v n) :
    PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk u) =
      PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk v) := by
  induction h with
  | refl => rfl
  | move h => exact move_sound h
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordSubstitution
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.WordPictures
variable {A B : Type*}
variable (c : A × Bool → Word B) (hc : ∀ e, c (e.1,!e.2) = FreeGroup.invRev (c e))

include hc

lemma substitute_reverse (z : Word A) :
    (FreeGroup.invRev z).flatMap c = FreeGroup.invRev (z.flatMap c) := by
  induction z with
  | nil => rfl
  | cons e z ih =>
    rw [FreeGroup.invRev_cons,List.flatMap_append,ih,List.flatMap_cons,FreeGroup.invRev_append]
    congr 1
    change c (e.1,!e.2) ++ [] = FreeGroup.invRev (c e)
    simpa only [List.append_nil] using hc e

lemma substitute_free_step {z t : Word A} (h : FreeGroup.Red.Step z t) :
    FreeGroup.mk (z.flatMap c) = FreeGroup.mk (t.flatMap c) := by
  cases h with
  | @not l r x b =>
    simp only [List.flatMap_append,List.flatMap_cons]
    rw [hc (x,b)]
    simp only [← FreeGroup.mul_mk,← FreeGroup.inv_mk]
    group

namespace Move
variable {R : Set (Word A)} {S : Set (Word B)} {C k : ℕ}
variable (hR : ∀ z ∈ R, ∃ a ≤ C, Homotopy S (z.flatMap c) [] a)
include hR

lemma substitute {z t : Word A} (h : Move R z t k) :
    ∃ a ≤ C * k, Homotopy S (z.flatMap c) (t.flatMap c) a := by
  cases h with
  | free h => exact ⟨0,by simp,Homotopy.free (substitute_free_step c hc h)⟩
  | face l r z hz =>
    obtain ⟨a,ha,hh⟩ := hR z hz
    refine ⟨a,by simpa using ha,?_⟩
    simpa only [List.flatMap_append,List.append_nil] using hh.contextual (l.flatMap c) (r.flatMap c)
  | reverseFace l r z hz =>
    obtain ⟨a,ha,hh⟩ := hR z hz
    refine ⟨a,by simpa using ha,?_⟩
    simpa only [List.flatMap_append,substitute_reverse c hc,FreeGroup.invRev_empty,List.append_nil] using
      hh.reverse.contextual (l.flatMap c) (r.flatMap c)
end Move

namespace Homotopy
variable {R : Set (Word A)} {S : Set (Word B)} {C k : ℕ}
variable (hR : ∀ z ∈ R, ∃ a ≤ C, Homotopy S (z.flatMap c) [] a)
include hR

/-- Quantitative substitution of proved literal relator disks. All contexts,
free folds, reverse relators and intermediate words are retained. -/
theorem substitute {z t : Word A} (h : Homotopy R z t k) :
    ∃ a ≤ C * k, Homotopy S (z.flatMap c) (t.flatMap c) a := by
  induction h with
  | refl => exact ⟨0,by simp,Homotopy.refl _⟩
  | move h => exact h.substitute c hc hR
  | symm h ih => obtain ⟨a,ha,hh⟩ := ih; exact ⟨a,ha,hh.symm⟩
  | trans h h' ih ih' =>
    obtain ⟨a,ha,hh⟩ := ih
    obtain ⟨b,hb,hh'⟩ := ih'
    exact ⟨a+b,by rw [Nat.mul_add]; exact Nat.add_le_add ha hb,hh.trans hh'⟩
end Homotopy
end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.CycleDecomposition
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeWalks
open SimpleGraph
variable {V A : Type*} {G : SimpleGraph V} [AddCommGroup A]

def chain (c : G.Dart → A) {u v : V} (p : G.Walk u v) : A := (p.darts.map c).sum
@[simp] lemma chain_nil (c : G.Dart → A) (u : V) : chain c (.nil : G.Walk u u) = 0 := rfl
@[simp] lemma chain_cons (c : G.Dart → A) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    chain c (.cons h p) = c ⟨(u,v),h⟩ + chain c p := rfl
@[simp] lemma chain_append (c : G.Dart → A) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    chain c (p.append q) = chain c p + chain c q := by simp [chain]

/-- A simple loop with its actual base vertex and edge traversals. -/
abbrev Circuit (G : SimpleGraph V) := Σ a : V, {p : G.Walk a a // p.IsCycle}
def perimeter (cs : List (Circuit G)) : ℕ := (cs.map (fun c => c.2.val.length)).sum
def total (c : G.Dart → A) (cs : List (Circuit G)) : A := (cs.map (fun q => chain c q.2.val)).sum
@[simp] lemma perimeter_nil : perimeter ([] : List (Circuit G)) = 0 := rfl
@[simp] lemma perimeter_cons (q : Circuit G) (cs : List (Circuit G)) :
    perimeter (q::cs) = q.2.val.length + perimeter cs := rfl
@[simp] lemma total_nil (c : G.Dart → A) : total c [] = 0 := rfl
@[simp] lemma total_cons (c : G.Dart → A) (q : Circuit G) (cs : List (Circuit G)) :
    total c (q::cs) = chain c q.2.val + total c cs := rfl

lemma short_loop_chain (c : G.Dart → A) (hc : ∀ d, c d.symm = -c d)
    {u v : V} (h : G.Adj u v) (p : G.Walk v u) (hp : p.length + 1 < 3) :
    chain c (.cons h p) = 0 := by
  cases p with
  | nil => exact (h.ne rfl).elim
  | @cons v w u h' p =>
    have hp0 : p.length = 0 := by simp only [Walk.length_cons] at hp; omega
    have hn := Walk.length_eq_zero_iff.mp hp0
    cases hn
    have hh := hc ⟨(u,v),h⟩
    simpa only [chain_cons,chain_nil,add_zero,hh,add_neg_cancel] using
      (show c ⟨(u,v),h⟩ + c ⟨(v,u),h'⟩ = 0 by
        rw [show c ⟨(v,u),h'⟩ = -c ⟨(u,v),h⟩ from hh,add_neg_cancel])

/-- Loop erasure WITH the removed simple circuits retained, preserving the
exact signed edge chain. This is stronger than existence of an elementary
cycle and does not discard a nonzero cellular chain. -/
theorem decompose_walk (c : G.Dart → A) (hc : ∀ d, c d.symm = -c d)
    {u v : V} (p : G.Walk u v) :
    ∃ (q : G.Walk u v) (cs : List (Circuit G)), q.IsPath ∧
      chain c p = chain c q + total c cs ∧ q.length + perimeter cs ≤ p.length := by
  classical
  induction p with
  | nil => exact ⟨.nil,[],Walk.IsPath.nil,by simp,by simp⟩
  | @cons u v w h p ih =>
    obtain ⟨q,cs,hq,he,hl⟩ := ih
    by_cases hu : u ∈ q.support
    · let a := q.takeUntil u hu
      let b := q.dropUntil u hu
      have hab : a.append b = q := q.take_spec hu
      have ha : a.IsPath := hq.takeUntil hu
      have hb : b.IsPath := hq.dropUntil hu
      have hlab : a.length + b.length = q.length := by rw [← Walk.length_append,hab]
      have heab : chain c a + chain c b = chain c q := by rw [← chain_append,hab]
      by_cases hlen : 3 ≤ a.length + 1
      · have hcy : (Walk.cons h a).IsCycle := by
          apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
          exact ⟨by simpa using ha,hlen⟩
        refine ⟨b,⟨u,⟨Walk.cons h a,hcy⟩⟩::cs,hb,?_,?_⟩
        · simp only [chain_cons,total_cons]
          rw [he,← heab]
          abel
        · simp only [perimeter_cons,Walk.length_cons]
          omega
      · have hz := short_loop_chain c hc h a (by omega)
        refine ⟨b,cs,hb,?_,?_⟩
        · rw [chain_cons,he,← heab]
          have hz' : c ⟨(u,v),h⟩ + chain c a = 0 := hz
          calc
            _ = (c ⟨(u,v),h⟩ + chain c a) + (chain c b + total c cs) := by abel
            _ = _ := by rw [hz',zero_add]
        · simp only [Walk.length_cons]
          omega
    · refine ⟨.cons h q,cs,hq.cons hu,?_,?_⟩
      · simp only [chain_cons,he,add_assoc]
      · simp only [Walk.length_cons]
        omega

/-- Every closed macro walk splits into simple cycles and cancelling
backtracks, with exact signed cone chain and nonincreasing total perimeter. -/
theorem decompose_closed (c : G.Dart → A) (hc : ∀ d, c d.symm = -c d)
    {u : V} (p : G.Walk u u) :
    ∃ cs : List (Circuit G), chain c p = total c cs ∧ perimeter cs ≤ p.length := by
  obtain ⟨q,cs,hq,he,hl⟩ := decompose_walk c hc p
  have hn := Walk.isPath_iff_nil.mp hq
  cases hn
  exact ⟨cs,by simpa using he,by simpa using hl⟩

end HyperbolicObstruction.ConeWalks
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.GraphGroupWalk
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.GraphGroupWalk
open SimpleGraph
variable {V H : Type*} {G : SimpleGraph V} [Group H]

def eval (c : G.Dart → H) {u v : V} (p : G.Walk u v) : H := (p.darts.map c).prod
@[simp] lemma eval_nil (c : G.Dart → H) (u : V) : eval c (.nil : G.Walk u u) = 1 := rfl
@[simp] lemma eval_cons (c : G.Dart → H) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    eval c (.cons h p) = c ⟨(u,v),h⟩ * eval c p := rfl
@[simp] lemma eval_append (c : G.Dart → H) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    eval c (p.append q) = eval c p * eval c q := by simp [eval]

lemma short_loop_eval (c : G.Dart → H) (hc : ∀ d, c d.symm = (c d)⁻¹)
    {u v : V} (h : G.Adj u v) (p : G.Walk v u) (hp : p.length + 1 < 3) :
    eval c (.cons h p) = 1 := by
  cases p with
  | nil => exact (h.ne rfl).elim
  | @cons v w u h' p =>
    have hp0 : p.length = 0 := by simp only [Walk.length_cons] at hp; omega
    have hn := Walk.length_eq_zero_iff.mp hp0
    cases hn
    have hh := hc ⟨(u,v),h⟩
    simp only [eval_cons,eval_nil,mul_one]
    rw [show c ⟨(v,u),h'⟩ = (c ⟨(u,v),h⟩)⁻¹ from hh,mul_inv_cancel]

/-- Noncommutative loop erasure. Killing all elementary cycles suffices;
commutativity, a commutator relation, or graph connectedness is not assumed. -/
theorem reduce_to_path (c : G.Dart → H) (hc : ∀ d, c d.symm = (c d)⁻¹)
    (hcycle : ∀ (u : V) (p : G.Walk u u), p.IsCycle → eval c p = 1)
    {u v : V} (p : G.Walk u v) :
    ∃ q : G.Walk u v, q.IsPath ∧ eval c p = eval c q := by
  classical
  induction p with
  | nil => exact ⟨.nil,Walk.IsPath.nil,rfl⟩
  | @cons u v w h p ih =>
    obtain ⟨q,hq,he⟩ := ih
    by_cases hu : u ∈ q.support
    · let a := q.takeUntil u hu
      let b := q.dropUntil u hu
      have hab : a.append b = q := q.take_spec hu
      have ha : a.IsPath := hq.takeUntil hu
      have hb : b.IsPath := hq.dropUntil hu
      have heab : eval c a * eval c b = eval c q := by rw [← eval_append,hab]
      have hz : eval c (Walk.cons h a) = 1 := by
        by_cases hlen : 3 ≤ a.length + 1
        · apply hcycle
          apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
          exact ⟨by simpa using ha,hlen⟩
        · exact short_loop_eval c hc h a (by omega)
      refine ⟨b,hb,?_⟩
      rw [eval_cons,he,← heab,← mul_assoc]
      change eval c (Walk.cons h a) * eval c b = eval c b
      rw [hz,one_mul]
    · exact ⟨.cons h q,hq.cons hu,by simp only [eval_cons,he]⟩

theorem closed_eval_one (c : G.Dart → H) (hc : ∀ d, c d.symm = (c d)⁻¹)
    (hcycle : ∀ (u : V) (p : G.Walk u u), p.IsCycle → eval c p = 1)
    {u : V} (p : G.Walk u u) : eval c p = 1 := by
  obtain ⟨q,hq,he⟩ := reduce_to_path c hc hcycle p
  have hn := Walk.isPath_iff_nil.mp hq
  cases hn
  exact he

lemma eval_reverse (c : G.Dart → H) (hc : ∀ d, c d.symm = (c d)⁻¹)
    {u v : V} (p : G.Walk u v) : eval c p.reverse = (eval c p)⁻¹ := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    rw [Walk.reverse_cons,eval_append,ih]
    simp only [eval_cons,eval_nil,mul_one,mul_inv_rev]
    rw [show c ⟨(v,u),h.symm⟩ = (c ⟨(u,v),h⟩)⁻¹ from hc ⟨(u,v),h⟩]

/-- Route potentials under elementary-cycle relations. Only the chosen
routes, not a spanning-tree axiom, are needed. -/
theorem route_edge (c : G.Dart → H) (hc : ∀ d, c d.symm = (c d)⁻¹)
    (hcycle : ∀ (u : V) (p : G.Walk u u), p.IsCycle → eval c p = 1)
    {r u v : V} (p : G.Walk r u) (q : G.Walk r v) (h : G.Adj u v) :
    eval c p * c ⟨(u,v),h⟩ = eval c q := by
  have hz := closed_eval_one c hc hcycle (p.append ((Walk.cons h Walk.nil).append q.reverse))
  simp only [eval_append,eval_cons,eval_nil,mul_one,eval_reverse c hc] at hz
  exact mul_inv_eq_one.mp (by simpa only [mul_assoc] using hz)

end HyperbolicObstruction.GraphGroupWalk
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.GraphWordFilling
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.GraphWordFilling
open SimpleGraph WordPictures
variable {V A : Type*} {G : SimpleGraph V}

def word (r : G.Dart → A × Bool) {u v : V} (p : G.Walk u v) : Word A := p.darts.map r
@[simp] lemma word_nil (r : G.Dart → A × Bool) (v : V) : word r (.nil : G.Walk v v) = [] := rfl
@[simp] lemma word_cons (r : G.Dart → A × Bool) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    word r (.cons h p) = r ⟨(u,v),h⟩ :: word r p := rfl
@[simp] lemma word_append (r : G.Dart → A × Bool) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) : word r (p.append q) = word r p ++ word r q := by
  simp [word]
@[simp] lemma word_length (r : G.Dart → A × Bool) {u v : V} (p : G.Walk u v) :
    (word r p).length = p.length := by simp [word]

lemma short_filling (r : G.Dart → A × Bool)
    (hr : ∀ e, r e.symm = ((r e).1,!(r e).2)) (R : Set (Word A))
    {u v : V} (h : G.Adj u v) (p : G.Walk v u) (hp : p.length + 1 < 3) :
    Homotopy R (word r (.cons h p)) [] 0 := by
  apply Homotopy.free
  have hv : ∀ e : G.Dart, FreeGroup.mk [r e.symm] = (FreeGroup.mk [r e])⁻¹ := by
    intro e
    rw [hr]
    rfl
  have hh := GraphGroupWalk.short_loop_eval (fun e => FreeGroup.mk [r e]) hv h p hp
  have he {a b : V} (q : G.Walk a b) :
      FreeGroup.mk (word r q) = GraphGroupWalk.eval (fun e => FreeGroup.mk [r e]) q := by
    induction q with
    | nil => rfl
    | cons h q ih =>
      change FreeGroup.mk ([r ⟨_,h⟩] ++ word r q) = _
      rw [← FreeGroup.mul_mk,ih]
      rfl
  exact (he _).trans hh

/-- Quantitative noncommutative loop erasure. Each deleted elementary cycle
costs one, and each backtrack costs zero. The residual path pays for its own
length; no relator injection or distinct-letter assumption is needed. -/
theorem path_filling (r : G.Dart → A × Bool)
    (hr : ∀ e, r e.symm = ((r e).1,!(r e).2)) (R : Set (Word A))
    (hR : ∀ (u : V) (p : G.Walk u u), p.IsCycle → word r p ∈ R)
    {u v : V} (p : G.Walk u v) :
    ∃ (q : G.Walk u v) (a : ℕ), q.IsPath ∧
      Homotopy R (word r p) (word r q) a ∧ a + q.length ≤ p.length := by
  classical
  induction p with
  | nil => exact ⟨.nil,0,Walk.IsPath.nil,WordPictures.Homotopy.refl _,by simp⟩
  | @cons u v w h p ih =>
    obtain ⟨q,a,hq,he,ha⟩ := ih
    have he' : Homotopy R (word r (.cons h p)) (word r (.cons h q)) a := by
      simpa only [List.nil_append,List.append_nil,List.singleton_append,word_cons] using
        he.contextual [r ⟨(u,v),h⟩] []
    by_cases hu : u ∈ q.support
    · let s := q.takeUntil u hu
      let t := q.dropUntil u hu
      have hst : s.append t = q := q.take_spec hu
      have hs : s.IsPath := hq.takeUntil hu
      have ht : t.IsPath := hq.dropUntil hu
      have hlen : s.length + t.length = q.length := by rw [← Walk.length_append,hst]
      obtain ⟨k,hk,hklen⟩ : ∃ k, Homotopy R (word r (.cons h s)) [] k ∧ k ≤ s.length + 1 := by
        by_cases hl : 3 ≤ s.length + 1
        · have hc : (Walk.cons h s).IsCycle :=
            Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using hs,hl⟩
          refine ⟨1,?_,by omega⟩
          simpa only [List.nil_append,List.append_nil] using
            (Homotopy.move (Move.face [] [] _ (hR _ _ hc)))
        · exact ⟨0,short_filling r hr R h s (by omega),by omega⟩
      have hkt : Homotopy R (word r (.cons h q)) (word r t) k := by
        have hh := hk.contextual [] (word r t)
        simpa only [List.nil_append,← word_append,Walk.cons_append,hst] using hh
      refine ⟨t,a+k,ht,he'.trans hkt,?_⟩
      simp only [Walk.length_cons]
      omega
    · refine ⟨.cons h q,a,hq.cons hu,he',?_⟩
      simp only [Walk.length_cons]
      omega

/-- A closed graph walk of length L
has a disk derivation over its simple cycles using at most L relator disks. -/
theorem closed_filling (r : G.Dart → A × Bool)
    (hr : ∀ e, r e.symm = ((r e).1,!(r e).2)) (R : Set (Word A))
    (hR : ∀ (u : V) (p : G.Walk u u), p.IsCycle → word r p ∈ R)
    {u : V} (p : G.Walk u u) :
    ∃ a ≤ p.length, Homotopy R (word r p) [] a := by
  obtain ⟨q,a,hq,hh,ha⟩ := path_filling r hr R hR p
  have hn := Walk.isPath_iff_nil.mp hq
  cases hn
  exact ⟨a,by simpa using ha,hh⟩

end HyperbolicObstruction.GraphWordFilling
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.GraphSubstitution
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.GraphWordFilling
open SimpleGraph
variable {V W A : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

lemma word_reverse (r : G.Dart → A × Bool)
    (hr : ∀ e, r e.symm = ((r e).1,!(r e).2)) {u v : V} (p : G.Walk u v) :
    word r p.reverse = FreeGroup.invRev (word r p) := by
  simp only [word,Walk.darts_reverse,List.map_reverse,List.map_map,FreeGroup.invRev]
  congr 1
  apply List.map_congr_left
  intro e he
  exact hr e

/-- Replace each oriented edge by a prescribed genuine edge-path. Endpoints
are enforced in the type, thereby preserving closedness exactly. -/
def expand (f : V → W) (r : ∀ {u v}, G.Adj u v → H.Walk (f u) (f v)) :
    {u v : V} → G.Walk u v → H.Walk (f u) (f v)
  | _,_,.nil => .nil
  | _,_,.cons h p => (r h).append (expand f r p)

lemma expand_length (f : V → W) (r : ∀ {u v}, G.Adj u v → H.Walk (f u) (f v))
    (L : ℕ) (hr : ∀ {u v} (h : G.Adj u v), (r h).length ≤ L)
    {u v : V} (p : G.Walk u v) : (expand f r p).length ≤ L * p.length := by
  induction p with
  | nil => simp [expand]
  | cons h p ih =>
    simp only [expand,Walk.length_append,Walk.length_cons,Nat.mul_add,Nat.mul_one]
    exact (Nat.add_le_add (hr h) ih).trans_eq (Nat.add_comm _ _)

lemma expand_word (f : V → W) (r : ∀ {u v}, G.Adj u v → H.Walk (f u) (f v))
    (l : H.Dart → A × Bool) {u v : V} (p : G.Walk u v) :
    word l (expand f r p) = p.darts.flatMap (fun e => word l (r e.adj)) := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [expand,word_append,ih,Walk.darts_cons,List.flatMap_cons]

end HyperbolicObstruction.GraphWordFilling
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.GraphSeparatorTransfer
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V W : Type*} [DecidableEq W]

lemma preconnected_image (G : SimpleGraph V) (H : SimpleGraph W) (f : G →g H)
    (U : Finset V) (hc : (G.induce (U : Set V)).Preconnected) :
    (H.induce (U.image f : Set W)).Preconnected := by
  let g : G.induce (U : Set V) →g H.induce (U.image f : Set W) := {
    toFun := fun v => ⟨f v,Finset.mem_image.mpr ⟨v,v.property,rfl⟩⟩
    map_rel' := fun h => f.map_adj h }
  apply hc.map g
  intro w
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp w.property
  exact ⟨⟨v,hv⟩,Subtype.ext he⟩

/-- Stability of the actual component-separator conclusion under an
injective graph homomorphism; separator vertices outside the given carrier
are not charged. -/
theorem component_separator_pullback (G : SimpleGraph V) (H : SimpleGraph W)
    (f : G →g H) (hinj : Function.Injective f) (c : ℕ)
    (hH : ∀ U : Finset W, ∃ S : Finset W, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
      ∀ A : Finset W, A ⊆ U → Disjoint A S →
        (H.induce (A : Set W)).Preconnected → 2*A.card ≤ U.card)
    (U : Finset V) :
    ∃ S : Finset V, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
      ∀ A : Finset V, A ⊆ U → Disjoint A S →
        (G.induce (A : Set V)).Preconnected → 2*A.card ≤ U.card := by
  classical
  obtain ⟨S,hSU,hSc,hsep⟩ := hH (U.image f)
  let S' := U.filter (fun v => f v ∈ S)
  have he : S'.image f = S := by
    apply Finset.Subset.antisymm
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp hv).2
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hSU hw)
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,hw⟩,rfl⟩
  have hcS : S'.card = S.card := (Finset.card_image_of_injective S' hinj).symm.trans (congrArg Finset.card he)
  have hcU := Finset.card_image_of_injective U hinj
  refine ⟨S',Finset.filter_subset _ _,?_,?_⟩
  · rw [hcS]
    simpa only [hcU] using hSc
  · intro A hAU hAS hconn
    have hh := hsep (A.image f) (Finset.image_mono f hAU) (by
      apply Finset.disjoint_left.mpr
      intro w hw hwS
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      exact Finset.disjoint_left.mp hAS hv (Finset.mem_filter.mpr ⟨hAU hv,hwS⟩))
      (preconnected_image G H f A hconn)
    simpa only [Finset.card_image_of_injective _ hinj] using hh

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.CyclicLink
section
namespace OAI

section
section


/-! Finite cyclic-link counting used at the literal fan apices.  No planarity,
normal-form, or diagram conclusions are postulated here. -/
noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FanLink

inductive State
  | absent | triangle | other | dominant
  deriving DecidableEq

namespace State

def active : State → Bool
  | absent => false
  | _ => true

def d : State → ℕ
  | dominant => 1
  | _ => 0

def n : State → ℕ
  | other => 1
  | _ => 0

def f : State → ℕ
  | triangle => 1
  | _ => 0

def turn : State → ℕ
  | other | dominant => 1
  | _ => 0

def bit (b : Bool) : ℕ := if b then 1 else 0

def boundary (a b : State) : ℕ := if a.active = b.active then 0 else 1

lemma endpoint_bound (a b : State) (L : Bool)
    (h : ¬ (a = dominant ∧ b = dominant)) :
    d a + d b ≤ n a + n b + f a * bit L + f b * bit L +
      turn a * bit (!L) + turn b * bit (!L) + boundary a b := by
  cases a <;> cases b <;> cases L <;>
    simp_all [d,n,f,turn,bit,boundary,active]

lemma fan_partition (s : State) (L R : Bool)
    (h : s = triangle → L ≠ R) :
    f s * bit L + f s * bit R = f s := by
  cases s <;> cases L <;> cases R <;> simp_all [f,bit]

end State
open State

variable {V : Type*} [Fintype V]

def D (s : V → State) : ℕ := ∑ i, (s i).d
def N (s : V → State) : ℕ := ∑ i, (s i).n
def Q (s : V → State) : ℕ := ∑ i, (s i).f
def P (next : Equiv.Perm V) (s : V → State) (line : V → Bool) : ℕ :=
  ∑ i, (s i).turn * (bit (!(line i)) + bit (!(line (next i))))
def B (next : Equiv.Perm V) (s : V → State) : ℕ :=
  ∑ i, State.boundary (s i) (s (next i))

/-- Direct endpoint charging proves the dominant-turn bound. A selected
triangle has one line endpoint. A nonline endpoint of a top turn incurs its
exceptional loose-side payment. No two dominant turns share a radial side.
This works even before the five-step bound and allows any selection of steps. -/
theorem dominant_endpoint_bound (next : Equiv.Perm V) (s : V → State) (line : V → Bool)
    (hcancel : ∀ i, ¬ (s i = dominant ∧ s (next i) = dominant))
    (hbip : ∀ i, s i = triangle → line i ≠ line (next i)) :
    2 * D s ≤ 2 * N s + Q s + P next s line + B next s := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => endpoint_bound (s i) (s (next i)) (line (next i)) (hcancel i))
  have hfan : (∑ i, (s i).f * bit (line i)) +
      (∑ i, (s i).f * bit (line (next i))) = Q s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => fan_partition _ _ _ (hbip i))
  have hpay : (∑ i, (s i).turn * bit (!(line i))) +
      (∑ i, (s i).turn * bit (!(line (next i)))) = P next s line := by
    simp only [P,Nat.mul_add,Finset.sum_add_distrib]
  simp only [Finset.sum_add_distrib] at h
  rw [Equiv.sum_comp next (fun i => (s i).d),
    Equiv.sum_comp next (fun i => (s i).n),
    Equiv.sum_comp next (fun i => (s i).f * bit (line i)),
    Equiv.sum_comp next (fun i => (s i).turn * bit (!(line i)))] at h
  dsimp [D,N,B] at *
  omega

/-- One connected cyclic order, including the one-element cycle. -/
def IsCyclic (next : Equiv.Perm V) : Prop :=
  ∀ i j, ∃ k : ℕ, (next ^ k) i = j

def enter (a b : Bool) : ℕ := if a = false ∧ b = true then 1 else 0
def leave (a b : Bool) : ℕ := if a = true ∧ b = false then 1 else 0

lemma transition_balance (a b : Bool) : bit a + enter a b = bit b + leave a b := by
  cases a <;> cases b <;> decide

lemma transition_split (a b : State) :
    boundary a b = enter a.active b.active + leave a.active b.active := by
  cases a <;> cases b <;> decide

lemma total_balance (next : Equiv.Perm V) (sel : V → Bool) :
    (∑ i, enter (sel i) (sel (next i))) = ∑ i, leave (sel i) (sel (next i)) := by
  have h := congrArg (fun f : V → ℕ => ∑ i, f i)
    (funext (fun i => transition_balance (sel i) (sel (next i))))
  simp only [Finset.sum_add_distrib] at h
  rw [Equiv.sum_comp next (fun i => bit (sel i))] at h
  omega

lemma boundary_eq_twice (next : Equiv.Perm V) (s : V → State) :
    B next s = 2 * ∑ i, leave (s i).active (s (next i)).active := by
  simp only [B,transition_split,Finset.sum_add_distrib,total_balance,two_mul]

lemma boundary_le_four (next : Equiv.Perm V) (s : V → State)
    (hcard : Fintype.card V ≤ 5) : B next s ≤ 4 := by
  have ha : (∑ i, leave (s i).active (s (next i)).active) ≤ ∑ i, bit (s i).active := by
    apply Finset.sum_le_sum
    intro i _
    cases h : (s i).active <;> cases h' : (s (next i)).active <;> decide
  have hb : (∑ i, enter (s i).active (s (next i)).active) ≤ ∑ i, bit (!(s i).active) := by
    apply Finset.sum_le_sum
    intro i _
    cases h : (s i).active <;> cases h' : (s (next i)).active <;> decide
  have hab : (∑ i, bit (s i).active) + (∑ i, bit (!(s i).active)) = Fintype.card V := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : V, 1 := Finset.sum_congr rfl (fun i _ => by cases (s i).active <;> decide)
      _ = _ := by simp
  rw [total_balance] at hb
  rw [boundary_eq_twice]
  omega

lemma selected_of_no_leave (next : Equiv.Perm V) (sel : V → Bool)
    (hz : (∑ i, leave (sel i) (sel (next i))) = 0) {i : V} (hi : sel i = true) :
    sel (next i) = true := by
  have hz' : leave (sel i) (sel (next i)) = 0 :=
    (Finset.sum_eq_zero_iff.mp hz) i (Finset.mem_univ _)
  cases h : sel (next i)
  · simp [leave,hi,h] at hz'
  · rfl

lemma partial_boundary (next : Equiv.Perm V) (hc : IsCyclic next) (s : V → State)
    (ha : ∃ i, (s i).active = true) (hb : ∃ j, (s j).active = false) :
    2 ≤ B next s := by
  rw [boundary_eq_twice]
  suffices 0 < ∑ i, leave (s i).active (s (next i)).active by omega
  by_contra! hz
  have hz' : (∑ i, leave (s i).active (s (next i)).active) = 0 := Nat.eq_zero_of_le_zero hz
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk⟩ := hc i j
  have hi' : ∀ k : ℕ, (s ((next^k) i)).active = true := by
    intro k
    induction k with
    | zero => simpa using hi
    | succ k ih =>
      simpa [pow_succ',Equiv.Perm.mul_apply] using selected_of_no_leave next (fun i => (s i).active) hz' ih
  have := hi' k
  rw [hk,hj] at this
  cases this

/-- Source's four-unit error for a represented partial link of at most five
steps, derived from endpoint charging and actual cyclic transitions. -/
theorem dominant_partial_bound (next : Equiv.Perm V) (s : V → State) (line : V → Bool)
    (hcancel : ∀ i, ¬ (s i = dominant ∧ s (next i) = dominant))
    (hbip : ∀ i, s i = triangle → line i ≠ line (next i))
    (hcard : Fintype.card V ≤ 5) :
    2 * D s ≤ 2 * N s + Q s + P next s line + 4 := by
  exact (dominant_endpoint_bound next s line hcancel hbip).trans
    (Nat.add_le_add_left (boundary_le_four next s hcard) _)

lemma boundary_full (next : Equiv.Perm V) (s : V → State)
    (h : ∀ i, (s i).active = true) : B next s = 0 := by
  simp [B,boundary,h]

end FanLink
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.LinkApex
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.FanLink
open State
variable {V : Type*} [Fintype V]

def T (s : V → State) : ℕ := ∑ i, (s i).turn

def allDominant : State → State
  | .other => .dominant
  | a => a

lemma turn_eq (a : State) : a.turn = a.d + a.n := by cases a <;> rfl
lemma T_eq (s : V → State) : T s = D s + N s := by
  simp only [T,turn_eq,Finset.sum_add_distrib,D,N]
lemma D_allDominant (s : V → State) : D (allDominant ∘ s) = T s := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  cases s i <;> rfl
lemma N_allDominant (s : V → State) : N (allDominant ∘ s) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  simp only [Function.comp_apply]
  cases s i <;> rfl
lemma Q_allDominant (s : V → State) : Q (allDominant ∘ s) = Q s := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  cases s i <;> rfl
lemma P_allDominant (next : Equiv.Perm V) (s : V → State) (line : V → Bool) :
    P next (allDominant ∘ s) line = P next s line := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  cases s i <;> rfl
lemma active_allDominant (a : State) : (allDominant a).active = a.active := by
  cases a <;> rfl

lemma two_turns_le (s : V → State) {i j : V} (hne : i ≠ j)
    (hi : (s i).turn = 1) (hj : (s j).turn = 1) : 2 ≤ T s := by
  classical
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({i,j} : Finset V) ⊆ Finset.univ from Finset.subset_univ _)
    (fun i _ _ => Nat.zero_le ((s i).turn))
  simpa [T,hne,hi,hj] using h

/-- A full triangle-only normalized fan link has at least four steps. The
normality condition rules out immediate reversal of the same indexed triangle;
the fan's bipartition rules out odd circuits. -/
lemma triangle_only_four (next : Equiv.Perm V) (line : V → Bool) [Nonempty V]
    (hbip : ∀ i, line i ≠ line (next i))
    (hback : ∀ i, next (next i) ≠ i) : 4 ≤ Fintype.card V := by
  classical
  obtain ⟨i⟩ := ‹Nonempty V›
  have h01 : i ≠ next i := fun h => hbip i (congrArg line h)
  have h12 : next i ≠ next (next i) := fun h => hbip (next i) (congrArg line h)
  have h02 : i ≠ next (next i) := (hback i).symm
  have hcard : 3 ≤ Fintype.card V := by
    have h := Finset.card_le_card (show ({i,next i,next (next i)} : Finset V) ⊆ Finset.univ from
      Finset.subset_univ _)
    simpa [h01,h12,h02] using h
  have parity : 2 * (∑ i, bit (line i)) = Fintype.card V := by
    have hh : (∑ i, (bit (line i) + bit (line (next i)))) = ∑ _ : V, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      have hi := hbip i
      cases he : line i <;> cases he' : line (next i) <;> simp_all [bit]
    simp only [Finset.sum_add_distrib] at hh
    rw [Equiv.sum_comp next (fun i => bit (line i))] at hh
    simpa [two_mul] using hh
  omega

/-- The full-link inequality in the r-dominant case.
The assumptions are only the ordinary indexed-side normality and the fan's
bipartition, not a pre-assumed apex or isoperimetric inequality. -/
theorem full_instance_bound (next : Equiv.Perm V) (s : V → State) (line : V → Bool)
    [Nonempty V] (hfull : ∀ i, (s i).active = true)
    (hfix : ∀ i, next i ≠ i)
    (hbip : ∀ i, s i = triangle → line i ≠ line (next i))
    (hback : ∀ i, s i = triangle → s (next i) = triangle → next (next i) ≠ i) :
    (4 : ℝ) - 2 * T s ≤ (Q s : ℝ) + P next s line := by
  rcases Nat.lt_trichotomy (T s) 1 with ht | ht | ht
  · have ht0 : T s = 0 := by omega
    have htri : ∀ i, s i = triangle := by
      intro i
      have hi : (s i).turn = 0 := (Finset.sum_eq_zero_iff.mp ht0) i (Finset.mem_univ _)
      have ha := hfull i
      cases he : s i <;> simp_all [State.turn,State.active]
    have hh := triangle_only_four next line (fun i => hbip i (htri i))
      (fun i => hback i (htri i) (htri (next i)))
    have hq : Q s = Fintype.card V := by simp [Q,htri,State.f]
    rw [ht0,hq]
    have hq' : (4:ℝ) ≤ Fintype.card V := by exact_mod_cast hh
    have hp : (0:ℝ) ≤ P next s line := Nat.cast_nonneg _
    linarith
  · have hcancel : ∀ i, ¬ (allDominant (s i) = dominant ∧
        allDominant (s (next i)) = dominant) := by
      intro i ⟨hi,hj⟩
      have hai : (s i).turn = 1 := by cases he : s i <;> simp_all [allDominant,State.turn]
      have haj : (s (next i)).turn = 1 := by cases he : s (next i) <;> simp_all [allDominant,State.turn]
      have hh := two_turns_le s (hfix i).symm hai haj
      omega
    have hbip' : ∀ i, (allDominant ∘ s) i = triangle → line i ≠ line (next i) := by
      intro i hi
      apply hbip i
      cases he : s i <;> simp_all [allDominant]
    have hh := dominant_endpoint_bound next (allDominant ∘ s) line hcancel hbip'
    rw [D_allDominant,N_allDominant,Q_allDominant,P_allDominant,
      boundary_full next (allDominant ∘ s) (fun i => (active_allDominant _).trans (hfull i)),ht] at hh
    have hh' : (2:ℝ) ≤ (Q s:ℝ) + P next s line := by exact_mod_cast (by simpa using hh : 2 ≤ Q s + P next s line)
    rw [ht]
    norm_num
    exact hh'
  · have hh : (2:ℝ) ≤ (T s:ℝ) := by exact_mod_cast (show 2 ≤ T s by omega)
    have hq : (0:ℝ) ≤ Q s := Nat.cast_nonneg _
    have hp : (0:ℝ) ≤ P next s line := Nat.cast_nonneg _
    linarith

end HyperbolicObstruction.FanLink
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FanApex
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.FanLink
open State

inductive Mark (F : Type*)
  | absent | triangle | top (f : F)
  deriving DecidableEq

namespace Mark
variable {F O : Type*}
def plain : Mark F → State
  | absent => .absent
  | triangle => .triangle
  | top _ => .dominant

def color [DecidableEq O] (occ : F → O) (a : O) : Mark F → State
  | absent => .absent
  | triangle => .triangle
  | top f => if occ f = a then .dominant else .other

lemma color_active [DecidableEq O] (occ : F → O) (a : O) (m : Mark F) :
    (m.color occ a).active = m.plain.active := by
  cases m with
  | absent => rfl
  | triangle => rfl
  | top f => by_cases h : occ f = a <;> simp [color,plain,State.active,h]
lemma color_f [DecidableEq O] (occ : F → O) (a : O) (m : Mark F) :
    (m.color occ a).f = m.plain.f := by
  cases m with
  | absent => rfl
  | triangle => rfl
  | top f => by_cases h : occ f = a <;> simp [color,plain,State.f,h]
lemma color_turn [DecidableEq O] (occ : F → O) (a : O) (m : Mark F) :
    (m.color occ a).turn = m.plain.turn := by
  cases m with
  | absent => rfl
  | triangle => rfl
  | top f => by_cases h : occ f = a <;> simp [color,plain,State.turn,h]
end Mark

/-- Combinatorial data at ONE fan occurrence in a fragment of a normalized
picture. `S` indexes all selected top faces whose occurrence has this fan slot,
including top faces that do not actually turn at this fan. The injectivity
condition is that a simple macro polygon turns at a fan at most once. -/
structure FanData (r S o : ℕ) where
  n : Fin r → ℕ
  next : (z : Fin r) → Equiv.Perm (Fin (n z))
  cyclic : ∀ z, IsCyclic (next z)
  mark : (z : Fin r) → Fin (n z) → Mark (Fin S)
  line : (z : Fin r) → Fin (n z) → Bool
  occurrence : Fin S → Fin o
  represented : ∀ z, ∃ i, mark z i ≠ .absent
  card_le : ∀ z, n z ≤ 5
  no_fixed : ∀ z i, next z i ≠ i
  bipartite : ∀ z i, mark z i = .triangle → line z i ≠ line z (next z i)
  no_backtrack : ∀ z i, mark z i = .triangle → mark z (next z i) = .triangle →
    next z (next z i) ≠ i
  no_same_side : ∀ z i f g, mark z i = .top f → mark z (next z i) = .top g →
    occurrence f ≠ occurrence g
  unique_turn : ∀ (p q : Σ z, Fin (n z)) f,
    mark p.1 p.2 = .top f → mark q.1 q.2 = .top f → p = q

namespace FanData
variable {r S o : ℕ} (L : FanData r S o)

def state (z : Fin r) := Mark.plain ∘ L.mark z
def colored (a : Fin o) (z : Fin r) := Mark.color L.occurrence a ∘ L.mark z

def triangles : ℕ := ∑ z, Q (L.state z)
def turns : ℕ := ∑ z, T (L.state z)
def payments : ℕ := ∑ z, P (L.next z) (L.state z) (L.line z)
def boundary : ℕ := ∑ z, B (L.next z) (L.state z)
def isPartial (z : Fin r) : Prop := ∃ i, L.mark z i = .absent
instance partialDecidable (z : Fin r) : Decidable (L.isPartial z) := inferInstanceAs (Decidable (∃ i, L.mark z i = .absent))
def partialCount : ℕ := ∑ z, if L.isPartial z then 1 else 0

def multiplicity (a : Fin o) : ℕ := Fintype.card {f : Fin S // L.occurrence f = a}
def maxMultiplicity : ℕ := Finset.univ.sup L.multiplicity
def weight : ℕ := max r L.maxMultiplicity

lemma count_le (R : Fin S → Prop) [DecidablePred R] :
    (∑ z, ∑ i, match L.mark z i with
      | .top f => if R f then (1:ℕ) else 0
      | _ => 0) ≤ Fintype.card {f : Fin S // R f} := by
  classical
  let Idx := {p : Σ z, Fin (L.n z) // ∃ f, L.mark p.1 p.2 = .top f ∧ R f}
  let g : Idx → {f : Fin S // R f} := fun p =>
    ⟨p.property.choose,p.property.choose_spec.2⟩
  have hg : Function.Injective g := by
    intro p q hpq
    apply Subtype.ext
    apply L.unique_turn p.val q.val p.property.choose p.property.choose_spec.1
    have hval := congrArg Subtype.val hpq
    change p.property.choose = q.property.choose at hval
    rw [hval]
    exact q.property.choose_spec.1
  have h := Fintype.card_le_of_injective g hg
  have hcard : Fintype.card Idx = (∑ z, ∑ i, match L.mark z i with
      | .top f => if R f then (1:ℕ) else 0
      | _ => 0) := by
    rw [show Fintype.card Idx = _ from Fintype.card_subtype _]
    have hh := Finset.sum_boole (R := ℕ)
      (fun p : Σ z, Fin (L.n z) => ∃ f, L.mark p.1 p.2 = .top f ∧ R f) Finset.univ
    simp only [Nat.cast_id] at hh
    rw [← hh,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro i _
    cases L.mark z i <;> simp
  rwa [hcard] at h

lemma turns_le : L.turns ≤ S := by
  have h := L.count_le (fun _ => True)
  simp only [Fintype.card_subtype_true,Fintype.card_fin,ite_true] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  cases he : L.mark z i <;> simp [state,Mark.plain,State.turn,he]

lemma color_counts (a : Fin o) :
    (∑ z, D (L.colored a z)) + (∑ z, N (L.colored a z)) = L.turns := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [← T_eq]
  apply Finset.sum_congr rfl
  intro i _
  exact Mark.color_turn _ _ _

lemma other_count_le (a : Fin o) : (∑ z, N (L.colored a z)) ≤ S - L.multiplicity a := by
  have h := L.count_le (fun f => L.occurrence f ≠ a)
  rw [Fintype.card_subtype_compl,Fintype.card_fin] at h
  convert h using 1
  · apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro i _
    cases he : L.mark z i with
    | absent => simp [colored,Mark.color,State.n,he]
    | triangle => simp [colored,Mark.color,State.n,he]
    | top f => by_cases hf : L.occurrence f = a <;> simp [colored,Mark.color,State.n,he,hf]
  · rfl

lemma multiplicity_le (a : Fin o) : L.multiplicity a ≤ S := by
  simpa [multiplicity] using (Fintype.card_le_of_injective
    (Subtype.val : {f : Fin S // L.occurrence f = a} → Fin S) Subtype.val_injective)

lemma color_Q (a : Fin o) (z : Fin r) : Q (L.colored a z) = Q (L.state z) := by
  apply Finset.sum_congr rfl
  intro i _
  exact Mark.color_f _ _ _
lemma color_P (a : Fin o) (z : Fin r) :
    P (L.next z) (L.colored a z) (L.line z) = P (L.next z) (L.state z) (L.line z) := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [colored,state,Function.comp_apply,Mark.color_turn]
lemma color_B (a : Fin o) (z : Fin r) :
    B (L.next z) (L.colored a z) = B (L.next z) (L.state z) := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [State.boundary,colored,state,Function.comp_apply,Mark.color_active]
  rfl

lemma state_full (z : Fin r) (h : ¬ L.isPartial z) : ∀ i, (L.state z i).active = true := by
  intro i
  have hi : L.mark z i ≠ .absent := fun hi => h ⟨i,hi⟩
  cases he : L.mark z i <;> simp_all [state,Mark.plain,State.active]

lemma boundary_le (z : Fin r) :
    B (L.next z) (L.state z) ≤ 4 * (if L.isPartial z then 1 else 0) := by
  split_ifs with hp
  · simpa using boundary_le_four (L.next z) (L.state z) (by simpa using L.card_le z)
  · rw [boundary_full _ _ (L.state_full z hp)]

lemma partial_le_boundary : 2 * L.partialCount ≤ L.boundary := by
  have h : ∀ z, 2 * (if L.isPartial z then 1 else 0) ≤ B (L.next z) (L.state z) := by
    intro z
    split_ifs with hp
    · obtain ⟨j,hj⟩ := hp
      obtain ⟨i,hi⟩ := L.represented z
      apply partial_boundary (L.next z) (L.cyclic z) (L.state z)
      · refine ⟨i,?_⟩
        cases he : L.mark z i <;> simp_all [state,Mark.plain,State.active]
      · exact ⟨j,by simp [state,hj,Mark.plain,State.active]⟩
    · simp
  simpa only [partialCount,boundary,Finset.mul_sum] using Finset.sum_le_sum (s := Finset.univ) (fun z _ => h z)

lemma one_instance_bound (z : Fin r) :
    (4:ℝ) - 2 * T (L.state z) ≤ (Q (L.state z):ℝ) + P (L.next z) (L.state z) (L.line z) +
      4 * (if L.isPartial z then 1 else 0) := by
  by_cases hp : L.isPartial z
  · simp only [hp,ite_true,mul_one]
    have ht : (0:ℝ) ≤ T (L.state z) := Nat.cast_nonneg _
    have hq : (0:ℝ) ≤ Q (L.state z) := Nat.cast_nonneg _
    have hp : (0:ℝ) ≤ P (L.next z) (L.state z) (L.line z) := Nat.cast_nonneg _
    linarith
  · simp only [hp,ite_false,mul_zero,add_zero]
    obtain ⟨i,_⟩ := L.represented z
    let : Nonempty (Fin (L.n z)) := ⟨i⟩
    apply full_instance_bound (L.next z) (L.state z) (L.line z) (L.state_full z hp) (L.no_fixed z)
    · intro i hi
      apply L.bipartite z i
      cases he : L.mark z i <;> simp_all [state,Mark.plain]
    · intro i hi hj
      apply L.no_backtrack z i
      · cases he : L.mark z i <;> simp_all [state,Mark.plain]
      · cases he : L.mark z (L.next z i) <;> simp_all [state,Mark.plain]

lemma r_case_bound :
    (4:ℝ) * r - 2 * L.turns ≤ (L.triangles:ℝ) + L.payments + 4 * L.partialCount := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun z _ => L.one_instance_bound z)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hj : (∑ z : Fin r, if L.isPartial z then (1:ℝ) else 0) = (L.partialCount : ℝ) := by
    simp [partialCount]
  simp only [hj] at h
  simpa [turns,triangles,payments,Nat.cast_sum,mul_comm] using h

lemma dominant_bound (a : Fin o) :
    2 * (∑ z, D (L.colored a z)) ≤ 2 * (∑ z, N (L.colored a z)) +
      L.triangles + L.payments + 4 * L.partialCount := by
  have h : ∀ z, 2 * D (L.colored a z) ≤ 2 * N (L.colored a z) + Q (L.state z) +
      P (L.next z) (L.state z) (L.line z) + 4 * (if L.isPartial z then 1 else 0) := by
    intro z
    have hc : ∀ i, ¬ (L.colored a z i = dominant ∧ L.colored a z (L.next z i) = dominant) := by
      intro i ⟨hi,hj⟩
      obtain ⟨f,hf,hfa⟩ : ∃ f, L.mark z i = .top f ∧ L.occurrence f = a := by
        cases he : L.mark z i <;> simp_all [colored,Mark.color]
      obtain ⟨g,hg,hga⟩ : ∃ g, L.mark z (L.next z i) = .top g ∧ L.occurrence g = a := by
        cases he : L.mark z (L.next z i) <;> simp_all [colored,Mark.color]
      exact L.no_same_side z i f g hf hg (hfa.trans hga.symm)
    have hb : ∀ i, L.colored a z i = triangle → L.line z i ≠ L.line z (L.next z i) := by
      intro i hi
      apply L.bipartite z i
      cases he : L.mark z i with
      | absent => simp_all [colored,Mark.color]
      | triangle => rfl
      | top f => by_cases hf : L.occurrence f = a <;> simp_all [colored,Mark.color]
    have hh := dominant_endpoint_bound (L.next z) (L.colored a z) (L.line z) hc hb
    rw [L.color_Q a z,L.color_P a z,L.color_B a z] at hh
    exact hh.trans (Nat.add_le_add_left (L.boundary_le z) _)
  simpa only [triangles,payments,partialCount,Finset.sum_add_distrib,← Finset.mul_sum]
    using Finset.sum_le_sum (s := Finset.univ) (fun z _ => h z)

/-- Full source per-fan apex inequality, including omission of the fan by some
selected top faces and shared dominant occurrences. It follows from the actual
cyclic-link/side conditions and the simple-polygon injection above. -/
theorem apex_bound :
    (L.turns:ℝ) + 2 * ((L.weight:ℝ) - S) ≤
      ((L.triangles:ℝ) + L.payments) / 2 + 2 * L.partialCount := by
  by_cases hm : L.maxMultiplicity ≤ r
  · have hw : L.weight = r := max_eq_left hm
    rw [hw]
    have ht : (L.turns:ℝ) ≤ S := by exact_mod_cast L.turns_le
    have hh := L.r_case_bound
    linarith
  · have hm' : r < L.maxMultiplicity := lt_of_not_ge hm
    have ho : 0 < o := by
      by_contra! ho
      have ho' : o = 0 := Nat.eq_zero_of_le_zero ho
      subst o
      simp [maxMultiplicity] at hm'
    have hne : (Finset.univ : Finset (Fin o)).Nonempty := ⟨⟨0,ho⟩,Finset.mem_univ _⟩
    obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup Finset.univ hne L.multiplicity
    have hw : L.weight = L.multiplicity a := (max_eq_right (le_of_lt hm')).trans ha
    rw [hw]
    have hn := L.other_count_le a
    have hmS := L.multiplicity_le a
    have hn' : ((∑ z, N (L.colored a z)):ℝ) ≤ (S:ℝ) - L.multiplicity a := by
      have hh : (((∑ z, N (L.colored a z)) + L.multiplicity a : ℕ):ℝ) ≤ S := by
        exact_mod_cast (show (∑ z, N (L.colored a z)) + L.multiplicity a ≤ S by omega)
      push_cast at hh
      linarith
    have hc : ((∑ z, D (L.colored a z)):ℝ) + (∑ z, N (L.colored a z)) = L.turns := by
      exact_mod_cast L.color_counts a
    have hd : 2 * ((∑ z, D (L.colored a z)):ℝ) ≤ 2 * ((∑ z, N (L.colored a z)):ℝ) +
        L.triangles + L.payments + 4 * L.partialCount := by exact_mod_cast L.dominant_bound a
    push_cast at hn' hc hd ⊢
    linarith

lemma triangles_le : L.triangles ≤ 5 * L.weight := by
  have h : ∀ z, Q (L.state z) ≤ 5 := by
    intro z
    calc
      _ ≤ ∑ _ : Fin (L.n z), 1 := by
        apply Finset.sum_le_sum
        intro i _
        cases L.state z i <;> decide
      _ = L.n z := by simp
      _ ≤ 5 := L.card_le z
  have hh : L.triangles ≤ 5*r := by
    simpa [triangles,mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun z _ => h z)
  exact hh.trans (Nat.mul_le_mul_left 5 (le_max_left _ _))

end FanData
end HyperbolicObstruction.FanLink
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FiniteFanData
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.FanLink
open Equiv
namespace Mark
variable {F G : Type*}
def map (e : F ≃ G) : Mark F → Mark G
  | absent => absent
  | triangle => triangle
  | top f => top (e f)
@[simp] lemma map_absent (e : F ≃ G) (m : Mark F) : map e m = absent ↔ m = absent := by cases m <;> simp [map]
@[simp] lemma map_triangle (e : F ≃ G) (m : Mark F) : map e m = triangle ↔ m = triangle := by cases m <;> simp [map]
@[simp] lemma map_top (e : F ≃ G) (m : Mark F) (g : G) : map e m = top g ↔ m = top (e.symm g) := by
  cases m <;> simp [map,Equiv.eq_symm_apply]
end Mark

/-- The same local finite-link data, with natural geometric index types.
`toFin` is only a change of finite coordinates, not an additional assumption. -/
structure IndexedFanData (I F O : Type*) (L : I → Type*) [Fintype I] [Fintype F] [Fintype O]
    [∀ z, Fintype (L z)] where
  next : (z : I) → Equiv.Perm (L z)
  cyclic : ∀ z, IsCyclic (next z)
  mark : (z : I) → L z → Mark F
  line : (z : I) → L z → Bool
  occurrence : F → O
  represented : ∀ z, ∃ i, mark z i ≠ .absent
  card_le : ∀ z, Fintype.card (L z) ≤ 5
  no_fixed : ∀ z i, next z i ≠ i
  bipartite : ∀ z i, mark z i = .triangle → line z i ≠ line z (next z i)
  no_backtrack : ∀ z i, mark z i = .triangle → mark z (next z i) = .triangle → next z (next z i) ≠ i
  no_same_side : ∀ z i f g, mark z i = .top f → mark z (next z i) = .top g → occurrence f ≠ occurrence g
  unique_turn : ∀ (p q : Σ z, L z) f, mark p.1 p.2 = .top f → mark q.1 q.2 = .top f → p = q

namespace IndexedFanData
variable {I F O : Type*} {L : I → Type*} [Fintype I] [Fintype F] [Fintype O]
  [∀ z, Fintype (L z)] (D : IndexedFanData I F O L)

def numberLink (_D : IndexedFanData I F O L) (z : Fin (Fintype.card I)) : ℕ := Fintype.card (L ((Fintype.equivFin I).symm z))

def linkEquiv (z : Fin (Fintype.card I)) :
    L ((Fintype.equivFin I).symm z) ≃ Fin (D.numberLink z) := Fintype.equivFin _

def nextFin (z : Fin (Fintype.card I)) : Equiv.Perm (Fin (D.numberLink z)) :=
  (D.linkEquiv z).permCongr (D.next ((Fintype.equivFin I).symm z))

lemma nextFin_symm (z : Fin (Fintype.card I)) (i : Fin (D.numberLink z)) :
    (D.linkEquiv z).symm (D.nextFin z i) =
      D.next ((Fintype.equivFin I).symm z) ((D.linkEquiv z).symm i) := by
  simp [nextFin,Equiv.permCongr_apply]

lemma nextFin_cyclic (z : Fin (Fintype.card I)) : IsCyclic (D.nextFin z) := by
  intro i j
  obtain ⟨k,hk⟩ := D.cyclic ((Fintype.equivFin I).symm z)
    ((D.linkEquiv z).symm i) ((D.linkEquiv z).symm j)
  refine ⟨k,?_⟩
  have he : D.nextFin z ^ k = (D.linkEquiv z).permCongr
      (D.next ((Fintype.equivFin I).symm z) ^ k) :=
    (map_pow (D.linkEquiv z).permCongrHom _ _).symm
  rw [he,Equiv.permCongr_apply,hk,Equiv.apply_symm_apply]

def markFin (z : Fin (Fintype.card I)) (i : Fin (D.numberLink z)) : Mark (Fin (Fintype.card F)) :=
  Mark.map (Fintype.equivFin F) (D.mark ((Fintype.equivFin I).symm z) ((D.linkEquiv z).symm i))

def decode : (Σ z, Fin (D.numberLink z)) → Σ z, L z := fun p =>
  ⟨(Fintype.equivFin I).symm p.1,(D.linkEquiv p.1).symm p.2⟩

lemma decode_injective : Function.Injective D.decode := by
  intro p q h
  have hz : p.1 = q.1 := (Fintype.equivFin I).symm.injective (congrArg Sigma.fst h)
  rcases p with ⟨z,i⟩; rcases q with ⟨y,j⟩
  dsimp at hz
  subst y
  have h' := Sigma.mk.inj h
  have hij : i = j := (D.linkEquiv z).symm.injective (eq_of_heq h'.2)
  subst j
  rfl

/-- Transport to the already proved finite-coordinate fan inequality. -/
def toFin : FanData (Fintype.card I) (Fintype.card F) (Fintype.card O) where
  n := D.numberLink
  next := D.nextFin
  cyclic := D.nextFin_cyclic
  mark := D.markFin
  line := fun z i => D.line ((Fintype.equivFin I).symm z) ((D.linkEquiv z).symm i)
  occurrence := fun f => Fintype.equivFin O (D.occurrence ((Fintype.equivFin F).symm f))
  represented := by
    intro z
    obtain ⟨x,hx⟩ := D.represented ((Fintype.equivFin I).symm z)
    refine ⟨D.linkEquiv z x,?_⟩
    simpa only [markFin,ne_eq,Mark.map_absent,Equiv.symm_apply_apply] using hx
  card_le := fun z => D.card_le _
  no_fixed := by
    intro z i h
    have hh := congrArg (D.linkEquiv z).symm h
    rw [D.nextFin_symm] at hh
    exact D.no_fixed _ _ hh
  bipartite := by
    intro z i h
    simp only [markFin,Mark.map_triangle] at h
    simpa only [D.nextFin_symm] using D.bipartite _ _ h
  no_backtrack := by
    intro z i hi hj he
    simp only [markFin,Mark.map_triangle,D.nextFin_symm] at hi hj
    have hh := congrArg (D.linkEquiv z).symm he
    simp only [D.nextFin_symm] at hh
    exact D.no_backtrack _ _ hi hj hh
  no_same_side := by
    intro z i f g hf hg he
    simp only [markFin,Mark.map_top,D.nextFin_symm] at hf hg
    exact D.no_same_side _ _ _ _ hf hg ((Fintype.equivFin O).injective he)
  unique_turn := by
    intro p q f hp hq
    simp only [markFin,Mark.map_top] at hp hq
    exact D.decode_injective (D.unique_turn (D.decode p) (D.decode q) _ hp hq)

end IndexedFanData
end HyperbolicObstruction.FanLink
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FiniteMassTransfer
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {A B : Type*} [Fintype A]

/-- Push a nonnegative mass along an actual finite map. -/
def pushMass (f : A → B) (weight : A → ℝ) (b : B) : ℝ :=
  ∑ a : A, if f a = b then weight a else 0

lemma pushMass_nonneg (f : A → B) (weight : A → ℝ) (hw : ∀ a, 0 ≤ weight a) :
    ∀ b, 0 ≤ pushMass f weight b := by
  classical
  intro b
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · exact hw a
  · exact le_rfl

lemma pushMass_total [Fintype B] (f : A → B) (weight : A → ℝ) :
    ∑ b : B, pushMass f weight b = ∑ a : A, weight a := by
  classical
  unfold pushMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [eq_comm]

lemma pushMass_sum (f : A → B) (weight : A → ℝ) (C : Finset B) :
    ∑ b ∈ C, pushMass f weight b =
      ∑ a ∈ Finset.univ.filter (fun a => f a ∈ C), weight a := by
  classical
  unfold pushMass
  rw [Finset.sum_comm,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  simp [eq_comm]

/-- If the image of a set lies in one dual component, its primal mass is
bounded by that component's pushed-forward mass, with no injectivity of
the assignment assumed or needed. -/
theorem mass_le_pushMass (f : A → B) (weight : A → ℝ) (hw : ∀ a, 0 ≤ weight a)
    (U : Finset A) (C : Finset B) (hUC : ∀ a ∈ U, f a ∈ C) :
    ∑ a ∈ U, weight a ≤ ∑ b ∈ C, pushMass f weight b := by
  classical
  rw [pushMass_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hUC a ha⟩
  · exact fun a _ _ => hw a

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end
