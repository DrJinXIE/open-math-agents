-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0140
import OAI.Fused.B0141

-- SOURCE OAI.Geometry.HyperbolicGroups.BoundarySplice
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]

lemma formPerm_append_join (l : List D) (a b : D) (r : List D) :
    (l++a::b::r).formPerm = (l++[a]).formPerm * swap a b * (b::r).formPerm := by
  induction l with
  | nil => simp only [List.nil_append,List.formPerm_singleton,one_mul,List.formPerm_cons_cons]
  | cons x l ih =>
    cases l with
    | nil => simp only [List.cons_append,List.nil_append,List.formPerm_cons_cons,List.formPerm_singleton,mul_one,mul_assoc]
    | cons y l =>
      simp only [List.cons_append,List.formPerm_cons_cons] at ih ⊢
      rw [ih]; simp only [mul_assoc]

namespace IsBoundary
variable {f : Perm D} {l r : List D} {a b : D}

/-- Concatenation is the literal connected-sum splice at the two incoming
corners. The side order, not merely the freely represented word, is retained. -/
theorem splice_append (hl : IsBoundary f (l++[a])) (hr : IsBoundary f (b::r))
    (hd : ∀ x ∈ l++[a], x ∉ b::r) :
    IsBoundary (f * swap a ((b::r).getLast (by simp))) ((l++[a])++(b::r)) := by
  let xs := l++[a]
  let ys := b::r
  let c := ys.getLast (by simp [ys])
  have ha : a ∈ xs := by simp [xs]
  have hc : c ∈ ys := List.getLast_mem _
  have hdis : ∀ x ∈ xs, x ∉ ys := hd
  have hn : (xs++ys).Nodup := by
    rw [List.nodup_append]
    exact ⟨hl.nodup,hr.nodup,fun x hx y hy he => hdis x hx (he ▸ hy)⟩
  have hform : (xs++ys).formPerm = xs.formPerm * ys.formPerm * swap a c := by
    have hz : ys.formPerm a = a := List.formPerm_apply_of_notMem (hdis a ha)
    have hy : ys.formPerm c = b := List.formPerm_apply_getLast b r
    have hs : ys.formPerm * swap a c = swap a b * ys.formPerm := by
      rw [mul_swap_eq_swap_mul,hz,hy]
    dsimp only [xs,ys]
    rw [List.append_assoc]
    change (l++a::b::r).formPerm = (l++[a]).formPerm * (b::r).formPerm * swap a c
    rw [formPerm_append_join]
    simp only [mul_assoc]
    rw [hs]
  have ht : ∀ x ∈ xs++ys, f x = (xs.formPerm*ys.formPerm) x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [mul_apply,List.formPerm_apply_of_notMem (hdis x hx),hl.turn x hx]
    · have hn : ys.formPerm x ∉ xs := by
        intro hh
        exact hdis _ hh (List.formPerm_apply_mem_of_mem hx)
      rw [mul_apply,List.formPerm_apply_of_notMem hn,hr.turn x hx]
  refine ⟨hn,?_⟩
  intro x hx
  have hs : swap a c x ∈ xs++ys := by
    by_cases he : x = a
    · subst x; rw [swap_apply_left]; exact List.mem_append_right xs hc
    by_cases hf : x = c
    · subst x; rw [swap_apply_right]; exact List.mem_append_left ys ha
    · rwa [swap_apply_of_ne_of_ne he hf]
  change f (swap a c x) = (xs++ys).formPerm x
  rw [ht _ hs,hform]; rfl

end IsBoundary
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.BoundaryEraseList
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]

lemma bypassPair_consecutive (f : Perm D) {a b x : D} (ha : x ≠ a) (hb : x ≠ b)
    (hab : a ≠ b) (hn : f a = b) :
    bypassPair f a b x = if f x = a then f b else f x := by
  rw [bypassPair,bypass_away _ _ _ hb,bypass_away _ _ _ ha]
  by_cases he : f x = a
  · have hf : f b ≠ a := fun h => hb (f.injective (he.trans h.symm))
    rw [ite_eq_left he,hn,ite_eq_left rfl,bypass_away _ _ _ hab.symm,ite_eq_right hf,ite_eq_left he]
  · have hf : f x ≠ b := fun h => ha (f.injective (h.trans hn.symm))
    rw [ite_eq_right he,ite_eq_right hf,ite_eq_right he]

namespace IsBoundary
variable {f : Perm D} {xs : List D} (h : IsBoundary f xs)
include h

lemma lift {p : D → Prop} (hp : ∀ x ∈ xs, p x) (g : Perm {x // p x})
    (hg : ∀ x (hx : x ∈ xs), (g ⟨x,hp x hx⟩).val = f x) :
    IsBoundary g (xs.attachWith p hp) := by
  let ys := xs.attachWith p hp
  have hm : ys.map Subtype.val = xs := by
    simpa only [List.map_id_fun,id_eq] using (List.attachWith_map_val (f := id) hp)
  have hnodup : (ys.map Subtype.val).Nodup := by rw [hm]; exact h.nodup
  refine ⟨(List.nodup_map_iff Subtype.val_injective).mp hnodup,?_⟩
  intro x hx
  have hx' : x.val ∈ xs := (List.mem_attachWith hp x).mp hx
  apply Subtype.ext
  have hh := formPerm_map_apply Subtype.val Subtype.val_injective ys x
  rw [hm] at hh
  exact (hg x.val hx').trans ((h.turn x.val hx').trans hh)

omit h in
lemma middle_next {l r : List D} {a b : D} (h : IsBoundary f (l++a::b::r)) : f a = b := by
  have hr : (l++a::b::r) ~r (a::b::(r++l)) := by
    simpa using (List.isRotated_append : (l++a::b::r) ~r ((a::b::r)++l))
  rw [h.turn a (by simp),List.formPerm_eq_of_isRotated h.nodup hr]
  exact List.formPerm_apply_head a b (r++l) (hr.nodup_iff.mp h.nodup)

omit h [DecidableEq D] in
lemma middle_offpair {l r : List D} {a b : D} (hn : (l++a::b::r).Nodup) :
    ∀ x ∈ l++r, OffPair a b x := by
  have hh := List.nodup_append.mp hn
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ⟨hh.2.2 x hx a (by simp),hh.2.2 x hx b (by simp)⟩
  · have ha := (List.nodup_cons.mp hh.2.1).1
    have hb := (List.nodup_cons.mp (List.nodup_cons.mp hh.2.1).2).1
    exact ⟨fun he => ha (by simp [← he,hx]),fun he => hb (he ▸ hx)⟩

omit h in
lemma erase_middle {l r : List D} {a b : D} (h : IsBoundary f (l++a::b::r)) :
    IsBoundary (bypassPair f a b) (l++r) := by
  have ho := middle_offpair h.nodup
  have hn := List.nodup_append.mp h.nodup
  have ht : (a::b::r).Nodup := hn.2.1
  have hab : a ≠ b := by
    intro he
    exact (List.nodup_cons.mp ht).1 (by simp [he])
  have hp : (l++a::b::r).formPerm a = b := by
    rw [← h.turn a (by simp)]
    exact h.middle_next
  refine ⟨List.nodup_append.mpr ⟨hn.1,ht.of_cons.of_cons,?_⟩,?_⟩
  · intro x hx y hy
    exact hn.2.2 x hx y (by simp [hy])
  · intro x hx
    have ix : x ∈ l++a::b::r := by
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ hx
      · simp [hx]
    rw [← bypassPair_formPerm l r a b h.nodup]
    rw [bypassPair_consecutive f (ho x hx).1 (ho x hx).2 hab h.middle_next,
      bypassPair_consecutive _ (ho x hx).1 (ho x hx).2 hab hp,
      h.turn x ix,h.turn b (by simp)]

end IsBoundary

namespace PictureMap
variable (M : PictureMap D) {l r : List D} {a b : D}

/-- The free fold deletes exactly the two consecutive entries of the literal
outside word; no cyclic rotation or word-equality surrogate is used. -/
theorem boundaryFold_boundary (h : IsBoundary M.face (l++a::b::r)) (hab : a ≠ b) :
    IsBoundary (M.boundaryFold hab h.middle_next).face
      ((l++r).attachWith (OffPair a b) (IsBoundary.middle_offpair h.nodup)) := by
  apply h.erase_middle.lift
  intro x hx
  exact congrArg Subtype.val (M.boundaryFold_face hab h.middle_next _)

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.BoundaryIndex
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D S L : Type*} [DecidableEq D]

/-- A literal indexed match between two enumerated boundaries. Repeated
edge letters are not quotiented: this map uses the unique side positions. -/
def boundaryIndex (xs : List D) (ys : List S) (hlen : xs.length = ys.length)
    (x : D) (hx : x ∈ xs) : S :=
  ys[xs.idxOf x]'(by rw [← hlen]; exact List.idxOf_lt_length_iff.mpr hx)

lemma boundaryIndex_get (xs : List D) (ys : List S) (hn : xs.Nodup)
    (hlen : xs.length = ys.length) (i : ℕ) (hi : i < xs.length) :
    boundaryIndex xs ys hlen xs[i] (List.getElem_mem hi) = ys[i]'(by omega) := by
  have hh : xs.idxOf xs[i] < xs.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  have he : xs.idxOf xs[i] = i := hn.getElem_inj_iff.mp (List.getElem_idxOf hh)
  simp only [boundaryIndex,he]

lemma boundaryIndex_label (xs : List D) (ys : List S) (hlen : xs.length = ys.length)
    (label : D → L) (edge : S → L) (he : xs.map label = ys.map edge)
    (x : D) (hx : x ∈ xs) : edge (boundaryIndex xs ys hlen x hx) = label x := by
  have hi : xs.idxOf x < xs.length := List.idxOf_lt_length_iff.mpr hx
  have h := congrArg (fun l => l[xs.idxOf x]?) he
  simp only [List.getElem?_map,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (show xs.idxOf x < ys.length by omega),Option.map_some,
    Option.some.injEq,List.getElem_idxOf] at h
  exact h.symm

lemma boundaryIndex_inj (xs : List D) (ys : List S) (hny : ys.Nodup)
    (hlen : xs.length = ys.length) {x y : D} (hx : x ∈ xs) (hy : y ∈ xs)
    (he : boundaryIndex xs ys hlen x hx = boundaryIndex xs ys hlen y hy) : x = y := by
  have hi := hny.getElem_inj_iff.mp he
  have hx' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)
  have hy' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy)
  have ht : xs[xs.idxOf x]'(List.idxOf_lt_length_iff.mpr hx) =
      xs[xs.idxOf y]'(List.idxOf_lt_length_iff.mpr hy) := by simp only [hi]
  exact hx'.symm.trans (ht.trans hy')

variable [DecidableEq S]

lemma boundaryIndex_commute {f : Perm D} {t : Perm S} {xs : List D} {ys : List S}
    (hf : IsBoundary f xs) (ht : IsBoundary t ys) (hlen : xs.length = ys.length)
    (x : D) (hx : x ∈ xs) :
    boundaryIndex xs ys hlen (f x) (hf.invariant hx) = t (boundaryIndex xs ys hlen x hx) := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  have hn : 0 < xs.length := (Nat.zero_le i).trans_lt hi
  have hn' : 0 < ys.length := by omega
  rw [boundaryIndex_get xs ys hf.nodup hlen i hi,ht.turn _ (List.getElem_mem (by omega)),
    List.formPerm_apply_getElem ys ht.nodup i (by omega)]
  have he : f xs[i] = xs[(i+1)%xs.length]'(Nat.mod_lt _ hn) :=
    (hf.turn _ (List.getElem_mem hi)).trans (List.formPerm_apply_getElem xs hf.nodup i hi)
  simp only [he,boundaryIndex_get xs ys hf.nodup hlen,hlen]

/-- Build a coherent index map by selecting one boundary match PER FACE,
not independently per side. This is the coherence step between
word van Kampen diagrams and actual cellular pictures. -/
theorem indexedFaceMap_exists (f : Perm D) (t : Perm S) (label : D → L) (edge : S → L)
    (h : ∀ x : D, ∃ xs : List D, ∃ ys : List S,
      IsBoundary f xs ∧ x ∈ xs ∧ IsBoundary t ys ∧ xs.map label = ys.map edge) :
    ∃ j : D → S, IndexedFaceMap f t j ∧ ∀ x, edge (j x) = label x := by
  let F := Quotient (SameCycle.setoid f)
  let cls : D → F := Quotient.mk _
  let xs : F → List D := fun c => (h c.out).choose
  let ys : F → List S := fun c => (h c.out).choose_spec.choose
  have hd : ∀ c : F, IsBoundary f (xs c) ∧ c.out ∈ xs c ∧
      IsBoundary t (ys c) ∧ (xs c).map label = (ys c).map edge :=
    fun c => (h c.out).choose_spec.choose_spec
  have hlen : ∀ c, (xs c).length = (ys c).length := fun c => by
    have hh := congrArg List.length (hd c).2.2.2
    simpa only [List.length_map] using hh
  have hm : ∀ x, x ∈ xs (cls x) := by
    intro x
    exact (hd (cls x)).1.mem_of_sameCycle (hd (cls x)).2.1
      (Quotient.exact (Quotient.out_eq' (cls x)))
  have hc : ∀ x, cls (f x) = cls x := fun x =>
    Quotient.sound (SameCycle.rfl.apply_right.symm)
  let j : D → S := fun x => boundaryIndex (xs (cls x)) (ys (cls x)) (hlen _) x (hm x)
  refine ⟨j,⟨?_,?_⟩,?_⟩
  · intro x
    dsimp only [j]
    simp only [hc x]
    exact boundaryIndex_commute (hd (cls x)).1 (hd (cls x)).2.2.1 (hlen _) x (hm x)
  · intro x y hxy he
    have hec : cls x = cls y := Quotient.sound hxy
    dsimp only [j] at he
    simp only [← hec] at he
    exact boundaryIndex_inj _ _ (hd (cls x)).2.2.1.nodup (hlen _) (hm x) (hec ▸ hm y) he
  · intro x
    exact boundaryIndex_label _ _ (hlen _) label edge (hd (cls x)).2.2.2 x (hm x)

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.BoundaryGraphWalk
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm SimpleGraph
attribute [local instance] Classical.propDecidable
variable {D V : Type*} [DecidableEq D] {p : Perm D} {G : SimpleGraph V}
variable {xs : List D} (h : IsBoundary p xs) (j : D → G.Dart)
  (hc : ∀ x ∈ xs, (j (p x)).fst = (j x).snd)

include h hc in
lemma IsBoundary.graph_chain : (xs.map j).IsChain G.DartAdj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hl : i+1 < xs.length := by simpa only [List.length_map] using hi
  have hi' : i < xs.length := by omega
  simp only [List.getElem_map]
  change (j xs[i]).snd = (j xs[i+1]).fst
  have he := hc xs[i] (List.getElem_mem hi')
  rw [h.turn _ (List.getElem_mem hi'),List.formPerm_apply_getElem _ h.nodup] at he
  simpa only [Nat.mod_eq_of_lt hl] using he.symm

include h hc in
/-- Read a literal permutation face as an actual graph closed walk. -/
lemma IsBoundary.graph_closed_walk (hne : xs ≠ []) :
    ∃ (v : V) (q : G.Walk v v), q.darts = xs.map j := by
  have hn : xs.map j ≠ [] := by
    intro hh
    exact hne (List.map_eq_nil_iff.mp hh)
  let q := Walk.ofDarts (xs.map j) hn (h.graph_chain j hc)
  have he : ((xs.map j).getLast hn).snd = ((xs.map j).head hn).fst := by
    rw [List.getLast_map,List.head_map]
    have hh := hc (xs.getLast hne) (List.getLast_mem hne)
    rw [h.turn _ (List.getLast_mem hne)] at hh
    have hp : xs.formPerm (xs.getLast hne) = xs.head hne := by
      cases xs with
      | nil => contradiction
      | cons a xs => exact List.formPerm_apply_getLast a xs
    rw [hp] at hh
    exact hh.symm
  refine ⟨((xs.map j).head hn).fst,q.copy rfl he,?_⟩
  rw [Walk.darts_copy]
  exact Walk.darts_ofDarts hn (h.graph_chain j hc)

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.BoundaryEnumeration
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

/-- Every finite face orbit has a literal nonempty boundary enumeration,
including monogons (which Perm.toList alone omits). -/
theorem exists_boundary (p : Perm D) (a : D) :
    ∃ xs, IsBoundary p xs ∧ a ∈ xs := by
  by_cases ha : p a = a
  · refine ⟨[a],⟨by simp,?_⟩,by simp⟩
    intro x hx
    have he : x = a := by simpa only [List.mem_singleton] using hx
    subst x
    simpa only [List.formPerm_singleton,one_apply] using ha
  · have has : a ∈ p.support := mem_support.mpr ha
    refine ⟨p.toList a,⟨p.nodup_toList a,?_⟩,mem_toList_iff.mpr ⟨SameCycle.rfl,has⟩⟩
    intro x hx
    rw [formPerm_toList]
    rw [cycleOf_apply,ite_eq_left (mem_toList_iff.mp hx).1]

lemma IsBoundary.length_eq_card {p : Perm D} {xs : List D} (h : IsBoundary p xs)
    {a : D} (ha : a ∈ xs) :
    xs.length = Fintype.card {x : D // p.SameCycle a x} := by
  rw [Fintype.card_of_subtype xs.toFinset (by
    intro x
    rw [List.mem_toFinset]
    exact ⟨h.sameCycle ha,h.mem_of_sameCycle ha⟩),List.toFinset_card_of_nodup h.nodup]

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureLeaf
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

lemma cycles_le_half_of_no_fixed (p : Perm D) (h : ∀ x, p x ≠ x) :
    2 * cycles p ≤ Fintype.card D := by
  have hb : ∀ s : Multiset ℕ, (∀ t ∈ s, 2 ≤ t) → 2*s.card ≤ s.sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      intro hs
      have ha := hs a (by simp)
      have hi := ih (fun t ht => hs t (by simp [ht]))
      simp only [Multiset.card_cons,Multiset.sum_cons]
      omega
  have hc := hb p.cycleType (fun _ hm => two_le_of_mem_cycleType hm)
  have hs : p.support = Finset.univ := by ext x; simp [mem_support,h x]
  rw [sum_cycleType,hs,Finset.card_univ] at hc
  simp only [cycles,defect,hs,Finset.card_univ]
  omega

lemma IsBoundary.cycles_eq_one {p : Perm D} {xs : List D}
    (h : IsBoundary p xs) (hall : ∀ x, x ∈ xs) (hne : xs ≠ []) : cycles p = 1 := by
  have hp : p = xs.formPerm := by ext x; exact h.turn x (hall x)
  have hf : xs.toFinset = Finset.univ := by ext x; simp [hall x]
  have hl : xs.length = Fintype.card D := by
    rw [← List.toFinset_card_of_nodup h.nodup,hf,Finset.card_univ]
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons a s =>
    rw [hp,cycles,defect_list a s h.nodup]
    simp only [List.length_cons] at hl
    omega

/-- A one-face genus-zero side pairing has a genuine valence-one vertex.
The genus assumption is essential: the analogous torus pairing has none. -/
theorem PictureMap.single_face_leaf (M : PictureMap D) (hG : M.GenusZero)
    {xs : List D} (hb : IsBoundary M.face xs) (hall : ∀ x, x ∈ xs)
    (hne : xs ≠ []) : ∃ x, M.face (M.edge x) = x := by
  have : Nonempty D := by
    cases xs with
    | nil => exact False.elim (hne rfl)
    | cons a xs => exact ⟨a⟩
  have : Nonempty (Quotient M.components) := ⟨Quotient.mk _ (Classical.choice ‹Nonempty D›)⟩
  have hco : 0 < Nat.card (Quotient M.components) := Nat.card_pos
  have hf := hb.cycles_eq_one hall hne
  by_contra hn
  push Not at hn
  have hv := cycles_le_half_of_no_fixed M.vertex hn
  change M.euler = _ at hG
  rw [PictureMap.euler,hf] at hG
  omega

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end
