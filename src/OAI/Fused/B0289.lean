-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0274
import OAI.Fused.B0275
import OAI.Computability.BorderVNP.CoverDeckTower
import OAI.Fused.B0175x0a
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.FinRange
import OAI.Fused.B0265
import OAI.Fused.B0104
import OAI.Fused.B0135

-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierMarkerSort
section
/-!
# Sparse histogram verification by sorted end markers

Use rows are tagged zero; each label has one end-marker row tagged one, with
a proposed position in the low bits. Padding is tagged by a separate high bit.
A single Batcher sort and local comparisons with hardwired output positions
certify all the proposed ranks simultaneously.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open VPVNP.VerifierNetwork ParseBatchVerifier ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

variable {U P : Type*} {a b : ℕ}

/-- Binary use labels followed by one guessed rank word per possible label. -/
abbrev MarkerPins (U : Type*) (a b : ℕ) := (U × Fin a) ⊕ (Fin (2^a) × Fin b)

/-- The numerical label obtained by reading the bits of one occurrence. -/
noncomputable def readLabel (z : MarkerPins U a b → Bool) (u : U) : Fin (2^a) :=
  numberWords a (fun j => z (.inl (u,j)))

private def zeroCode (w : ℕ) : Fin (2^w) := ⟨0, Nat.two_pow_pos _⟩

private noncomputable def prepare (row : Rows U (2^a) P) :
    Fin ((b+1+a)+1) → Expr (MarkerPins U a b) :=
  match row with
  | .inl u => word (.const false) (fun j => .input (.inl (u,j))) (.const false)
      (fun _ => .const false)
  | .inr (.inl i) => word (.const false) (fun j => .const ((numberWords a).symm i j)) (.const true)
      (fun j => .input (.inr (i,j)))
  | .inr (.inr _) => word (.const true) (fun j => .const ((numberWords a).symm (zeroCode a) j))
      (.const false) (fun _ => .const false)

private noncomputable def rowWord (z : MarkerPins U a b → Bool) :
    Rows U (2^a) P → Fin ((b+1+a)+1) → Bool
  | .inl u => word false (fun j => z (.inl (u,j))) false (fun _ => false)
  | .inr (.inl i) => word false ((numberWords a).symm i) true (fun j => z (.inr (i,j)))
  | .inr (.inr _) => word true ((numberWords a).symm (zeroCode a)) false (fun _ => false)

private theorem prepare_eval (row : Rows U (2^a) P) (z : MarkerPins U a b → Bool) :
    (fun j => (prepare row j).eval z) = rowWord z row := by
  rcases row with u | i | p <;> exact word_map (StatementCircuit.Expr.eval z) ..

private theorem word_size {σ : Type*} {a b : ℕ} (p m : Expr σ) (l : Fin a → Expr σ)
    (v : Fin b → Expr σ) (hp : p.size = 1) (hm : m.size = 1) (hl : ∀ i, (l i).size = 1)
    (hv : ∀ i, (v i).size = 1) (j : Fin ((b+1+a)+1)) : (word p l m v j).size = 1 := by
  have he := word_map StatementCircuit.Expr.size p l m v
  have hc : word (1 : ℕ) (fun _ : Fin a => 1) 1 (fun _ : Fin b => 1) = fun _ => 1 := by
    have hz := word_map (fun _ : Unit => (1 : ℕ)) () (fun _ : Fin a => ()) () (fun _ : Fin b => ())
    exact hz.symm
  change (StatementCircuit.Expr.size ∘ word p l m v) j = _
  rw [he, hp, hm, show StatementCircuit.Expr.size ∘ l = fun _ => 1 from funext hl,
    show StatementCircuit.Expr.size ∘ v = fun _ => 1 from funext hv, hc]

private theorem prepare_size (row : Rows U (2^a) P) (j : Fin ((b+1+a)+1)) :
    (prepare row j).size = 1 := by
  rcases row with u | i | p <;> exact word_size _ _ _ _ rfl rfl (fun _ => rfl) (fun _ => rfl) j

private theorem row_key (z : MarkerPins U a b → Bool) (row : Rows U (2^a) P) :
    value (rowWord z row) / 2^b = key (readLabel z) row := by
  rcases row with u | i | p
  · simp [rowWord, word_key, key, readLabel, numberWords]
  · simp [rowWord, word_key, key]
  · simp [rowWord, word_key, key, zeroCode]

private noncomputable def positionCheck (i : Fin (2^b)) : Expr (Pins b ((b+1+a)+1)) :=
  .or (.not (.input (i, tagPin a b))) <| every (fun j : Fin b =>
    let bit : Expr (Pins b ((b+1+a)+1)) := .input (i, positionPin a b j)
    if (numberWords b).symm i j then bit else .not bit)

private theorem positionCheck_eval (i : Fin (2^b)) (z : Pins b ((b+1+a)+1) → Bool) :
    (positionCheck i).eval z = true ↔
      z (i,tagPin a b) = true → value (fun j => z (i,positionPin a b j)) = i.val := by
  have bitCheck (j : Fin b) :
      (if (numberWords b).symm i j then (.input (i,positionPin a b j) : Expr _)
        else .not (.input (i,positionPin a b j))).eval z = true ↔
        z (i,positionPin a b j) = (numberWords b).symm i j := by
    cases (numberWords b).symm i j <;> simp [StatementCircuit.Expr.eval]
  have whole : (∀ j, z (i,positionPin a b j) = (numberWords b).symm i j) ↔
      value (fun j => z (i,positionPin a b j)) = i.val := by
    rw [← value_encode i, (value_injective b).eq_iff, funext_iff]
  cases h : z (i,tagPin a b) <;> simp [positionCheck, StatementCircuit.Expr.eval, every_eval, h, bitCheck, whole]

private theorem positionCheck_size (i : Fin (2^b)) : (positionCheck (a := a) i).size ≤ 3*b+4 := by
  apply Nat.le_trans ?_ (Nat.le_refl _)
  have hs := every_size (fun j : Fin b =>
    let bit : Expr (Pins b ((b+1+a)+1)) := .input (i,positionPin a b j)
    if (numberWords b).symm i j then bit else .not bit) 2 (fun j => by split <;> simp [StatementCircuit.Expr.size])
  dsimp [positionCheck, StatementCircuit.Expr.size] at *
  omega

variable [Fintype U] [Fintype P]

/-- The physical histogram sorting circuit checks all ranks with one sorting network. -/
noncomputable def markerFrame (layout : Fin (2^b) ≃ Rows U (2^a) P) :
    Frame (MarkerPins U a b) Unit :=
  let raw := (Frame.initial id).step (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2)
  ((phases b le_rfl raw).step positionCheck).step (fun _ => every fun i => .input i)

omit [Fintype P] in
private theorem rowFrame_eval (layout : Fin (2^b) ≃ Rows U (2^a) P) (z : MarkerPins U a b → Bool)
    (i : Fin (2^b)) (j : Fin ((b+1+a)+1)) :
    ((Frame.initial id).step (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2)).eval z (i,j) =
      rowWord z (layout i) j := by
  have hi : (Frame.initial (id : MarkerPins U a b → MarkerPins U a b)).eval z = z :=
    funext fun v => Frame.initial_eval id z v
  simpa only [Frame.step_eval, hi] using congrFun (prepare_eval (layout i) z) j

/-- The guessed words passing the sorted-row checks are exactly the true marker ranks.
The permutation argument includes every copy of a repeated use row. -/
theorem markerFrame_eval (layout : Fin (2^b) ≃ Rows U (2^a) P) (z : MarkerPins U a b → Bool) :
    (markerFrame layout).eval z () = true ↔
      ∀ i : Fin (2^a), value (fun j => z (.inr (i,j))) = markerRank (readLabel z) i := by
  let f := (Frame.initial id).step (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2)
  let s := phases b le_rfl f
  obtain ⟨π, hπ⟩ := phases_order f z
  let e := π.trans layout
  have wire (i j) : s.eval z (i,j) = rowWord z (e i) j :=
    (hπ i j).trans (rowFrame_eval layout z (π i) j)
  have hs : Monotone (fun i => key (readLabel z) (e i)) := by
    intro i j hij
    change key (readLabel z) (e i) ≤ key (readLabel z) (e j)
    rw [← row_key z (e i), ← row_key z (e j)]
    apply Nat.div_le_div_right
    have ei : rowWord z (e i) = fun v => s.eval z (i,v) := (funext (wire i)).symm
    have ej : rowWord z (e j) = fun v => s.eval z (j,v) := (funext (wire j)).symm
    rw [ei, ej]
    exact phases_monotone f z hij
  change ((s.step positionCheck).step (fun _ : Unit => every fun i => .input i)).eval z () = true ↔ _
  simp only [Frame.step_eval, every_eval, StatementCircuit.Expr.eval, positionCheck_eval]
  constructor
  · intro h i
    let u := e.symm (.inr (.inl i))
    have hu : e u = .inr (.inl i) := e.apply_symm_apply _
    have step := h u
    simp only [wire, hu, rowWord, word_tag, true_implies, word_position] at step
    exact step.trans (marker_rank_eq (readLabel z) e hs i)
  · intro h i
    rcases hi : e i with u | l | p
    · simp [wire, hi, rowWord]
    · simp only [wire, hi, rowWord, word_tag, true_implies, word_position]
      exact (h l).trans ((marker_rank_eq (readLabel z) e hs l).symm.trans
        (congrArg Fin.val (e.symm_apply_eq.mpr hi.symm)))
    · simp [wire, hi, rowWord]

omit [Fintype P] in
/-- The sole sort and all surrounding scans charge a polynomial in word width
per row. No loop over all parameters is performed for any occurrence. -/
theorem markerFrame_size (layout : Fin (2^b) ≃ Rows U (2^a) P) :
    (markerFrame layout).size ≤ 2^b * ((b+1+a+1) + b^2*(24*(b+1+a+1)+1) + (3*b+4)+2) + 1 := by
  let f := (Frame.initial id).step (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2)
  have h₁ := Frame.step_size_le (Frame.initial id) (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2) 1
    (fun ij => (prepare_size _ _).le)
  change f.size ≤ _ at h₁
  simp only [Frame.initial_size, zero_add, Fintype.card_prod, Fintype.card_fin, mul_one] at h₁
  have h₂ := phases_size b le_rfl f
  have h₃ := Frame.step_size_le (phases b le_rfl f) positionCheck (3*b+4) (fun i => positionCheck_size i)
  have h₄ := Frame.step_size_le ((phases b le_rfl f).step positionCheck) (fun _ : Unit => every fun i => .input i)
    (2 * 2^b + 1) (fun _ => every_size _ 1 (fun _ => le_rfl))
  simp only [Fintype.card_fin, Fintype.card_unit, one_mul] at h₃ h₄
  change _ ≤ _ at h₄
  exact h₄.trans (by nlinarith only [h₁,h₂,h₃])

end ParseBatchCounts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckProductKey
section
/-!
# Binary keys for sparse product-cover tables

A product residue is keyed by the concatenated canonical quaternion address
wires of its factors. Sorting records by these keys needs one row per residue
even when many binary keys do not encode a tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open BorderVNP.StackFrame

/-- Width of the ordinary binary sort key for a product residue. -/
abbrev keyWidth (q d : ℕ) := q * (width d * 3)

/-- Fixed ordering of the product factor, quaternion position, and symbol. -/
def keySlots (q d : ℕ) : Fin q × Slots (width d) ≃ Fin (keyWidth q d) :=
  let symbol : Option Bool ≃ Fin 3 :=
    (Equiv.optionCongr finTwoEquiv.symm).trans (finSuccEquiv 2).symm
  let slot := (Equiv.prodCongr (Equiv.refl (Fin (width d))) symbol).trans finProdFinEquiv
  (Equiv.prodCongr (Equiv.refl (Fin q)) slot).trans finProdFinEquiv

/-- Flattened product-address wires in numerical sort order. -/
def keyWord (q d : ℕ) (x : Fin q → Deck d) (b : Fin (keyWidth q d)) : Bool :=
  let i := (keySlots q d).symm b
  deckWires d (x i.1) i.2

@[simp] theorem keyWord_slot (q d : ℕ) (x : Fin q → Deck d) (i : Fin q) (j : Slots (width d)) :
    keyWord q d x (keySlots q d (i,j)) = deckWires d (x i) j := by simp [keyWord]

/-- A sparse numerical key directly readable from the quaternion wires. -/
noncomputable def productKey (q d : ℕ) : (Fin q → Deck d) ↪ Fin (2^(keyWidth q d)) where
  toFun x := ParseBatchCounts.numberWords _ (keyWord q d x)
  inj' := by
    intro x y h
    have hword := (ParseBatchCounts.numberWords _).injective h
    funext i
    apply deckWires_injective
    funext j
    simpa using congrFun hword (keySlots q d (i,j))

@[simp] theorem encode_productKey (q d : ℕ) (x : Fin q → Deck d) :
    (ParseBatchCounts.numberWords _).symm (productKey q d x) = keyWord q d x := by
  exact (ParseBatchCounts.numberWords _).symm_apply_apply _

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckGreedy
section
/-!
# Completing a deterministic deck translation down the tower

At each level the procedure chooses the first child minimizing the exact
histogram score. At the final level conditioning on the chosen residue is
conditioning on the translation itself. The resulting translation therefore
has no larger squared-deviation increment than the initial conditional mean.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

private theorem product_reduce_self (q l : ℕ) (x : Fin q → Deck l) :
    productReduction q (le_rfl : l ≤ l) x = x := by
  funext i
  change deckReduction le_rfl (x i) = x i
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective _ (x i)
  rw [← hg]
  rfl

private theorem self_mean (q l : ℕ) (f : (Fin q → Deck l) → ℚ) (x : Fin q → Deck l) :
    CoverDeck.residueMean (productReduction q (le_rfl : l ≤ l)) f x = f x := by
  have he : CoverDeck.fiber (productReduction q (le_rfl : l ≤ l)) x = {x} := by
    ext y
    simp [CoverDeck.fiber,product_reduce_self]
  simp [CoverDeck.residueMean,CoverDeck.histogram,he]

/-- Ascending canonical quaternion-address order breaks ties at every level. -/
noncomputable def digitChildren (q d : ℕ) (v : Fin q → Deck d) : List (Fin q → Deck (d+1)) :=
  letI := LinearOrder.lift' (AddressCircuit.productKey q (d+1)) (AddressCircuit.productKey q (d+1)).injective
  (CoverDeck.fiber (productReduction q (Nat.le_succ d)) v).sort

/-- Resolve `k` successive translation digits, retaining the selected
parent residue between steps. -/
noncomputable def refineDigits {B : Type*} [Fintype B] (q d l : ℕ)
    (prior candidate : B → (Fin q → Deck l) → ℚ) (mean : B → ℚ) (start : Fin q → Deck d) :
    (k : ℕ) → d+k ≤ l → Option (Fin q → Deck (d+k))
  | 0, _ => some start
  | k+1, hk => (refineDigits q d l prior candidate mean start k (by omega)).bind fun v =>
    CoverDeck.chooseResidue (CoverDeck.conditionalScore (productReduction q hk) prior candidate mean)
      (digitChildren q (d+k) v)

private theorem resolve_mean {B : Type*} [Fintype B] (q d l : ℕ)
    (prior candidate : B → (Fin q → Deck l) → ℚ) (mean : B → ℚ) (start : Fin q → Deck d)
    (k : ℕ) (hk : d+k ≤ l) :
    ∃ v, refineDigits q d l prior candidate mean start k hk = some v ∧
      CoverDeck.residueMean (productReduction q hk) (CoverDeck.increment prior candidate mean) v ≤
      CoverDeck.residueMean (productReduction q (show d ≤ l by omega))
        (CoverDeck.increment prior candidate mean) start := by
  induction k with
  | zero => exact ⟨start,rfl,le_rfl⟩
  | succ k ih =>
    obtain ⟨v,hv,hprior⟩ := ih (by omega)
    have hlist (w) : w ∈ digitChildren q (d+k) v ↔
        productReduction q (Nat.le_succ (d+k)) w = v := by
      simp [digitChildren,CoverDeck.fiber]
    obtain ⟨u,hu,_,hule⟩ := choose_product_digit q (d+k) l hk prior candidate mean
      v (digitChildren q (d+k) v) hlist
    exact ⟨u, by rw [refineDigits,hv,Option.bind_some]; exact hu, hule.trans hprior⟩

/-- Resolving every remaining digit returns an actual translation whose
unconditional increment in the selected placement meets the original
conditional bound. -/
theorem refineDigits_complete {B : Type*} [Fintype B] (q d k : ℕ)
    (prior candidate : B → (Fin q → Deck (d+k)) → ℚ) (mean : B → ℚ)
    (start : Fin q → Deck d) :
    ∃ v, refineDigits q d (d+k) prior candidate mean start k le_rfl = some v ∧
      CoverDeck.increment prior candidate mean v ≤
      CoverDeck.residueMean (productReduction q (show d ≤ d+k by omega))
        (CoverDeck.increment prior candidate mean) start := by
  obtain ⟨v,hv,h⟩ := resolve_mean q d (d+k) prior candidate mean start k le_rfl
  exact ⟨v,hv,by rwa [self_mean] at h⟩

/-- The level-one starting residue is unique, so the fully resolved translation
meets the expectation over all product deck translations. -/
theorem refineDigits_uniform {B : Type*} [Fintype B] (q k : ℕ)
    (prior candidate : B → (Fin q → Deck (1+k)) → ℚ) (mean : B → ℚ) :
    ∃ v, refineDigits q 1 (1+k) prior candidate mean 1 k le_rfl = some v ∧
      CoverDeck.increment prior candidate mean v ≤
        (∑ h, CoverDeck.increment prior candidate mean h) / Fintype.card (Fin q → Deck (1+k)) := by
  have hroot (v : Deck 1) : v = 1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ v
    exact (QuotientGroup.eq_one_iff _).mpr g.property
  have hπ (h : Fin q → Deck (1+k)) : productReduction q (show 1 ≤ 1+k by omega) h = 1 :=
    funext fun i => hroot _
  obtain ⟨v,hv,h⟩ := refineDigits_complete q 1 k prior candidate mean 1
  exact ⟨v,hv,by simpa [CoverDeck.residueMean,CoverDeck.histogram,CoverDeck.fiber,hπ] using h⟩

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckChildFrames
section
/-!
# Listing the children of a dynamically supplied product-cover residue

One shared literal test identifies each possible parent in the public table.
The second gate layer reads the addresses of that parent's children in
ascending canonical order. The number of tests is the number of actual
parent tiles, independently of the ambient binary key space.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)
open VPVNP.VerifierMachineDecode
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Number of children of any parent at the given level. -/
noncomputable def childCount (q d : ℕ) :=
  (CoverDeck.fiber (productReduction q (Nat.le_succ d)) 1).card

/-- The first quotient layer may be smaller than later layers. Every layer
used in digit refinement has at most this fixed number of children. -/
theorem childCount_le (q d : ℕ) (hd : 1 ≤ d) : childCount q d ≤ 7^(3*q) := by
  rcases d with _ | _ | d
  · omega
  · have h := Finset.card_le_univ (CoverDeck.fiber (productReduction q (Nat.le_succ 1)) 1)
    simp only [Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card (α := Deck _),deck_card] at h
    exact h.trans ((Nat.pow_le_pow_left tileCount_two_bounds.2 q).trans_eq (pow_mul ..).symm)
  · exact (product_children_card q d 1).le

/-- The fiber over the identity contains the identity. -/
theorem childCount_pos (q d : ℕ) : 0 < childCount q d := by
  exact Finset.card_pos.mpr ⟨1,by simp [CoverDeck.fiber]⟩

/-- The ordered child list has the same length at each parent. -/
theorem digitChildren_length (q d : ℕ) (u : Fin q → Deck d) :
    (digitChildren q d u).length = childCount q d := by
  simpa [digitChildren,childCount] using
    CoverDeck.fiber_card_eq_kernel _ (productReduction_surjective q (Nat.le_succ d)) u

/-- The child with a specified position in the ordered list. -/
noncomputable def childAt (q d : ℕ) (u : Fin q → Deck d) (j : Fin (childCount q d)) :
    Fin q → Deck (d+1) := (digitChildren q d u)[j.val]'(by rw [digitChildren_length]; exact j.isLt)

theorem childAt_list (q d : ℕ) (u : Fin q → Deck d) :
    List.ofFn (childAt q d u) = digitChildren q d u := by
  apply List.ext_getElem (by simp [digitChildren_length])
  intros
  simp [childAt]

private def parentTest (q d : ℕ) (u : Fin q → Deck d) :=
  matchAt (keyWidth q d) 0 (List.ofFn (keyWord q d u))

private theorem parentTest_eval (q d : ℕ) (u v : Fin q → Deck d) :
    (parentTest q d v).eval (keyWord q d u) = decide (u = v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [parentTest,eval_matchAt_drop,Nat.zero_le,List.drop_zero,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨t,ht⟩
    have hlen := congrArg List.length ht
    simp only [List.length_append,List.length_ofFn] at hlen
    have hempty : t = [] := List.length_eq_zero_iff.mp (by omega)
    have hw := List.ofFn_injective (by simpa [hempty] using ht)
    apply (productKey q d).injective
    exact congrArg (ParseBatchCounts.numberWords _) hw
  · rintro rfl
    exact ⟨[],by simp⟩

private noncomputable def parentFlags (q d : ℕ) : Frame (Fin (keyWidth q d)) (Fin q → Deck d) :=
  (Frame.initial id).step (parentTest q d)

private theorem parentFlags_size (q d : ℕ) : (parentFlags q d).size ≤
    Fintype.card (Fin q → Deck d) * (3 * keyWidth q d + 1) := by
  apply (Frame.step_size_le (Frame.initial id) (parentTest q d) _ ?_).trans_eq (Nat.zero_add _)
  intro u
  simpa [parentTest] using size_matchAt (keyWidth q d) 0 (List.ofFn (keyWord q d u))

/-- Shared parent equality tests followed by hardwired table reads. -/
noncomputable def childrenFrame (q d : ℕ) :
    Frame (Fin (keyWidth q d)) (Fin (childCount q d) × Fin (keyWidth q (d+1))) :=
  (parentFlags q d).step fun p =>
    StatementCircuit.table (fun u => keyWord q (d+1) (childAt q d u p.1) p.2)
      StatementCircuit.Expr.input true

/-- On canonical product-address wires, every output row is the indicated
child of the supplied parent. -/
theorem childrenFrame_eval (q d : ℕ) (u : Fin q → Deck d) (j : Fin (childCount q d))
    (b : Fin (keyWidth q (d+1))) :
    (childrenFrame q d).eval (keyWord q d u) (j,b) = keyWord q (d+1) (childAt q d u j) b := by
  rw [childrenFrame,Frame.step_eval]
  have hf (v : Fin q → Deck d) :
      (StatementCircuit.Expr.input v).eval ((parentFlags q d).eval (keyWord q d u)) = decide (u=v) := by
    have hid : (Frame.initial id).eval (keyWord q d u) = keyWord q d u :=
      funext (Frame.initial_eval id (keyWord q d u))
    simpa [parentFlags,StatementCircuit.Expr.eval,hid] using parentTest_eval q d u v
  simpa using StatementCircuit.eval_table ((parentFlags q d).eval (keyWord q d u))
    (fun v => keyWord q (d+1) (childAt q d v j) b) StatementCircuit.Expr.input u hf true

/-- The table circuit has linear cost in the actual number of parents at
fixed output arity and key width. -/
theorem childrenFrame_size (q d : ℕ) : (childrenFrame q d).size ≤
    Fintype.card (Fin q → Deck d) * (3 * keyWidth q d + 1) +
    (childCount q d * keyWidth q (d+1)) * (Fintype.card (Fin q → Deck d) * 4 + 1) := by
  unfold childrenFrame
  have h := Frame.step_size_le (parentFlags q d)
    (fun (p : Fin (childCount q d) × Fin (keyWidth q (d+1))) =>
      StatementCircuit.table (fun u => keyWord q (d+1) (childAt q d u p.1) p.2)
        StatementCircuit.Expr.input true) _ (fun _ => StatementCircuit.size_table_le _ _ _ 1 (fun _ => le_rfl))
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  exact h.trans (Nat.add_le_add_right (parentFlags_size q d) _)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckChoice
section
/-! # First minimizing child in a batch of unsigned exact scores -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckChoice

open VPVNP.VerifierNetwork ParseBatchVerifier ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m w : ℕ}

/-- Earlier candidates must be strictly more expensive. Later candidates may tie. -/
def wins (i : Fin m) : Expr (Fin m × Fin w) := every (fun j : Fin m =>
  if j < i then .not (leExpr (fun k => (j,k)) (fun k => (i,k)))
  else leExpr (fun k => (i,k)) (fun k => (j,k)))

/-- One-hot first-minimum selector with the original list order for ties. -/
noncomputable def firstMin (m w : ℕ) : Frame (Fin m × Fin w) (Fin m) :=
  (Frame.initial id).step wins

theorem firstMin_size (m w : ℕ) : (firstMin m w).size ≤ m * ((15*w+3)*m+1) := by
  apply (Frame.step_size_le _ _ ((15*w+3)*m+1) ?_).trans (by simp)
  intro i
  apply every_size _ (15*w+2)
  intro j
  split <;> simp [StatementCircuit.Expr.size, leExpr_size]

/-- The selector agrees with the manuscript's first-minimum list routine, including ties. -/
theorem firstMin_eval (z : Fin m × Fin w → Bool) (i : Fin m) :
    (firstMin m w).eval z i = true ↔ (List.finRange m).argmin (fun l => value (fun d => z (l,d))) = some i := by
  let f (j : Fin m) := value (fun d => z (j,d))
  have hi : (Frame.initial (id : Fin m × Fin w → _)).eval z = z := funext (Frame.initial_eval id z)
  have check (j : Fin m) :
      ((if j < i then StatementCircuit.Expr.not (leExpr (fun d : Fin w => (j,d)) (fun d => (i,d)))
        else leExpr (fun d => (i,d)) (fun d => (j,d)))).eval z = true ↔
      if j < i then f i < f j else f i ≤ f j := by
    by_cases h : j < i <;> simp [h, StatementCircuit.Expr.eval, leExpr_eval, f, Function.comp_def]
  simp only [firstMin, Frame.step_eval, hi, wins, every_eval, check, List.argmin_eq_some_iff,
    List.mem_finRange, true_and, true_implies, List.idxOf_finRange]
  change (∀ j, if j < i then f i < f j else f i ≤ f j) ↔
    (∀ j, f i ≤ f j) ∧ ∀ j, f j ≤ f i → i.val ≤ j.val
  constructor
  · intro h
    constructor
    · intro j
      by_cases hji : j < i
      · exact (show f i < f j by simpa [hji] using h j).le
      · simpa [hji] using h j
    · intro j hj
      by_contra! hji
      have hlt : j < i := hji
      exact (not_lt_of_ge hj) (by simpa [hlt] using h j)
  · rintro ⟨hm,ht⟩ j
    by_cases hji : j < i
    · rw [ite_eq_left hji]
      exact lt_of_not_ge (fun h => hji.not_ge (ht j h))
    · simpa [hji] using hm j

/-- Applying a function to an ordered child list commutes with choosing its minimum,
when the compared scores are transported exactly. -/
theorem argmin_map {T S : Type*} [LinearOrder S] (g : Fin m → T) (s : T → S) :
    (List.ofFn g).argmin s = ((List.finRange m).argmin (s ∘ g)).map g := by
  have aux (l : List (Fin m)) : (l.map g).argmin s = (l.argmin (s ∘ g)).map g := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.argmin_cons, ih, List.argmin_cons]
      cases l.argmin (s ∘ g) with
      | none => rfl
      | some b =>
        simp only [Option.map_some, Function.comp_apply]
        split <;> rfl
  simpa [List.finRange, List.map_ofFn, Function.comp_def] using aux (List.finRange m)

/-- Identical weak orders, including ties, give the same first list minimum. -/
theorem argmin_congr {T R S : Type*} [LinearOrder R] [LinearOrder S]
    (a : T → R) (b : T → S) (h : ∀ i j, a i ≤ a j ↔ b i ≤ b j) (l : List T) :
    l.argmin a = l.argmin b := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.argmin_cons, List.argmin_cons, ih]
    cases l.argmin b with
    | none => rfl
    | some j =>
      change (if a j < a v then some j else some v) = if b j < b v then some j else some v
      have hlt : a j < a v ↔ b j < b v := by simpa only [not_le] using (h v j).not
      simp only [hlt]

end PackedDeckChoice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryOutputModel
section
/-! # Geometry output addresses and word order

Geometry frames name bits from high to low. The literal output directory names the
validity wire first, then all word bits from low to high, as consumed by the packer.
The same gate valuation supplies both the validity check and the complete word array.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VPVNP.BurstRAM GeometryFrameEncoding DiagonalResidueRAM

variable {σ : Type*} {o b w u v : ℕ}

/-- Output references grouped by word, in the order consumed by the RAM packer. -/
private def refChunks (t : Table σ o b) : List (List (Ref Bool σ t.size)) :=
  List.ofFn fun i => (List.ofFn (t.bit i)).reverse

/-- Read a geometry reference after executing the one shared gate program. -/
private def readBit (t : Table σ o b) (x : σ → Bool) (r : Ref Bool σ t.size) : Bool :=
  r.read id x (t.program.run x)

/-- The valid flag read by the native output guard. -/
def validBit (t : Table σ o b) (x : σ → Bool) : Bool := readBit t x t.valid

/-- Actual low-to-high output digits, with a separate list for each word. -/
def chunks (t : Table σ o b) (x : σ → Bool) : List (List Bool) :=
  (refChunks t).map (List.map (readBit t x))

@[simp] theorem chunks_length (t : Table σ o b) (x : σ → Bool) : (chunks t x).length = o := by
  simp [chunks,refChunks]

/-- Each chunk is the reverse of the named geometry wires for that word. -/
theorem chunk_eq (t : Table σ o b) (x : σ → Bool) (i : Fin o) :
    (chunks t x)[i.val]'(by simp) =
      (List.ofFn fun j => (t.bit i j).read id x (t.program.run x)).reverse := by
  simp [chunks,refChunks,readBit,List.map_reverse, List.map_ofFn, Function.comp_def]

/-- All output chunks have the frame's specified bit width, including width zero. -/
theorem chunk_width (t : Table σ o b) (x : σ → Bool) (bits : List Bool)
    (h : bits ∈ chunks t x) : bits.length = b := by
  obtain ⟨_,hr,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  simp

/-- Reversing the named wires changes an MSB-first word into its LSB-first
representation with the identical natural value. -/
theorem value_reverse_ofFn (bits : Fin b → Bool) :
    TapeWord.value (List.ofFn bits).reverse = ParseBatchSort.value bits := by
  induction b with
  | zero => simp [TapeWord.value,ParseBatchSort.value]
  | succ b ih =>
    rw [List.ofFn_succ,List.reverse_cons,TapeWord.value_append,ParseBatchSort.value,ih]
    simp [TapeWord.value, Nat.mul_comm, Nat.add_comm]

/-- The packed RAM word has the same numerical value as the original geometry word. -/
theorem chunk_value (t : Table σ o b) (x : σ → Bool) (i : Fin o) :
    TapeWord.value ((chunks t x)[i.val]'(by simp)) =
      ParseBatchSort.value (fun j => (t.bit i j).read id x (t.program.run x)) := by
  rw [chunk_eq,value_reverse_ofFn]

/-- On a compiled geometry frame this is exactly the validity flag of the original circuit. -/
theorem compiled_valid {τ : Type*} [Fintype σ] (f : VerifierNetwork.Frame σ (Outputs o b))
    (pins : σ → τ ⊕ Bool) (x : τ → Bool) :
    validBit (compile f pins) x = f.eval (fun j => (pins j).elim x id) (.inr ()) :=
  valid_eval f pins x

/-- The packed output of a compiled frame gives its original MSB-first numerical word. -/
theorem compiled_chunk_value {τ : Type*} [Fintype σ] (f : VerifierNetwork.Frame σ (Outputs o b))
    (pins : σ → τ ⊕ Bool) (x : τ → Bool) (i : Fin o) :
    TapeWord.value ((chunks (compile f pins) x)[i.val]'(by simp)) =
      ParseBatchSort.value (fun j => f.eval (fun a => (pins a).elim x id) (.inl (i,j))) := by
  rw [chunk_value]
  exact congrArg ParseBatchSort.value (funext fun j => bit_eval f pins i j x)

/-- Address/bit pairs expected by the native indirect-gather loop, excluding the validity flag. -/
def outputPairs (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b) (x : Fin u ⊕ Fin v → Bool) :
    List (ℕ × Bool) :=
  (refChunks t).flatten.map fun r => (address base r, readBit t x r)

/-- Literal address table. Its contents depend only on the compiled circuit and its base. -/
def referenceWords (w base : ℕ) (t : Table (Fin u ⊕ Fin v) o b) : List (Word w) :=
  word w (address base t.valid) :: (refChunks t).flatten.map (word w ∘ address base)

private theorem ref_count (t : Table σ o b) : (refChunks t).flatten.length = o*b := by
  rw [List.length_flatten]
  simp [refChunks, List.map_ofFn, Function.comp_def,List.ofFn_const]

@[simp] theorem referenceWords_length (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b) :
    (referenceWords w base t).length = o*b+1 := by simp only [referenceWords,List.length_cons,List.length_map,ref_count]

@[simp] theorem outputPairs_length (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u ⊕ Fin v → Bool) : (outputPairs base t x).length = o*b := by
  simp only [outputPairs,List.length_map,ref_count]

/-- The bit stream gathered through the directory is the concatenation of the packed chunks. -/
theorem outputPairs_bits (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b) (x : Fin u ⊕ Fin v → Bool) :
    (outputPairs base t x).map Prod.snd = (chunks t x).flatten := by
  simp only [outputPairs,List.map_map, Function.comp_def, List.map_flatten, chunks]

/-- Every selected output points into the finite valuation bank, including repeated references. -/
theorem outputPairs_address_lt (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u ⊕ Fin v → Bool) (p : ℕ × Bool) (hp : p ∈ outputPairs base t x) :
    p.1 < gateBase base u v + t.size := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
  exact address_lt base r

/-- The actual literal words and the gate-memory invariant supply the guard operand and
the complete indirect address/bit stream required by the native output reader. -/
theorem references_loaded (base ptr : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u → Bool) (y : Fin v → Bool) (m : Memory w)
    (advice : Words m ptr (referenceWords w base t))
    (run : Knows base x y (t.program.run (Sum.elim x y)) m)
    (fit : gateBase base u v + t.size ≤ 2^w) :
    m ptr = word w (address base t.valid) ∧
      m (address base t.valid) = wordBit w (validBit t (Sum.elim x y)) ∧
      sourcesAt m (ptr+1) (outputPairs base t (Sum.elim x y)) := by
  change Words m ptr ([word w (address base t.valid)] ++ _) at advice
  obtain ⟨first,rest⟩ := advice.append
  refine ⟨by simpa using first ⟨0, by simp⟩,run t.valid,?_⟩
  apply sourcesAt_of_words
  · simpa only [outputPairs,List.map_map,Function.comp_def,List.length_singleton] using rest
  · intro pair hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨(address_lt base r).trans_le fit, run r⟩

end GeometryOutput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchLookupFrame
section
/-! # Shared Boolean circuit for simultaneous reads

The sort reads address bits followed by a table/read tag and a suffix. The
adjacent check reads these same physical wires after sorting. The optional
payload positions in the suffix may omit the request number and other tie breakers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort

/-- Physical positions of the high field of a packed word. -/
def highPin (w : ℕ) : {a : ℕ} → Fin a → Fin (w+a)
  | 0, i => i.elim0
  | _+1, i => Fin.cases 0 (fun j => (highPin w j).succ) i

/-- Physical positions of the low field after skipping the high field. -/
def lowPin {w : ℕ} : (a : ℕ) → Fin w → Fin (w+a)
  | 0, j => j
  | a+1, j => (lowPin a j).succ

private theorem repack {w a : ℕ} (z : Fin (w+a) → Bool) :
    prepend (z ∘ highPin w) (z ∘ lowPin a) = z := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [prepend, highPin]
    · change (Fin.cons (α := fun _ => Bool) _ (prepend (fun j => z ((highPin w j).succ))
        (fun j => z ((lowPin a j).succ)))) j.succ = _
      rw [Fin.cons_succ]
      exact congrFun (ih (z ∘ Fin.succ)) j

/-- Decode a designated subset of the low-field pins after the address and tag. -/
def selectedPayload {p w : ℕ} (a : ℕ) (pick : Fin p → Fin w) (z : Fin ((w+1)+a) → Bool) :
    Fin p → Bool := fun j => z (lowPin a (pick j).succ)

/-- Reading the physical slice pins recovers the decoder used to prove lookup correctness. -/
theorem row_from_pins {a p w : ℕ} (pick : Fin p → Fin w) (z : Fin ((w+1)+a) → Bool) :
    fromWord w (selectedPayload a pick) z =
      ⟨value (z ∘ highPin (w+1)), z (lowPin a 0), selectedPayload a pick z⟩ := by
  let tag := z (lowPin a 0)
  let address := z ∘ highPin (w+1)
  let tail := fun j : Fin w => z (lowPin a j.succ)
  have hz : bits address tag tail = z := by
    have ht : Fin.cons tag tail = z ∘ lowPin a := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    rw [bits, ht]
    exact repack z
  simpa only [hz] using fromWord_bits (selectedPayload a pick) address tag tail

variable {σ : Type*} [Fintype σ] {b a w p : ℕ}

/-- Sort and check all rows, selecting payload pins inside the low field. -/
noncomputable def lookupFrame (f : Frame σ (Pins b ((w+1)+a))) (pick : Fin p → Fin w) :
    Frame σ Unit :=
  adjacentFrame (phases b le_rfl f) (fun i j => (i, highPin (w+1) j))
    (fun i => (i, lowPin a 0)) (fun i j => (i, lowPin a (pick j).succ))

/-- The actual sorted circuit accepts exactly the prescribed table reads, in their original
positions. The only inputs are the table data and requests, including proposed values. -/
theorem lookupFrame_eval (f : Frame σ (Pins b ((w+1)+a))) (pick : Fin p → Fin w)
    (x : σ → Bool) (table : ℕ → Option (Fin p → Bool))
    (ht : TableSpec table (fun i => fromWord w (selectedPayload a pick) (fun j => f.eval x (i,j)))) :
    (lookupFrame f pick).eval x () = true ↔ ∀ i,
      table (value (fun j => f.eval x (i,highPin (w+1) j))) =
        some (fun j => f.eval x (i,lowPin a (pick j).succ)) := by
  rw [lookupFrame, adjacentFrame_eval]
  have hrows : pinRows (fun i j => (i, highPin (w+1) j)) (fun i => (i, lowPin a 0))
      (fun i j => (i, lowPin a (pick j).succ)) ((phases b le_rfl f).eval x) =
      fun i => fromWord w (selectedPayload a pick) (fun j => (phases b le_rfl f).eval x (i,j)) := by
    funext i
    rw [row_from_pins]
    rfl
  rw [hrows, checks_after_sort_iff f x w (selectedPayload a pick) table ht]
  simp only [row_from_pins, Function.comp_def]
  rfl

/-- Explicit gate cost of the complete sort, physical slice comparisons, and final conjunction. -/
theorem lookupFrame_size (f : Frame σ (Pins b ((w+1)+a))) (pick : Fin p → Fin w) :
    (lookupFrame f pick).size ≤ f.size + b^2 * (2^b*(24*((w+1)+a)+1)) +
      2^b*(10*(a+p)+11)+2 := by
  apply (adjacentFrame_size _ _ _ _).trans
  have h := phases_size b le_rfl f
  omega

end ParseBatchLookup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistogramWords
section
/-! # Packing a bucket-sort record and its stable return address -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort

variable {α β : Type*} {k b w : ℕ}

/-- The high and low bit fields commute with evaluating or renaming every bit. -/
theorem prepend_map (f : α → β) (a : Fin k → α) (v : Fin w → α) :
    f ∘ prepend a v = prepend (f ∘ a) (f ∘ v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simpa [prepend, Function.comp_def] using congrFun (ih (fun i => a i.succ)) j

/-- Selecting a high-field bit in a packed word returns the chosen input bit. -/
@[simp] theorem prepend_high (a : Fin k → α) (v : Fin w → α) (j : Fin k) :
    prepend a v (highPin w j) = a j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.cases rfl (fun l => ?_) j
    simpa [prepend, highPin] using ih (fun i => a i.succ) l

/-- Selecting a low-field bit in a packed word returns the chosen input bit. -/
@[simp] theorem prepend_low (a : Fin k → α) (v : Fin w → α) (j : Fin w) :
    prepend a v (lowPin k j) = v j := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [prepend, lowPin] using ih (fun i => a i.succ)

/-- Sort key, query tag, original ordinal, and unsigned weight. -/
def record (address : Fin k → α) (query : α) (ordinal : Fin b → α) (weight : Fin w → α) :
    Fin (((w+b)+1)+k) → α := bits address query (prepend ordinal weight)

/-- Pin occupied by an address bit in a record. -/
def addressPin (b w : ℕ) (i : Fin k) : Fin (((w+b)+1)+k) := highPin ((w+b)+1) i

/-- Pin occupied by an ordinal bit in a record. -/
def ordinalPin (k w : ℕ) (i : Fin b) : Fin (((w+b)+1)+k) := lowPin k (highPin w i).succ

/-- Pin occupied by a weight bit in a record. -/
def weightPin (k b : ℕ) (i : Fin w) : Fin (((w+b)+1)+k) := lowPin k (lowPin b i).succ

@[simp] theorem record_address (a : Fin k → α) (q : α) (o : Fin b → α) (v : Fin w → α) (i : Fin k) :
    record a q o v (addressPin b w i) = a i := by simp [record, bits, addressPin]

@[simp] theorem record_ordinal (a : Fin k → α) (q : α) (o : Fin b → α) (v : Fin w → α) (i : Fin b) :
    record a q o v (ordinalPin k w i) = o i := by simp [record, bits, ordinalPin]

@[simp] theorem record_weight (a : Fin k → α) (q : α) (o : Fin b → α) (v : Fin w → α) (i : Fin w) :
    record a q o v (weightPin k b i) = v i := by simp [record, bits, weightPin]

/-- Evaluating a physical record evaluates each field separately. -/
theorem record_map (f : α → β) (a : Fin k → α) (q : α) (o : Fin b → α) (v : Fin w → α) :
    f ∘ record a q o v = record (f ∘ a) (f q) (f ∘ o) (f ∘ v) := by
  simp only [record, bits, prepend_map, Fin.comp_cons]

/-- Every pin belongs to one of the original fields, including the tag. -/
theorem record_const (x : α) :
    record (fun _ : Fin k => x) x (fun _ : Fin b => x) (fun _ : Fin w => x) = fun _ => x :=
  (record_map (fun _ : Unit => x) (fun _ => ()) () (fun _ => ()) (fun _ => ())).symm

/-- The high field of a return record is its original ordinal. -/
theorem ordinal_of_return (o : Fin b → Bool) (v : Fin w → Bool) :
    value (prepend o v) / 2^w = value o := by
  rw [value_prepend, Nat.mul_comm (value o), Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (value_lt _), Nat.add_zero]

end PackedHistogram

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchKeyPins
section
/-! # Physical pins of concatenated binary keys -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

/-- Pointwise functions commute with binary field concatenation. -/
theorem map_prepend {α β : Type*} {a w : ℕ} (f : α → β)
    (high : Fin a → α) (low : Fin w → α) :
    f ∘ prepend high low = prepend (f ∘ high) (f ∘ low) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (ih (fun k => high k.succ)) j

/-- Pointwise evaluation commutes with packing all three fields. -/
theorem map_bits {α β : Type*} {a w : ℕ} (f : α → β) (high : Fin a → α) (tag : α)
    (low : Fin w → α) : f ∘ bits high tag low = bits (f ∘ high) (f tag) (f ∘ low) := by
  simp only [bits, map_prepend]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- The physical high-field pins are a left inverse to packing the high field. -/
theorem high_prepend {α : Type*} {a w : ℕ} (high : Fin a → α) (low : Fin w → α) :
    prepend high low ∘ highPin w = high := by
  induction a with
  | zero => exact Subsingleton.elim ..
  | succ a ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (ih (fun k => high k.succ)) j

/-- The physical low-field pins are a left inverse to packing the low field. -/
theorem low_prepend {α : Type*} {a w : ℕ} (high : Fin a → α) (low : Fin w → α) :
    prepend high low ∘ lowPin a = low := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext j
    exact congrFun (ih (fun k => high k.succ)) j

/-- All payload pins of a packed record read its original payload. -/
theorem selectedPayload_bits {a w : ℕ} (address : Fin a → Bool) (tag : Bool)
    (payload : Fin w → Bool) : selectedPayload a id (bits address tag payload) = payload := by
  funext j
  exact congrFun (low_prepend address (Fin.cons tag payload)) j.succ

/-- Every position of a concatenation has either a high-field or a low-field source. -/
theorem forall_prepend {α : Type*} {a w : ℕ} (P : α → Prop)
    (high : Fin a → α) (low : Fin w → α) (hh : ∀ i, P (high i)) (hl : ∀ j, P (low j)) :
    ∀ k, P (prepend high low k) := by
  induction a with
  | zero => exact hl
  | succ a ih => exact Fin.cases (hh 0) (ih (fun k => high k.succ) (fun k => hh k.succ))

end ParseBatchLookup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchTwoReads
section
/-! # Two simultaneous child reads per preorder row

Each physical slot carries a table entry or one of the two proposed child
records. Inactive and padding slots repeat a table entry, introducing no
additional choices. A single Batcher sort and adjacent scan checks all reads.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TwoReads

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort BorderVNP.ParseBatchLookup
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {ι : Type*} {J a p : ℕ}

/-- Live fields for the table value and two requested address/value pairs per row. -/
structure Columns (ι : Type*) (J a p : ℕ) where
  /-- Table row payload. -/
  table : Fin J → Fin p → Expr ι
  /-- Only binary productions issue child reads. -/
  active : Fin J → Expr ι
  /-- The two child addresses, encoded most significant bit first. -/
  address : Fin J → Bool → Fin a → Expr ι
  /-- The depth and state requested at each child. -/
  payload : Fin J → Bool → Fin p → Expr ι

/-- The payload returned by a simultaneous read must equal the proposed payload.
An out-of-range address has no row that could satisfy this condition. -/
def Checks (c : Columns ι J a p) (z : ι → Bool) : Prop :=
  ∀ u side, (c.active u).eval z = true → ∃ v : Fin J,
    v.val = value (fun k => (c.address u side k).eval z) ∧
      (fun k => (c.table v k).eval z) = fun k => (c.payload u side k).eval z

/-- Number of Batcher address bits needed for the table and both reads. -/
def sortBits (J : ℕ) := Nat.clog 2 (3*J)

private def index (hJ : 0 < J) (lane : Fin (2^(sortBits J))) : Fin J :=
  ⟨lane.val % J, Nat.mod_lt _ hJ⟩

private def side (J : ℕ) (lane : Fin (2^(sortBits J))) : Option Bool :=
  if lane.val / J = 1 then some false else if lane.val / J = 2 then some true else none

private def position (u : Fin J) (t : Fin 3) : Fin (2^(sortBits J)) :=
  ⟨t.val*J+u.val, lt_of_lt_of_le (by have := t.isLt; have := u.isLt; nlinarith) (Nat.le_pow_clog (by decide) _)⟩

private theorem index_position (hJ : 0 < J) (u : Fin J) (t : Fin 3) : index hJ (position u t) = u := by
  apply Fin.ext
  simp only [index, position, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]

private theorem side_position (hJ : 0 < J) (u : Fin J) (t : Fin 3) :
    side J (position u t) = if t.val = 1 then some false else if t.val = 2 then some true else none := by
  simp [side, position, Nat.mul_comm t.val J, Nat.mul_add_div hJ, Nat.div_eq_of_lt u.isLt]

private def tableAt (c : Columns ι J a p) (z : ι → Bool) (k : ℕ) : Option (Fin p → Bool) :=
  if h : k < J then some (fun j => (c.table ⟨k,h⟩ j).eval z) else none

private theorem tableAt_iff (c : Columns ι J a p) (z : ι → Bool) (k : ℕ) (out : Fin p → Bool) :
    tableAt c z k = some out ↔ ∃ v : Fin J, v.val = k ∧ (fun j => (c.table v j).eval z) = out := by
  constructor
  · unfold tableAt
    split
    · intro he; exact ⟨_,rfl,Option.some.inj he⟩
    · simp
  · rintro ⟨v,rfl,rfl⟩
    simp [tableAt, v.isLt]

private def tableRow (c : Columns ι J a p) (z : ι → Bool) (u : Fin J) : Row (Fin p → Bool) :=
  ⟨u.val, false, fun k => (c.table u k).eval z⟩

private def childRow (c : Columns ι J a p) (z : ι → Bool) (u : Fin J) (s : Bool) : Row (Fin p → Bool) :=
  ⟨value (fun k => (c.address u s k).eval z), true, fun k => (c.payload u s k).eval z⟩

private def row (hJ : 0 < J) (c : Columns ι J a p) (z : ι → Bool) (lane : Fin (2^(sortBits J))) :
    Row (Fin p → Bool) :=
  let u := index hJ lane
  match side J lane with
  | none => tableRow c z u
  | some s => if (c.active u).eval z then childRow c z u s else tableRow c z u

private theorem spec (hJ : 0 < J) (c : Columns ι J a p) (z : ι → Bool) :
    TableSpec (tableAt c z) (row hJ c z) := by
  constructor
  · intro lane
    cases hs : side J lane with
    | none => simp [row, hs, tableAt, tableRow, (index hJ lane).isLt]
    | some s =>
      cases ha : (c.active (index hJ lane)).eval z <;>
        simp [row, hs, ha, tableAt, tableRow, childRow, (index hJ lane).isLt]
  · intro k val hv
    obtain ⟨u,hu,_⟩ := (tableAt_iff c z k val).mp hv
    refine ⟨position u 0, ?_⟩
    simpa [row, index_position, side_position hJ, tableRow] using hu

private theorem rows_check_iff (hJ : 0 < J) (c : Columns ι J a p) (z : ι → Bool) :
    (∀ lane, tableAt c z (row hJ c z lane).address = some (row hJ c z lane).payload) ↔ Checks c z := by
  constructor
  · intro h u s ha
    let t : Fin 3 := if s then 2 else 1
    have hh := h (position u t)
    cases s <;> simpa [row, index_position, side_position hJ, t, ha, childRow, tableAt_iff] using hh
  · intro h lane
    cases hs : side J lane with
    | none => simp [row, hs, tableRow, tableAt, (index hJ lane).isLt]
    | some s =>
      cases ha : (c.active (index hJ lane)).eval z with
      | false => simp [row, hs, ha, tableRow, tableAt, (index hJ lane).isLt]
      | true =>
        simpa [row, hs, ha, childRow, tableAt_iff] using h (index hJ lane) s ha

private def tableKey (c : Columns ι J a p) (u : Fin J) :=
  bits (ParseRecords.constWord a u.val) (.const false) (c.table u)

private def requestKey (c : Columns ι J a p) (u : Fin J) (s : Bool) :=
  bits (c.address u s) (.const true) (c.payload u s)

/-- Pack the table and both conditional read requests into a power-of-two block. -/
def expr (hJ : 0 < J) (c : Columns ι J a p) (lane : Fin (2^(sortBits J))) (k : Fin ((p+1)+a)) :
    Expr ι :=
  let u := index hJ lane
  match side J lane with
  | none => tableKey c u k
  | some s => mux (c.active u) (requestKey c u s k) (tableKey c u k)

private theorem decoded (hJ : 0 < J) (hwidth : J ≤ 2^a) (c : Columns ι J a p) (z : ι → Bool)
    (lane : Fin (2^(sortBits J))) :
    fromWord p (selectedPayload a id) (fun k => (expr hJ c lane k).eval z) = row hJ c z lane := by
  let E := fun e : Expr ι => e.eval z
  have tableDecoded (u : Fin J) : fromWord p (selectedPayload a id) (E ∘ tableKey c u) = tableRow c z u := by
    simp only [tableKey, map_bits, fromWord_bits, selectedPayload_bits]
    have h := ParseRecords.constWord_value z a u.val (u.isLt.trans_le hwidth)
    exact congrArg (fun v => Row.mk v false (E ∘ c.table u)) h
  have requestDecoded (u : Fin J) (s : Bool) :
      fromWord p (selectedPayload a id) (E ∘ requestKey c u s) = childRow c z u s := by
    simp only [requestKey, map_bits, fromWord_bits, selectedPayload_bits]
    rfl
  cases hs : side J lane with
  | none => simpa [expr, row, hs, E, Function.comp_def] using tableDecoded (index hJ lane)
  | some s =>
    cases ha : (c.active (index hJ lane)).eval z with
    | false => simpa [expr, row, hs, ha, mux_eval, E, Function.comp_def] using tableDecoded (index hJ lane)
    | true => simpa [expr, row, hs, ha, mux_eval, E, Function.comp_def] using requestDecoded (index hJ lane) s

/-- Compile simultaneous child lookups into a Boolean frame after any preceding shared gates. -/
noncomputable def frame {σ : Type*} [Fintype σ] [Fintype ι] (f : Frame σ ι)
    (hJ : 0 < J) (c : Columns ι J a p) : Frame σ Unit :=
  lookupFrame (f.step fun i : Pins (sortBits J) ((p+1)+a) => expr hJ c i.1 i.2) id

/-- The emitted gates check both child requests at every active row. -/
theorem frame_eval {σ : Type*} [Fintype σ] [Fintype ι] (f : Frame σ ι) (hJ : 0 < J)
    (hwidth : J ≤ 2^a) (c : Columns ι J a p) (x : σ → Bool) :
    (frame f hJ c).eval x () = true ↔ Checks c (f.eval x) := by
  let g := f.step fun i : Pins (sortBits J) ((p+1)+a) => expr hJ c i.1 i.2
  let z := f.eval x
  have dec (i) : fromWord p (selectedPayload a id) (fun k => g.eval x (i,k)) = row hJ c z i := by
    simpa only [g, z, Frame.step_eval] using decoded hJ hwidth c z i
  have htable : TableSpec (tableAt c z) (fun i => fromWord p (selectedPayload a id) (fun k => g.eval x (i,k))) := by
    simpa only [dec] using spec hJ c z
  change (lookupFrame g id).eval x () = true ↔ _
  rw [lookupFrame_eval g id x (tableAt c z) htable, ← rows_check_iff hJ c z]
  apply forall_congr'
  intro i
  rw [← dec i, row_from_pins]
  rfl

/-- Each primitive field bit is a wire selection or constant in a packed child lookup. -/
def UnitFields (c : Columns ι J a p) : Prop :=
  (∀ u j, (c.table u j).size ≤ 1) ∧ (∀ u, (c.active u).size ≤ 1) ∧
  (∀ u s j, (c.address u s j).size ≤ 1) ∧ (∀ u s j, (c.payload u s j).size ≤ 1)

private theorem expr_size (c : Columns ι J a p) (h : UnitFields c) (hJ : 0 < J)
    (lane : Fin (2^(sortBits J))) (k : Fin ((p+1)+a)) : (expr hJ c lane k).size ≤ 8 := by
  have hh (u : Fin J) : ∀ k, (tableKey c u k).size ≤ 1 :=
    forall_prepend (fun e : Expr ι => e.size ≤ 1) (ParseRecords.constWord a u.val)
      (Fin.cons (.const false) (c.table u)) (fun _ => le_rfl) (fun j => by
        induction j using Fin.cases with
        | zero => exact le_rfl
        | succ j => exact h.1 u j)
  have hq (u : Fin J) (s : Bool) : ∀ k, (requestKey c u s k).size ≤ 1 :=
    forall_prepend (fun e : Expr ι => e.size ≤ 1) (c.address u s)
      (Fin.cons (.const true) (c.payload u s)) (h.2.2.1 u s) (fun j => by
        induction j using Fin.cases with
        | zero => exact le_rfl
        | succ j => exact h.2.2.2 u s j)
  cases hs : side J lane with
  | none => simpa only [expr, hs] using (hh (index hJ lane) k).trans (by decide : 1 ≤ 8)
  | some s =>
    simp only [expr, hs, mux, StatementCircuit.Expr.size]
    have ha := h.2.1 (index hJ lane)
    have ht := hh (index hJ lane) k
    have hr := hq (index hJ lane) s k
    omega

/-- Gate cost including table packing, both reads, sorting, and the adjacent checks. -/
theorem frame_size {σ : Type*} [Fintype σ] [Fintype ι] (f : Frame σ ι) (hJ : 0 < J)
    (c : Columns ι J a p) (h : UnitFields c) :
    let b := sortBits J
    (frame f hJ c).size ≤ f.size + 2^b*((p+1)+a)*8 +
      b^2*(2^b*(24*((p+1)+a)+1)) + 2^b*(10*(a+p)+11)+2 := by
  have hs := Frame.step_size_le f (fun i : Pins (sortBits J) ((p+1)+a) => expr hJ c i.1 i.2) 8
    (fun i => expr_size c h hJ i.1 i.2)
  simp only [Pins, Fintype.card_prod, Fintype.card_fin] at hs
  exact (lookupFrame_size _ _).trans (by gcongr)

end TwoReads

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchChildWords
section
/-! # Address and label words emitted by a binary parse record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Three extra address bits suffice for all intermediate calculations on a whole tree. -/
def workingWidth (m g n : ℕ) := recordWidth m g n + 3

/-- The widened word range contains all input bounds and all addresses up to four
times the largest field bound. -/
theorem workingWidth_bound (m g n : ℕ) :
    4*max m (max g n) + 2 < 2 ^ workingWidth m g n := by
  have h : max m (max g n)+1 ≤ 2^recordWidth m g n :=
    Nat.le_pow_clog (by decide) _
  simp only [workingWidth, pow_add]
  omega

/-- Six most-significant-bit-first output words: left address, layer, state and then
right address, layer, state. These outputs are consumed only on a binary record. -/
def requestWordExpr (m g n u : ℕ) :
    Fin 6 → Fin (workingWidth m g n) → Expr (BitSlot (recordWidth m g n)) :=
  let w := workingWidth m g n
  let b := rawWord w 2
  ![constWord w (u+1), b, rawWord w 3,
    addWord (constWord w (u+2)) (doubleWord b),
    subWord (rawWord w 1) (incWord b), rawWord w 4]

/-- Mathematical payload of the six words from one binary production. -/
def requestValues {g n : ℕ} (u : ℕ) (d : Fin n) (b : Fin d.val) (i j : Fin g) : Fin 6 → ℕ :=
  ![u+1, b.val, i.val, u+2*(b.val+1), d.val-1-b.val, j.val]

/-- Every word of the two requests decodes to its unbounded natural number. In particular
no wrapping address or borrow changes a lookup in a valid block. -/
theorem requestWordExpr_eval {m g n : ℕ} (u : ℕ) (hu : u < 2*n)
    (a : Fin n) (h i j : Fin g) (b : Fin a.val)
    (z : BitSlot (recordWidth m g n) → Bool)
    (hz : fieldsOfBits z = pack (.inr ⟨a, h, b, i, j⟩ : GrammarLabel (Fin m × Bool) (Fin g) n))
    (k : Fin 6) :
    wordValue z (requestWordExpr m g n u k) = requestValues u a b i j k := by
  let w := workingWidth m g n
  have hh := workingWidth_bound m g n
  have ha := a.isLt
  have hb := b.isLt
  have hw : recordWidth m g n ≤ w := by dsimp [w, workingWidth]; omega
  have val (l : Fin 6) : wordValue z (rawWord w l) =
      (pack (.inr ⟨a,h,b,i,j⟩ : GrammarLabel (Fin m × Bool) (Fin g) n)).word l := by
    rw [rawWord_value hw, hz]
  have hsplit : wordValue z (rawWord w 2) = b.val := val 2
  have hlayer : wordValue z (rawWord w 1) = a.val := val 1
  have hdouble := doubleWord_value z (rawWord w 2) (by rw [hsplit]; dsimp [w]; omega)
  have hinc := incWord_value z (rawWord w 2) (by rw [hsplit]; dsimp [w]; omega)
  have hc := constWord_value z w (u+2) (by dsimp [w]; omega)
  have hadd := addWord_value z (constWord w (u+2)) (doubleWord (rawWord w 2))
    (by rw [hc, hdouble, hsplit]; dsimp [w]; omega)
  have hsub := subWord_value z (rawWord w 1) (incWord (rawWord w 2)) (by rw [hinc, hlayer, hsplit]; omega)
  fin_cases k
  · exact constWord_value z w _ (by dsimp [w]; omega)
  · exact val 2
  · exact val 3
  · change wordValue z (addWord (constWord w (u+2)) (doubleWord (rawWord w 2))) = u+2*(b.val+1)
    rw [hadd, hc, hdouble, hsplit]
    omega
  · change wordValue z (subWord (rawWord w 1) (incWord (rawWord w 2))) = a.val-1-b.val
    rw [hsub, hlayer, hinc, hsplit]
    omega
  · exact val 4

/-- Every request bit has quadratic formula size even if its ripple carry is copied.
There are six words of these bits per row. -/
theorem requestWordExpr_size (m g n u : ℕ) (k : Fin 6) (j : Fin (workingWidth m g n)) :
    (requestWordExpr m g n u k j).size ≤ 300*(workingWidth m g n+1)^2 := by
  let w := workingWidth m g n
  have raw (a : Fin 6) (i : Fin w) : ((rawWord (v := recordWidth m g n) w a i).size) ≤ 1 :=
    (rawWord_size ..).le
  have con (a : ℕ) (i : Fin w) : ((constWord w a i : Expr (BitSlot (recordWidth m g n))).size) ≤ 1 := le_rfl
  have inc (i : Fin w) : ((incWord (rawWord (v := recordWidth m g n) w 2) i).size) ≤ 16*w+22 :=
    sumWord_size_le true _ _ 1 (raw 2) (fun _ => le_rfl) i
  have hd (i : Fin w) : ((doubleWord (rawWord (v := recordWidth m g n) w 2) i).size) ≤ 1 :=
    doubleWord_size_le _ 1 (raw 2) i
  have hsum := sumWord_size_le false _ _ 1 (con (u+2)) hd j
  have hsub := subWord_size_le (rawWord w 1) (incWord (rawWord w 2)) (16*w+22)
    (fun i => (raw 1 i).trans (by omega)) inc j
  change _ ≤ 300*(w+1)^2
  fin_cases k
  · change 1 ≤ _; nlinarith
  · exact (raw 2 j).trans (by nlinarith)
  · exact (raw 3 j).trans (by nlinarith)
  · exact hsum.trans (by nlinarith)
  · exact hsub.trans (by nlinarith)
  · exact (raw 4 j).trans (by nlinarith)

end ParseRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchRowFrame
section
/-!
# Physical Boolean frame for the rows of a parse block

The first output flag tests the canonical encoding, the record interval, and the label
of the root. The second flag identifies rows that emit child reads. The six output
words give the two addresses and their expected layer/state payloads. The raw inputs
remain available to the other parts of the batched verifier for leaf and weight checks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

private def eqWord {ι : Type*} {w : ℕ} (a b : Fin w → Expr ι) : Expr ι :=
  (wordLE a b).and (wordLE b a)

private theorem eqWord_eval {ι : Type*} {w : ℕ} (a b : Fin w → Expr ι) (z : ι → Bool) :
    (eqWord a b).eval z = true ↔ wordValue z a = wordValue z b := by
  simp only [eqWord, StatementCircuit.Expr.eval, wordLE_eval, Bool.and_eq_true, decide_eq_true_eq]
  exact le_antisymm_iff.symm

private theorem eqWord_size {ι : Type*} {w : ℕ} (a b : Fin w → Expr ι)
    (ha : ∀ k, (a k).size ≤ 1) (hb : ∀ k, (b k).size ≤ 1) :
    (eqWord a b).size ≤ 30*w+3 := by
  have h := wordLE_size a b (by decide : 1 ≤ 1) ha hb
  have h' := wordLE_size b a (by decide : 1 ≤ 1) hb ha
  simp only [eqWord, StatementCircuit.Expr.size]
  omega

/-- Actual AND/OR/NOT check on one raw row, including the fixed state at index zero. -/
def localFlag {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1)) :
    Expr (BitSlot (recordWidth m g n)) :=
  let w := workingWidth m g n
  let root := if u.val = 0 then
    (eqWord (rawWord w 1) (constWord w d.val)).and (eqWord (rawWord w 0) (constWord w h.val))
    else .const true
  let inside := wordLE (rawWord w 1) (constWord w ((2*d.val - u.val)/2))
  (rawFormat m g n).and (inside.and root)

/-- The three local tests hold exactly when this row is a canonical label, fits in
its interval, and has the prescribed layer and state if it is at the root. -/
theorem localFlag_eval {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : BitSlot (recordWidth m g n) → Bool) :
    (localFlag m d h u).eval z = true ↔
      ∃ t, unpack m g n (fieldsOfBits z) = some t ∧ u.val + 2*depth t < 2*d.val+1 ∧
        (u.val = 0 → depth t = d.val ∧ state t = h) := by
  let w := workingWidth m g n
  have hw : recordWidth m g n ≤ w := by dsimp [w, workingWidth]; omega
  have hW := workingWidth_bound m g n
  have hidx := u.isLt
  have hd := d.isLt
  have hg := h.isLt
  have layer := rawWord_value hw 1 z
  have parent := rawWord_value hw 0 z
  change wordValue z (rawWord w 1) = (fieldsOfBits z).layer at layer
  change wordValue z (rawWord w 0) = (fieldsOfBits z).parent at parent
  have cb := constWord_value z w ((2*d.val-u.val)/2) (by dsimp [w]; omega)
  have cd := constWord_value z w d.val (by dsimp [w]; omega)
  have ch := constWord_value z w h.val (by dsimp [w]; omega)
  have payload {t : GrammarLabel (Fin m × Bool) (Fin g) n} (ht : unpack m g n (fieldsOfBits z) = some t) :
      (fieldsOfBits z).layer = depth t ∧ (fieldsOfBits z).parent = (state t).val := by
    rw [unpack_eq_some_iff.mp ht]
    rcases t with t | ⟨a,i,b,j,k⟩ <;> exact ⟨rfl,rfl⟩
  change ((rawFormat m g n).and ((wordLE (rawWord w 1) (constWord w ((2*d.val-u.val)/2))).and
    (if u.val = 0 then (eqWord (rawWord w 1) (constWord w d.val)).and
      (eqWord (rawWord w 0) (constWord w h.val)) else .const true))).eval z = true ↔ _
  by_cases hu : u.val = 0
  · simp only [hu, ite_true, StatementCircuit.Expr.eval, Bool.and_eq_true, rawFormat_eval,
      wordLE_eval, decide_eq_true_eq, eqWord_eval, layer, parent, cd, ch, true_implies,
      Nat.sub_zero, Nat.zero_add] at cb ⊢
    rw [cb]
    constructor
    · rintro ⟨⟨t,ht⟩, hl, he, hs⟩
      obtain ⟨hL,hS⟩ := payload ht
      exact ⟨t,ht,by omega, by omega, Fin.ext (hS.symm.trans hs)⟩
    · rintro ⟨t,ht,hl,he,hs⟩
      obtain ⟨hL,hS⟩ := payload ht
      exact ⟨⟨t,ht⟩, by omega, hL.trans he, hS.trans (congrArg Fin.val hs)⟩
  · simp only [hu, ite_false, StatementCircuit.Expr.eval, Bool.and_eq_true, rawFormat_eval,
      wordLE_eval, decide_eq_true_eq, layer, cb, and_true, false_implies]
    constructor
    · rintro ⟨⟨t, ht⟩, hle⟩
      have hh := (payload ht).1
      exact ⟨t, ht, by omega⟩
    · rintro ⟨t, ht, hle⟩
      have hh := (payload ht).1
      exact ⟨⟨t,ht⟩, by omega⟩

private theorem localFlag_size {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1)) :
    (localFlag m d h u).size ≤ 300*(workingWidth m g n + 1)^2 := by
  let w := workingWidth m g n
  have raw (a : Fin 6) (i : Fin w) : ((rawWord (v := recordWidth m g n) w a i).size) ≤ 1 :=
    (rawWord_size ..).le
  have con (a : ℕ) (i : Fin w) : ((constWord w a i : Expr (BitSlot (recordWidth m g n))).size) ≤ 1 := le_rfl
  have hf : (rawFormat m g n).size ≤ 165*w+40 := rawFormat_size ..
  have hi := wordLE_size _ _ (by decide : 1 ≤ 1) (raw 1) (con ((2*d.val-u.val)/2))
  have hd := eqWord_size _ _ (raw 1) (con d.val)
  have hh := eqWord_size _ _ (raw 0) (con h.val)
  change _ ≤ 300*(w+1)^2
  unfold localFlag
  split <;> simp only [StatementCircuit.Expr.size] <;> nlinarith

/-- The outputs for one row. Words are ordered as left and right address/layer/state
triples, with the most significant bit first. -/
def rowExpressions {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1)) :
    BitSlot (workingWidth m g n) → Expr (BitSlot (recordWidth m g n))
  | .inl false => localFlag m d h u
  | .inl true => .input (.inl false)
  | .inr (k,j) => requestWordExpr m g n u.val k j

/-- Parallel local frame over one tree's entire block, taking the raw record bits as its inputs. -/
noncomputable def rowFrame {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) :
    Frame (Fin (2*d.val+1) × BitSlot (recordWidth m g n))
      (Fin (2*d.val+1) × BitSlot (workingWidth m g n)) :=
  (Frame.initial id).step fun (t : Fin (2*d.val+1) × BitSlot (workingWidth m g n)) =>
    (rowExpressions m d h t.1 t.2).rename (fun i => (t.1,i))

/-- Each row is read directly from its own physical bits. -/
theorem rowFrame_eval {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : Fin (2*d.val+1) × BitSlot (recordWidth m g n) → Bool) (i : BitSlot (workingWidth m g n)) :
    (rowFrame m d h).eval z (u,i) = (rowExpressions m d h u i).eval (fun j => z (u,j)) := by
  simp [rowFrame]

/-- The frame's format/interval/root output is equivalent to the exact local conditions. -/
theorem rowFrame_valid {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : Fin (2*d.val+1) × BitSlot (recordWidth m g n) → Bool) :
    (rowFrame m d h).eval z (u,.inl false) = true ↔
      ∃ t, unpack m g n (fieldsOfBits fun j => z (u,j)) = some t ∧
        u.val + 2*depth t < 2*d.val+1 ∧ (u.val = 0 → depth t = d.val ∧ state t = h) := by
  rw [rowFrame_eval]
  exact localFlag_eval ..

/-- The second flag is the raw row's binary-production tag. -/
theorem rowFrame_tag {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : Fin (2*d.val+1) × BitSlot (recordWidth m g n) → Bool) :
    (rowFrame m d h).eval z (u,.inl true) = z (u,.inl false) :=
  rowFrame_eval ..

/-- The selected word on a checked production has the exact address, layer, or state
of the appropriate child. -/
theorem rowFrame_requestWords {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : Fin (2*d.val+1) × BitSlot (recordWidth m g n) → Bool)
    (a : Fin n) (v i j : Fin g) (b : Fin a.val)
    (hz : unpack m g n (fieldsOfBits fun k => z (u,k)) = some (.inr ⟨a,v,b,i,j⟩)) (k : Fin 6) :
    value (fun t => (rowFrame m d h).eval z (u,.inr (k,t))) = requestValues u.val a b i j k := by
  simp only [rowFrame_eval]
  exact requestWordExpr_eval u.val (by have := u.isLt; have := d.isLt; omega) a v i j b _
    (unpack_eq_some_iff.mp hz) k

/-- The total AND/OR/NOT gate count is linear in the number of rows times a cubic
polynomial in the working width. -/
theorem rowFrame_size {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) :
    let w := workingWidth m g n
    (rowFrame m d h).size ≤ (2*d.val+1) * (2+6*w) * (300*(w+1)^2) := by
  let w := workingWidth m g n
  apply (Frame.step_size_le _ _ (300*(w+1)^2) ?_).trans
  · simp only [Frame.initial_size, zero_add, Fintype.card_prod, Fintype.card_fin, card_bitSlot]
    rfl
  · rintro ⟨u, flag | ⟨k,j⟩⟩ <;> rw [StatementCircuit.Expr.size_rename]
    · cases flag
      · exact localFlag_size ..
      · exact Nat.succ_le_of_lt (Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos w) _))
    · exact requestWordExpr_size ..

end ParseRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueIndexScale
section
/-! # Binary multiplication of the Laurent index fields by the fixed extraction power -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueIndex

open VPVNP.VerifierNetwork ParseBatchSort ParseRecords
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {I : Type*} [Fintype I] {w : ℕ}

private def digit (q : ℕ) (i : I) : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) :=
  let acc : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) := fun j => .input (.inr (i,j))
  let src : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) := fun j => .input (.inl (i,j))
  if q % 2 = 1 then addWord (doubleWord acc) src else doubleWord acc

/-- Horner multiplication of every word by the same fixed `t`-bit natural number.
Each Horner step has its own gates and shares the preceding accumulator. -/
noncomputable def scale (I : Type*) [Fintype I] (w : ℕ) :
    ℕ → ℕ → Frame (I × Fin w) (I × Fin w)
  | 0, _ => (Frame.initial id).step fun _ => .const false
  | t+1, q => (scale I w t (q / 2)).withInput.step fun (i,j) => digit q i j

/-- Horner multiplication recovers the exact natural product whenever it fits the word. -/
theorem scale_value (t q : ℕ) (x : I × Fin w → Bool) (i : I)
    (hq : q < 2^t) (h : q * value (fun j => x (i,j)) < 2^w) :
    value (fun j => (scale I w t q).eval x (i,j)) = q * value (fun j => x (i,j)) := by
  induction t generalizing q with
  | zero =>
    have : q = 0 := by simpa using hq
    subst q
    simp only [scale, Frame.step_eval, StatementCircuit.Expr.eval, Nat.zero_mul]
    simpa using bigValue_testBit w 0
  | succ t ih =>
    let a := value (fun j => x (i,j))
    let prev := scale I w t (q/2)
    let z := prev.withInput.eval x
    let acc : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) := fun j => .input (.inr (i,j))
    let src : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) := fun j => .input (.inl (i,j))
    have hm := Nat.mod_add_div q 2
    have he : q / 2 < 2^t := by rw [pow_succ] at hq; omega
    have hsmall : (q/2) * a ≤ q * a := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    have ha := ih (q/2) he (hsmall.trans_lt h)
    have hacc : wordValue z acc = (q/2) * a := by
      simpa [wordValue,z,acc,prev,StatementCircuit.Expr.eval,a] using ha
    have hsrc : wordValue z src = a := by simp [wordValue,z,src,a,StatementCircuit.Expr.eval]
    have hd : 2 * ((q/2) * a) ≤ q*a := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have hdouble := doubleWord_value z acc (by rw [hacc]; exact hd.trans_lt h)
    rw [hacc] at hdouble
    change value (fun j => ((prev.withInput.step (fun (k,l) => digit q k l)).eval x (i,j))) = q*a
    simp only [Frame.step_eval, digit]
    split_ifs with hp
    · change wordValue z (addWord (doubleWord acc) src) = q*a
      have heq : 2 * ((q/2)*a) + a = q*a := by
        calc
          _ = (2*(q/2)+1)*a := by ring
          _ = q*a := by congr 1; omega
      rw [addWord_value z _ _ (by rw [hdouble,hsrc,heq]; exact h),hdouble,hsrc,heq]
    · change wordValue z (doubleWord acc) = q*a
      rw [hdouble, ← Nat.mul_assoc]
      congr 1
      omega

omit [Fintype I] in
private theorem digit_size (q : ℕ) (i : I) (j : Fin w) :
    (digit q i j).size ≤ 64*(w+1) := by
  unfold digit
  split
  · exact (sumWord_size_le false _ _ 1 (fun l => doubleWord_size_le _ 1 (fun _ => le_rfl) l)
      (fun _ => le_rfl) j).trans (by omega)
  · exact (doubleWord_size_le _ 1 (fun _ => le_rfl) j).trans (by omega)

/-- All coordinate products use at most a cubic number of gates in word width and a
linear number in the number of input coordinates. -/
theorem scale_size (t q : ℕ) :
    (scale I w t q).size ≤ (t+1) * (Fintype.card I * w * (64*(w+1))) := by
  induction t generalizing q with
  | zero =>
    refine ((Frame.initial (id : I × Fin w → I × Fin w)).step_size_le _ 1
      (fun _ => le_rfl)).trans ?_
    simp only [Frame.initial_size,Fintype.card_prod,Fintype.card_fin,zero_add,one_mul,mul_one]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  | succ t ih =>
    have hh := (scale I w t (q/2)).withInput.step_size_le
      (fun (i,j) => digit q i j) (64*(w+1)) (fun (i,j) => digit_size q i j)
    simp only [Frame.withInput_size,Fintype.card_prod,Fintype.card_fin] at hh
    exact hh.trans ((Nat.add_le_add_right (ih (q/2)) _).trans_eq
      (Nat.succ_mul (t+1) _).symm)

end ResidueIndex

end BorderVNP
end Computability
end OAI
end
