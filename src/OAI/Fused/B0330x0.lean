-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0302
import OAI.Fused.B0315x3
import OAI.Fused.B0275
import OAI.Fused.B0315x1
import OAI.Fused.B0289
import OAI.Fused.B0194x2

-- SOURCE OAI.Computability.BorderVNP.CoverDeckDigitRead
section
/-! # Reading the selected child of a product-cover residue -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)

/-- Read the ordinary child address whose flag is set. -/
noncomputable def readFlagged (m k : ℕ) : Frame ((Fin m × Fin k) ⊕ Fin m) (Fin k) :=
  (Frame.initial id).step fun b => PackedChoiceMux.read Sum.inr (fun j => .inl (j,b))

theorem readFlagged_size (m k : ℕ) : (readFlagged m k).size ≤ k*(4*m+1) := by
  unfold readFlagged
  exact (Frame.step_size_le _ _ (4*m+1) (fun _ => PackedChoiceMux.read_size _ _)).trans (by simp)

/-- A one-hot first-minimum flag selects precisely that row's wire value. -/
theorem readFlagged_eval (m k : ℕ) (x : (Fin m × Fin k) ⊕ Fin m → Bool) (j : Fin m)
    (h : ∀ i, x (.inr i) = true ↔ i = j) (b : Fin k) :
    (readFlagged m k).eval x b = x (.inl (j,b)) := by
  have hid : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  simpa [readFlagged,hid] using PackedChoiceMux.read_eval Sum.inr (fun i => Sum.inl (i,b)) x j h

/-- Gate bound for one complete digit, including the translated lookup keys,
two batched histograms per bin, the score comparisons, and the child read. -/
noncomputable def digitCost (B : Type*) [Fintype B] (q d l w U t C e : ℕ) : ℕ :=
  (childrenFrame q d).size + 1 + (childCount q d * (Fintype.card (Fin q → Deck (d+1)) * q)) *
      (3 * width (d+1) + U * (d+1+1)^t) +
    (1 + childCount q d * PackedDeckScore.childCost B (Fin q → Deck l) (Fin q → Deck (d+1))
        (keyWidth q (d+1)) w C e +
      childCount q d * ((15*PackedDeckScore.scoreBits B (Fin q → Deck (d+1)) w+3)*childCount q d+1)) +
    keyWidth q (d+1)*(4*childCount q d+1)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckDigitCost
section
/-!
# Bit costs of conditional digit selection on the product cover

The sparse key embedding bounds the logarithms in the histogram circuit.
Surjective reduction bounds each intermediate volume by the number of
full-depth product tiles. These two bounds give a single linear volume
factor for the entire search.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckScore

private abbrev Tiles (q l : ℕ) := Fin q → Deck l

private theorem card_mono (q : ℕ) {d l : ℕ} (h : d ≤ l) :
    Fintype.card (Tiles q d) ≤ Fintype.card (Tiles q l) :=
  Fintype.card_le_of_surjective _ (productReduction_surjective q h)

private theorem key_width (q : ℕ) {d l w : ℕ} (h : d ≤ l) :
    keyWidth q d ≤ (90*q)*(l+w+1) := by
  change q*(30*(d+1)*3) ≤ _
  calc
    _ = (90*q)*(d+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private def widthFactor (b q : ℕ) := 270*q+b+5

private theorem digitWidths (B : Type*) [Fintype B] (q : ℕ) {d l : ℕ} (h : d ≤ l) (w : ℕ) :
    workBits B (Tiles q l) (Tiles q d) (keyWidth q d) w ≤
      widthFactor (Fintype.card B) q * (l+w+1) ∧
    scoreBits B (Tiles q d) w ≤ widthFactor (Fintype.card B) q * (l+w+1) := by
  let b := Fintype.card B
  let K := keyWidth q l
  let S := l+w+1
  have hG : Fintype.card (Tiles q l) ≤ 2^K := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (productKey q l).injective
  have hH := (card_mono q h).trans hG
  have a : batchBits (Tiles q l) (Tiles q d) ≤ K+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    omega
  have b' : batchBits (B × Tiles q d) Unit ≤ b+K := by
    apply Nat.clog_le_of_le_pow
    rw [Fintype.card_prod,Fintype.card_unit,pow_add]
    change b * _ + 1 ≤ _
    calc
      _ ≤ b * 2^K + 2^K := Nat.add_le_add (Nat.mul_le_mul_left _ hH) Nat.one_le_two_pow
      _ = (b+1)*2^K := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ b.lt_two_pow_self
  have hl : K ≤ 90*q*S := key_width q (le_refl l)
  have hd : keyWidth q d ≤ 90*q*S := key_width q h
  have h270 : 270*q*S = 3*(90*q*S) := by ring
  have hw : w+1 ≤ S := by dsimp [S]; omega
  have hb : b ≤ b*S := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change _ ≤ widthFactor b q * S ∧ _ ≤ widthFactor b q * S
  constructor
  · unfold workBits widthFactor
    rw [Nat.add_mul, Nat.add_mul]
    omega
  · have hs : scoreBits B (Tiles q d) w = 2*w+batchBits (B × Tiles q d) Unit := by
      simp [sumBits,batchBits]
    rw [hs]
    unfold widthFactor
    rw [Nat.add_mul, Nat.add_mul]
    omega

private def childFactor (b A C : ℕ) :=
  2 + 1800*b*A^3 + b*C + 2400*(b+2)*A^3

private theorem child_cost_bound (B : Type*) [Fintype B] (q : ℕ) {d l : ℕ} (h : d ≤ l)
    (w C e p : ℕ) (he : e ≤ p) (hp : 3 ≤ p) :
    childCost B (Tiles q l) (Tiles q d) (keyWidth q d) w C e ≤
      Fintype.card (Tiles q l) * childFactor (Fintype.card B) (widthFactor (Fintype.card B) q) C *
        (l+w+1)^p := by
  let V := Fintype.card (Tiles q l)
  let b := Fintype.card B
  let A := widthFactor b q
  let S := l+w+1
  let P := S^p
  have hV : 1 ≤ V := Fintype.card_pos
  have hP : 1 ≤ P := Nat.pow_pos (Nat.succ_pos _)
  have hH : Fintype.card (Tiles q d) ≤ V := card_mono q h
  have hc : Fintype.card (Tiles q l)+Fintype.card (Tiles q d)+1 ≤ 3*V := by
    change V+_+1 ≤ _; omega
  have hb : b*Fintype.card (Tiles q d)+2 ≤ (b+2)*V := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hH) (by omega)
  have hx : workBits B (Tiles q l) (Tiles q d) (keyWidth q d) w ^3 ≤ A^3*P := by
    apply (Nat.pow_le_pow_left (digitWidths B q h w).1 3).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hp)
  have hw : (w+1)^e ≤ P :=
    (Nat.pow_le_pow_left (show w+1 ≤ S by dsimp [S]; omega) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) he)
  have hvp : 1 ≤ V*P := Nat.mul_pos hV hP
  apply (childCost_le B (Tiles q l) (Tiles q d) _ w C e).trans
  calc
    _ ≤ 2*(V*P) + 600*b*(3*V)*(A^3*P) + b*V*C*P + 2400*((b+2)*V)*(A^3*P) := by
      change 2 + 600*b*_ * _ + b*_ * C * _ + 2400*(b*_+2)*_ ≤ _
      gcongr
      · omega
    _ = V * childFactor b A C * P := by unfold childFactor; ring

/-- All levels of the tower use a common gate bound linear in the full
product-cover volume and polynomial in the depth and numerical bit width. -/
theorem digitCost_uniform (B : Type*) [Fintype B] (q U t C e : ℕ) :
    ∃ D p : ℕ, ∀ l w d : ℕ, 1 ≤ d → d+1 ≤ l →
      digitCost B q d l w U t C e ≤ Fintype.card (Fin q → Deck l) * D * (l+w+1)^p := by
  let b := Fintype.card B
  let K := 90*q
  let M := 7^(3*q)
  let A := widthFactor b q
  let E := childFactor b A C
  let p := t+e+3
  let D := 3*K+1+5*M*K+1+M*q*(90+U)+(1+M*E+M*((15*A+3)*M+1))+K*(4*M+1)
  refine ⟨D,p,?_⟩
  intro l w d hd hl
  let V := Fintype.card (Tiles q l)
  let S := l+w+1
  let P := S^p
  have hV : 1 ≤ V := Fintype.card_pos
  have hS : 1 ≤ S := Nat.succ_pos _
  have hP : S ≤ P := by
    simpa only [pow_one] using Nat.pow_le_pow_right hS (show 1 ≤ p by dsimp [p]; omega)
  have h1 : 1 ≤ P := hS.trans hP
  have hVP : 1 ≤ V*P := Nat.mul_pos hV h1
  have hPV : P ≤ V*P := Nat.le_mul_of_pos_left _ hV
  have hH : Fintype.card (Tiles q (d+1)) ≤ V := card_mono q hl
  have hF : Fintype.card (Tiles q d) ≤ V := card_mono q (by omega)
  have hM : childCount q d ≤ M := childCount_le q d hd
  have hkd : keyWidth q d ≤ K*P :=
    (key_width q (show d ≤ l by omega)).trans (Nat.mul_le_mul_left _ hP)
  have hk : keyWidth q (d+1) ≤ K*P :=
    (key_width q hl).trans (Nat.mul_le_mul_left _ hP)
  have hku : keyWidth q (d+1) ≤ K*(V*P) := hk.trans (Nat.mul_le_mul_left _ hPV)
  have hW : width (d+1) ≤ 30*P :=
    Nat.mul_le_mul_left _ ((show d+1+1 ≤ S by dsimp [S]; omega).trans hP)
  have ht : (d+1+1)^t ≤ P :=
    (Nat.pow_le_pow_left (show d+1+1 ≤ S by dsimp [S]; omega) _).trans
      (Nat.pow_le_pow_right hS (show t ≤ p by dsimp [p]; omega))
  have hscore : scoreBits B (Tiles q (d+1)) w ≤ A*(V*P) :=
    (digitWidths B q hl w).2.trans (Nat.mul_le_mul_left _ (hP.trans hPV))
  have hchild : childCost B (Tiles q l) (Tiles q (d+1)) (keyWidth q (d+1)) w C e ≤ V*E*P :=
    child_cost_bound B q hl w C e p (by dsimp [p]; omega) (by dsimp [p]; omega)
  have hf : (childrenFrame q d).size ≤ V*(3*(K*P)+P)+(M*(K*P))*(V*4+V) := by
    apply (childrenFrame_size q d).trans
    gcongr
  unfold digitCost
  calc
    _ ≤ (V*(3*(K*P)+P)+(M*(K*P))*(V*4+V)) + (V*P) +
        (M*(V*q))*(3*(30*P)+U*P) +
        (V*P+M*(V*E*P)+M*((15*(A*(V*P))+3*(V*P))*M+(V*P))) +
        (K*(V*P))*(4*M+1) := by
      gcongr
      · omega
    _ = V*D*P := by unfold D; ring

/-- Summing the valid digit budgets through level `l` preserves one volume
factor, with one extra power of the common depth/bit-width bound. -/
theorem digitCost_sum (B : Type*) [Fintype B] (q U t C e : ℕ) :
    ∃ D p : ℕ, ∀ l w : ℕ,
      ∑ d ∈ (Finset.range l).filter (1 ≤ ·), digitCost B q d l w U t C e ≤
        Fintype.card (Fin q → Deck l) * D * (l+w+1)^p := by
  obtain ⟨D,p,h⟩ := digitCost_uniform B q U t C e
  refine ⟨D,p+1,?_⟩
  intro l w
  let budget := Fintype.card (Tiles q l) * D * (l+w+1)^p
  calc
    _ ≤ ∑ _d ∈ (Finset.range l).filter (1 ≤ ·), budget := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdl,hd⟩ := Finset.mem_filter.mp hd
      exact h l w d hd (Finset.mem_range.mp hdl)
    _ ≤ l * budget := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      apply Nat.mul_le_mul_right
      exact (Finset.card_filter_le ..).trans_eq (Finset.card_range _)
    _ ≤ (l+w+1)*budget := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by unfold budget; rw [pow_succ]; ring

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckDigitFrames
section
/-!
# Boolean circuits for a complete conditional deck-digit choice

The only variable inputs are the two physical count arrays and the current
product tile. Relative-bin means cancel in the comparisons, so one circuit
works for all rational centering constants. Its output is the child chosen
by the exact rational routine in the manuscript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)

/-- Prior and candidate physical count arrays on the full cover. -/
abbrev CountBits (B : Type*) (q l w : ℕ) := Bool × B × (Fin q → Deck l) × Fin w

/-- A nonnegative bin count represented by ordinary most-significant-first wires. -/
def physicalCount {B : Type*} {q l w : ℕ} (z : CountBits B q l w → Bool)
    (s : Bool) (b : B) (g : Fin q → Deck l) : ℕ :=
  ParseBatchSort.value fun j => z (s,b,g,j)

/-- The complete deterministic digit circuit and its explicit gate bound,
uniform in the number of factors, full depth, digit position and word width. -/
theorem digit_frames :
    ∃ U t C e : ℕ, ∀ (B : Type) [Fintype B] (q d l w : ℕ) (hle : d+1 ≤ l),
      ∃ f : Frame (CountBits B q l w ⊕ Fin (keyWidth q d)) (Fin (keyWidth q (d+1))),
        f.size ≤ digitCost B q d l w U t C e ∧
        ∀ (z : CountBits B q l w → Bool) (u : Fin q → Deck d) (base mean : B → ℚ),
          (∀ s b, (∑ g, physicalCount z s b g) < 2^w) →
          ∃ v, CoverDeck.chooseResidue (CoverDeck.conditionalScore (productReduction q hle)
            (fun b g => (physicalCount z false b g : ℚ) - base b)
            (fun b g => (physicalCount z true b g : ℚ)) mean) (digitChildren q d u) = some v ∧
            f.eval (Sum.elim z (keyWord q d u)) = keyWord q (d+1) v := by
  obtain ⟨U,t,makeRequest⟩ := childRequests_frames
  obtain ⟨C,e,makeChoice⟩ := PackedDeckChoice.exists_choices
  refine ⟨U,t,C,e,?_⟩
  intro B instB q d l w hle
  let m := childCount q d
  let k := keyWidth q (d+1)
  let Raw := CountBits B q l w
  let Parent := Fin (keyWidth q d)
  let Children := Fin m × Fin k
  let Reads := Fin m × (Fin q → Deck (d+1)) × Fin k
  let Src := Raw ⊕ Parent
  let Mid := Src ⊕ (Children ⊕ Reads)
  let π := productReduction q hle
  obtain ⟨req,hr,child,translate⟩ := makeRequest q d
  obtain ⟨decide,hs,choice⟩ := makeChoice B (Fin q → Deck l) (Fin q → Deck (d+1))
    m k w π (productReduction_surjective q hle) (productKey q (d+1))
  let moved : Frame Src (Children ⊕ Reads) := req.subst (Frame.initial Sum.inr)
  let before : Frame Src Mid := moved.withInput
  let inputs : Frame Mid (Raw ⊕ Reads) :=
    Frame.initial (Sum.elim (fun b => .inl (.inl b)) (fun r => .inr (.inr r)))
  let view : Frame Mid (Children ⊕ Fin m) := (decide.subst inputs).withInput.select
    (Sum.elim (fun c => .inl (.inr (.inl c))) Sum.inr)
  let f := (readFlagged m k).subst (view.subst before)
  refine ⟨f,?_,?_⟩
  · have h := Nat.add_le_add (Nat.add_le_add hr hs) (readFlagged_size m k)
    have hb : before.size = req.size := (Frame.withInput_size moved).trans (by simp [moved])
    simpa [f,view,inputs,hb,digitCost,m,k] using h
  · intro z u base mean fits
    let kids := childAt q d u
    let a : Src → Bool := Sum.elim z (keyWord q d u)
    let ch : Children → Bool := fun p => keyWord q (d+1) (kids p.1) p.2
    let read : Reads → Bool := fun p => keyWord q (d+1) (kids p.1 * p.2.1) p.2.2
    let mid : Mid → Bool := Sum.elim a (Sum.elim ch read)
    let x : Raw ⊕ Reads → Bool := Sum.elim z read
    have hparent : (Frame.initial (Sum.inr : Parent → Src)).eval a = keyWord q d u := by
      funext b
      simp [a]
    have hmoved : moved.eval a = req.eval (keyWord q d u) := by
      funext p; simp only [moved,Frame.subst_eval,hparent]
    have hbefore : before.eval a = mid := by
      funext j
      rcases j with j | (j | j)
      · exact Frame.withInput_eval_inl moved a j
      · exact (Frame.withInput_eval_inr moved a (.inl j)).trans
          ((congrFun hmoved (.inl j)).trans (child u j.1 j.2))
      · exact (Frame.withInput_eval_inr moved a (.inr j)).trans
          ((congrFun hmoved (.inr j)).trans (translate u j.1 j.2.1 j.2.2))
    have hx : inputs.eval mid = x := by funext j; cases j <;> simp [inputs,mid,a,x]
    let score := CoverDeck.conditionalScore π
      (fun b g => (physicalCount z false b g : ℚ) - base b)
      (fun b g => (physicalCount z true b g : ℚ)) mean
    have haddr (i : Fin m) (v : Fin q → Deck (d+1)) :
        PackedDeckScore.translated x i v = (productKey q (d+1) (kids i * v)).val := rfl
    have hfit s b v : CoverDeck.histogram π (PackedDeckScore.counts x s b) v < 2^w :=
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_lt (fits s b)
    have hflags (i : Fin m) : decide.eval x i = true ↔
        (List.finRange m).argmin (score ∘ kids) = some i :=
      choice x kids base mean haddr hfit i
    obtain ⟨j,hj⟩ : ∃ j, (List.finRange m).argmin (score ∘ kids) = some j := by
      cases h : (List.finRange m).argmin (score ∘ kids) with
      | some i => exact ⟨i,rfl⟩
      | none =>
        have hl := congrArg List.length (List.argmin_eq_none.mp h)
        have hp := childCount_pos q d
        simp [m] at hl
        omega
    refine ⟨kids j,?_,?_⟩
    · simpa only [kids,childAt_list] using PackedDeckChoice.chosen_child kids score hj
    · have winner (i : Fin m) : view.eval mid (.inr i) = true ↔ i = j := by
        simp only [view,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,Frame.subst_eval,hx]
        rw [hflags i,hj,Option.some.injEq]
        exact eq_comm
      have selected (b : Fin k) : view.eval mid (.inl (j,b)) = keyWord q (d+1) (kids j) b := by
        simp [view,mid,ch]
      funext b
      simp only [f,Frame.subst_eval]
      change (readFlagged m k).eval ((view.subst before).eval a) b = _
      have hv : (view.subst before).eval a = view.eval mid := by
        funext i; simp [hbefore]
      rw [hv]
      exact (readFlagged_eval m k (view.eval mid) j winner b).trans (selected b)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckRefinementFrame
section
/-! # A near-linear circuit for the complete deck refinement

Starting from the unique level-one residue, successive digit circuits refine
the chosen product address. Each layer retains direct references to the two
original count arrays. The final address agrees with the deterministic
minimum-score choice and its squared-deviation increment meets the uniform
deck average.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)

/-- Center the prior histogram by its fixed mean and read the candidate
histogram from its second, uncentered bank. -/
def centeredPrior {B : Type*} {q l w : ℕ} (z : CountBits B q l w → Bool) (base : B → ℚ)
    (b : B) (g : Fin q → Deck l) : ℚ := (physicalCount z false b g : ℚ) - base b

/-- The raw candidate bin counts as exact rationals. -/
def candidateCounts {B : Type*} {q l w : ℕ} (z : CountBits B q l w → Bool)
    (b : B) (g : Fin q → Deck l) : ℚ := physicalCount z true b g

/-- All the refinement steps share a single physical input. The chosen output
is exactly the canonical first-minimizing translation of the full tower. -/
theorem refinement_frames (B : Type) [Fintype B] (q : ℕ) :
    ∃ D p : ℕ, ∀ k w : ℕ,
      ∃ f : Frame (CountBits B q (1+k) w) (Fin (keyWidth q (1+k))),
      f.size ≤ Fintype.card (Fin q → Deck (1+k))*D*(1+k+w+1)^p ∧
      ∀ (z : CountBits B q (1+k) w → Bool) (base mean : B → ℚ),
        (∀ s b, (∑ g, physicalCount z s b g) < 2^w) →
        ∃ v, refineDigits q 1 (1+k) (centeredPrior z base) (candidateCounts z) mean 1 k le_rfl =
          some v ∧ f.eval z = keyWord q (1+k) v := by
  obtain ⟨U,t,C,e,hdigit⟩ := digit_frames
  obtain ⟨D,p,hcost⟩ := digitCost_uniform B q U t C e
  refine ⟨D+keyWidth q 1,p+1,?_⟩
  intro k w
  let l := 1+k
  let V := Fintype.card (Fin q → Deck l)
  let S := l+w+1
  let stepCost := V*D*S^p
  have build (j : ℕ) (hj : 1+j ≤ l) :
      ∃ f : Frame (CountBits B q l w) (Fin (keyWidth q (1+j))),
      f.size ≤ keyWidth q 1+j*stepCost ∧
      ∀ (z : CountBits B q l w → Bool) (base mean : B → ℚ),
        (∀ s b, (∑ g, physicalCount z s b g) < 2^w) →
        ∃ v, refineDigits q 1 l (centeredPrior z base) (candidateCounts z) mean 1 j hj = some v ∧
          f.eval z = keyWord q (1+j) v := by
    induction j with
    | zero =>
      let src := Frame.initial (Empty.elim : Empty → CountBits B q l w)
      let literal (b : Fin (keyWidth q 1)) :
          BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr Empty :=
        .const (keyWord q 1 1 b)
      refine ⟨src.step literal, ?_, ?_⟩
      · simpa [src] using Frame.step_size_le src literal 1 (fun _ => le_rfl)
      · intro z base mean _
        exact ⟨1,rfl,funext fun b => (Frame.step_eval src literal z b).trans rfl⟩
    | succ j ih =>
      obtain ⟨prev,hp,he⟩ := ih (by omega)
      obtain ⟨next,hn,he'⟩ := hdigit B q (1+j) l w hj
      refine ⟨next.subst prev.withInput, ?_, ?_⟩
      · have hnext : next.size ≤ stepCost := hn.trans (hcost l w (1+j) (by omega) hj)
        simpa only [Frame.subst_size,Frame.withInput_size,Nat.succ_mul,Nat.add_assoc] using
          Nat.add_le_add hp hnext
      · intro z base mean fits
        obtain ⟨u,hu,hu'⟩ := he z base mean fits
        obtain ⟨v,hv,hv'⟩ := he' z u base mean fits
        have hread : prev.withInput.eval z = Sum.elim z (keyWord q (1+j) u) := by
          funext i
          cases i <;> simp [hu']
        refine ⟨v, ?_, ?_⟩
        · rw [refineDigits,hu,Option.bind_some]
          exact hv
        · funext b
          rw [Frame.subst_eval,hread]
          exact congrFun hv' b
  obtain ⟨f,hf,he⟩ := build k le_rfl
  refine ⟨f, ?_, he⟩
  have hV : 1 ≤ V := Fintype.card_pos
  have hS : 1 ≤ S := Nat.succ_pos _
  have hk : k ≤ S := by dsimp [S,l]; omega
  have hroot : keyWidth q 1 ≤ V*(keyWidth q 1)*S^(p+1) :=
    (Nat.le_mul_of_pos_left _ hV).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hS))
  calc
    f.size ≤ keyWidth q 1 + k*stepCost := hf
    _ ≤ V*(keyWidth q 1)*S^(p+1) + S*stepCost :=
      Nat.add_le_add hroot (Nat.mul_le_mul_right stepCost hk)
    _ = V*(D+keyWidth q 1)*S^(p+1) := by dsimp only [stepCost]; rw [pow_succ]; ring

/-- A circuit whose size is linear in the volume up to a polynomial in depth
and word length outputs a translation meeting the unconditional squared-
deviation bound for the actual input counts, including arbitrary rational
centering constants. -/
theorem translationChoice_frames (B : Type) [Fintype B] (q : ℕ) :
    ∃ D p : ℕ, ∀ (l w : ℕ), 1 ≤ l →
      ∃ f : Frame (CountBits B q l w) (Fin (keyWidth q l)),
      f.size ≤ Fintype.card (Fin q → Deck l)*D*(l+w+1)^p ∧
      ∀ (z : CountBits B q l w → Bool) (base mean : B → ℚ),
        (∀ s b, (∑ g, physicalCount z s b g) < 2^w) →
        ∃ v : Fin q → Deck l, f.eval z = keyWord q l v ∧
          CoverDeck.increment (centeredPrior z base) (candidateCounts z) mean v ≤
            (∑ h, CoverDeck.increment (centeredPrior z base) (candidateCounts z) mean h) /
              Fintype.card (Fin q → Deck l) := by
  obtain ⟨D,p,make⟩ := refinement_frames B q
  refine ⟨D,p,?_⟩
  intro l w hl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨f,hs,he⟩ := make k w
  refine ⟨f,hs,?_⟩
  intro z base mean fits
  obtain ⟨v,hv,hev⟩ := he z base mean fits
  obtain ⟨u,hu,havg⟩ := refineDigits_uniform q k (centeredPrior z base) (candidateCounts z) mean
  rw [hv,Option.some.injEq] at hu
  exact ⟨v,hev,hu.symm ▸ havg⟩

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCellAddressCircuit
section
/-! # Physical cell address circuit

The endpoint pointers are resolved by a shared batched lookup in the public site
directory. A stable segmented prefix scan orders internal wires, site staging
storage, and supplied endpoints. Zero-width markers return the ends of all three
regions for every cell. The public row capacities are fixed across histories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork Function
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private eqWord eqWord_eval eqWord_size from OAI.Fused.B0289
open scoped Classical

/-- All possible external incidences, ordered by source, destination, then port. -/
abbrev End (m n : ℕ) := (Fin m ⊕ Fin m) ⊕ Fin n

/-- Rows of the stable scan, including a zero-width total marker per cell after each region. -/
abbrev Row (s m n C : ℕ) := ((Fin m ⊕ Fin C) ⊕ (Fin s ⊕ Fin C)) ⊕ (End m n ⊕ Fin C)

/-- Number of slots before power-of-two padding. -/
def count (s m n C : ℕ) : ℕ := ((m+C)+(s+C))+(((m+m)+n)+C)

/-- Static physical order of the entire descriptor batch. -/
def order (s m n C : ℕ) : Row s m n C ≃ Fin (count s m n C) :=
  (((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv).sumCongr
    ((((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).sumCongr
      (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv

/-- Public field pins. Site keys and total marker cell keys use static code maps. -/
structure Fields (s m n C d k w : ℕ) (σ : Type*) where
  /-- Hardwired public IDs of the site directory rows. -/
  sites : Fin s ↪ Fin (2^d)
  /-- Cell IDs in the returned total rows. -/
  cells : Fin C ↪ Fin (2^k)
  /-- Dynamic cell placement from the public site directory. -/
  owner : Fin s → Fin k → σ
  /-- Dynamic source, destination, or attachment site pointer. -/
  ptr : End m n → Fin d → σ
  /-- Current physical cable widths, zero for holes. -/
  edgeWidth : Fin m → Fin w → σ
  /-- Private staging length, zero for empty site slots. -/
  auxWidth : Fin s → Fin w → σ
  /-- Width of each argument bundle. -/
  portWidth : Fin n → Fin w → σ

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- One lookup resolves every physical cable and argument endpoint to a cell ID. -/
noncomputable def labels : Frame σ (End m n × Fin k) :=
  PackedLookup.lookup (layout (Fin s) (End m n)) F.sites
    (fun u j => .input (F.owner u j)) (fun e j => .input (F.ptr e j))

/-- If the pointer refers to a given public site, its resolved label is the cell word there. -/
theorem labels_value (x : σ → Bool) (e : End m n) (v : Fin s) (h : value (x ∘ F.ptr e) = (F.sites v).val) :
    value (fun j => (labels F).eval x (e,j)) = value (x ∘ F.owner v) :=
  PackedLookup.lookup_value _ _ _ _ x e v h

private abbrev Work (σ : Type*) (m n k : ℕ) := σ ⊕ (End m n × Fin k)

private def loc (e : End m n) (j : Fin k) : Expr (Work σ m n k) := .input (.inr (e,j))

private def same (e : Fin m) : Expr (Work σ m n k) := eqWord (loc (.inl (.inl e))) (loc (.inl (.inr e)))

private noncomputable def key : Row s m n C → Fin k → Expr (Work σ m n k)
  | .inl (.inl (.inl e)) => loc (.inl (.inl e))
  | .inl (.inr (.inl v)) => fun j => .input (.inl (F.owner v j))
  | .inr (.inl e) => loc e
  | .inl (.inl (.inr c)) | .inl (.inr (.inr c)) | .inr (.inr c) => fixed (F.cells c)

private def wt : Row s m n C → Fin w → Expr (Work σ m n k)
  | .inl (.inl (.inl e)), j => (same e).and (.input (.inl (F.edgeWidth e j)))
  | .inl (.inr (.inl v)), j => .input (.inl (F.auxWidth v j))
  | .inr (.inl (.inl (.inl e))), j | .inr (.inl (.inl (.inr e))), j =>
    (same e).not.and (.input (.inl (F.edgeWidth e j)))
  | .inr (.inl (.inr p)), j => .input (.inl (F.portWidth p j))
  | _, _ => .const false

/-- The dynamic public quantities consumed by the weighted scan. -/
structure Data (s m n : ℕ) where
  /-- Resolved endpoint cell IDs. -/
  loc : End m n → ℕ
  /-- Current cell for each site. -/
  owner : Fin s → ℕ
  /-- Active cable widths. -/
  edge : Fin m → ℕ
  /-- Staging region lengths. -/
  aux : Fin s → ℕ
  /-- Supplied argument widths. -/
  port : Fin n → ℕ

/-- Decode the actual input and resolved cell words. -/
noncomputable def data (x : σ → Bool) : Data s m n where
  loc e := value fun j => (labels F).eval x (e,j)
  owner v := value (x ∘ F.owner v)
  edge e := value (x ∘ F.edgeWidth e)
  aux v := value (x ∘ F.auxWidth v)
  port p := value (x ∘ F.portWidth p)

/-- Cell key attached to each scanned row. -/
def Data.address (a : Data s m n) (code : Fin C → ℕ) : Row s m n C → ℕ
  | .inl (.inl (.inl e)) => a.loc (.inl (.inl e))
  | .inl (.inr (.inl v)) => a.owner v
  | .inr (.inl e) => a.loc e
  | .inl (.inl (.inr c)) | .inl (.inr (.inr c)) | .inr (.inr c) => code c

/-- A wire contributes to the private prefix or to both crossing endpoint columns. -/
def Data.weight (a : Data s m n) : Row s m n C → ℕ
  | .inl (.inl (.inl e)) => if a.loc (.inl (.inl e)) = a.loc (.inl (.inr e)) then a.edge e else 0
  | .inl (.inr (.inl v)) => a.aux v
  | .inr (.inl (.inl (.inl e))) | .inr (.inl (.inl (.inr e))) =>
    if a.loc (.inl (.inl e)) = a.loc (.inl (.inr e)) then 0 else a.edge e
  | .inr (.inl (.inr p)) => a.port p
  | _ => 0

private theorem zero_value : ∀ t, value (fun _ : Fin t => false) = 0
  | 0 => rfl
  | t+1 => by simp [value, zero_value t]

private theorem key_value (x : σ → Bool) (r : Row s m n C) :
    wordValue ((labels F).withInput.eval x) (key F r) = (data F x).address (fun c => (F.cells c).val) r := by
  rcases r with ((e|c)|(v|c)) | (e|c) <;> simp [key, Data.address, loc, wordValue,data,StatementCircuit.Expr.eval,fixed,Function.comp_def]

private theorem same_true (x : σ → Bool) (e : Fin m) :
    (same e).eval ((labels F).withInput.eval x) = true ↔
      (data F x).loc (.inl (.inl e)) = (data F x).loc (.inl (.inr e)) := by
  rw [same,eqWord_eval]
  simp only [wordValue,loc,StatementCircuit.Expr.eval,Frame.withInput_eval_inr,data]

private theorem wt_value (x : σ → Bool) (r : Row s m n C) :
    wordValue ((labels F).withInput.eval x) (wt F r) = (data F x).weight r := by
  let y := (labels F).withInput.eval x
  have eqb (e : Fin m) :
      (same e).eval y = decide ((data F x).loc (.inl (.inl e)) = (data F x).loc (.inl (.inr e))) :=
    Bool.eq_iff_iff.mpr ((same_true F x e).trans decide_eq_true_iff.symm)
  have mask (b : Bool) (z : Fin w → Bool) : value (fun i => b && z i) = if b then value z else 0 := by
    cases b <;> simp [zero_value]
  rcases r with ((e|c)|(v|c)) | (((e|e)|p)|c)
  all_goals try (simp [wt,Data.weight,wordValue,StatementCircuit.Expr.eval,zero_value,data,Function.comp_def]; done)
  all_goals
    change wordValue y _ = _
    simp only [wt, Data.weight, wordValue, StatementCircuit.Expr.eval,eqb,mask]
    by_cases h : (data F x).loc (.inl (.inl e)) = (data F x).loc (.inl (.inr e)) <;>
      simp [h]
  all_goals simp [y,data,Function.comp_def]


private abbrev B (s m n C : ℕ) := Nat.clog 2 (count s m n C)

/-- The ordinal of each real row after adding zero-width power-of-two padding. -/
def slot (r : Row s m n C) : Fin (2^B s m n C) :=
  Fin.castLE (Nat.le_pow_clog (by decide) _) (order s m n C r)

private noncomputable def raw (ij : Stable.Input (B s m n C) k w) : Expr (Work σ m n k) :=
  if h : ij.1.val < count s m n C then
    let r := (order s m n C).symm ⟨ij.1.val,h⟩
    ij.2.elim (key F r) (wt F r)
  else .const false

private noncomputable def source : Frame σ (Stable.Input (B s m n C) k w) :=
  (labels F).withInput.step (raw F)

/-- Full Boolean circuit producing absolute compact start addresses and all region endpoints. -/
noncomputable def frame : Frame σ (Row s m n C × Fin w) :=
  ((Stable.frame (B s m n C) k w).subst (source F)).select (fun rj => (slot rj.1,rj.2))

private theorem raw_key (x : σ → Bool) (r : Row s m n C) :
    Stable.key ((source F).eval x) (slot r) = (data F x).address (fun c => (F.cells c).val) r := by
  have hx := (order s m n C r).isLt
  simp only [Stable.key,source,Frame.step_eval,slot,raw,Fin.val_castLE,hx,dite_true,
    Fin.eta,Equiv.symm_apply_apply,Sum.elim_inl]
  exact key_value F x r

private theorem raw_wt (x : σ → Bool) (r : Row s m n C) :
    Stable.weight ((source F).eval x) (slot r) = (data F x).weight r := by
  have hx := (order s m n C r).isLt
  simp only [Stable.weight,source,Frame.step_eval,slot,raw,Fin.val_castLE,hx,dite_true,
    Fin.eta,Equiv.symm_apply_apply,Sum.elim_inr]
  exact wt_value F x r

private theorem sum_rows (x : σ → Bool) (pick : Fin (2^B s m n C) → Prop) [DecidablePred pick] :
    (∑ i, if pick i then Stable.weight ((source F).eval x) i else 0) =
      ∑ r : Row s m n C, if pick (slot r) then (data F x).weight r else 0 := by
  symm
  apply Fintype.sum_of_injective slot (fun _ _ h => (order s m n C).injective (Fin.ext (congrArg (fun u : Fin (2^B s m n C) => u.val) h)))
  · intro i hi
    have hn : ¬i.val < count s m n C := fun h => hi ⟨(order s m n C).symm ⟨i.val,h⟩,by
      apply Fin.ext; simp [slot]⟩
    simp [Stable.weight,source,raw,hn,StatementCircuit.Expr.eval,zero_value]
  · intro r
    rw [raw_wt]

/-- Each address word is the exact sum of earlier physical widths in that cell. -/
theorem frame_value (x : σ → Bool)
    (fit : ∀ v, (∑ r : Row s m n C, if (data F x).address (fun c => (F.cells c).val) r = v
      then (data F x).weight r else 0) < 2^w) (r : Row s m n C) :
    value (fun j => (frame F).eval x (r,j)) = ∑ t : Row s m n C,
      if (data F x).address (fun c => (F.cells c).val) t = (data F x).address (fun c => (F.cells c).val) r ∧
        order s m n C t < order s m n C r then (data F x).weight t else 0 := by
  let y := (source F).eval x
  have hf (v : ℕ) : bucket (Stable.key y) (Stable.weight y) v < 2^w := by
    unfold bucket
    rw [sum_rows F x (fun i => Stable.key y i = v)]
    simpa only [y,raw_key] using fit v
  simp only [frame,Frame.select_eval,Frame.subst_eval]
  rw [Stable.frame_value y hf, sum_rows F x (fun t => Stable.key y t = Stable.key y (slot r) ∧ t < slot r)]
  simp only [y,raw_key]
  rfl

end Packing.CellAddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCellAddressPhysical
section
/-! # The batched address scan on the actual adaptive network

A positive-width row in the scan is either a real internal cable, one real site
staging slab, one crossing incidence, or one external port. Zero-width holes
and markers contribute no slots. Site ownership is read through the actual
sparse pointers of the public input, including pointers that change between epochs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressPhysical

open Crossing CellAddressCircuit CellAddresses ParseBatchSort Function
open private endRow from OAI.Fused.B0061x1
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Sparse raw input fields for the given branch, with zero widths in all unused rows. -/
structure Represents (x : σ → Bool) : Prop where
  /-- A placed site stores its current cell. -/
  owner : ∀ v, value (x ∘ F.owner (siteID v)) = (F.cells (cell v)).val
  /-- Each live source pointer names the actual source. -/
  src : ∀ e, value (x ∘ F.ptr (.inl (.inl (edgeID e)))) = (F.sites (siteID (N.src e))).val
  /-- Each live destination pointer names the actual destination. -/
  dst : ∀ e, value (x ∘ F.ptr (.inl (.inr (edgeID e)))) = (F.sites (siteID (N.dst e))).val
  /-- A live port names the site to which it is attached. -/
  attach : ∀ p, value (x ∘ F.ptr (.inr (portID p))) = (F.sites (siteID (N.attach p))).val
  /-- The physical cable width register. -/
  edge : ∀ e, value (x ∘ F.edgeWidth (edgeID e)) = N.width e
  /-- The per-site staging width. -/
  stage : ∀ v, value (x ∘ F.auxWidth (siteID v)) = aux v
  /-- The port width register. -/
  port : ∀ p, value (x ∘ F.portWidth (portID p)) = bits p
  /-- Reserved cable holes have no live lanes. -/
  edgeHole : ∀ i, i ∉ Set.range edgeID → value (x ∘ F.edgeWidth i) = 0
  /-- Reserved site holes have no staging words. -/
  stageHole : ∀ i, i ∉ Set.range siteID → value (x ∘ F.auxWidth i) = 0
  /-- Reserved port holes have no supplied bits. -/
  portHole : ∀ i, i ∉ Set.range portID → value (x ∘ F.portWidth i) = 0

variable {x : σ → Bool}

private theorem srcKey (h : Represents N cell aux siteID edgeID portID F x) (e : N.Edge) :
    (data F x).loc (.inl (.inl (edgeID e))) = (F.cells (cell (N.src e))).val :=
  (labels_value F x _ _ (h.src e)).trans (h.owner _)

private theorem dstKey (h : Represents N cell aux siteID edgeID portID F x) (e : N.Edge) :
    (data F x).loc (.inl (.inr (edgeID e))) = (F.cells (cell (N.dst e))).val :=
  (labels_value F x _ _ (h.dst e)).trans (h.owner _)

private theorem portKey (h : Represents N cell aux siteID edgeID portID F x) (p : P) :
    (data F x).loc (.inr (portID p)) = (F.cells (cell (N.attach p))).val :=
  (labels_value F x _ _ (h.attach p)).trans (h.owner _)

variable (c : Fin C)

/-- The three kinds of live local word, ordered by their region in the bank. -/
abbrev Local := (N.InsideEdge cell c ⊕ {v : N.Site // cell v = c}) ⊕ Supplied N cell c

/-- The physical bit width of a local row. -/
def localWidth : Local N cell c → ℕ :=
  Sum.elim (Sum.elim (fun e => N.width e.val) (fun v => aux v.val)) (suppliedWidth N cell c)

/-- Every local row occurs once in the static sparse address circuit. -/
noncomputable def localRow : Local N cell c ↪ Row s m n C :=
  (((((Embedding.subtype _).trans edgeID).trans Embedding.inl).sumMap
    (((Embedding.subtype _).trans siteID).trans Embedding.inl)).sumMap
    (((endRow N cell c edgeID).sumMap ((Embedding.subtype _).trans portID)).trans Embedding.inl))

omit [Fintype σ] in
private theorem code_ne {u v : Fin C} (hn : u ≠ v) : (F.cells u).val ≠ (F.cells v).val :=
  fun h => hn (F.cells.injective (Fin.ext h))

private theorem sourceRow (e : Boundary N cell c) (hs : cell (N.src e.val.val) = c) :
    localRow N cell siteID edgeID portID c (.inr (.inl e)) = .inr (.inl (.inl (.inl (edgeID e.val.val)))) := by
  simp [localRow,endRow,hs]

private theorem destRow (e : Boundary N cell c) (hs : cell (N.src e.val.val) ≠ c) :
    localRow N cell siteID edgeID portID c (.inr (.inl e)) = .inr (.inl (.inl (.inr (edgeID e.val.val)))) := by
  simp [localRow,endRow,hs]

private theorem row_key_width (h : Represents N cell aux siteID edgeID portID F x) (u : Local N cell c) :
    (data F x).address (fun v => (F.cells v).val) (localRow N cell siteID edgeID portID c u) = (F.cells c).val ∧
    (data F x).weight (localRow N cell siteID edgeID portID c u) = localWidth N cell aux c u := by
  rcases u with (e|v) | (e|p)
  · change (data F x).loc (.inl (.inl (edgeID e.val))) = _ ∧
      (if (data F x).loc (.inl (.inl (edgeID e.val))) = (data F x).loc (.inl (.inr (edgeID e.val)))
        then (data F x).edge (edgeID e.val) else 0) = _
    rw [srcKey N cell aux siteID edgeID portID F h, dstKey N cell aux siteID edgeID portID F h,
      e.property.1,e.property.2,ite_eq_left rfl]
    exact ⟨rfl,h.edge _⟩
  · exact ⟨(h.owner _).trans (congrArg (fun t => (F.cells t).val) v.property),h.stage _⟩
  · rcases e.property with hs | hd
    · rw [sourceRow N cell siteID edgeID portID c e hs]
      simp only [Data.address,Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,code_ne F e.val.property,ite_false]
      exact ⟨congrArg (fun t => (F.cells t).val) hs,h.edge _⟩
    · have hs : cell (N.src e.val.val) ≠ c := fun eqn => e.val.property (eqn.trans hd.symm)
      rw [destRow N cell siteID edgeID portID c e hs]
      simp only [Data.address,Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,code_ne F e.val.property,ite_false]
      exact ⟨congrArg (fun t => (F.cells t).val) hd,h.edge _⟩
  · exact ⟨(portKey N cell aux siteID edgeID portID F h _).trans (congrArg (fun t => (F.cells t).val) p.property), h.port _⟩

private theorem covered (h : Represents N cell aux siteID edgeID portID F x) (t : Row s m n C)
    (ht : (data F x).weight t ≠ 0) : ∃ c, t ∈ Set.range (localRow N cell siteID edgeID portID c) := by
  rcases t with ((i|v)|(u|v)) | (((i|i)|p)|v)
  all_goals try (exact (ht rfl).elim)
  · have hr : i ∈ Set.range edgeID := by
      by_contra hn
      exact ht (by simp [Data.weight,show (data F x).edge i = 0 from h.edgeHole i hn])
    obtain ⟨e,rfl⟩ := hr
    by_cases eqn : cell (N.src e) = cell (N.dst e)
    · exact ⟨cell (N.src e),.inl (.inl ⟨e,rfl,eqn.symm⟩),rfl⟩
    · have hn := code_ne F eqn
      exact (ht (by simp [Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,hn])).elim
  · have hr : u ∈ Set.range siteID := by
      by_contra hn
      exact ht (h.stageHole u hn)
    obtain ⟨v,rfl⟩ := hr
    exact ⟨cell v,.inl (.inr ⟨v,rfl⟩),rfl⟩
  · have hr : i ∈ Set.range edgeID := by
      by_contra hn
      exact ht (by simp [Data.weight,show (data F x).edge i = 0 from h.edgeHole i hn])
    obtain ⟨e,rfl⟩ := hr
    by_cases eqn : cell (N.src e) = cell (N.dst e)
    · exact (ht (by simp [Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,eqn])).elim
    · refine ⟨cell (N.src e),.inr (.inl ⟨⟨e,eqn⟩,.inl rfl⟩),?_⟩
      simp [localRow,endRow]
  · have hr : i ∈ Set.range edgeID := by
      by_contra hn
      exact ht (by simp [Data.weight,show (data F x).edge i = 0 from h.edgeHole i hn])
    obtain ⟨e,rfl⟩ := hr
    by_cases eqn : cell (N.src e) = cell (N.dst e)
    · exact (ht (by simp [Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,eqn])).elim
    · refine ⟨cell (N.dst e),.inr (.inl ⟨⟨e,eqn⟩,.inr rfl⟩),?_⟩
      simp [localRow,endRow,eqn]
  · have hr : p ∈ Set.range portID := by
      by_contra hn
      exact ht (h.portHole p hn)
    obtain ⟨p,rfl⟩ := hr
    exact ⟨cell (N.attach p),.inr (.inr ⟨p,rfl⟩),rfl⟩

variable [Fintype P]

/-- Reindex the circuit's positive-width rows in one cell by the actual network words there. -/
theorem physical_sum (h : Represents N cell aux siteID edgeID portID F x) (pick : Row s m n C → Prop)
    [DecidablePred pick] :
    (∑ r : Row s m n C, if (data F x).address (fun v => (F.cells v).val) r = (F.cells c).val ∧ pick r
      then (data F x).weight r else 0) =
    ∑ u : Local N cell c, if pick (localRow N cell siteID edgeID portID c u) then localWidth N cell aux c u else 0 := by
  symm
  let row := localRow N cell siteID edgeID portID c
  apply Fintype.sum_of_injective row row.injective
  · intro t hnot
    by_cases hz : (data F x).weight t = 0
    · simp [hz]
    obtain ⟨c',u,rfl⟩ := covered N cell aux siteID edgeID portID F h t hz
    have hne : c' ≠ c := fun he => by subst c'; exact hnot ⟨u,rfl⟩
    have hk := (row_key_width N cell aux siteID edgeID portID F c' h u).1
    simp [hk, code_ne F hne]
  · intro u
    obtain ⟨hk,hw⟩ := row_key_width N cell aux siteID edgeID portID F c h u
    simp [row,hk,hw]

/-- Total bit count in the compact cell stack, before any padding. -/
theorem sum_width : (∑ u : Local N cell c, localWidth N cell aux c u) =
    guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c := by
  simp only [guessedSize,siteSize,suppliedSize,Fintype.sum_sum_type,localWidth,Sum.elim_inl,Sum.elim_inr]
  congr 3 <;> exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- The actual scan computes the prefix of the compact physical bits in this cell.
Only the capacity of the actual live cell banks has to fit the machine word. -/
theorem physical_prefix (h : Represents N cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    (r : Row s m n C) (hr : (data F x).address (fun v => (F.cells v).val) r = (F.cells c).val) :
    value (fun j => (frame F).eval x (r,j)) =
      ∑ u : Local N cell c, if order s m n C (localRow N cell siteID edgeID portID c u) < order s m n C r
        then localWidth N cell aux c u else 0 := by
  have hf (t : ℕ) : (∑ r : Row s m n C, if (data F x).address (fun v => (F.cells v).val) r = t
      then (data F x).weight r else 0) < 2^w := by
    by_cases hn : ∃ c, (F.cells c).val = t
    · obtain ⟨v,rfl⟩ := hn
      have heq := physical_sum N cell aux siteID edgeID portID F v h (fun _ => True)
      simp only [and_true,ite_true,sum_width] at heq
      rw [heq]
      exact fit v
    · have zero (r : Row s m n C) :
          (if (data F x).address (fun v => (F.cells v).val) r = t then (data F x).weight r else 0) = 0 := by
        by_cases hz : (data F x).weight r = 0
        · simp [hz]
        obtain ⟨v,u,rfl⟩ := covered N cell aux siteID edgeID portID F h r hz
        simp [(row_key_width N cell aux siteID edgeID portID F v h u).1,show (F.cells v).val ≠ t from fun hh => hn ⟨v,hh⟩]
      simp [zero]
  rw [frame_value F x hf,hr]
  exact physical_sum N cell aux siteID edgeID portID F c h (fun t => order s m n C t < order s m n C r)

end Packing.CellAddressPhysical

end BorderVNP
end Computability
end OAI
end
