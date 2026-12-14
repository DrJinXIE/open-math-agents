-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0328
import OAI.Fused.B0315x3
import OAI.Fused.B0275
import OAI.Fused.B0330x0
import OAI.Computability.RationalHitting.Feasibility
import OAI.Fused.B0331
import OAI.Fused.B0177
import OAI.Fused.B0194x2
import OAI.Fused.B0225x0
import OAI.Fused.B0330x1b
import OAI.Computability.BorderVNP.CellPacketInputSize
import OAI.Fused.B0287x1

-- SOURCE OAI.Computability.BorderVNP.PackedDeckCandidateBounds
section
/-! # A logarithmic working width for the varying-norm score -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open PackedDeckScore

variable {B G : Type*} [Fintype G] {m w : ℕ}

/-- Working width sufficient for input counts, cleared mean numerators, and every scalar
charge before summation over relative bins. -/
def choiceBits (N D K L : ℕ) :=
  Nat.log2 (K + L + 3*D*N^2*K^2 + 2*N^2*L*K) + 1

private theorem sum_bound (f : G → ℕ) (K : ℕ) (hk : ∀ g, f g ≤ K) : (∑ g, f g) ≤ Fintype.card G*K := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun g _ => hk g)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] using h

/-- The capacity needed in the score circuit follows from the magnitude of the raw counts and
the common-denominator numerators. -/
theorem charge_fits (D K L : ℕ) (x : Input B G m w → Bool)
    (counts_le : ∀ p t g, inputCounts x p t g ≤ K) (mean_le : ∀ t, meanNumerator x t ≤ L)
    (width : choiceBits (Fintype.card G) D K L ≤ w) (i : Fin m) (neg : Bool) (t : B) :
    charge D x i neg t < 2^w := by
  let n := Fintype.card G
  have h (p) := sum_bound (inputCounts x p t) K (counts_le p t)
  have hs := sum_bound (fun g => inputCounts x (some i) t g * inputCounts x (some i) t g)
    (K*K) (fun g => Nat.mul_le_mul (counts_le _ _ g) (counts_le _ _ g))
  have hc : charge D x i neg t ≤ K + L + 3*D*n^2*K^2 + 2*n^2*L*K := by
    cases neg with
    | false =>
      change D*n*(∑ g, inputCounts x (some i) t g * inputCounts x (some i) t g) +
        2*D*(∑ g, inputCounts x none t g)*(∑ g, inputCounts x (some i) t g) ≤ _
      calc
        _ ≤ D*n*(n*(K*K)) + 2*D*(n*K)*(n*K) := Nat.add_le_add (Nat.mul_le_mul_left _ hs)
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (h none)) (h (some i)))
        _ = 3*D*n^2*K^2 := by ring
        _ ≤ _ := by omega
    | true =>
      change 2*n*(meanNumerator x t)*(∑ g, inputCounts x (some i) t g) ≤ _
      calc
        _ ≤ 2*n*L*(n*K) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (mean_le t)) (h _)
        _ = 2*n^2*L*K := by ring
        _ ≤ _ := by omega
  exact (lt_of_le_of_lt hc Nat.lt_log2_self).trans_le (Nat.pow_le_pow_right (by decide) width)

/-- Input fields are representable at the same working width. -/
theorem fields_fit (N D K L : ℕ) :
    K < 2^choiceBits N D K L ∧ L < 2^choiceBits N D K L := by
  have h : K + L + 3*D*N^2*K^2 + 2*N^2*L*K < 2^choiceBits N D K L := Nat.lt_log2_self
  omega

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckCandidateCost
section
/-! # Linear-in-volume gate bound for the initial finite motion comparison -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open PackedDeckScore

/-- Combined word and address width for the per-candidate moment, bin, and final sum stages. -/
def workBits (B G : Type*) [Fintype B] [Fintype G] (w : ℕ) :=
  batchBits B Unit + batchBits G Unit + w + 1

private theorem sumCost_le (U : Type*) [Fintype U] (s L : ℕ)
    (hl : batchBits U Unit + sumBits U s + 1 ≤ 2*L) :
    queryCost (batchBits U Unit) 0 (sumBits U s) ≤ 2400*(Fintype.card U+2)*L^3 := by
  have hp := PackedHistogram.layout_size U Unit (by simp)
  have hb : 2^batchBits U Unit ≤ 2*(Fintype.card U+2) := by
    change 2^(Nat.clog 2 (Fintype.card U + Fintype.card Unit)) ≤ _
    simp only [Fintype.card_unit] at hp ⊢
    omega
  calc
    _ ≤ 2^batchBits U Unit * (150*(batchBits U Unit+0+sumBits U s+1)^3) := queryCost_le ..
    _ ≤ (2*(Fintype.card U+2)) * (150*(2*L)^3) :=
      Nat.mul_le_mul hb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simpa using hl) _))
    _ = _ := by ring

/-- The per-channel gate count is linear in tile volume times a polynomial in count width and
logarithmic index width, for fixed relative bin count. -/
theorem channelCost_le (B G : Type*) [Fintype B] [Fintype G] (w C e M z : ℕ) :
    let L := workBits B G w
    channelCost B G w C e M z ≤
      1 + Fintype.card B * (2 + 7200*(Fintype.card G+2)*L^3 + Fintype.card G*(C*(w+1)^e) +
        9*(M*(w+1)^z+w*(16*w+22)+1)) + 2400*(Fintype.card B+2)*L^3 := by
  intro L
  have hg (s : ℕ) (hs : s ≤ 2*w) : batchBits G Unit + sumBits G s + 1 ≤ 2*L := by
    simp only [sumBits, batchBits, Fintype.card_unit, L, workBits]
    omega
  have hb : batchBits B Unit + sumBits B w + 1 ≤ 2*L := by
    simp only [sumBits, batchBits, Fintype.card_unit, L, workBits]
    omega
  have h₁ := sumCost_le G w L (hg w (by omega))
  have h₂ := sumCost_le G (2*w) L (hg _ le_rfl)
  have h₃ := sumCost_le B w L hb
  unfold channelCost scalarCost momentCost
  calc
    _ ≤ 1 + Fintype.card B * (2 + 2*(2400*(Fintype.card G+2)*L^3) + Fintype.card G*(C*(w+1)^e) +
        2400*(Fintype.card G+2)*L^3 + 9*(M*(w+1)^z+w*(16*w+22)+1)) + 2400*(Fintype.card B+2)*L^3 := by gcongr
    _ = _ := by ring

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckWeightedChoice
section
/-!
# Finite motion choice with its actual rational mean

The finite motion candidates are averaged with their rational probabilities
and the subsequent deck translation is uniform. The Boolean frame updates
the running bin means before scoring the candidates. Its output exposes the
updated banks and the ordinal of the first minimizing candidate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

open PackedDeckCandidate PackedDeckScore
open VPVNP.VerifierNetwork (Frame)

/-- All gates in the mean update and finite-motion choice at one pack. -/
def candidateCost (B G : Type*) [Fintype B] [Fintype G] (m w U t C e M z : ℕ) :=
  (1 + Fintype.card B * meanCost G m w U t) + (1 + m*2*channelCost B G w C e M z +
    m*m*(sumBits B w+1)*(16*(sumBits B w+1)+22) + m*((15*(sumBits B w+1)+3)*m+1))

/-- Positive common-denominator weights specialize the mean updater and
score network to the given distribution. The gate constants are independent
of the finite index types, weights, cover size, and working width. -/
theorem weightedChoice_frames :
    ∃ U t C e M z : ℕ, ∀ (m : ℕ) (prob : Fin m → ℚ) (_ : ∀ c, 0 ≤ prob c) (_ : ∑ c, prob c = 1),
      ∃ P : ℕ, 0 < P ∧ ∀ (B G : Type) [Fintype B] [Fintype G] [Group G] (w : ℕ), P < 2^w →
      ∃ f : Frame (Input B G m w) (Input B G m w ⊕ Fin m),
        f.size ≤ candidateCost B G m w U t C e M z ∧
        (∀ x j, f.eval x (.inl (.inl j)) = x (.inl j)) ∧
        ∀ (x : Input B G m w → Bool) (base : B → ℚ) (K A : ℕ),
          (∀ b, ((P * Fintype.card G : ℕ) : ℚ) * base b = meanNumerator x b) →
          (∀ b, meanNumerator x b ≤ A) →
          (∀ s b g, inputCounts x s b g ≤ K) →
          choiceBits (Fintype.card G) (P * Fintype.card G) K (A+P*(Fintype.card G*K)) ≤ w →
          let μ := fun b => mean prob (fun c => inputCounts x (some c)) b 1
          (∀ b, ((P * Fintype.card G : ℕ) : ℚ) * (base b + μ b) =
            meanNumerator (f.eval x ∘ Sum.inl) b) ∧
          ∀ i, f.eval x (.inr i) = true ↔ (List.finRange m).argmin
            (fun j => uniformScore (inputCounts x none) (inputCounts x (some j)) base μ) = some i := by
  obtain ⟨U,t,makeUpdate⟩ := updateFrames
  obtain ⟨C,e,M,z,makeChoice⟩ := exists_choice
  refine ⟨U,t,C,e,M,z,?_⟩
  intro m prob hn hsum
  obtain ⟨P,pnum,hP,hnum,hprob,hmax⟩ := common_probability_denominator prob hn hsum
  refine ⟨P,hP,?_⟩
  intro B G instB instG groupG w hwidth
  have hw : 0 < w := by cases w with | zero => simp at hwidth; omega | succ _ => omega
  let n := Fintype.card G
  let D := P*n
  have hD : 0 < D := Nat.mul_pos hP Fintype.card_pos
  obtain ⟨upd,hu,bank,hup⟩ := makeUpdate B G m w hw pnum (fun c => (hmax c).trans_lt hwidth)
  obtain ⟨select,hs,hselect⟩ := makeChoice B G m w D hD
  let f := select.withInput.subst upd
  refine ⟨f,by simpa [f,candidateCost] using Nat.add_le_add hu hs,?_,?_⟩
  · intro x j
    simp [f,bank]
  · intro x base K A hbase hold hcount hbits
    let μ := fun b => mean prob (fun c => inputCounts x (some c)) b 1
    let L := A+P*(n*K)
    let y := upd.eval x
    have hcounts (s : Option (Fin m)) : inputCounts y s = inputCounts x s := by
      funext b g
      simp [y,inputCounts,bank]
    have htotal (c : Fin m) (b : B) : ∑ g, inputCounts x (some c) b g ≤ n*K := by
      simpa [n] using Finset.sum_le_sum (s := Finset.univ) (fun g _ => hcount (some c) b g)
    have hnext (b : B) : nextNumerator pnum x b ≤ L := by
      apply Nat.add_le_add (hold b)
      simpa [hnum] using weighted_le pnum (fun c => inputCounts x (some c)) b (fun c => htotal c b)
    have hfit : L < 2^w := (fields_fit n D K L).2.trans_le (Nat.pow_le_pow_right (by decide) hbits)
    have hnum' (b : B) : meanNumerator y b = nextNumerator pnum x b := hup x b ((hnext b).trans_lt hfit)
    have hscale (b : B) : (D : ℚ)*(base b+μ b) = meanNumerator y b := by
      rw [hnum']
      exact scaled_update hP hprob (fun c => inputCounts x (some c)) (meanNumerator x) base hbase b 1
    have hcharge : ∀ i neg b, charge D y i neg b < 2^w :=
      charge_fits D K L y (fun s b g => by rw [hcounts]; exact hcount s b g)
        (fun b => (hnum' b).le.trans (hnext b)) hbits
    have hfirst : f.eval x ∘ Sum.inl = y := by funext i; simp [f,y]
    refine ⟨fun b => by rw [hfirst]; exact hscale b,?_⟩
    intro i
    simpa [f,y,hcounts] using hselect y base μ hscale hcharge i

end PackedDeckMean

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckPackBanks
section
/-!
# The two count banks supplied to deck refinement

The prior tile counts pass through on the first channel. A shared one-hot
motion label selects a complete candidate bank for the second channel.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame Expr)
open BinPackingGames.Foundations.Complexity.CookLevin
open PackedDeckCandidate

/-- Count arrays, updated mean numerators, and one-hot finite motion label. -/
abbrev ChoicePins (B : Type*) (q l m w : ℕ) := Input B (Fin q → Deck l) m w ⊕ Fin m

private def bankExpr (B : Type*) (q l m w : ℕ) (p : CountBits B q l w) : Expr (ChoicePins B q l m w) :=
  if p.1 then PackedChoiceMux.read Sum.inr (fun j => .inl (.inl (some j,p.2))) else .input (.inl (.inl (none,p.2)))

/-- Realize the choice of a complete candidate array in parallel, one
short multiplexer per selected output bit. -/
noncomputable def packBanks (B : Type*) [Fintype B] (q l m w : ℕ) :
    Frame (ChoicePins B q l m w) (CountBits B q l w) := (Frame.initial id).step (bankExpr B q l m w)

theorem packBanks_size (B : Type*) [Fintype B] (q l m w : ℕ) :
    (packBanks B q l m w).size ≤ Fintype.card (CountBits B q l w)*(4*m+1) := by
  apply (Frame.step_size_le _ _ (4*m+1) ?_).trans_eq (Nat.zero_add _)
  intro p
  unfold bankExpr
  split
  · exact PackedChoiceMux.read_size _ _
  · change 1 ≤ 4*m+1
    omega

/-- The two physical count words exposed by the selected motion. -/
def bankWord {B : Type*} {q l m w : ℕ} (x : Input B (Fin q → Deck l) m w → Bool)
    (j : Fin m) (p : CountBits B q l w) := x (.inl (if p.1 then some j else none,p.2))

theorem packBanks_eval {B : Type*} [Fintype B] {q l m w : ℕ} (y : ChoicePins B q l m w → Bool)
    (x : Input B (Fin q → Deck l) m w → Bool) (j : Fin m)
    (hraw : ∀ p, y (.inl (.inl p)) = x (.inl p)) (hflag : ∀ i, y (.inr i) = true ↔ i=j) :
    (packBanks B q l m w).eval y = bankWord x j := by
  have hid : (Frame.initial id).eval y = y := funext (Frame.initial_eval id y)
  funext p
  rcases p with ⟨s,tail⟩
  cases s <;> simp [packBanks,bankExpr,bankWord,hid,StatementCircuit.Expr.eval,
    PackedChoiceMux.read_eval _ _ y j hflag,hraw]

@[simp] theorem physicalCount_bankWord {B : Type*} {q l m w : ℕ}
    (x : Input B (Fin q → Deck l) m w → Bool) (j : Fin m) (s : Bool) (b : B) (g : Fin q → Deck l) :
    physicalCount (bankWord x j) s b g = inputCounts x (if s then some j else none) b g := rfl

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckPackCost
section
/-!
# Linear-volume cost of the finite pack choice

The high cover contributes one lane per actual product tile. Only its binary
key width enters the polynomial factors in the sorting and scoring costs.
The number of candidates and the number of relative bins are fixed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting PackedDeckScore

private theorem log_lanes (m q l : ℕ) :
    Nat.clog 2 (m*Fintype.card (Fin q → Deck l)+2) ≤ m+2+keyWidth q l := by
  have h : Fintype.card (Fin q → Deck l) ≤ 2^(keyWidth q l) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (productKey q l).injective
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  calc
    _ ≤ m*2^(keyWidth q l)+2*2^(keyWidth q l) := Nat.add_le_add (Nat.mul_le_mul_left m h)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    _ = (m+2)*2^(keyWidth q l) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (m+2).lt_two_pow_self.le

private def keyBound (q : ℕ) : TimeBound := .const (90*q) * TimeBound.variable

private theorem key_le (q l w : ℕ) : keyWidth q l ≤ (keyBound q).eval (l+w+1) := by
  change q*(30*(l+1)*3) ≤ 90*q*(l+w+1)
  calc
    _ = 90*q*(l+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private def channelBound (B : Type*) [Fintype B] (q C e M z : ℕ) : TimeBound :=
  let X := TimeBound.variable
  let L := .const (batchBits B Unit) + (keyBound q+3) + X + 1
  let b := Fintype.card B
  1 + .const b * (2 + 7200*3*L^3 + .const C*X^e + 9*(.const M*X^z+X*(16*X+22)+1)) +
    2400 * .const (b+2) * L^3

private theorem channel_le (B : Type*) [Fintype B] (q l w C e M z : ℕ) :
    PackedDeckCandidate.channelCost B (Fin q → Deck l) w C e M z ≤
      Fintype.card (Fin q → Deck l) * (channelBound B q C e M z).eval (l+w+1) := by
  let G := Fin q → Deck l
  let V := Fintype.card G
  let b := Fintype.card B
  let S := l+w+1
  let L := batchBits B Unit + ((keyBound q).eval S+3) + S + 1
  have hv : 1 ≤ V := Fintype.card_pos
  have hw : w+1 ≤ S := by dsimp [S]; omega
  have hw' : w ≤ S := by omega
  have hkey := key_le q l w
  have hlog := log_lanes 1 q l
  have hg : batchBits G Unit ≤ (keyBound q).eval S+3 := by
    change Nat.clog 2 (V+1) ≤ _
    have hl : Nat.clog 2 (V+1) ≤ Nat.clog 2 (V+2) := Nat.clog_mono_right _ (by omega)
    simp only [one_mul] at hlog
    dsimp [S,V,G] at *; omega
  have hL : PackedDeckCandidate.workBits B G w ≤ L := by
    dsimp only [PackedDeckCandidate.workBits,L]; omega
  have hcount : V+2 ≤ 3*V := by omega
  have hscalar : 9*(M*(w+1)^z+w*(16*w+22)+1) ≤ V*(9*(M*S^z+S*(16*S+22)+1)) :=
    (show _ ≤ 9*(M*S^z+S*(16*S+22)+1) by gcongr).trans (Nat.le_mul_of_pos_left _ hv)
  have hsum : 2400*(b+2)*PackedDeckCandidate.workBits B G w^3 ≤ V*(2400*(b+2)*L^3) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 3)).trans (Nat.le_mul_of_pos_left _ hv)
  apply (PackedDeckCandidate.channelCost_le B G w C e M z).trans
  calc
    _ ≤ V + b*(2*V+7200*(3*V)*L^3+V*(C*S^e)+V*(9*(M*S^z+S*(16*S+22)+1))) +
        V*(2400*(b+2)*L^3) := by
      change 1+b*(2+7200*(V+2)*_+V*(C*(w+1)^e)+9*(M*(w+1)^z+w*(16*w+22)+1))+
        2400*(b+2)*_ ≤ _
      gcongr
      omega
    _ = V*(channelBound B q C e M z).eval S := by
      simp only [channelBound,L,b,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,
        TimeBound.eval_const,TimeBound.eval_numeral,TimeBound.eval_variable]; ring

private def meanBound (m q U t : ℕ) : TimeBound :=
  let X := TimeBound.variable
  let A := .const (m+2) + keyBound q + X + 1
  .const (m+1)*(2*X) + (1 + .const (m+1)*(.const U*X^t) + 2400*.const (m+2)*A^3)

private theorem mean_le (m q l w U t : ℕ) :
    PackedDeckMean.meanCost (Fin q → Deck l) m w U t ≤
      Fintype.card (Fin q → Deck l) * (meanBound m q U t).eval (l+w+1) := by
  let V := Fintype.card (Fin q → Deck l)
  let S := l+w+1
  let A := m+2 + (keyBound q).eval S + S + 1
  have hV : 1 ≤ V := Fintype.card_pos
  have hW : w+1 ≤ S := by dsimp [S]; omega
  have hw : w ≤ S := by omega
  have hn : m*V+1 ≤ (m+1)*V := by rw [add_mul,one_mul]; omega
  have hn' : m*V+1+1 ≤ (m+2)*V := by rw [add_mul]; omega
  have hb : Nat.clog 2 (m*V+1+1)+w+1 ≤ A := by
    change Nat.clog 2 (m*V+2)+w+1 ≤ A
    have h := log_lanes m q l
    have hk := key_le q l w
    dsimp only [A,S,V] at *; omega
  apply (PackedDeckMean.meanCost_le (Fin q → Deck l) m w U t).trans
  calc
    _ ≤ ((m+1)*V)*(2*S) + (V+((m+1)*V)*(U*S^t)+2400*((m+2)*V)*A^3) := by
      change (m*V+1)*(2*w)+(1+(m*V+1)*(U*(w+1)^t)+2400*(m*V+1+1)*_ ) ≤ _
      gcongr
    _ = V*(meanBound m q U t).eval S := by
      simp only [meanBound,A,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,
        TimeBound.eval_numeral,TimeBound.eval_const,TimeBound.eval_variable]; ring

/-- The motion scoring, mean update, and two selected count banks together
cost one factor of actual product-tile volume times a polynomial in the sum
of the cover depth and count width. The polynomial is common to every pack. -/
theorem packCost_uniform (B : Type*) [Fintype B] (q m U t C e M z : ℕ) :
    ∃ D p : ℕ, ∀ l w : ℕ,
      PackedDeckMean.candidateCost B (Fin q → Deck l) m w U t C e M z +
        Fintype.card (CountBits B q l w)*(4*m+1) ≤
          Fintype.card (Fin q → Deck l)*D*(l+w+1)^p := by
  let b := Fintype.card B
  let X := TimeBound.variable
  let A : TimeBound := X + .const (Nat.clog 2 (b+1)) + 1
  let choice : TimeBound := .const (m*m)*A*(16*A+22) + .const m*((15*A+3)*.const m+1)
  let budget := (1 + .const b * meanBound m q U t) +
    (1 + .const (m*2)*channelBound B q C e M z + choice) + .const (2*b)*X*.const (4*m+1)
  obtain ⟨D,p,_,_,hg⟩ := budget.growth
  refine ⟨D,p,?_⟩
  intro l w
  let G := Fin q → Deck l
  let V := Fintype.card G
  let S := l+w+1
  have hV : 1 ≤ V := Fintype.card_pos
  have hw : w ≤ S := by dsimp [S]; omega
  have ha : sumBits B w + 1 ≤ A.eval S := by
    change w + Nat.clog 2 (b+1) + 1 ≤ S + Nat.clog 2 (b+1) + 1; omega
  have hsel : m*m*(sumBits B w+1)*(16*(sumBits B w+1)+22) +
        m*((15*(sumBits B w+1)+3)*m+1) ≤ V*choice.eval S := by
    apply (Nat.le_mul_of_pos_left _ hV).trans'
    change _ ≤ m*m*A.eval S*(16*A.eval S+22)+m*((15*A.eval S+3)*m+1)
    gcongr
  have hcard : Fintype.card (CountBits B q l w) = 2*b*V*w := by
    simp only [CountBits,b,V,G,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]; ring
  have hm := mean_le m q l w U t
  have hc := channel_le B q l w C e M z
  calc
    _ ≤ (V+b*(V*(meanBound m q U t).eval S)) +
        (V + m*2*(V*(channelBound B q C e M z).eval S) + V*choice.eval S) +
        2*b*V*S*(4*m+1) := by
      rw [hcard]
      unfold PackedDeckMean.candidateCost
      rw [Nat.add_assoc (1+m*2*_) (m*m*_ *_) (m*_)]
      gcongr
    _ = V*budget.eval S := by
      simp only [budget,X,TimeBound.eval_mul,TimeBound.eval_add,TimeBound.eval_const,
        TimeBound.eval_variable,TimeBound.eval_numeral]; ring
    _ ≤ _ := by
      simpa only [mul_assoc] using Nat.mul_le_mul_left V (hg S (by dsimp [S]; omega))

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckPackSelection
section
/-! # One circuit selects the finite pack motion and its deck translation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)

/-- The selected motion, its two count banks, and the pullback tile address. -/
abbrev SelectionPins (B : Type*) (q l m w : ℕ) :=
  (ChoicePins B q l m w ⊕ CountBits B q l w) ⊕ Fin (keyWidth q l)

/-- Natural range and mean-bank invariants of the physical input at one pack. -/
structure PackInputFits {B : Type*} (q l m w P K A : ℕ)
    (x : Input B (Fin q → Deck l) m w → Bool) (base : B → ℚ) : Prop where
  /-- The previous accumulator is the cleared numerator of the previous means. -/
  mean : ∀ b, ((P * Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*base b = meanNumerator x b
  /-- Bound on the stored previous numerator. -/
  old : ∀ b, meanNumerator x b ≤ A
  /-- Bounds on physical counts, including the prior bank. -/
  counts : ∀ s b g, inputCounts x s b g ≤ K
  /-- A common bit width for counts and all scalar charge comparisons. -/
  width : let n := Fintype.card (Fin q → Deck l)
    choiceBits n (P*n) K (A+P*(n*K)) ≤ w

/-- Uniform source mean at one tile, independent of the tile by deck averaging. -/
noncomputable def packMean {B : Type*} {q l m w : ℕ} (prob : Fin m → ℚ)
    (x : Input B (Fin q → Deck l) m w → Bool) (b : B) : ℚ :=
  PackedDeckMean.mean prob (fun c => inputCounts x (some c)) b 1

/-- Meaning of every output port, and the conditional-expectation guarantee
of the combined finite-motion and deck choice. -/
structure PackSelected {B : Type*} [Fintype B] {q l m w : ℕ} (P : ℕ) (prob : Fin m → ℚ)
    (x : Input B (Fin q → Deck l) m w → Bool) (base : B → ℚ)
    (y : SelectionPins B q l m w → Bool) (j : Fin m) (h : Fin q → Deck l) : Prop where
  /-- The first minimizing finite motion is the unique flagged ordinal. -/
  flags : ∀ i, y (.inl (.inl (.inr i))) = true ↔ i = j
  /-- Every unselected count bank remains available to subsequent geometric reads. -/
  original : ∀ p, y (.inl (.inl (.inl (.inl p)))) = x (.inl p)
  /-- Both banks of the selected comparison, in the order expected by deck arithmetic. -/
  banks : ∀ p, y (.inl (.inr p)) = bankWord x j p
  /-- The pullback translation for counts; the physical posttranslation is its inverse. -/
  key : ∀ b, y (.inr b) = keyWord q l h b
  /-- The new accumulated bin means, with the same fixed probability denominator. -/
  updated : ∀ b, ((P * Fintype.card (Fin q → Deck l) : ℕ) : ℚ) * (base b + packMean prob x b) =
    meanNumerator (fun a => y (.inl (.inl (.inl a)))) b
  /-- The actual full choice costs no more than the average over both random choices. -/
  increment_le : CoverDeck.increment (centeredPrior (bankWord x j) base)
    (candidateCounts (bankWord x j)) (packMean prob x) h ≤
    ∑ i, prob i * uniformScore (inputCounts x none) (inputCounts x (some i)) base (packMean prob x)

private theorem first_minimum {m : ℕ} (prob score : Fin m → ℚ) (hn : ∀ i, 0 ≤ prob i)
    (hs : ∑ i, prob i = 1) :
    ∃ j, (List.finRange m).argmin score = some j ∧ score j ≤ ∑ i, prob i * score i := by
  have hm : 0 < m := by
    by_contra! hz
    have he : m = 0 := by omega
    subst m
    simp at hs
  cases he : (List.finRange m).argmin score with
  | none =>
    have hlen := congrArg List.length (List.argmin_eq_none.mp he)
    simp at hlen
    omega
  | some j =>
    refine ⟨j,rfl,?_⟩
    calc
      score j = ∑ i, prob i * score j := by rw [← Finset.sum_mul,hs,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (List.le_of_mem_argmin (List.mem_finRange i) he) (hn i)

/-- One shared circuit for the exact two-part choice. The finite probability
denominator is selected before the cover level. -/
theorem packSelection_frames (B : Type) [Fintype B] (q m : ℕ) (prob : Fin m → ℚ)
    (hn : ∀ i, 0 ≤ prob i) (hsum : ∑ i, prob i = 1) :
    ∃ P U t C e M z D p : ℕ, 0 < P ∧ ∀ (l w : ℕ), 1 ≤ l → P < 2^w →
      ∃ f : Frame (Input B (Fin q → Deck l) m w) (SelectionPins B q l m w),
        f.size ≤ PackedDeckMean.candidateCost B (Fin q → Deck l) m w U t C e M z +
          Fintype.card (CountBits B q l w)*(4*m+1) + Fintype.card (Fin q → Deck l)*D*(l+w+1)^p ∧
        ∀ x base K A, PackInputFits q l m w P K A x base →
          ∃ j h, PackSelected P prob x base (f.eval x) j h := by
  obtain ⟨U,t,C,e,M,z,hfinite⟩ := PackedDeckMean.weightedChoice_frames
  obtain ⟨P,hP,makeFinite⟩ := hfinite m prob hn hsum
  obtain ⟨D,p,makeDeck⟩ := translationChoice_frames B q
  refine ⟨P,U,t,C,e,M,z,D,p,hP,?_⟩
  intro l w hl hw
  obtain ⟨win,hsize,horig,hwin⟩ := makeFinite B (Fin q → Deck l) w hw
  obtain ⟨deck,hdeck,choose⟩ := makeDeck l w hl
  let staged := (packBanks B q l m w).withInput.subst win
  let next := (deck.subst (Frame.initial (Sum.inr : CountBits B q l w → ChoicePins B q l m w ⊕ _))).withInput
  let f := next.subst staged
  refine ⟨f,?_,?_⟩
  · simpa [f,next,staged] using Nat.add_le_add (Nat.add_le_add hsize (packBanks_size B q l m w)) hdeck
  · intro x base K A hx
    obtain ⟨hmean,hflag⟩ := hwin x base K A hx.mean hx.old hx.counts hx.width
    let score i := uniformScore (inputCounts x none) (inputCounts x (some i)) base (packMean prob x)
    obtain ⟨j,hj,havg⟩ := first_minimum prob score hn hsum
    have flags (i : Fin m) : win.eval x (.inr i) = true ↔ i=j := by
      rw [hflag]
      change (List.finRange m).argmin score = some i ↔ _
      rw [hj,Option.some.injEq]
      exact eq_comm
    have hb := packBanks_eval (win.eval x) x j (horig x) flags
    have hmid : staged.eval x = Sum.elim (win.eval x) (bankWord x j) := by
      funext a
      cases a <;> simp [staged,hb]
    let n := Fintype.card (Fin q → Deck l)
    let L := A+P*(n*K)
    have hL : L < 2^w := (fields_fit n (P*n) K L).2.trans_le (Nat.pow_le_pow_right (by decide) hx.width)
    have hcap : n*K < 2^w := lt_of_le_of_lt (by
      have hmult := Nat.mul_le_mul_right (n*K) (show 1 ≤ P from hP)
      dsimp [L]
      simpa only [one_mul] using hmult.trans (Nat.le_add_left _ A)) hL
    have hfits (s : Bool) (b : B) : (∑ g, physicalCount (bankWord x j) s b g) < 2^w := by
      have h := Finset.sum_le_sum (s := Finset.univ) (fun g _ => hx.counts (if s then some j else none) b g)
      exact (by simpa [n] using h : (∑ g, physicalCount (bankWord x j) s b g) ≤ n*K).trans_lt hcap
    obtain ⟨h,hkey,hbound⟩ := choose (bankWord x j) base (packMean prob x) hfits
    have hroute : (Frame.initial (Sum.inr : CountBits B q l w → ChoicePins B q l m w ⊕ _)).eval
        (staged.eval x) = bankWord x j := by funext a; simp [hmid]
    have first (a : ChoicePins B q l m w) : f.eval x (.inl (.inl a)) = win.eval x a := by
      simp [f,next,hmid]
    refine ⟨j,h,⟨fun i => by rw [first]; exact flags i,
      fun p => by rw [first]; exact horig x p, fun a => by simp [f,next,hmid],
      fun b => by simp [f,next,hroute,hkey],?_,?_⟩⟩
    · intro b
      have hbank : (fun a => f.eval x (.inl (.inl (.inl a)))) = win.eval x ∘ Sum.inl :=
        funext fun a => first (.inl a)
      rw [hbank]
      exact hmean b
    · apply hbound.trans
      change score j ≤ ∑ i, prob i * score i
      exact havg

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankEmit
section
/-! # Joint word output of the complete fixed seed-bank packet collection

One frame prepares the shared arithmetic, then emits each site's tagged record
sequence. The gate budget is linear in the seed count, quadratic in word width,
and independent of the matched multiplicity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open CellSparse Word Crossing Shortening.StaticRows ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- One actual packet word of one fixed seed site. -/
noncomputable abbrev Output := Σ v : TemplateSite e, Fin (BankPacket.tape (rows e first v)).length

/-- Arithmetic expression for an emitted packet word. -/
noncomputable def expr (z : Output e first) : WidthExpr (Operands e z.1) :=
  (BankPacket.tape (rows e first z.1))[z.2]

/-- Number of arithmetic expression nodes of the final serialization phase. -/
noncomputable def nodes := ∑ z : Output e first, (expr e first z).nodes

/-- The actual merged-ID, relocated records of a single seed site at these public fields. -/
noncomputable def emitted (raw : Raw e → ℕ) (v : TemplateSite e) : List Record :=
  (rows e first v).map (BankPacket.RecordCode.read (fun i => word e raw (pin e v i)))

/-- The tagged numerical word is exactly its word in the serialized sparse record list. -/
theorem expr_packet (raw : Raw e → ℕ) (z : Output e first) :
    (expr e first z).eval (fun i => word e raw (pin e z.1 i)) =
      (Packet.fieldList Packet.record (emitted e first raw z.1))[z.2.val]?.getD 0 := by
  unfold emitted
  rw [← BankPacket.tape_eval]
  simp [expr]

/-- One shared Boolean circuit produces every flat tagged packet word at every
paid seed site. The input consists of the matched size and guessed histogram
together with the earlier pass's concrete address columns. -/
theorem exists_packetFrame {S σ : Type*} [Fintype S] [Fintype σ] (w : ℕ)
    (source : Frame σ (S × Raw e × Fin w)) :
    ∃ f : Frame σ (S × Output e first × Fin w),
      f.size ≤ source.size + 3 + Fintype.card S *
        ((BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      ∀ x s, let raw := fun i => value (fun j => source.eval x (s,i,j))
        Fits e w raw → ∀ z : Output e first,
          (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) →
          value (fun j => f.eval x (s,z,j)) =
            (Packet.fieldList Packet.record (emitted e first raw z.1))[z.2.val]?.getD 0 := by
  classical
  obtain ⟨pre,hpre,pe⟩ := exists_prepare e w source
  let leaf (t : S × Output e first) := ((expr e first t.2).frame w).subst
    (Frame.initial (fun i : Operands e t.2.1 × Fin w => (t.1,pin e t.2.1 i.1,i.2)))
  obtain ⟨joint,hj,he⟩ := Crossing.exists_parallelFrames leaf
  let select (i : S × Output e first × Fin w) : Σ _ : S × Output e first, Fin w := ⟨(i.1,i.2.1),i.2.2⟩
  refine ⟨(joint.select select).subst pre, ?_, ?_⟩
  · have hl (t : S × Output e first) : (leaf t).size ≤ (expr e first t.2).nodes * (100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (expr e first t.2).frame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
    have htotal : (∑ i : S × Output e first, (expr e first i.2).nodes * (100*(w+1)^2)) =
        Fintype.card S * (nodes e first * (100*(w+1)^2)) := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
        nodes,← Finset.sum_mul,Nat.mul_assoc]
    rw [htotal] at hsum
    simp only [Frame.subst_size,Frame.select_size,Nat.add_mul,Nat.mul_add] at hpre ⊢
    omega
  · intro x s raw hfit z hword
    let input := fun i : Operands e z.1 × Fin w => pre.eval x (s,pin e z.1 i.1,i.2)
    have hinput : (fun i => value (fun j => input (i,j))) = (fun i => word e raw (pin e z.1 i)) :=
      funext fun i => pe x s hfit (pin e z.1 i)
    have hvalue : (fun j => ((joint.select select).subst pre).eval x (s,z,j)) =
        ((expr e first z).frame w).eval input := by
      funext j
      simp [select,he,leaf,input]
      congr 1
      funext k
      simp
    have hsafe : (expr e first z).Fits w (fun i => value (fun j => input (i,j))) := hinput.symm ▸ hword
    rw [hvalue,(expr e first z).frame_value w input hsafe,hinput,expr_packet]

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankSiteHooks
section
/-! # Physical site acceptance for an emitted seed and its clipped hooks

The seed compiler's actual origin packet and terminal packets read the public
site offsets and canonical cable starts. The terminal assignments may belong to
different cells. Each clipped wire supplies its own side of the gathered word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Crossing.Profile Crossing.Profile.Cell Shortening Shortening.SeedIntervals
open BankPacket BankCircuit CellSparse
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable (raw : Raw e → ℕ)

/-- The public operands of the seed's origin packet. -/
noncomputable def originWords : SiteInput D e.count → ℕ :=
  fun i => word e raw (pin e (.inl ()) i)

/-- The public operands of one actual terminal of the seed. -/
noncomputable def terminalWords (t : Fin D × Bool) : SiteInput D e.count → ℕ :=
  fun i => word e raw (pin e (.inr (.inl t)) i)

variable (first : Fin D × Bool)

/-- The returned origin records test the selector words at the physical bases
and fix all allocated bits behind the emitted origin offset. -/
theorem emitted_origin_accept (j : ℕ) (p : Fin e.count → ℕ)
    (hcount : ∀ i, raw (.inl i) = i.elim j p) (boxes : List (List Factor)) (bank : ℕ → Bool) :
    let x := originWords e raw
    let L := originLayout (Fin D × Bool) j e.count
    let phys := fun u => physicalPort m x (.inl u)
    (∀ r ∈ emitted e first raw (.inl ()),r.Valid boxes bank) ↔
      Stages L (fun t => bank (x none+t)) (fun u i k => bank ((phys u).atBit i k)) ∧
        originTest first p (fun u => selector (j := j) bank (phys u)) := by
  apply origin_accept_iff
  change headerWord (D := D) m (fun i => raw (.inl i)) = _
  rw [funext hcount]

/-- The linear terminal destination addressed by all clipped hooks of this orientation. -/
noncomputable def gatheredPort (j : ℕ) (p : Fin e.count → ℕ) (t : Fin D × Bool) : Port :=
  ((terminalLayout j m p).port (.inr (.inl ()))).shift (terminalWords e raw t none)

variable [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {S : Type} (bin : N.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (binName : S → ℕ) (siteName : N.Site → ℕ) (positive : N.Edge → Bool) (a : S)
variable (cuts : Ports ((layout N bin perm m).cutWidths ((partition N bin perm m).part a)))
variable (hooks : ∀ d, {z : N.Edge // bin z = some (perm d a)} → Bool → Port)
variable (boxes : Fin D × Bool → List (List Factor)) (bank : Fin D × Bool → ℕ → Bool)

/-- All emitted terminal packets and all clipped-hook rows accept exactly the
physical terminal predicates on the true gathered exterior words. Each accepted
assignment has the prescribed padded auxiliary bits at every terminal. -/
theorem emitted_terminals_hooks_accept (p : Fin e.count → ℕ)
    (hp : ∑ t, p t = blocks N bin perm m a)
    (hcount : ∀ i, raw (.inl i) = i.elim (blocks N bin perm m a) p)
    (hread : ∀ d z src k, let r := endpointRecord N bin perm m binName siteName positive a d z src
      bank (d,r.side) ((hooks d z src).atBit 0 k.val) = hookBit N bin perm m a cuts d z src k) :
    let j := blocks N bin perm m a
    let L := terminalLayout j m p
    let gathered := (bundle N bin perm m positive a).gather cuts
    ((∀ t r, r ∈ emitted e first raw (.inr (.inl t)) → r.Valid (boxes t) (bank t)) ∧
      ∀ d z src, let r := endpointRecord N bin perm m binName siteName positive a d z src
        (directHook r.wire (hooks d z src) (gatheredPort e raw j p (d,r.side))).Valid
          (boxes (d,r.side)) (bank (d,r.side))) ↔
    ∀ t, let x := terminalWords e raw t
      let phys := fun r => physicalPort m x (.inr r)
      let s := selector (A := e.count) (j := j) (bank t) (phys (.inl ()))
      let f := feeders (b := m) p (bank t) (fun a' => phys (.inr (.inr a')))
      Stages L (fun i => bank t (x none+i)) (terminalData p s f (gathered t)) ∧
        terminalTest p s f (gathered t) := by
  intro j L gathered
  rw [directHooksAt_iff N bin perm m binName siteName positive a cuts hooks
    (gatheredPort e raw j p) boxes bank hread]
  have hh (t : Fin D × Bool) :
      localHeader (terminalWords e raw t) = headerWord m (fun i => i.elim j p) := by
    change headerWord (D := D) m (fun i => raw (.inl i)) = _
    rw [funext hcount]
  have one (t : Fin D × Bool) := terminal_accept_iff m j p (terminalWords e raw t) (hh t)
    (boxes t) (bank t) hp (gathered t)
  constructor
  · rintro ⟨hrec,hhook⟩ t
    exact (one t).mp ⟨hrec t,hhook t⟩
  · intro h
    exact ⟨fun t => ((one t).mpr (h t)).1,fun t => ((one t).mpr (h t)).2⟩

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankProfileFactor
section
/-! # The sewn physical factors at an origin and a terminal

Each seed reads selectors and feeders on its actual named bank cables.
Its input word is the true concatenation of its clipped hooks in the sewn
assignment. These observations identify the factors of the combining step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (a : S)
private noncomputable abbrev J := blocks p.layout bin perm m a
private noncomputable abbrev part := partition p.layout bin perm m
private noncomputable abbrev B := bundle p.layout bin perm m positive a
variable (y : (G e p bin perm positive first q).Assignment)

/-- The actual hook assignment at this seed, in the two-ended cut-port representation. -/
noncomputable def cuts := (part p bin perm (m := m)).inputs (fun z => y (.inl z)) a

/-- The physical selector blocks on a sewn spoke. -/
noncomputable def selectors (t : Fin D × Bool) :
    Fin (J p bin perm (m := m) a) → Fin (Nat.clog 2 e.count) → Fin 2 :=
  Profile.spokeBlocks (y (.inr (.inr ⟨a,.inl t⟩)))

/-- The compacted physical blocks on a feeder for one term at this terminal. -/
def feederBlocks (t : Fin D × Bool) (u : Fin e.count) : Fin ((q a).val u) → Fin m → Bool :=
  Profile.blocks (y (.inr (.inr ⟨a,.inr (.inl (u,t))⟩)))

private theorem parallel_read {D : ℕ} {P A : Type} {bits : P → ℕ} {R : Type*} [Fintype A]
    {N : Network D P bits} (t : AddressPartition N A)
    (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))
    (T : ∀ a, (G a).Tables R)
    (z : (t.parallel G).Assignment) (h : Ports (N.cutWidths t.selected)) (a : A) (v : (G a).Site) :
    (t.parallel G).read (t.parallelTables G T) z h ⟨a,v⟩ =
      (G a).read (T a) (fun u => z ⟨a,u⟩) (t.inputs h a) v := by
  apply congrArg (T a v _)
  funext u
  rcases u with ⟨u | u, hu⟩ <;> rfl

private theorem seed_read (x : Ports bits) (v : TemplateSite e) :
    (G e p bin perm positive first q).read (output e p bin perm positive first q).table y x (.inr ⟨a,v⟩) =
      (e.profile (J p bin perm (m := m) a) (q a).val).read
        (e.profileTables (J p bin perm (m := m) a) (q a).val first)
        (fun z => y (.inr (.inr ⟨a,z⟩))) ((B p bin perm (m := m) positive a).gather
          (cuts e p bin perm positive first q a y)) v := by
  let j := blocks p.layout bin perm m
  let t := partition p.layout bin perm m
  let bundles := bundle p.layout bin perm m positive
  let src := pieces (m := m) p bin perm
  let tables := seedTables e j (p := src) t bundles first q
  let H := seedNetwork e j (p := src) t bundles q
  let z : (t.parallel H).Assignment := fun u => y (.inr (.inr u))
  let h : Ports (src.layout.cutWidths t.selected) := fun u => y (.inl u)
  change (t.parallel H).read (t.parallelTables H tables) z h ⟨a,v⟩ = _
  trans (H a).read (tables a) (fun u => z ⟨a,u⟩) (t.inputs h a) v
  · exact parallel_read t H tables z h a v
  · rfl

/-- The actual sewn table at the origin is exactly its selector/histogram indicator. -/
theorem origin_factor (x : Ports bits) :
    (G e p bin perm positive first q).read (output e p bin perm positive first q).table y x (.inr ⟨a,.inl ()⟩) =
      if Profile.originTest first (q a).val (selectors e p bin perm positive first q a y) then 1 else 0 := by
  rw [seed_read]
  rfl

/-- The physical terminal factor reads precisely the selector, compact feeder
blocks and gathered actual hook assignment of this terminal. -/
theorem terminal_factor (x : Ports bits) (t : Fin D × Bool) :
    (G e p bin perm positive first q).read (output e p bin perm positive first q).table y x (.inr ⟨a,.inr (.inl t)⟩) =
      if Profile.terminalTest (q a).val (selectors e p bin perm positive first q a y t)
        (feederBlocks e p bin perm positive first q a y t)
        ((B p bin perm (m := m) positive a).gather (cuts e p bin perm positive first q a y) t) then 1 else 0 := by
  rw [seed_read]
  rfl

end Packing.BankSite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankReferences
section
/-! # Physical site and cable addresses of the seed packet operands

Selectors and feeders refer to the fixed bank rectangles of the actual sewn
network. An internal paid-site bundle is either one of its one-copy edges or
an attached terminal feeder. The same static endpoint choice works on every
histogram branch, including self-loops.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

private noncomputable def paidReference (a : Fin e.count) (v : (e.net a).Site) :
    PaidBox.Bundle (e.net a) v → Option (TemplateEdge e × Bool)
  | .inl z => some (.inr (.inr ⟨a,z.val⟩),decide ((e.net a).src z.val = v))
  | .inr u => some (.inr (.inl (a,u.val)),false)

/-- Canonical cable and end required by one physical site input. False selects
the destination end, true the source. Unused rectangular pins carry zero. -/
noncomputable def reference : (v : TemplateSite e) → Bases e v → Option (TemplateEdge e × Bool)
  | .inl _, .inl u => some (.inl u,true)
  | .inl _, .inr _ => none
  | .inr (.inl u), .inr (.inl _) => some (.inl u,false)
  | .inr (.inl u), .inr (.inr (.inr a)) => some (.inr (.inl (a,u)),true)
  | .inr (.inl _), _ => none
  | .inr (.inr ⟨a,v⟩), r =>
    paidReference e a v ((Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r)

/-- Every physical reference picks an actual endpoint at its own template site. -/
theorem reference_at (v : TemplateSite e) (r : Bases e v) (u : TemplateEdge e) (source : Bool)
    (h : reference e v r = some (u,source)) :
    (if source then templateSrc e u else templateDst e u) = v := by
  rcases v with o | z | ⟨a,v⟩
  · rcases o with ⟨⟩
    rcases r with s | r
    · cases h; rfl
    · cases h
  · rcases r with s | (_ | _ | t)
    · cases h
    · cases h; rfl
    · cases h
    · cases h; rfl
  · change paidReference e a v ((Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r) = _ at h
    generalize hz : (Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r = z at h
    cases z with
    | inl z =>
      change some (.inr (.inr ⟨a,z.val⟩),decide ((e.net a).src z.val = v)) = some (u,source) at h
      cases h
      by_cases hs : (e.net a).src z.val = v
      · simp [hs,templateSrc]
      · have hd := z.property.resolve_left hs
        simp [hs,hd,templateDst]
    | inr z =>
      change some (.inr (.inl (a,z.val)),false) = some (u,source) at h
      cases h
      simp [templateDst,z.property]

/-- Absolute site slot in the bank rectangle, independent of the input pack. -/
noncomputable def siteSlot {n : ℕ} (old : ℕ) (seed : Fin n) (v : TemplateSite e) :
    Fin (siteCapacity e old n) :=
  finSumFinEquiv (.inr (finProdFinEquiv (seed,Fintype.equivFin (TemplateSite e) v)))

/-- Absolute edge slot after the two hook rectangles and the retained-band rectangle. -/
noncomputable def edgeSlot {n : ℕ} (old : ℕ) (seed : Fin n) (u : TemplateEdge e) :
    Fin (edgeCapacity e old n) :=
  finSumFinEquiv (.inr (finSumFinEquiv (.inr (finProdFinEquiv (seed,Fintype.equivFin (TemplateEdge e) u)))))

/-- The slot read by the public address pass is exactly the seed site's actual stable row. -/
theorem siteSlot_actual {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} {s n : ℕ} (old : p.layout.Site ↪ Fin s) (seed : A ↪ Fin n)
    (a : A) (v : TemplateSite e) : siteSlot e s (seed a) v = siteRows e p old seed (.inr ⟨a,v⟩) := rfl

/-- The slot queried for a selector, feeder or internal cable is its true physical
row in every branch, regardless of the count vector. -/
theorem edgeSlot_actual [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {k n : ℕ} (old : p.layout.Edge ↪ Fin k) (seed : A ↪ Fin n) (a : A) (u : TemplateEdge e) :
    edgeSlot e k (seed a) u = outputRows e p bin perm positive first q old seed (.inr (.inr ⟨a,u⟩)) := rfl

/-- The actual owner site of the selected end of the sewn edge. -/
theorem reference_site [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (a : A) (v : TemplateSite e) (r : Bases e v) (u : TemplateEdge e) (source : Bool)
    (h : reference e v r = some (u,source)) :
    let L := (output e p bin perm positive first q).layout
    let edge : L.Edge := .inr (.inr ⟨a,u⟩)
    (if source then L.src edge else L.dst edge) = .inr ⟨a,v⟩ := by
  have he := reference_at e v r u source h
  have hf := bank_fields e p bin perm positive first q a u
  cases source
  · change templateDst e u = v at he
    exact hf.2.1.trans (congrArg (fun z => (Sum.inr ⟨a,z⟩ : SiteShape e p A)) he)
  · change templateSrc e u = v at he
    exact hf.1.trans (congrArg (fun z => (Sum.inr ⟨a,z⟩ : SiteShape e p A)) he)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankInstall
section
/-! # Selecting the true physical fields for every seed packet

The cell address pass produces canonical starts for source and destination
cable ends and the site staging areas. Each bank template reads a static
slot of that pass. Empty rectangle pins use one shared zero gate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening.StaticRows VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

/-- Cell address pass output order: cable/argument ends, site prefixes, then
the three ends of the internal, auxiliary, and supplied regions of each cell. -/
abbrev Views := CellAddressViews.View

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) {S : Type*} [Fintype S]
variable {n p C : ℕ} (seed : S ↪ Fin n) (oldSites oldEdges : ℕ)

private abbrev V := Views (siteCapacity e oldSites n) (edgeCapacity e oldEdges n) p C

private noncomputable def endPin (s : S) (u : TemplateEdge e) (source : Bool) :
    V (p := p) (C := C) e oldSites oldEdges (n := n) :=
  let k := edgeSlot e oldEdges (seed s) u
  if source then .inl (.inl (.inl k)) else .inl (.inl (.inr k))

variable {σ : Type*} [Fintype σ] {w : ℕ}
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (view : Frame σ (V (p := p) (C := C) e oldSites oldEdges (n := n) × Fin w))
variable (ids : Frame σ (Fin (siteCapacity e oldSites n) × Fin w))

/-- Numeric inputs of the bank circuit in terms of true site and cable address views. -/
noncomputable def rawWord (x : σ → Bool) (s : S) : Raw e → ℕ
  | .inl i => value (fun j => counts.eval x (s,i,j))
  | .inr ⟨v,none⟩ => value (fun j => view.eval x (.inr (.inl (siteSlot e oldSites (seed s) v)),j))
  | .inr ⟨v,some none⟩ => value (fun j => ids.eval x (siteSlot e oldSites (seed s) v,j))
  | .inr ⟨v,some (some r)⟩ =>
    match reference e v r with
    | none => 0
    | some (u,source) => value (fun j => view.eval x (endPin e seed oldSites oldEdges s u source,j))

private noncomputable def zero : Frame σ Unit :=
  (Frame.initial (Empty.elim : Empty → σ)).step (fun _ => .const false)

private theorem zero_size : (zero (σ := σ)).size ≤ 1 := by
  simpa [zero] using Frame.step_size_le (Frame.initial (Empty.elim : Empty → σ))
    (fun _ : Unit => .const false) 1 (fun _ => le_rfl)

private theorem false_word {w : ℕ} : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa only [value,Bool.toNat_false,zero_mul,zero_add] using ih

/-- Concrete Boolean pin selection from the public profile, cell-layout, and box-ID frames.
All operands are read from the exact static geometry rows. -/
noncomputable def install : Frame σ (S × Raw e × Fin w) :=
  let all := Crossing.parallelFrame counts (Crossing.parallelFrame view (Crossing.parallelFrame ids zero))
  all.select fun (i : S × Raw e × Fin w) => match i.2.1 with
    | .inl h => .inl (i.1,h,i.2.2)
    | .inr ⟨v,none⟩ => .inr (.inl (.inr (.inl (siteSlot e oldSites (seed i.1) v)),i.2.2))
    | .inr ⟨v,some none⟩ => .inr (.inr (.inl (siteSlot e oldSites (seed i.1) v,i.2.2)))
    | .inr ⟨v,some (some r)⟩ =>
      match reference e v r with
      | none => .inr (.inr (.inr ()))
      | some (u,source) => .inr (.inl (endPin e seed oldSites oldEdges i.1 u source,i.2.2))

/-- The three source programs occur once, and absent rectangular pins share one zero. -/
theorem install_size :
    (install e seed oldSites oldEdges counts view ids).size ≤ counts.size + view.size + ids.size + 1 := by
  simp only [install,Frame.select_size,Crossing.parallelFrame_size]
  have h := zero_size (σ := σ)
  omega

/-- Every actual input word of the complete packet compiler agrees with its assigned
physical source, merged directory ID, or guessed histogram. -/
theorem install_value (x : σ → Bool) (s : S) (r : Raw e) :
    value (fun j => (install e seed oldSites oldEdges counts view ids).eval x (s,r,j)) =
      rawWord e seed oldSites oldEdges counts view ids x s r := by
  rcases r with i | ⟨v,(_ | _ | b)⟩
  · simp [install,rawWord]
  · simp [install,rawWord]
  · simp [install,rawWord]
  · cases hr : reference e v b with
    | none => simp [install,hr,rawWord,zero,false_word,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
    | some u => rcases u with ⟨u,side⟩; simp [install,hr,rawWord]

/-- The installed circuit emits all tagged seed packet words from the real profile,
address and box ordinal passes, with their source gates shared across the entire batch. -/
theorem installed_packets (first : Fin D × Bool) :
    ∃ f : Frame σ (S × Output e first × Fin w),
      f.size ≤ counts.size + view.size + ids.size + 4 + Fintype.card S *
        ((BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      ∀ x s, let raw := rawWord e seed oldSites oldEdges counts view ids x s
        Fits e w raw → ∀ z : Output e first, (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) →
          value (fun j => f.eval x (s,z,j)) =
            (CellSparse.Packet.fieldList CellSparse.Packet.record (emitted e first raw z.1))[z.2.val]?.getD 0 := by
  obtain ⟨f,hf,he⟩ := exists_packetFrame e first w (install e seed oldSites oldEdges counts view ids)
  refine ⟨f,?_,?_⟩
  · have hs := install_size e seed oldSites oldEdges counts view ids
    omega
  · intro x s
    have h := he x s
    dsimp only at h ⊢
    rw [funext (install_value e seed oldSites oldEdges counts view ids x s)] at h
    exact h

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankInstalledAddresses
section
/-! # Certified physical addresses in the installed packet program

The returned site offset and cable starts are the addresses actually read
by the private checker in the sewn pack's owning cell. The proof uses the
same shared/private or crossing/supplied selection as the concrete address
circuit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep ParseBatchSort VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressPhysical CellAddresses

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {n s k u C d h w : ℕ} (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k)
variable (seed : S ↪ Fin n) (portID : P ↪ Fin u)
variable (cell : (L e p bin perm positive first q).Site → Fin C)
variable (aux : (L e p bin perm positive first q).Site → ℕ)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (ids : Frame σ (Fin (siteCapacity e s n) × Fin w))
variable {x : σ → Bool}
variable (rep : Represents (L e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
  (outputRows e p bin perm positive first q oldEdge seed) portID F x)
variable (fit : ∀ c, let N := L e p bin perm positive first q
  guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include rep fit in
/-- The geometry packet carries the absolute start of the owning site's auxiliary slab. -/
theorem installed_site_value (a : S) (v : TemplateSite e) :
    let N := L e p bin perm positive first q
    let t : N.Site := .inr ⟨a,v⟩
    value (fun j => (install e seed s k counts (CellAddressViews.frame F) ids).eval x (a,.inr ⟨v,none⟩,j)) =
      siteBase N cell (cell t) (siteRows e p oldSite seed) aux ⟨t,rfl⟩ := by
  rw [install_value]
  change value (fun j => (CellAddressViews.frame F).eval x (.inr (.inl (siteSlot e s (seed a) v)),j)) = _
  rw [siteSlot_actual e p oldSite seed]
  exact CellAddressViews.site_value _ _ _ _ _ _ F rep fit _

include rep fit in
/-- The chosen source/destination reference gives the canonical word start inside its
own cell, both for shared internal cables and for nonlocal supplied cables. -/
theorem installed_endpoint_value (a : S) (v : TemplateSite e) (r : Bases e v) (edge : TemplateEdge e)
    (src : Bool) (hr : reference e v r = some (edge,src)) :
    let N := L e p bin perm positive first q
    let z : N.Edge := .inr (.inr ⟨a,edge⟩)
    let edgeID := outputRows e p bin perm positive first q oldEdge seed
    value (fun j => (install e seed s k counts (CellAddressViews.frame F) ids).eval x (a,.inr ⟨v,some (some r)⟩,j)) =
      if src then wireBase N cell (cell (N.src z)) edgeID portID aux ⟨N.src z,rfl⟩ ⟨z,.inl rfl⟩
      else wireBase N cell (cell (N.dst z)) edgeID portID aux ⟨N.dst z,rfl⟩ ⟨z,.inr rfl⟩ := by
  rw [install_value]
  cases src
  · simp only [rawWord,hr]
    change value (fun j => (CellAddressViews.frame F).eval x (.inl (.inl (.inr (edgeSlot e k (seed a) edge))),j)) = _
    rw [edgeSlot_actual e p bin perm positive first q oldEdge seed]
    exact CellAddressViews.dest_value _ _ _ _ _ _ F rep fit _
  · simp only [rawWord,hr]
    change value (fun j => (CellAddressViews.frame F).eval x (.inl (.inl (.inl (edgeSlot e k (seed a) edge))),j)) = _
    rw [edgeSlot_actual e p bin perm positive first q oldEdge seed]
    exact CellAddressViews.source_value _ _ _ _ _ _ F rep fit _

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPacketLocality
section
/-! # Locality of the complete native profile packets

The origin and terminal acceptance proofs reduce the record list to its
allocated auxiliary slab and physical cable lanes. Consequently two bank
assignments that agree on precisely these addresses give the same verdict.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Crossing.Profile Crossing.Profile.Cell BankCircuit CellSparse
open scoped Classical

variable {D A : ℕ} (b j : ℕ) (p : Fin A → ℕ) (x : SiteInput D A → ℕ)
variable (hx : localHeader x = headerWord b (fun i => i.elim j p)) (boxes : List (List Factor)) (f g : ℕ → Bool)

private theorem stages_congr {R : Type*} [Fintype R] (L : BankLayout R) (data : L.Data)
    (off : ℕ) (h : ∀ k : Fin (Fintype.card R * L.stride), f (off+k.val) = g (off+k.val)) :
    Stages L (fun k => f (off+k)) data ↔ Stages L (fun k => g (off+k)) data :=
  forall_congr' fun k => by dsimp only; rw [h k]

include hx in
/-- All possible origin checks agree when the auxiliary slab and source spokes agree. -/
theorem origin_congr (first : Fin D × Bool)
    (slab : ∀ k : Fin (Fintype.card (Fin D × Bool)*(originLayout (Fin D × Bool) j A).stride),
      f (x none+k.val) = g (x none+k.val))
    (cables : ∀ t (i : Fin j) (k : Fin (Nat.clog 2 A)),
      f ((physicalPort b x (.inl t)).atBit i k) = g ((physicalPort b x (.inl t)).atBit i k)) :
    (∀ r ∈ (origin (A := A) b first).map (RecordCode.read x),r.Valid boxes f) ↔
      ∀ r ∈ (origin (A := A) b first).map (RecordCode.read x),r.Valid boxes g := by
  apply (origin_accept_iff b j p x hx boxes f first).trans
  apply Iff.trans _ (origin_accept_iff b j p x hx boxes g first).symm
  let L := originLayout (Fin D × Bool) j A
  let bits (bank : ℕ → Bool) : L.Data := fun t i k => bank ((physicalPort b x (.inl t)).atBit i k)
  let s (bank : ℕ → Bool) := fun t => selector (A := A) (j := j) bank (physicalPort b x (.inl t))
  have hbits : bits f = bits g := funext fun t => funext fun i => funext (cables t i)
  have hs : s f = s g := funext fun t => funext fun i => funext fun k => congrArg finTwoEquiv.symm (cables t i k)
  change Stages L _ (bits f) ∧ originTest first p (s f) ↔ Stages L _ (bits g) ∧ originTest first p (s g)
  rw [hbits,hs]
  exact and_congr_left' (stages_congr f g L (bits g) (x none) slab)

/-- A linear bit of the staged original terminal word is inside its allocated slab. -/
theorem inputBit_lt (k : Fin (j*b)) :
    let L := terminalLayout j b p
    (L.port (.inr (.inl ()))).atBit 0 k.val < Fintype.card (Unit ⊕ Unit ⊕ Fin A)*L.stride := by
  intro L
  obtain ⟨⟨i,l⟩,rfl⟩ := finProdFinEquiv.surjective k
  rw [← input_address b j p i l]
  exact L.atBit_lt (.inr (.inl ())) i l

include hx in
/-- Terminal packet validity depends only on the allocated slab, the physical
selector and the compact feeders. Its staged input can be arbitrary. -/
theorem terminal_congr (hp : ∑ a,p a = j)
    (slab : ∀ k : Fin (Fintype.card (Unit ⊕ Unit ⊕ Fin A)*(terminalLayout j b p).stride),
      f (x none+k.val) = g (x none+k.val))
    (spoke : ∀ (i : Fin j) (k : Fin (Nat.clog 2 A)),
      f ((physicalPort b x (.inr (.inl ()))).atBit i k) = g ((physicalPort b x (.inr (.inl ()))).atBit i k))
    (feed : ∀ a (i : Fin (p a)) (k : Fin b), f ((physicalPort b x (.inr (.inr (.inr a)))).atBit i k) =
      g ((physicalPort b x (.inr (.inr (.inr a)))).atBit i k)) :
    (∀ r ∈ (terminal (D := D) (A := A) b).map (RecordCode.read x),r.Valid boxes f) ↔
      ∀ r ∈ (terminal (D := D) (A := A) b).map (RecordCode.read x),r.Valid boxes g := by
  let L := terminalLayout j b p
  let t := ((L.port (.inr (.inl ()))).shift (x none))
  let orig := fun k : Fin (j*b) => f (t.atBit 0 k)
  have hf (k : Fin (j*b)) : f (t.atBit 0 k) = orig k := rfl
  have hg (k : Fin (j*b)) : g (t.atBit 0 k) = orig k := by
    dsimp only [orig,t]
    rw [Port.atBit_shift]
    exact (slab ⟨_,inputBit_lt b j p k⟩).symm
  have htF := terminal_accept_iff b j p x hx boxes f hp orig
  have htG := terminal_accept_iff b j p x hx boxes g hp orig
  dsimp only at htF htG
  rw [and_iff_left hf] at htF
  rw [and_iff_left hg] at htG
  rw [htF,htG]
  let s (bank : ℕ → Bool) := selector (j := j) (A := A) bank (physicalPort b x (.inr (.inl ())))
  let y (bank : ℕ → Bool) := feeders (b := b) p bank (fun a => physicalPort b x (.inr (.inr (.inr a))))
  have hs : s f = s g := funext fun i => funext fun k => congrArg finTwoEquiv.symm (spoke i k)
  have hy : y f = y g := funext fun a => funext fun i => funext (feed a i)
  change Stages L _ (terminalData p (s f) (y f) orig) ∧ terminalTest p (s f) (y f) orig ↔
    Stages L _ (terminalData p (s g) (y g) orig) ∧ terminalTest p (s g) (y g) orig
  rw [hs,hy]
  exact and_congr_left' (stages_congr f g L _ (x none) slab)

end Packing.BankPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPacketFields
section
/-! # Raw field and stored factor bounds for the seed-site packets

The full private row-ID table is charged even for a term of multiplicity zero.
All words of the public packet, including length prefixes and arithmetic
intermediates, have a uniform bound obtained from the fixed arithmetic tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing CellSparse BankPacket Word Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Full static mass of the stored one-copy gadget matrix. -/
theorem paid_staticMass (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) :
    (PaidBox.tableFactor e position a v).staticMass =
      (PaidBox.arity e a v + 1)*(2^(PaidBox.arity e a v) + 1) := by
  simp [PaidBox.tableFactor,CellBox.factor,CellBox.rows,Factor.staticMass,PaidBox.arity]

/-- The stored private directory mass at a paid site includes its one-copy
matrix once, for all multiplicities. -/
theorem paid_storedMass (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) (copies : ℕ) :
    Packet.storedMass (PaidBox.siteDirectory e position a v copies) =
      1 + (PaidBox.arity e a v + 1)*(2^(PaidBox.arity e a v) + 1) := by
  simp [PaidBox.siteDirectory,Packet.storedMass,paid_staticMass]

/-- Bounds all relative wire numbers, dimension prefixes, and actual gadget IDs
in the private one-copy table for this site. -/
theorem paid_factorFields (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)
    (U : ℕ) (hw : PaidBox.arity e a v ≤ U) (hr : 2^(PaidBox.arity e a v) ≤ U)
    (hid : ∀ t, position t ≤ U) : Packet.FactorFields (PaidBox.tableFactor e position a v) U := by
  simp only [Packet.FactorFields,Factor.FieldBound,Factor.TableBound,PaidBox.tableFactor,
    CellBox.factor,CellBox.rows,List.length_ofFn,List.forall_mem_ofFn_iff]
  exact ⟨⟨⟨hw,hr⟩,fun i => i.isLt.le.trans hw⟩,fun _ => hid _⟩

/-- Bounds on all serialized natural words imply the raw field conditions of a
sparse record, including histogram entries and all four box operands. -/
theorem recordFields_of_words (r : Record) (U : ℕ)
    (h : ∀ x ∈ Packet.record r, x ≤ U) : Packet.RecordFields r U := by
  cases r <;>
    simp [Packet.RecordFields,Record.GuardBound,CellSparse.Profile.PortBound,Packet.record,
      Packet.port,Packet.fieldList,Packet.vector,Packet.route] at h ⊢ <;> try tauto
  obtain ⟨_,hc,hb,hs,hl,hw,hh,h⟩ := h
  refine ⟨⟨hc,hw,hh,h _ (Or.inr (Or.inl rfl)),⟨hb,hs,hl⟩,fun r hr => ?_⟩,
    fun k hk => h _ (Or.inl hk)⟩
  repeat' apply And.intro
  all_goals apply h; exact Or.inr (Or.inr ⟨r,hr,by tauto⟩)

/-- Static upper coefficient for any nonnegative value computed by a word expression. -/
def coefficient {I : Type*} : WidthExpr I → ℕ
  | .field _ => 1
  | .const k => k
  | .binary _ a b => coefficient a + coefficient b

private theorem op_le (op : Op) (a b : ℕ) : op.apply a b ≤ a+b := by
  cases op <;> simp only [Op.apply] <;> omega

/-- Every intermediate arithmetic value is at most the sum of the scaled leaf bounds. -/
theorem eval_le {I : Type*} (f : WidthExpr I) (x : I → ℕ) {M : ℕ} (hx : ∀ i, x i ≤ M) :
    f.eval x ≤ coefficient f * (M+1) := by
  induction f with
  | field i => exact (hx i).trans (by simp [coefficient])
  | const k => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  | binary op a b ha hb =>
    rw [coefficient,Nat.add_mul]
    exact (op_le _ _ _).trans (Nat.add_le_add ha hb)

/-- The same static coefficient guarantees that every subexpression fits its installed word. -/
theorem fits_of_coefficient {I : Type*} (f : WidthExpr I) (x : I → ℕ) (w M : ℕ)
    (hx : ∀ i, x i ≤ M) (h : coefficient f * (M+1) < 2^w) : f.Fits w x := by
  induction f with
  | field i => exact ((eval_le (.field i) x hx).trans_lt h)
  | const k => exact ((eval_le (.const k) x hx).trans_lt h)
  | binary op a b ha hb =>
    have hsize := h
    rw [coefficient,Nat.add_mul] at hsize
    exact ⟨ha (by omega),hb (by omega),(eval_le (.binary op a b) x hx).trans_lt h⟩

private theorem entry_le_sum {α : Type*} (f : α → ℕ) (l : List α) (a : α) (ha : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simp
    · exact (ih ha).trans (Nat.le_add_left _ _)

/-- Uniform coefficient for all arithmetic subexpressions of a frozen physical site tape. -/
noncomputable def wordCoefficient (first : Fin D × Bool) (v : TemplateSite e) : ℕ :=
  ((tape (format e first v).2).map coefficient).sum

/-- Every serialized public record at the site satisfies the concrete raw-field bound,
including values affected by offsets, merged IDs and the physical bundle addresses. -/
theorem emitted_recordFields (first : Fin D × Bool) (v : TemplateSite e)
    (x : (format e first v).1 → ℕ) (M : ℕ) (hx : ∀ i, x i ≤ M) (r : Record)
    (hr : r ∈ (format e first v).2.map (RecordCode.read x)) :
    Packet.RecordFields r (wordCoefficient e first v * (M+1)) := by
  apply recordFields_of_words
  intro k hk
  let rows := (format e first v).2
  have hm : k ∈ Packet.fieldList Packet.record (rows.map (RecordCode.read x)) :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,hk⟩)
  rw [← tape_eval] at hm
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hm
  exact (eval_le f x hx).trans (Nat.mul_le_mul_right _ (entry_le_sum coefficient (tape rows) f hf))

/-- The frozen frame can be used at this word width simultaneously on every output. -/
theorem emitted_fits (first : Fin D × Bool) (v : TemplateSite e)
    (x : (format e first v).1 → ℕ) (w M : ℕ) (hx : ∀ i, x i ≤ M)
    (h : wordCoefficient e first v * (M+1) < 2^w) :
    ∀ f ∈ tape (format e first v).2, f.Fits w x := by
  intro f hf
  apply fits_of_coefficient f x w M hx
  exact (Nat.mul_le_mul_right _ (entry_le_sum coefficient _ f hf)).trans_lt h

/-- The contribution of a seed site to the full private metadata matrix mass. -/
noncomputable def stored : TemplateSite e → ℕ
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr ⟨a,v⟩) => 1 + (PaidBox.arity e a v+1)*(2^(PaidBox.arity e a v)+1)

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- Sum of private matrix masses in any tile of the actual sewn output, charged
once per physical site and uniformly over all multiplicities. -/
theorem stored_tile_le (prior payload : (output e p bin perm positive first q).layout.Site → ℕ)
    (test : (output e p bin perm positive first q).layout.Site → Prop) :
    testedWidth (Sum.elim (fun _ : p.layout.Site => 0)
      (fun z : Σ _ : A, TemplateSite e => stored e z.2)) test ≤
      (∑ v, stored e v) * localRecords (output e p bin perm positive first q).layout
        false prior payload test :=
  static_tile_le e p bin perm positive first q (stored e) false prior payload test

end Packing.BankCharges

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankBoxMerged
section
/-! # Paid-site observations from a merged private box directory

The emitted row points at a specified slot in the owning cell's directory.
Resolving that slot in the actual occurrence traversal produces one genuine
paid-entry address per copy, even when distinct entries have equal scalars.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBinding

open BankPacket BankPacket.Paid PaidBox Crossing Crossing.CellBox CellSparse
open scoped Classical
open private rows_shape stage_lt from OAI.Fused.B0331

variable {n : ℕ} (w : Fin n → ℕ) (copies off id : ℕ) (physical : Fin n → ℕ)

/-- A site's record segment resolved against the full cell's private box list. -/
def fragment (boxes : List (List Factor)) : Directory :=
  ⟨boxes,(rows w).map (RecordCode.read (fields w copies off id physical)),[]⟩

private theorem fragment_occurrences (boxes : List (List Factor)) (f : Factor) (hbox : boxes.getD id [] = [f]) :
    (fragment w copies off id physical boxes).occurrences = List.ofFn fun i : Fin copies =>
      (⟨f,(off+copies*(∑ r,w r))+i.val*(∑ r,w r),i.val⟩ : Occurrence) := by
  simp only [fragment,Directory.occurrences,rows_shape,List.flatMap_append]
  rw [show ((stageRecords copies (copies*∑ r,w r) (src w copies)).map (fun r => r.shift off)).flatMap _ =
      ([] : List Occurrence) from List.flatMap_eq_nil_iff.mpr (fun r hr => by
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
        obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hq
        rfl)]
  rw [show (List.ofFn (bundleTie w (fields w copies off id physical))).flatMap _ =
      ([] : List Occurrence) from List.flatMap_eq_nil_iff.mpr (fun r hr => by
        obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
        rfl)]
  simp only [List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,hbox,List.map_cons,List.map_nil]
  rw [← List.map_eq_flatMap]
  apply List.ext_getElem <;> simp

/-- The copy-major region of the canonical slab reads precisely the physical source lane. -/
theorem canonical_read (bank : ℕ → Bool) (i : Fin copies) (k : Fin (∑ r,w r)) :
    canonical w copies physical bank (copies*(∑ r,w r)+(i.val*(∑ r,w r)+k.val)) =
      data w copies physical bank i k := by
  simp [canonical,stageBank,packedBank_read,inputBank_read]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
  (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)

/-- Genuine local table address recovered from a copy of the wired physical incident lanes. -/
noncomputable def entryAt (physical : Fin (Fintype.card (Bundle (e.net a) v)) → ℕ)
    (bank : ℕ → Bool) (i : Fin copies) : e.Entry :=
  let bit (l : Lane (e.net a) v) := data (widths (e.net a) v) copies physical bank i ((laneOrder (e.net a) v) l)
  ⟨a,v,(fun u k => bit (.inl ⟨u,k⟩)),(fun u k => bit (.inr ⟨u,k⟩))⟩

/-- On a valid physical bank, the merged site's actual occurrence traversal selects
exactly the table positions of its incident wires, with its supplied box ID and cell offset. -/
theorem observations (physical : Fin (Fintype.card (Bundle (e.net a) v)) → ℕ)
    (boxes : List (List Factor)) (bank : ℕ → Bool)
    (hbox : boxes.getD id [] = [tableFactor e position a v])
    (hvalid : ∀ r ∈ (fragment (widths (e.net a) v) copies off id physical boxes).records, r.Valid boxes bank) :
    (fragment (widths (e.net a) v) copies off id physical boxes).observations bank =
      some (List.ofFn (fun i => (false,some (position (entryAt copies e a v physical bank i))))) := by
  let w := widths (e.net a) v
  let d := arity e a v
  have he := ((valid_iff w copies off id physical boxes bank).mp hvalid).2
  let result (i : Fin copies) := (false,some (position (entryAt copies e a v physical bank i)))
  have h (i : Fin copies) : (tableFactor e position a v).observe bank (off+copies*d+i.val*d) i.val = some (result i) := by
    rw [tableFactor,observe_factor]
    let z₁ := fun l => bank (off+copies*d+i.val*d+((laneOrder (e.net a) v) l).val)
    let z₂ := fun l => data w copies physical bank i ((laneOrder (e.net a) v) l)
    change some (false,some (localRow (e.net a) (ids e position a) v z₁)) =
      some (false,some (localRow (e.net a) (ids e position a) v z₂))
    apply congrArg (fun z => some (false,some (localRow (e.net a) (ids e position a) v z)))
    funext l
    let k := laneOrder (e.net a) v l
    change bank (off+copies*d+i.val*d+k.val) = data w copies physical bank i k
    have hlt := stage_lt i k
    rw [show off+copies*d+i.val*d+k.val = off+(copies*d+(i.val*d+k.val)) by omega,
      he _ (Nat.add_lt_add_left hlt _)]
    exact canonical_read w copies physical bank i k
  rw [Directory.observations,fragment_occurrences _ _ _ _ _ boxes _ hbox,List.ofFn_eq_map,List.mapM_map,List.ofFn_eq_map]
  change (List.finRange copies).mapM (fun i => (tableFactor e position a v).observe bank
    (off+copies*d+i.val*d) i.val) = some _
  rw [funext h]
  exact List.mapM_pure (m := Option) (f := result)

end Packing.PaidBinding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankBoxDirectory
section
/-! # Box ordinals in the transmitted sparse cell packet

The chunk schedule mixes opaque original-site strings with fixed paid-term
factors. The public stable count scan indexes this mixed list. Resolving the
private strings and then traversing the actual directory selects the factors
specified by the corresponding paid tensor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankBoxOrdinal

open CellSparse CellSparse.Packet.Source ParseBatchSort Crossing
open scoped Classical

variable {Site : Type} {s k w : ℕ}
variable (x : Input s k w → Bool) (owner : Fin s → ℕ) (boxes : Fin s → List (Box Site))
variable (ho : ∀ i, ownerWord x i = owner i) (hc : ∀ i, countWord x i = (boxes i).length)
variable (room : ∀ c, (table owner boxes c).length < 2^w)

/-- Physical box entries in the order read by the chunk encoder's directory. -/
def resolved (fs : Site → List Factor) (c : ℕ) : List (List Factor) :=
  (table owner boxes c).map (factors fs)

/-- The complete bit packet assembled from these merged boxes is the encoding
of the directory indexed by the public scan. -/
theorem packet_bits (fs : Site → List Factor) (c : ℕ) (slot : Site → ℕ)
    (header wires : ℕ) (rows : List Record) (reports : List (List ℕ)) (start : ℕ) :
    (chunks slot header fs start (plan wires (table owner boxes c) rows reports)).flatMap
      RoutingISA.CellPacket.Chunk.bits =
      CellSparse.Packet.bits ⟨resolved owner boxes fs c,rows,reports⟩ wires :=
  CellSparse.Packet.Source.packet_bits _ _ _ _ _ _ _ _

include ho hc room in
/-- The stable public ordinal resolves the genuine one-copy factors, including
for an inherited box whose bits arrived in a private site string. -/
theorem resolved_getD (fs : Site → List Factor) (r : Fin s) (j : Fin (boxes r).length) :
    (resolved owner boxes fs (owner r)).getD
      (value (fun b => (frame s k w).eval x (r,b)) + j.val) [] =
      factors fs ((boxes r).get j) := by
  have h := frame_getD x owner boxes ho hc room r j (Sum.inl [] : Box Site)
  exact (List.getD_map (table owner boxes (owner r)) (.inl []) (factors fs)).trans (congrArg (factors fs) h)

variable {D m : ℕ} {K : Type*} [Field K]
variable (e : PaidIdentity K D m) (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)

include ho hc room in
/-- The emitted public box ID and the mixed directory discharge the lookup
in the paid site's actual occurrence traversal. -/
theorem paid_observations (fs : Site → List Factor) (r : Fin s)
    (atSite : boxes r = [.inl [PaidBox.tableFactor e position a v]]) (copies off : ℕ)
    (physical : Fin (Fintype.card (PaidBox.Bundle (e.net a) v)) → ℕ) (bank : ℕ → Bool) :
    let id := value (fun b => (frame s k w).eval x (r,b))
    let merged := resolved owner boxes fs (owner r)
    let dir := PaidBinding.fragment (PaidBox.widths (e.net a) v) copies off id physical merged
    (∀ rec ∈ dir.records, rec.Valid merged bank) →
      dir.observations bank =
        some (List.ofFn fun i => (false,some (position (PaidBinding.entryAt copies e a v physical bank i)))) := by
  intro id merged dir valid
  let j : Fin (boxes r).length := ⟨0,by simp [atSite]⟩
  have hread := resolved_getD x owner boxes ho hc room fs r j
  have hj : (boxes r).get j = .inl [PaidBox.tableFactor e position a v] := by
    change (boxes r)[0]'j.isLt = _
    simp only [atSite,List.getElem_cons_zero]
  have hbox : merged.getD id [] = [PaidBox.tableFactor e position a v] := by
    simpa only [j,Nat.add_zero,hj,factors,Sum.elim_inl,id_eq,merged,id] using hread
  exact PaidBinding.observations copies off id e position a v physical merged bank hbox valid

end Packing.BankBoxOrdinal

end BorderVNP
end Computability
end OAI
end
