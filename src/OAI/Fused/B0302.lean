-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0285x1
import OAI.Fused.B0289
import OAI.Fused.B0274
import OAI.Fused.B0155x0
import Mathlib.Data.Fin.Rev
import OAI.Fused.B0102x1
import OAI.Fused.B0275
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import OAI.Computability.RationalHitting.Feasibility
import OAI.Fused.B0214
import OAI.Fused.B0288
import OAI.Fused.B0264
import OAI.Fused.B0291a
import OAI.Fused.B0108x0
import OAI.Fused.B0070x4
import OAI.Fused.B0083

-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierHistogram
section
/-!
# Physical verification of the occurrence histogram

A use row exposes only its label bits. Each possible label has a rank word and a count word.
Sorting the end markers verifies all ranks. One binary arithmetic scan verifies all the
counts. Thus for fixed use labels there is exactly one accepting assignment to the extra bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {U P : Type*} {a b : ℕ}

/-- Input labels of all occurrences, followed by both guessed words for every label. -/
abbrev HistogramPin (U : Type*) (a b : ℕ) := (U × Fin a) ⊕ ArithmeticPin (2 ^ a) b

/-- Decode a bit string for each occurrence as its numerical label. -/
noncomputable def useLabel (x : U × Fin a → Bool) (u : U) : Fin (2 ^ a) :=
  numberWords a (fun j => x (u, j))

private def rankPin : MarkerPins U a b → HistogramPin U a b
  | .inl x => .inl x
  | .inr (i, j) => .inr (i, false, j)

variable [Fintype U] [Fintype P]

/-- Conjoin the sorting and nonwrapping arithmetic circuits on the same guessed rank words. -/
noncomputable def histogramFrame (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) :
    Frame (HistogramPin U a b) Unit :=
  (Crossing.parallelFrame ((markerFrame layout).subst (Frame.initial rankPin))
    ((countArithmeticFrame (2 ^ a) b).subst (Frame.initial Sum.inr))).step
      fun _ => .and (.input (.inl ())) (.input (.inr ()))

/-- The physical histogram test accepts exactly the true ranks and counts of the input labels. -/
theorem histogramFrame_eval (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P)
    (z : HistogramPin U a b → Bool) :
    (histogramFrame layout).eval z () = true ↔
      (∀ i, pinValue (z ∘ Sum.inr) i false = markerRank (useLabel (z ∘ Sum.inl)) i) ∧
      (∀ i, pinValue (z ∘ Sum.inr) i true = useCount (useLabel (z ∘ Sum.inl)) i) := by
  have h₁ : (Frame.initial (rankPin : MarkerPins U a b → HistogramPin U a b)).eval z = z ∘ rankPin :=
    funext fun i => Frame.initial_eval rankPin z i
  have h₂ : (Frame.initial (Sum.inr : ArithmeticPin (2 ^ a) b → HistogramPin U a b)).eval z =
      z ∘ Sum.inr := funext fun i => Frame.initial_eval Sum.inr z i
  rw [histogramFrame, Frame.step_eval]
  simp only [StatementCircuit.Expr.eval, Bool.and_eq_true, Crossing.parallelFrame_eval_inl,
    Crossing.parallelFrame_eval_inr, Frame.subst_eval, h₁, h₂, markerFrame_eval, countArithmeticFrame_eval]
  change ((∀ i, pinValue (z ∘ Sum.inr) i false = markerRank (useLabel (z ∘ Sum.inl)) i) ∧
    RankEquations (fun i => pinValue (z ∘ Sum.inr) i false) (fun i => pinValue (z ∘ Sum.inr) i true)) ↔ _
  apply and_congr_right
  intro h
  rw [funext h, rankEquations_markerRank_iff, funext_iff]

omit [Fintype P] in
/-- Explicit gate budget for one sort, one arithmetic pass, and the final conjunction. -/
theorem histogramFrame_size (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) :
    (histogramFrame layout).size ≤
      2 ^ b * ((b+1+a+1) + b^2*(24*(b+1+a+1)+1) + (3*b+4)+2) +
        1300 * (2 ^ a + 1) * (b + 1) ^ 2 + 4 := by
  unfold histogramFrame
  apply (Frame.step_size_le _ _ 3 (fun _ => le_rfl)).trans
  simp only [Frame.subst_size, Frame.initial_size, zero_add, Crossing.parallelFrame_size,
    Fintype.card_unit, one_mul]
  have h₁ := markerFrame_size layout
  have h₂ := countArithmeticFrame_size (2 ^ a) b
  omega

private theorem capacity (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) :
    Fintype.card U + 2 ^ a ≤ 2 ^ b := by
  have h := Fintype.card_congr layout
  simp only [Rows, Fintype.card_fin, Fintype.card_sum] at h
  omega

/-- In a valid padded layout there are at least as many slots as distinct labels.
Consequently the gate count is linear in the padded length times the cube of its bit width. -/
theorem histogramFrame_size_per_row (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) :
    (histogramFrame layout).size ≤ 3000 * 2 ^ b * (b + 2) ^ 3 := by
  have hcap := capacity layout
  have hpow : 2 ^ a ≤ 2 ^ b := by omega
  have hab := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hrows := Nat.two_pow_pos b
  have htwice : 2 ^ a + 1 ≤ 2 * 2 ^ b := by omega
  apply (histogramFrame_size layout).trans
  calc
    _ ≤ 2 ^ b * ((b+1+b+1) + b^2*(24*(b+1+b+1)+1) + (3*b+4)+2) +
        1300 * (2 * 2 ^ b) * (b+1)^2 + 4 := by gcongr
    _ ≤ _ := by ring_nf; omega

private theorem fits (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) (label : U → Fin (2 ^ a))
    (i : Fin (2 ^ a)) (isCount : Bool) :
    (if isCount then useCount label i else markerRank label i) < 2 ^ b := by
  have h := capacity layout
  have rank : (Finset.univ.filter fun u => label u ≤ i).card ≤ Fintype.card U :=
    (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  have count : (Finset.univ.filter fun u => label u = i).card ≤ Fintype.card U :=
    (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  have := i.isLt
  cases isCount <;> simp only [Bool.false_eq_true, ite_false, ite_true, useCount, markerRank] <;> omega

/-- Unique numerical guess for fixed use-label pins, written in the same MSB-first
encoding read by the verifier. -/
noncomputable def canonicalGuess (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P)
    (x : U × Fin a → Bool) : ArithmeticPin (2 ^ a) b → Bool :=
  fun (i, isCount, j) => (numberWords b).symm
    ⟨if isCount then useCount (useLabel x) i else markerRank (useLabel x) i,
      fits layout (useLabel x) i isCount⟩ j

/-- Decoding either word of the canonical guess recovers the prescribed natural number. -/
theorem canonicalGuess_value (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) (x : U × Fin a → Bool)
    (i : Fin (2 ^ a)) (isCount : Bool) :
    pinValue (canonicalGuess layout x) i isCount =
      if isCount then useCount (useLabel x) i else markerRank (useLabel x) i := by
  unfold pinValue canonicalGuess
  exact value_encode _

/-- Once the occurrence label bits are fixed, the whole circuit accepts precisely one
assignment to the guessed rank and count bits. -/
theorem histogramFrame_eval_iff_eq_canonicalGuess (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P)
    (x : U × Fin a → Bool) (g : ArithmeticPin (2 ^ a) b → Bool) :
    (histogramFrame layout).eval (Sum.elim x g) () = true ↔ g = canonicalGuess layout x := by
  rw [histogramFrame_eval]
  change ((∀ i, pinValue g i false = markerRank (useLabel x) i) ∧
    (∀ i, pinValue g i true = useCount (useLabel x) i)) ↔ _
  constructor
  · rintro ⟨hr, hc⟩
    funext ⟨i, s, j⟩
    have hv : pinValue g i s = pinValue (canonicalGuess layout x) i s := by
      rw [canonicalGuess_value]
      cases s
      · exact hr i
      · exact hc i
    exact congrFun (value_injective b hv) j
  · rintro rfl
    exact ⟨fun i => canonicalGuess_value layout x i false, fun i => canonicalGuess_value layout x i true⟩

/-- The certificate multiplicity for each batch of fixed labels is exactly one. -/
theorem histogramFrame_uniqueGuess (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P)
    (x : U × Fin a → Bool) :
    ∃! g : ArithmeticPin (2 ^ a) b → Bool, (histogramFrame layout).eval (Sum.elim x g) () = true :=
  ⟨canonicalGuess layout x, (histogramFrame_eval_iff_eq_canonicalGuess layout x _).mpr rfl,
    fun g hg => (histogramFrame_eval_iff_eq_canonicalGuess layout x g).mp hg⟩

end ParseBatchCounts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierKeys
section
/-!
# Wiring the sparse counter to literal grammar records

The complete bit string is a parameter key. Only canonical grammar-label keys
are weighted, even though the counter accepts every binary word as a possible
key. Sorting lanes consist of the actual records, the end markers and enough
dummy rows to reach a power of two. Count bits are emitted at the fixed
parameter addresses in least-significant-bit order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP ParseRecords ParseBatchCounts ParseBatchSort ParseBatch

/-- Number of bits in a raw fixed-width parse record. -/
abbrev labelWidth (m g n : ℕ) := 2 + 6 * recordWidth m g n

/-- The fixed ordering of the fields used as sort-key bits. -/
noncomputable def labelPins (m g n : ℕ) : Fin (labelWidth m g n) ≃ BitSlot (recordWidth m g n) :=
  (Fintype.equivFinOfCardEq (card_bitSlot _)).symm

/-- The unsigned numerical key of an entire binary record. -/
noncomputable def recordKey {m g n : ℕ} (v : BitSlot (recordWidth m g n) → Bool) :
    Fin (2 ^ labelWidth m g n) :=
  numberWords _ (v ∘ labelPins m g n)

/-- Distinct binary records have distinct complete keys. -/
theorem recordKey_injective (m g n : ℕ) : Function.Injective (@recordKey m g n) := by
  intro v w e
  have h := (numberWords _).injective e
  funext i
  simpa [Function.comp_apply] using congrFun h ((labelPins m g n).symm i)

/-- Flat occurrences retain the tree index and the position within its preorder block. -/
abbrev Use {n : ℕ} (r : ℕ) (d : Fin n) := Fin r × Fin (2*d.val+1)

/-- Width of a marker-position or count word in the padded histogram sort. -/
abbrev histogramWidth {n : ℕ} (m g r : ℕ) (d : Fin n) :=
  Nat.clog 2 (r * (2*d.val+1) + 2 ^ labelWidth m g n)

/-- The padded sorting array contains every use row and exactly one marker per
possible binary key; every remaining row is an explicitly prescribed dummy. -/
noncomputable def histogramLayout {n : ℕ} (m g r : ℕ) (d : Fin n) :
    Fin (2 ^ histogramWidth m g r d) ≃
      Rows (Use r d) (2 ^ labelWidth m g n)
        (Fin (2 ^ histogramWidth m g r d - (r*(2*d.val+1) + 2^labelWidth m g n))) := by
  apply (Fintype.equivFinOfCardEq _).symm
  have h := Nat.le_pow_clog (by decide : 1 < 2) (r*(2*d.val+1) + 2 ^ labelWidth m g n)
  simp only [Rows, Use, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, histogramWidth]
  omega

/-- All occurrence bits in their sorting positions. -/
noncomputable def occurrenceBits {m g n r : ℕ} {d : Fin n} (bs : Guess m g n r d) :
    Use r d × Fin (labelWidth m g n) → Bool :=
  fun p => bs p.1.1 p.1.2 (labelPins m g n p.2)

private theorem count_ofFn {α : Type*} [DecidableEq α] {k : ℕ} (v : Fin k → α) (a : α) :
    (List.ofFn v).count a = ∑ i, if v i = a then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih, beq_iff_eq]
    omega

/-- The marker keyed by a grammar label reads exactly its total number of uses,
including all repetitions in the same tree or in different batch queries. -/
theorem label_uses {m g n r : ℕ} (d : Fin n) (bs : Guess m g n r d)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    useCount (useLabel (occurrenceBits bs)) (recordKey (packBits t)) = uses d bs t := by
  classical
  simp only [useCount, Finset.card_filter, Use, Fintype.sum_prod_type, uses, count_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (if recordKey (bs i j) = recordKey (packBits t) then 1 else 0) = _
  simp only [(recordKey_injective m g n).eq_iff]

/-- Position `j` in little-endian order reads position `rev j` of a big-endian word. -/
theorem value_testBit {b : ℕ} (v : Fin b → Bool) (j : Fin b) :
    (value v).testBit j.val = v j.rev := by
  induction b with
  | zero => exact j.elim0
  | succ b ih =>
    have hv := value_lt (fun i : Fin b => v i.succ)
    simp only [value, Nat.mul_comm (v 0).toNat, Nat.testBit_two_pow_mul_add _ hv]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · cases hx : v 0 <;> simp [hx]
    · simp only [Fin.val_castSucc, Fin.is_lt, ite_true, Fin.rev_castSucc]
      exact ih _ i

/-- Every bit of an occurrence multiplicity fits into the histogram word. -/
theorem countWidth_le {n : ℕ} (m g r : ℕ) (d : Fin n) :
    Nat.clog 2 (r*(2*d.val+1)+1) ≤ histogramWidth m g r d :=
  Nat.clog_mono_right 2 (Nat.add_le_add_left Nat.one_le_two_pow _)

/-- The guessed count wire carrying the factor `X_t ^ (2^j)`. -/
noncomputable def weightPin {m g n r : ℕ} (d : Fin n)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) (j : Fin (Nat.clog 2 (r*(2*d.val+1)+1))) :
    ArithmeticPin (2 ^ labelWidth m g n) (histogramWidth m g r d) :=
  (recordKey (packBits t), true, (j.castLE (countWidth_le m g r d)).rev)

/-- A canonical histogram guess fixes the bit of every unary parameter weight. -/
theorem canonical_weightPin {m g n r : ℕ} (d : Fin n) (bs : Guess m g n r d)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) (j : Fin (Nat.clog 2 (r*(2*d.val+1)+1))) :
    canonicalGuess (histogramLayout m g r d) (occurrenceBits bs) (weightPin d t j) =
      (uses d bs t).testBit j.val := by
  let g' := canonicalGuess (histogramLayout m g r d) (occurrenceBits bs)
  let k := recordKey (packBits t)
  have h : pinValue g' k true = uses d bs t := by
    rw [canonicalGuess_value, ite_eq_left rfl, label_uses]
  exact (value_testBit (fun i => g' (k,true,i)) (j.castLE (countWidth_le m g r d))).symm.trans
    (congrArg (fun q : ℕ => q.testBit j.val) h)

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierBudget
section
/-!
# Near-linear resources of the batched histogram in Lemma 2.3

Once the number of copies dominates a fixed polynomial in the original circuit
size, all labels fit in that many distinct binary keys. The uses, key markers and
sorting padding occupy only linearly many rows. The raw guess bits, rank/count
bits, and weighted parameter occurrences have one logarithmic factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier
open VPVNP ParseRecords ParseBatchCounts

/-- Numerical bounds on the actual label and histogram word layouts. -/
structure HistogramBudget (m g r : ℕ) (d : Fin m) : Prop where
  /-- The complete binary-label alphabet fits in the number of copies. -/
  keys : 2 ^ labelWidth m g m ≤ r
  /-- Every raw field fits the common size used for the logarithms. -/
  fieldRange : max m (max g m) + 1 ≤ 2 * m * r
  /-- Each use belongs to one of `r` trees with at most `2m` nodes. -/
  uses : r * (2 * d.val + 1) ≤ 2 * m * r
  /-- All use rows, key markers, and padding fit this many sorting lanes. -/
  lanes : 2 ^ histogramWidth m g r d ≤ 6 * m * r
  /-- The complete raw record has logarithmic width. -/
  labelBits : labelWidth m g m ≤ 6 * Nat.clog 2 (2 * m * r) + 2
  /-- The rank/count and sorting address words have logarithmic width. -/
  histogramBits : histogramWidth m g r d ≤ Nat.clog 2 (2 * m * r) + 2

/-- The absolute replication exponent 24 suffices for every smaller grammar and
all parse degrees below the matrix order. -/
theorem histogramBudget_of_replication {m g s r : ℕ} (d : Fin m)
    (hg : g ≤ 2 * m + s + 1) (hr : (m + s + 2) ^ 24 ≤ r) : HistogramBudget m g r d := by
  let z := m + s + 2
  let x := max m (max g m) + 1
  let a := labelWidth m g m
  let u := r * (2 * d.val + 1)
  have hm : 1 ≤ m := (Nat.zero_le d.val).trans_lt d.isLt
  have hx : 0 < x := Nat.succ_pos _
  have hz : 2 ≤ z := by dsimp [z]; omega
  have hxz : x ≤ 2 * z := by dsimp [x, z]; omega
  have hroot : 2 ^ Nat.clog 2 x ≤ 4 * z := (TeamSorting.padding_lt_twice hx).le.trans (by omega)
  have hkeys : 2 ^ a ≤ r := calc
    2 ^ a = 4 * (2 ^ Nat.clog 2 x) ^ 6 := by
      change 2 ^ (2 + 6 * Nat.clog 2 x) = _
      rw [pow_add, Nat.mul_comm 6 _, pow_mul]
      rfl
    _ ≤ 4 * (4 * z) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hroot _)
    _ = 4 ^ 7 * z ^ 6 := by ring
    _ ≤ z ^ 18 * z ^ 6 := by
      apply Nat.mul_le_mul_right
      exact (by decide : 4 ^ 7 ≤ 2 ^ 18).trans (Nat.pow_le_pow_left hz 18)
    _ = z ^ 24 := (pow_add z 18 6).symm
    _ ≤ r := hr
  have hzr : z ≤ r := (Nat.le_self_pow (by decide : 24 ≠ 0) z).trans hr
  have hmr : r ≤ m * r := Nat.le_mul_of_pos_left r hm
  have hrange : x ≤ 2 * m * r := hxz.trans (by nlinarith only [hzr, hmr])
  have huses : u ≤ 2 * m * r := by
    have hd := d.isLt
    change r * (2 * d.val + 1) ≤ _
    exact (Nat.mul_le_mul_left r (show 2 * d.val + 1 ≤ 2 * m by omega)).trans_eq (mul_comm ..)
  have hpos : 0 < u + 2 ^ a := Nat.add_pos_right _ (Nat.two_pow_pos a)
  have hpad := (TeamSorting.padding_lt_twice hpos).le
  have hbits : Nat.clog 2 (u + 2 ^ a) ≤ Nat.clog 2 (2 * m * r) + 2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add 2 (Nat.clog 2 (2 * m * r)) 2]
    have hcap := Nat.le_pow_clog (by decide : 1 < 2) (2 * m * r)
    change u + 2 ^ a ≤ 2 ^ Nat.clog 2 (2 * m * r) * 4
    nlinarith only [huses, hkeys, hmr, hcap]
  refine ⟨hkeys, hrange, huses, ?_, ?_, hbits⟩
  · change 2 ^ Nat.clog 2 (u + 2 ^ a) ≤ _
    exact hpad.trans (by nlinarith only [huses, hkeys, hmr])
  · change 2 + 6 * Nat.clog 2 x ≤ _
    have h := Nat.clog_mono_right 2 hrange
    omega

/-- The actual canonical grammar labels inject into the histogram keys, so the
number of unary-weight wires is bounded by the number of keys times the count width. -/
theorem grammarWeightCount_le {m g r : ℕ} (d : Fin m) :
    Fintype.card (GrammarLabel (Fin m × Bool) (Fin g) m) * Nat.clog 2 (r * (2 * d.val + 1) + 1)
      ≤ 2 ^ labelWidth m g m * histogramWidth m g r d := by
  have h := Fintype.card_le_of_injective (recordKey ∘ packBits :
    GrammarLabel (Fin m × Bool) (Fin g) m → Fin (2 ^ labelWidth m g m))
    ((recordKey_injective m g m).comp packBits_injective)
  rw [Fintype.card_fin] at h
  exact Nat.mul_le_mul h (countWidth_le m g r d)

/-- The histogram circuit, on the padded use/marker array with its actual widths,
costs at most a constant times `m*r` times the cube of the binary logarithm. -/
theorem HistogramBudget.gates {m g r : ℕ} {d : Fin m} (h : HistogramBudget m g r d) :
    (histogramFrame (histogramLayout m g r d)).size ≤
      1152000 * (m * r) * (Nat.clog 2 (2 * m * r) + 1) ^ 3 := by
  apply (histogramFrame_size_per_row _).trans
  have hw : histogramWidth m g r d + 2 ≤ 4 * (Nat.clog 2 (2 * m * r) + 1) := by
    have := h.histogramBits
    omega
  calc
    _ ≤ 3000 * (6 * m * r) * (4 * (Nat.clog 2 (2 * m * r) + 1)) ^ 3 := by gcongr; exact h.lanes
    _ = _ := by ring

/-- Total raw input, parse guess, auxiliary rank/count and unary-weight wire budget.
The first summand is the free query and the others are counted separately. -/
theorem HistogramBudget.wires {m g r : ℕ} {d : Fin m} (h : HistogramBudget m g r d) :
    m * r + r * (2 * d.val + 1) * labelWidth m g m +
      2 * 2 ^ labelWidth m g m * histogramWidth m g r d +
      Fintype.card (GrammarLabel (Fin m × Bool) (Fin g) m) * Nat.clog 2 (r * (2 * d.val + 1) + 1)
      ≤ 20 * (m * r) * (Nat.clog 2 (2 * m * r) + 1) := by
  let l := Nat.clog 2 (2 * m * r)
  have hmr : r ≤ m * r := Nat.le_mul_of_pos_left _ ((Nat.zero_le d.val).trans_lt d.isLt)
  have hk := h.keys.trans hmr
  have hraw := Nat.mul_le_mul h.uses h.labelBits
  have haux := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk) h.histogramBits
  have hweights := (grammarWeightCount_le (g := g) (r := r) d).trans (Nat.mul_le_mul hk h.histogramBits)
  change _ ≤ 20 * (m * r) * (l + 1)
  change _ ≤ 2 * m * r * (6 * l + 2) at hraw
  change _ ≤ 2 * (m * r) * (l + 2) at haux
  change _ ≤ m * r * (l + 2) at hweights
  nlinarith only [hraw, haux, hweights, Nat.zero_le (m * r * l), Nat.zero_le (m * r)]

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierWeightedSum
section
/-!
# Contraction of the physical parse and histogram guesses

Sum over every bit of the flat witness input. For a valid tuple of parses exactly one
rank-and-count assignment passes the checks. Its count wires determine the unary powers
in the product, so no auxiliary multiplicity is introduced into the integer coefficients.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open MvPolynomial VPVNP VPVNP.ParseGrammar ParseRecords ParseBatch ParseBatchCounts
open scoped Classical

variable {m g n r : ℕ}

/-- A flat physical parse-guess bit indexed by query, preorder row, and field position. -/
abbrev RawPin {n : ℕ} (m g r : ℕ) (d : Fin n) :=
  Fin r × Fin (2 * d.val + 1) × BitSlot (recordWidth m g n)

/-- The complete auxiliary input with a rank word and a count word for each potential key. -/
abbrev AuxPin {n : ℕ} (m g r : ℕ) (d : Fin n) :=
  ArithmeticPin (2 ^ labelWidth m g n) (histogramWidth m g r d)

/-- Regard a flat raw-bit array as a tuple of query blocks. -/
def decodeRaw (d : Fin n) (raw : RawPin m g r d → Bool) : Guess m g n r d :=
  fun i j s => raw (i, j, s)

private def rawEquiv (d : Fin n) : (RawPin m g r d → Bool) ≃ Guess m g n r d where
  toFun := decodeRaw d
  invFun := fun bs ij => bs ij.1 ij.2.1 ij.2.2
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Unary parameter factors selected by the actual guessed count wires. -/
noncomputable def guessedWeight (d : Fin n) (aux : AuxPin m g r d → Bool) :
    MvPolynomial (GrammarLabel (Fin m × Bool) (Fin g) n) ℤ :=
  ∏ t, ∏ j : Fin (Nat.clog 2 (r * (2 * d.val + 1) + 1)),
    if aux (weightPin d t j) then X t ^ (2 ^ j.val) else 1

/-- The unique accepted auxiliary words apply the factors for the actual multiplicities. -/
theorem guessedWeight_canonical (d : Fin n) (bs : Guess m g n r d) :
    guessedWeight d (canonicalGuess (histogramLayout m g r d) (occurrenceBits bs)) = bitWeight d bs := by
  simp only [guessedWeight, bitWeight, canonical_weightPin]

/-- Splitting a physical witness on disjoint pin types into independent Boolean guesses
introduces no change to the sum. -/
private theorem sum_split_pins {A B M : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] [DecidableEq (A ⊕ B)] [AddCommMonoid M]
    (f : (A ⊕ B → Bool) → M) :
    ∑ z, f z = ∑ x : A → Bool, ∑ y : B → Bool, f (Sum.elim x y) := by
  calc
    _ = ∑ p : (A → Bool) × (B → Bool), f (Sum.elim p.1 p.2) :=
      ((Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

/-- The checked Boolean acceptance condition and the prescribed unary factors contract to
the product of the original coefficient queries, with every physical guessed bit summed. -/
theorem weighted_sum_of_accept (d : Fin n) (h : Fin g) (x : Fin r → Fin m → Bool)
    (test : ((Fin r × Fin m) ⊕ (RawPin m g r d ⊕ AuxPin m g r d) → Bool) → Bool)
    (ht : ∀ (raw : RawPin m g r d → Bool) (aux : AuxPin m g r d → Bool),
      test (Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim raw aux)) = true ↔
        Accepted d h x (decodeRaw d raw) ∧
          aux = canonicalGuess (histogramLayout m g r d) (occurrenceBits (decodeRaw d raw))) :
    (∑ z : RawPin m g r d ⊕ AuxPin m g r d → Bool,
      if test (Sum.elim (fun ij => x ij.1 ij.2) z) then guessedWeight d (z ∘ Sum.inr) else 0) =
      ∏ i, labelQuery d h (x i) := by
  rw [product_eq_bit_sum]
  refine (sum_split_pins (A := RawPin m g r d) (B := AuxPin m g r d) (fun z =>
    if test (Sum.elim (fun ij => x ij.1 ij.2) z) then guessedWeight d (z ∘ Sum.inr) else 0)).trans ?_
  calc
    _ = ∑ raw : RawPin m g r d → Bool,
        if Accepted d h x (decodeRaw d raw) then bitWeight d (decodeRaw d raw) else 0 := by
      apply Finset.sum_congr rfl
      intro raw _
      simp only [ht, Sum.elim_comp_inr]
      by_cases accepted : Accepted d h x (decodeRaw d raw)
      · simp [accepted, guessedWeight_canonical]
      · simp [accepted]
    _ = _ := (rawEquiv d).sum_comp fun bs =>
      if Accepted d h x bs then bitWeight d bs else 0

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.StackFrameCodec
section
/-!
# Fixed-width numerical words and binary stack slots

The sort and arithmetic frames read most significant bits first. The stack
encoding of a natural number instead lists its bits least significant first
and ends at the last one bit. Its encoding of zero is empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open ParseBatchSort ParseBatchCounts
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

private def present {w : ℕ} (j : Fin w) : Expr (Fin w) :=
  Expr.disjoin (List.ofFn fun k : Fin w =>
    if j ≤ k then .input k.rev else .const false)

private theorem present_eval {w : ℕ} (j : Fin w) (x : Fin w → Bool) :
    (present j).eval x = decide (j.val < (value x).bits.length) := by
  apply Bool.eq_iff_iff.mpr
  simp only [present, Expr.eval_disjoin_true, List.mem_ofFn, exists_exists_eq_and,
    decide_eq_true_eq, Nat.size_eq_bits_len, Nat.lt_size]
  constructor
  · rintro ⟨k,hk⟩
    by_cases hj : j ≤ k
    · have hx : (value x).testBit k.val = true := by
        simpa [hj, Expr.eval, ParseBatchVerifier.value_testBit] using hk
      have hle : 2^k.val ≤ value x := by
        by_contra! h
        simp [Nat.testBit_eq_false_of_lt h] at hx
      exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj).trans hle
    · simp [hj, Expr.eval] at hk
  · intro hj
    have hn : value x ≠ 0 := Nat.ne_of_gt ((Nat.two_pow_pos _).trans_le hj)
    let k : Fin w := ⟨(value x).log2, (Nat.log2_lt hn).mpr (value_lt _)⟩
    have hk : j ≤ k := (Nat.le_log2 hn).mpr hj
    refine ⟨k,?_⟩
    simpa [hk, Expr.eval, ← ParseBatchVerifier.value_testBit, k] using Nat.testBit_log2 hn

private theorem present_size {w : ℕ} (j : Fin w) : (present j).size ≤ 2*w+1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [Nat.mul_comm]
  · intro e he
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
    split <;> rfl

private def natSlot {w : ℕ} : Slots w → Expr (Fin w)
  | (j, none) => .not (present j)
  | (j, some false) => .and (present j) (.not (.input j.rev))
  | (j, some true) => .and (present j) (.input j.rev)

private theorem natSlot_eval {w : ℕ} (x : Fin w → Bool) (i : Slots w) :
    (natSlot i).eval x = padded w (value x).bits i := by
  obtain ⟨j,b⟩ := i
  by_cases hj : j.val < (value x).bits.length
  · have hb : (value x).bits[j.val] = x j.rev :=
      (List.getI_eq_getElem _ hj).symm.trans <|
        (Nat.testBit_eq_inth _ _).symm.trans (ParseBatchVerifier.value_testBit x j)
    cases b with
    | none => simp [natSlot, Expr.eval, present_eval, hj, padded]
    | some b => cases b <;> simp [natSlot, Expr.eval, present_eval, hj, padded, hb]
  · cases b with
    | none => simp [natSlot, Expr.eval, present_eval, hj, padded]
    | some b => cases b <;> simp [natSlot, Expr.eval, present_eval, hj, padded]

/-- Serialize a fixed-width numerical word into its padded canonical binary
stack representation, including the absent slots above its highest one bit. -/
noncomputable def natEncodeFrame (w : ℕ) : Frame (Fin w) (Slots w) :=
  (Frame.initial id).step natSlot

/-- Every stack slot carries the exact symbol or absence flag of `Nat.bits`. -/
theorem natEncodeFrame_correct {w : ℕ} (x : Fin w → Bool) :
    (natEncodeFrame w).eval x = padded w (value x).bits := by
  funext i
  rw [natEncodeFrame, Frame.step_eval]
  have hi : (Frame.initial id).eval x = x := funext fun _ => by simp
  rw [hi]
  exact natSlot_eval x i

/-- The serializer uses quadratically many Boolean gates in the word width. -/
theorem natEncodeFrame_size (w : ℕ) :
    (natEncodeFrame w).size ≤ 12*w*(w+1) := by
  have hs (i : Slots w) : (natSlot i).size ≤ 2*w+4 := by
    obtain ⟨j,b⟩ := i
    have hp := present_size j
    cases b with
    | none => simp only [natSlot, Expr.size]; omega
    | some b => cases b <;> simp only [natSlot, Expr.size] <;> omega
  apply (Frame.step_size_le (Frame.initial id) _ _ hs).trans
  simp [Slots]
  nlinarith

/-- Reverse the slot order and read its true-bit wire. This supplies the
leading zeroes of the fixed-width numerical word for free. -/
noncomputable def natDecodeFrame (w : ℕ) : Frame (Slots w) (Fin w) :=
  Frame.initial fun j => (j.rev,some true)

/-- Deserialization recovers the canonical fixed-width representative. -/
theorem natDecodeFrame_correct {w : ℕ} (a : Fin (2^w)) :
    (natDecodeFrame w).eval (padded w a.val.bits) = (numberWords w).symm a := by
  funext j
  have h := ParseBatchVerifier.value_testBit ((numberWords w).symm a) j.rev
  rw [Fin.rev_rev, value_encode, Nat.testBit_eq_inth, List.getI_eq_getElem?_getD] at h
  rw [← h, natDecodeFrame, Frame.initial_eval]
  change decide (a.val.bits[j.rev.val]? = some true) = (a.val.bits[j.rev.val]?).getD false
  cases a.val.bits[j.rev.val]? with
  | none => rfl
  | some b => cases b <;> rfl

/-- The deserializer selects existing wires and introduces zero gates. -/
theorem natDecodeFrame_size (w : ℕ) : (natDecodeFrame w).size = 0 := rfl

end StackFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.StackFrameArithmetic
section
/-!
# Compiling binary arithmetic on fixed-width numerical words

Both operand words are serialized and joined by the stack language's escaped
pair encoding. The result of the fixed stack program is read in big-endian
order. This construction preserves the full product, including carries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open RationalHitting RationalHitting.StackLanguage
open VPVNP.VerifierNetwork (Frame)
open ParseBatchSort ParseBatchCounts

/-- Wire both operands from numerical inputs into one escaped binary pair. -/
noncomputable def numericPairFrame (w W : ℕ) : Frame (Fin w ⊕ Fin w) (Slots W) :=
  (pairCodeFrame w w W).subst (Crossing.parallelFrame
    ((natEncodeFrame w).subst (Frame.initial Sum.inl))
    ((natEncodeFrame w).subst (Frame.initial Sum.inr)))

/-- Numeric pairing produces exactly the pair accepted by the arithmetic programs. -/
theorem numericPairFrame_correct {w : ℕ} (W : ℕ) (x y : Fin w → Bool) :
    (numericPairFrame w W).eval (Sum.elim x y) =
      padded W (pairCode Nat.bits Nat.bits (value x,value y)) := by
  let a := (value x).bits
  let b := (value y).bits
  have hx : (Frame.initial Sum.inl).eval (Sum.elim x y) = x := funext fun _ => by simp
  have hy : (Frame.initial Sum.inr).eval (Sum.elim x y) = y := funext fun _ => by simp
  have hp : (Crossing.parallelFrame ((natEncodeFrame w).subst (Frame.initial Sum.inl))
      ((natEncodeFrame w).subst (Frame.initial Sum.inr))).eval (Sum.elim x y) =
      Sum.elim (padded w a) (padded w b) := by
    funext i
    cases i <;> simp only [Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr,
      Frame.subst_eval, hx, hy, natEncodeFrame_correct, Sum.elim_inl, Sum.elim_inr, a, b]
  funext i
  rw [numericPairFrame, Frame.subst_eval, hp]
  exact congrFun (pairCodeFrame_correct (Wout := W) a b
    ((Nat.size_eq_bits_len _).symm ▸ Nat.size_le.mpr (value_lt x))
    ((Nat.size_eq_bits_len _).symm ▸ Nat.size_le.mpr (value_lt y))) i

/-- Serialization and pairing together cost at most quadratically many gates. -/
theorem numericPairFrame_size (w W : ℕ) :
    (numericPairFrame w W).size ≤ 24*w*(w+1) + 30*W*(w+1) := by
  simp only [numericPairFrame, Frame.subst_size, Crossing.parallelFrame_size,
    Frame.initial_size, zero_add]
  have h := natEncodeFrame_size w
  have hp := pairCodeFrame_size w w W
  nlinarith only [h,hp]

/-- A fixed two-input binary stack procedure becomes a polynomial-size
numerical Boolean frame when its answer fits the output word. -/
theorem binaryProcedureFrames {op : ℕ × ℕ → ℕ}
    (p : Procedure (pairCode Nat.bits Nat.bits) Nat.bits op)
    (fits : ∀ (w : ℕ) (x y : Fin w → Bool), op (value x,value y) < 2^(2*w)) :
    ∃ C e : ℕ, ∀ w : ℕ, ∃ f : Frame (Fin w ⊕ Fin w) (Fin (2*w)),
      f.size ≤ C*(w+1)^e ∧ ∀ x y : Fin w → Bool,
        value (f.eval (Sum.elim x y)) = op (value x,value y) := by
  obtain ⟨c,hc⟩ := programFrame_size p.program p.input p.output
  let wb : TimeBound := 3*TimeBound.variable
  let budget : TimeBound := 114*TimeBound.variable^2 +
    .const c * (wb + p.bound.comp wb + 3)^2
  obtain ⟨C,e,_,_,hg⟩ := budget.growth
  refine ⟨C,e,?_⟩
  intro w
  let W := 3*(w+1)
  let f := programFrame p.program p.input p.output W (p.bound.eval W)
  let out : Slots (2*w) → Slots W := fun i => (i.1.castLE (by dsimp [W]; omega), i.2)
  refine ⟨(natDecodeFrame (2*w)).subst ((f.select out).subst (numericPairFrame w W)), ?_, ?_⟩
  · simp only [Frame.subst_size, Frame.select_size, natDecodeFrame_size, Nat.add_zero]
    have hp := numericPairFrame_size w W
    have hsum : (numericPairFrame w W).size ≤ 114*(w+1)^2 := by dsimp [W] at hp; nlinarith
    apply (Nat.add_le_add hsum (hc W (p.bound.eval W))).trans
    simpa only [budget,wb,W,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,
      TimeBound.eval_variable,TimeBound.eval_numeral,TimeBound.eval_const,TimeBound.eval_comp]
      using hg (w+1) (by omega)
  · intro x y
    let pair := (value x,value y)
    have hx : (value x).bits.length ≤ w := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (value_lt x)
    have hy : (value y).bits.length ≤ w := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (value_lt y)
    have hpair : (pairCode Nat.bits Nat.bits pair).length+1 ≤ W := by
      simp only [pair,pairCode_length,W]; omega
    obtain ⟨t,ht,he⟩ := p.correct pair
    have sim := programFrame_correct p.program p.input p.output he (W := W)
      (by omega) (ht.trans (p.bound.monotone hpair))
    have hout : ((f.select out).subst (numericPairFrame w W)).eval (Sum.elim x y) =
        padded (2*w) (op pair).bits := by
      funext i
      rw [Frame.subst_eval, Frame.select_eval, numericPairFrame_correct]
      exact congrFun sim (out i)
    let result : Fin (2^(2*w)) := ⟨op pair,fits w x y⟩
    have hd := natDecodeFrame_correct result
    have hn : ((natDecodeFrame (2*w)).subst ((f.select out).subst (numericPairFrame w W))).eval
        (Sum.elim x y) = (numberWords (2*w)).symm result := by
      funext j
      rw [Frame.subst_eval,hout]
      exact congrFun hd j
    rw [hn, value_encode]

/-- An exact full-width product of two numerical words computed by a shared
Boolean frame of polynomial size, uniformly in the input word width. -/
theorem multiplicationFrames :
    ∃ C e : ℕ, ∀ w : ℕ, ∃ f : Frame (Fin w ⊕ Fin w) (Fin (2*w)),
      f.size ≤ C*(w+1)^e ∧ ∀ x y : Fin w → Bool,
        value (f.eval (Sum.elim x y)) = value x * value y := by
  apply binaryProcedureFrames Procedure.binaryMul
  intro w x y
  rw [two_mul,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (value_lt x) (value_lt y)

end StackFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDivision
section
/-! # Public integer divisions for shortening pools

The divisors in a direction pool and a matched block are fixed constants. Compile the actual
stack division procedure into a shared Boolean circuit on the same most-significant-bit-first
words as the public sort, including zero input and words of length zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open StackFrame ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open RationalHitting RationalHitting.StackLanguage

/-- A polynomial-size Boolean DAG computing Euclidean division by a fixed positive constant. -/
theorem fixed_division_frames (d : ℕ) (hd : 0 < d) :
    ∃ C e : ℕ, ∀ w, ∃ f : Frame (Fin w) (Fin w),
      f.size ≤ C*(w+1)^e ∧ ∀ x, value (f.eval x) = value x / d := by
  let m : {a : ℕ // 0 < a} := ⟨d,hd⟩
  have hpair : Poly (fun x : ℕ => (x,m)) := StackLanguage.Poly.id.pair (StackLanguage.Poly.const m)
  have h : Poly (fun x : ℕ => x / d) := Cover.Frame.quotient_poly.comp hpair
  obtain ⟨p⟩ := h
  obtain ⟨c,hc⟩ := programFrame_size p.program p.input p.output
  let budget : TimeBound := 12*TimeBound.variable^2 +
    .const c * (TimeBound.variable + p.bound + 3)^2
  obtain ⟨C,e,_,_,hg⟩ := budget.growth
  refine ⟨C,e,fun w => ?_⟩
  let run := programFrame p.program p.input p.output w (p.bound.eval (w+1))
  let result := (natDecodeFrame w).subst (run.subst (natEncodeFrame w))
  refine ⟨result,?_,fun x => ?_⟩
  · have hcodec : (natEncodeFrame w).size ≤ 12*(w+1)^2 := (natEncodeFrame_size w).trans (by nlinarith)
    have hcost := hc w (p.bound.eval (w+1))
    simp only [result,Frame.subst_size,natDecodeFrame_size,add_zero]
    apply (Nat.add_le_add hcodec hcost).trans
    calc
      _ ≤ 12*(w+1)^2 + c*((w+1) + p.bound.eval (w+1) + 3)^2 := by gcongr; omega
      _ ≤ _ := by simpa [budget] using hg (w+1) (by omega)
  · have hl : (value x).bits.length ≤ w := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (value_lt x)
    obtain ⟨t,ht,he⟩ := p.correct (value x)
    have hlen : (code (value x)).length + 1 ≤ w+1 := Nat.add_le_add_right hl 1
    have hrun := programFrame_correct p.program p.input p.output he (W := w) hl
      (ht.trans (p.bound.monotone hlen))
    have hr : (run.subst (natEncodeFrame w)).eval x = padded w (value x / d).bits := by
      funext j
      rw [Frame.subst_eval, natEncodeFrame_correct]
      exact congrFun hrun j
    let q : Fin (2^w) := ⟨value x / d, (Nat.div_le_self _ _).trans_lt (value_lt x)⟩
    have heq : result.eval x = (numberWords w).symm q := by
      funext j
      rw [show result.eval x j = (natDecodeFrame w).eval ((run.subst (natEncodeFrame w)).eval x) j
        by simp only [result, Frame.subst_eval], hr]
      exact congrFun (natDecodeFrame_correct q) j
    rw [heq,value_encode]

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckTranslationKeys
section
/-!
# Translated lookup keys for a digit of a product deck motion

For each candidate translation and residue, modular quaternion multipliers
compute the translated address used by the sparse histogram lookup. The
network uses one multiplication per factor and query row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin

/-- All translated histogram read addresses at one level. Each row is
obtained by left multiplication by its candidate's dynamic translation. -/
theorem translationKeys_frames :
    ∃ C e : ℕ, ∀ q d m : ℕ, ∃ f :
      Frame (Fin m × Fin (keyWidth q d)) (Fin m × (Fin q → Deck d) × Fin (keyWidth q d)),
      f.size ≤ 1 + (m * (Fintype.card (Fin q → Deck d) * q)) * (3 * width d + C * (d+1)^e) ∧
      ∀ (c : Fin m → Fin q → Deck d) j v b,
        f.eval (fun p => keyWord q d (c p.1) p.2) (j,v,b) = keyWord q d (c j * v) b := by
  obtain ⟨C,e,hce⟩ := deckMul_frames
  refine ⟨C,e,?_⟩
  intro q d m
  obtain ⟨mul,hsize,heval⟩ := hce d
  let J := Fin m × (Fin q → Deck d) × Fin q
  let S := Fin m × Fin (keyWidth q d)
  let left (p : J) : Frame S (Slots (width d)) := Frame.initial (fun b => (p.1,keySlots q d (p.2.2,b)))
  let right (p : J) : Frame S (Slots (width d)) :=
    (Frame.initial (Empty.elim : Empty → S)).step fun b => .const (deckWires d (p.2.1 p.2.2) b)
  let single (p : J) := mul.subst (Crossing.parallelFrame (left p) (right p))
  have hs (p : J) : (single p).size ≤ 3*width d + C*(d+1)^e := by
    have hr := Frame.step_size_le (Frame.initial (Empty.elim : Empty → S))
      (fun b : Slots (width d) => .const (deckWires d (p.2.1 p.2.2) b)) 1 (fun _ => le_rfl)
    have hr' : (right p).size ≤ 3*width d := by simpa [right,Slots,mul_comm] using hr
    simpa [single,left] using Nat.add_le_add hr' hsize
  have hev (p : J) (c : Fin m → Fin q → Deck d) :
      (single p).eval (fun z => keyWord q d (c z.1) z.2) =
      deckWires d ((c p.1 * p.2.1) p.2.2) := by
    let x : S → Bool := fun z => keyWord q d (c z.1) z.2
    have hpair : (Crossing.parallelFrame (left p) (right p)).eval x =
        Sum.elim (deckWires d (c p.1 p.2.2)) (deckWires d (p.2.1 p.2.2)) := by
      funext a
      cases a <;> simp [left,right,x,StatementCircuit.Expr.eval]
    funext b
    simpa [single,← show x = (fun z => keyWord q d (c z.1) z.2) from rfl,hpair] using
      congrFun (heval (c p.1 p.2.2) (p.2.1 p.2.2)) b
  obtain ⟨all,ha,hal⟩ := Crossing.exists_parallelFrames (out := fun _ : J => Slots (width d)) single
  let lookup (p : Fin m × (Fin q → Deck d) × Fin (keyWidth q d)) : Σ _ : J, Slots (width d) :=
    let i := (keySlots q d).symm p.2.2
    ⟨(p.1,p.2.1,i.1),i.2⟩
  refine ⟨all.select lookup,?_,?_⟩
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hs p)
    simpa [J] using ha.trans (Nat.add_le_add_left h 1)
  · intro c j v b
    simp only [Frame.select_eval,lookup,hal]
    exact congrFun (hev (j,v,((keySlots q d).symm b).1) c) ((keySlots q d).symm b).2

/-- The gate cost of all lookup requests and child outputs, after identifying
the parent once in its table. -/
theorem childRequests_frames :
    ∃ C e : ℕ, ∀ q d : ℕ, ∃ f :
      Frame (Fin (keyWidth q d))
        ((Fin (childCount q d) × Fin (keyWidth q (d+1))) ⊕
        (Fin (childCount q d) × (Fin q → Deck (d+1)) × Fin (keyWidth q (d+1)))),
      f.size ≤ (childrenFrame q d).size + 1 +
        (childCount q d * (Fintype.card (Fin q → Deck (d+1)) * q)) *
          (3 * width (d+1) + C * (d+1+1)^e) ∧
      (∀ u j b, f.eval (keyWord q d u) (.inl (j,b)) = keyWord q (d+1) (childAt q d u j) b) ∧
      ∀ u j v b, f.eval (keyWord q d u) (.inr (j,v,b)) =
        keyWord q (d+1) (childAt q d u j * v) b := by
  obtain ⟨C,e,hce⟩ := translationKeys_frames
  refine ⟨C,e,?_⟩
  intro q d
  obtain ⟨f,hs,h⟩ := hce q (d+1) (childCount q d)
  refine ⟨f.withInput.subst (childrenFrame q d),?_,?_,?_⟩
  · simpa [Nat.add_assoc] using Nat.add_le_add_left hs (childrenFrame q d).size
  · intro u j b
    simp [childrenFrame_eval]
  · intro u j v b
    have hu : (childrenFrame q d).eval (keyWord q d u) =
        (fun p => keyWord q (d+1) (childAt q d u p.1) p.2) :=
      funext fun p => childrenFrame_eval q d u p.1 p.2
    simpa [hu] using h (childAt q d u) j v b

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionStageFrames
section
/-!
# Wiring all signed stages to one Boolean input

Every vertex compares the bits of its terminal and mode against the possible
labels. It reads the shared occupation masks directly from the two adjacent
boundaries. The energy tests and local signed verifiers run in parallel.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size)

variable {m d : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

private noncomputable def stageExpr (f : Checkers w left b) (i : Fin d) :
    Query (2^m) (leastEnergy m) (i.val*leastEnergy m) ⊕ Fin (f i).guesses → Expr (Raw f)
  | .inl (.inl x) => OracleBinaryTarget.expr (fun k => .inl (i.rev,k)) x.val
  | .inl (.inr (.inl j)) => OracleBinaryTarget.expr (fun k => .inr (.inl (i.rev,k))) j.val
  | .inl (.inr (.inr (.inl k))) => .input (.inr (.inr (.inl ⟨i.castSucc,k⟩)))
  | .inl (.inr (.inr (.inr k))) =>
    .input (.inr (.inr (.inl ⟨i.succ,k.cast (Nat.succ_mul i.val (leastEnergy m)).symm⟩)))
  | .inr k => .input (.inr (.inr (.inr ⟨i,k⟩)))

/-- The local signed flags read from the shared inputs and the private witness block. -/
noncomputable def stageFrame (f : Checkers w left b) (i : Fin d) : Frame (Raw f) Bool :=
  (f i).frame.subst ((Frame.initial id).step (stageExpr f i))

private theorem stageExpr_encode (f : Checkers w left b) (i : Fin d) (g : Data f) :
    (fun k => (stageExpr f i k).eval (encode f g)) =
      Sum.elim (stageQuery i g.1 g.2.1 g.2.2.1) (g.2.2.2 i) := by
  funext k
  rcases k with (x | j | v | v) | a
  · change (OracleBinaryTarget.expr _ x.val).eval _ = decide (x = g.1 i.rev)
    rw [OracleBinaryTarget.expr_eval (fun k => (.inl (i.rev,k) : Raw f)) x.val
      (g.1 i.rev).val (g.1 i.rev).isLt (encode f g)
      (fun a => (LiveHeader.testBit_wordBits (g.1 i.rev) a).symm)]
    simp [Fin.ext_iff, eq_comm]
  · change (OracleBinaryTarget.expr _ j.val).eval _ = decide (j = g.2.1 i.rev)
    rw [OracleBinaryTarget.expr_eval (fun k => (.inr (.inl (i.rev,k)) : Raw f)) j.val (g.2.1 i.rev).val
      ((g.2.1 i.rev).isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two _)) (encode f g)
      (fun a => (LiveHeader.testBit_wordBits ((g.2.1 i.rev).castLE (Nat.le_pow_clog Nat.one_lt_two _)) a).symm)]
    simp [Fin.ext_iff, eq_comm]
  · exact (stageQuery_old ..).symm
  · exact (stageQuery_next ..).symm
  · rfl

/-- Correctness of the wiring at every canonical guess, before summing local paths. -/
theorem stageFrame_encode (f : Checkers w left b) (i : Fin d) (g : Data f) (sign : Bool) :
    (stageFrame f i).eval (encode f g) sign = stageFlags f g.1 g.2.1 g.2.2.1 g.2.2.2 i sign := by
  have init : (Frame.initial (id : Raw f → Raw f)).eval (encode f g) = encode f g :=
    funext (fun k => Frame.initial_eval id _ k)
  rw [stageFrame, Frame.subst_eval]
  change (f i).frame.eval _ sign = (f i).frame.eval _ sign
  congr 1
  funext k
  rw [Frame.step_eval, init]
  exact congrFun (stageExpr_encode f i g) k

/-- Gate bound for a wired stage, including the input comparators. -/
theorem stageFrame_size (f : Checkers w left b) (i : Fin d) :
    (stageFrame f i).size ≤ (f i).frame.size +
      (2^m + 2*leastEnergy m + i.val*leastEnergy m + (i.val*leastEnergy m + leastEnergy m) +
        (f i).guesses) * (3*(m + Nat.clog 2 (2*leastEnergy m))+2) := by
  have h := Frame.step_size_le (Frame.initial (id : Raw f → Raw f)) (stageExpr f i)
    (3*(m + Nat.clog 2 (2*leastEnergy m))+2) (by
      rintro ((k|k|k|k)|k)
      · have := OracleBinaryTarget.expr_size_le (fun j : Fin m => (Sum.inl (i.rev,j) : Raw f)) k.val
        change (OracleBinaryTarget.expr _ _).size ≤ _
        omega
      · have := OracleBinaryTarget.expr_size_le
          (fun j : Fin (Nat.clog 2 (2*leastEnergy m)) => (Sum.inr (Sum.inl (i.rev,j)) : Raw f)) k.val
        change (OracleBinaryTarget.expr _ _).size ≤ _
        omega
      all_goals change 1 ≤ _; omega)
  simp only [Frame.initial_size, zero_add, Query, Fintype.card_sum, Fintype.card_fin] at h
  rw [stageFrame, Frame.subst_size, add_comm]
  apply Nat.add_le_add_left
  simpa only [Nat.add_assoc] using h

/-- The validity bit is obtained by reusing the occupancy bits for the appropriate boundary. -/
noncomputable def stateFrame (f : Checkers w left b) (i : Fin (d+1)) : Frame (Raw f) Unit :=
  (StateIndex.validFrame (i.val * leastEnergy m)).subst
    (Frame.initial (fun k => .inr (.inr (.inl ⟨i,k⟩))))

@[simp] theorem stateFrame_eval (f : Checkers w left b) (i : Fin (d+1)) (r : Raw f → Bool) :
    (stateFrame f i).eval r () = (StateIndex.validFrame _).eval (readState f r i) () := by
  rw [stateFrame, Frame.subst_eval]
  congr 1
  funext k
  exact Frame.initial_eval _ _ _

@[simp] theorem stateFrame_size (f : Checkers w left b) (i : Fin (d+1)) :
    (stateFrame f i).size = (StateIndex.validFrame (i.val * leastEnergy m)).size := by
  simp [stateFrame]

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierJoined
section
/-! # Joining the shared batch parse verifier and the sparse histogram verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP.VerifierNetwork ParseBatchCounts ParseBatchTrees ParseBatch
open BinPackingGames.Foundations.Complexity.CookLevin

variable {m g n r : ℕ}

/-- Actual free inputs, in the order external query, guessed records, guessed marker data. -/
abbrev Pins (m g n r : ℕ) (d : Fin n) :=
  (Fin r × Fin m) ⊕ ((Fin r × RowPins m g n d) ⊕
    ArithmeticPin (2^labelWidth m g n) (histogramWidth m g r d))

private def treeInput (d : Fin n) : BatchPins m g n r d → Pins m g n r d :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

private noncomputable def histogramInput (d : Fin n) :
    HistogramPin (Use r d) (labelWidth m g n) (histogramWidth m g r d) → Pins m g n r d
  | .inl ((i,j),k) => .inr (.inl (i,j,labelPins m g n k))
  | .inr v => .inr (.inr v)

/-- Compile one AND of both accepting wires. All occurrence bits are shared
between the two verifiers, including all repeated input uses inside each verifier. -/
noncomputable def joined (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit) :
    Frame (Pins m g n r d) Unit :=
  (Crossing.parallelFrame
    (trees.subst (Frame.initial (treeInput d)))
    ((histogramFrame (histogramLayout m g r d)).subst (Frame.initial (histogramInput d)))).step
    (fun _ => .and (.input (.inl ())) (.input (.inr ())))

/-- The assembled circuit accepts exactly one histogram transcript for each
valid raw parse tuple. Malformed record tuples are always rejected. -/
theorem joined_eval (d : Fin n) (h : Fin g) (trees : Frame (BatchPins m g n r d) Unit)
    (he : ∀ x bs, trees.eval (batchInput d x bs) () = true ↔ Accepted d h x bs)
    (x : Fin r → Fin m → Bool) (raw : Fin r × RowPins m g n d → Bool)
    (aux : ArithmeticPin (2^labelWidth m g n) (histogramWidth m g r d) → Bool) :
    let bs : Guess m g n r d := fun i j k => raw (i,j,k)
    (joined d trees).eval (Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim raw aux)) () = true ↔
      Accepted d h x bs ∧ aux = canonicalGuess (histogramLayout m g r d) (occurrenceBits bs) := by
  let bs : Guess m g n r d := fun i j k => raw (i,j,k)
  let z : Pins m g n r d → Bool := Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim raw aux)
  have ht : (Frame.initial (treeInput (m := m) (g := g) (r := r) d)).eval z = batchInput d x bs := by
    funext v
    cases v <;> simp [treeInput, batchInput, z, bs]
  have hh : (Frame.initial (histogramInput (m := m) (g := g) (r := r) d)).eval z =
      Sum.elim (occurrenceBits bs) aux := by
    funext v
    cases v <;> simp [histogramInput, occurrenceBits, z, bs]
  change (joined d trees).eval z () = true ↔ _
  simp only [joined, Frame.step_eval, StatementCircuit.Expr.eval, Bool.and_eq_true,
    Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr, Frame.subst_eval, ht, hh, he,
    histogramFrame_eval_iff_eq_canonicalGuess, bs]

/-- The joined circuit charges the two subcircuits once and adds only their
single accepting conjunction. -/
theorem joined_size (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit) :
    (joined d trees).size ≤ trees.size +
      3000 * 2 ^ histogramWidth m g r d * (histogramWidth m g r d + 2)^3 + 3 := by
  unfold joined
  apply (Frame.step_size_le _ _ 3 (fun _ => le_rfl)).trans
  simp only [Crossing.parallelFrame_size, Frame.subst_size, Frame.initial_size, zero_add,
    Fintype.card_unit, one_mul]
  gcongr
  exact histogramFrame_size_per_row _

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierNetwork
section
/-!
# The batched query network and its near-linear cost

The physical pin of each parameter/count-bit pair carries a single unary
weight. All other gates, all consistency checks and all fanout tensors have
Boolean entries. Both the exact contraction and the gate budget refer to the
same shared circuit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork
open ParseBatchTrees ParseBatch ParseBatchCounts MvPolynomial


variable {m g n r : ℕ}

/-- One and only one unary site for each parameter and each significant exponent bit. -/
abbrev WeightSites (m g r : ℕ) {n : ℕ} (d : Fin n) :=
  GrammarLabel (Fin m × Bool) (Fin g) n × Fin (Nat.clog 2 (r*(2*d.val+1)+1))

/-- Feed the physical guess carrying each exponent bit into its unary site. -/
noncomputable def weightedPin {d : Fin n} (j : WeightSites m g r d) :
    RawPin m g r d ⊕ AuxPin m g r d := .inr (weightPin d j.1 j.2)

/-- The two entries at a weighted vertex are exactly `1` and `X_t^(2^j)`. -/
noncomputable def unaryWeight {d : Fin n} (j : WeightSites m g r d) (b : Bool) :
    MvPolynomial (GrammarLabel (Fin m × Bool) (Fin g) n) ℤ :=
  if b then X j.1 ^ (2^j.2.val) else 1

/-- All external bits and private guesses enter one shared binary-gate table. -/
noncomputable def verifier (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit) :=
  (joined d trees).circuit ()

/-- The physical, degree-three network for a verified parse circuit. -/
noncomputable abbrev queryLayout (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit) :=
  BooleanLayout.layout (verifier d trees) (weightedPin (d := d))

/-- Contracting all of the internal wires gives the original product over all `r`
paired-monomial queries as a formal polynomial in the grammar parameters. -/
theorem queryLayout_value (d : Fin n) (h : Fin g) (trees : Frame (BatchPins m g n r d) Unit)
    (he : ∀ x bs, trees.eval (batchInput d x bs) () = true ↔ Accepted d h x bs)
    (x : Fin r → Fin m → Bool) :
    let L := queryLayout d trees
    L.network.value (L.tables (BooleanLayout.factor (verifier d trees) unaryWeight))
      (fun ij _ => x ij.1 ij.2) = ∏ i, labelQuery d h (x i) := by
  apply (BooleanLayout.value_eq (verifier d trees) (weightedPin (d := d)) unaryWeight (fun ij => x ij.1 ij.2)).trans
  have accept (raw : RawPin m g r d → Bool) (aux : AuxPin m g r d → Bool) :
      (verifier d trees).eval (Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim raw aux)) = true ↔
        Accepted d h x (decodeRaw d raw) ∧
          aux = canonicalGuess (histogramLayout m g r d) (occurrenceBits (decodeRaw d raw)) := by
    rw [verifier, Frame.circuit_eval]
    exact joined_eval d h trees he x raw aux
  classical
  trans ∑ w : RawPin m g r d ⊕ AuxPin m g r d → Bool,
    if (verifier d trees).eval (Sum.elim (fun ij => x ij.1 ij.2) w) then guessedWeight d (w ∘ Sum.inr) else 0
  · apply Finset.sum_congr (Finset.ext fun w => by simp)
    intro w _
    by_cases hw : (verifier d trees).eval (Sum.elim (fun ij => x ij.1 ij.2) w) = true
    · simp only [hw, ite_true, Fintype.prod_prod_type, WeightSites, guessedWeight, unaryWeight, weightedPin, Function.comp_apply]
      apply Finset.prod_congr (Finset.ext fun t => by simp)
      intro t _
      apply Finset.prod_congr (Finset.ext fun j => by simp)
      intro j _
      rfl
    · simp [hw]
  · exact weighted_sum_of_accept d h x (verifier d trees).eval accept

/-- The budget for the compiled query network includes all gate, histogram, fanout,
input and unary sites. Constants are absolute. -/
theorem queryLayout_volume (d : Fin m) (trees : Frame (BatchPins m g m r d) Unit)
    (hb : HistogramBudget m g r d) (hr : 0 < r)
    (ht : trees.size ≤ 1000607 * (m*r) * (Nat.clog 2 (2*m*r)+3)^3) :
    let L := queryLayout d trees
    Fintype.card L.Site + Fintype.card L.Edge + Fintype.card (Fin r × Fin m) ≤
      180000000 * (m*r) * (Nat.clog 2 (2*m*r)+3)^3 := by
  let l := Nat.clog 2 (2*m*r)+3
  let T := m*r*l^3
  have hT : 1 ≤ T := Nat.mul_pos (Nat.mul_pos ((Nat.zero_le d.val).trans_lt d.isLt) hr) (Nat.pow_pos (by dsimp [l]; omega : 0 < l))
  have bound := BooleanLayout.volume_bound (verifier d trees) (weightedPin (d := d))
  apply bound.trans
  have hgate : (joined d trees).size ≤ trees.size + (histogramFrame (histogramLayout m g r d)).size + 3 := by
    unfold joined
    apply (Frame.step_size_le _ _ 3 (fun _ => le_rfl)).trans
    simp only [Crossing.parallelFrame_size, Frame.subst_size, Frame.initial_size, zero_add,
      Fintype.card_unit, one_mul, le_refl]
  have hh := hb.gates
  have lift : (Nat.clog 2 (2*m*r)+1)^3 ≤ l^3 := Nat.pow_le_pow_left (by dsimp [l]; omega) 3
  have hhist : (histogramFrame (histogramLayout m g r d)).size ≤ 1152000*T := by
    exact hh.trans ((Nat.mul_le_mul_left _ lift).trans_eq (by dsimp [T]; ring))
  have htree : trees.size ≤ 1000607*T := ht.trans_eq (by dsimp [T,l]; ring)
  have hc := Frame.circuitSize_le (joined d trees) ()
  have hw := hb.wires
  have hw' : Fintype.card (Fin r × Fin m) + Fintype.card (RawPin m g r d ⊕ AuxPin m g r d) +
      Fintype.card (WeightSites m g r d) ≤ 20*T := by
    have hl : Nat.clog 2 (2*m*r)+1 ≤ l^3 := (show Nat.clog 2 (2*m*r)+1 ≤ l by dsimp [l]; omega).trans
      (Nat.le_self_pow (by decide : 3 ≠ 0) l)
    calc
      _ = m*r + r*(2*d.val+1)*labelWidth m g m + 2*2^labelWidth m g m*histogramWidth m g r d +
          Fintype.card (GrammarLabel (Fin m × Bool) (Fin g) m)*Nat.clog 2 (r*(2*d.val+1)+1)  := by
          simp only [RawPin, AuxPin, ArithmeticPin, WeightSites, Fintype.card_prod, Fintype.card_sum,
            Fintype.card_fin, Fintype.card_bool, labelWidth, ParseRecords.BitSlot]
          ring
      _ ≤ _ := hw.trans ((Nat.mul_le_mul_left _ hl).trans_eq (by dsimp [T]; ring))
  change 20 * (_ + (joined d trees).circuitSize () + 1) ≤ _
  rw [Nat.mul_assoc 180000000 (m*r)]
  change Fintype.card (Fin r × Fin m) + Fintype.card (Fin r × RowPins m g m d ⊕
    ArithmeticPin (2^labelWidth m g m) (histogramWidth m g r d)) + Fintype.card (WeightSites m g r d) ≤ 20*T at hw'
  change _ ≤ 180000000*T
  omega

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionAssembly
section
/-!
# Assembling the complete signed side verifier

A terminal or bridge output lights exactly one flag in its group. Each signed
stage supplies a negative flag. The acceptance output combines all the energy
and mode tests with the requirement that each local path has a nonzero sign.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size Expr.disjoin
  Expr.eval_disjoin_true Expr.size_disjoin_le Expr.not Expr.input)

variable {m d p : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

/-- Output monomial labels, together with the single sign flag for each stage. -/
abbrev Labels (d p m : ℕ) := ((Fin d ⊕ Fin p) × Fin (2^m)) ⊕ Fin d

private abbrev Bus (d p m : ℕ) := FusionFlags.Output d p m ⊕ (Fin d × Bool) ⊕ Fin (d+1)

private def flagSource (f : Checkers w left b) :
    FusionFlags.EncodedInput d m (Nat.clog 2 (2*leastEnergy m)) (d*leastEnergy m) → Raw f
  | .inl pair => .inl pair
  | .inr (.inl pair) => .inr (.inl pair)
  | .inr (.inr k) => .inr (.inr (.inl ⟨Fin.last d,k⟩))

private noncomputable def externalFrame (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m) :
    Frame (Raw f) (FusionFlags.Output d p m) := (FusionFlags.frame addr).subst (Frame.initial (flagSource f))

private theorem external_encode (f : Checkers w left b) (g : Data f) :
    (Frame.initial (flagSource f)).eval (encode f g) =
      FusionFlags.encoded g.1 g.2.1 (g.2.2.1 (Fin.last d)) := by
  funext k
  rw [Frame.initial_eval]
  rcases k with ⟨i,j⟩ | ⟨i,j⟩ | j
  · exact (LiveHeader.testBit_wordBits (g.1 i) j).symm
  · exact (LiveHeader.testBit_wordBits ((g.2.1 i).castLE (Nat.le_pow_clog Nat.one_lt_two _)) j).symm
  · rfl

private def allExpr {n : ℕ} {X : Type*} (e : Fin n → Expr X) : Expr X :=
  .not (.disjoin (List.ofFn fun i => .not (e i)))

private theorem allExpr_eval {n : ℕ} {X : Type*} (e : Fin n → Expr X) (x : X → Bool) :
    (allExpr e).eval x = true ↔ ∀ i, (e i).eval x = true := by
  rw [allExpr, Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change (¬ _ = true) ↔ _
  rw [Expr.eval_disjoin_true]
  simp only [List.mem_ofFn, exists_exists_eq_and, not_exists, Expr.eval, Bool.not_eq_true']
  simp

private theorem allExpr_size {n : ℕ} {X : Type*} (e : Fin n → Expr X) (N : ℕ)
    (h : ∀ i, (e i).size ≤ N) : (allExpr e).size ≤ n*(N+2)+2 := by
  have h₁ := Expr.size_disjoin_le (List.ofFn fun i => Expr.not (e i)) (N+1) (by
    rintro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact Nat.add_le_add_right (h i) 1)
  simp only [List.length_ofFn, show N+1+1 = N+2 by omega] at h₁
  change _ + 1 ≤ _
  omega

private def distinctFlags {X : Type*} (a c : X) : Expr X :=
  .or (.and (.input a) (.not (.input c))) (.and (.not (.input a)) (.input c))

private theorem distinct_eval {X : Type*} (a c : X) (x : X → Bool) :
    (distinctFlags a c).eval x = true ↔ x a ≠ x c := by
  cases ha : x a <;> cases hc : x c <;> simp [distinctFlags, Expr.eval, ha, hc]

private def outputExpr : Option (Labels d p m) → Expr (Bus d p m)
  | none => .and (.input (.inl (.inr ()))) (.and
      (allExpr (fun i => .input (.inr (.inr i))))
      (allExpr (fun i => distinctFlags (.inr (.inl (i,false))) (.inr (.inl (i,true))))))
  | some (.inl label) => .input (.inl (.inl label))
  | some (.inr i) => .input (.inr (.inl (i,true)))

private theorem outputExpr_size (t : Option (Labels d p m)) : (outputExpr t).size ≤ 30*(d+2) := by
  rcases t with _ | (label | i)
  · have h₁ := allExpr_size (fun i : Fin (d+1) => Expr.input (.inr (.inr i) : Bus d p m)) 1 (fun _ => le_rfl)
    have h₂ := allExpr_size (fun i : Fin d => distinctFlags (.inr (.inl (i,false)) : Bus d p m)
      (.inr (.inl (i,true)))) 9 (fun _ => le_rfl)
    simp only [outputExpr, Expr.size]
    omega
  · change 1 ≤ _
    omega
  · change 1 ≤ _
    omega

/-- Semantic and size guarantees for the complete Boolean verifier of a side. -/
structure CompleteFrame (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m) where
  /-- The sole shared Boolean frame, with acceptance at `none`. -/
  circuit : Frame (Raw f) (Option (Labels d p m))
  /-- Gate count before the standard weighted-CNF compilation. -/
  size_le : circuit.size ≤ (FusionFlags.frame addr).size +
    (1 + ∑ i, (stageFrame f i).size) + (1 + ∑ i, (stateFrame f i).size) +
    (1 + d + (d+p)*2^m)*(30*(d+2))
  /-- Acceptance excludes invalid state or mode encodings and all zero-valued paths. -/
  accepted : ∀ r, circuit.eval r none = true ↔ legal f r ∧
    ∀ i, (stageFrame f i).eval r false ≠ (stageFrame f i).eval r true
  /-- On canonical paths the variable flags report exactly their external word values. -/
  flag : ∀ (g : Data f) i z, circuit.eval (encode f g) (some (.inl (i,z))) =
    decide (Sum.elim g.1 (binaryBridge addr (g.2.1,maskIndex _ (g.2.2.1 (Fin.last d)))) i = z)
  /-- The negative local flags are individually available for the product of signs. -/
  negative : ∀ (g : Data f) i, circuit.eval (encode f g) (some (.inr i)) =
    stageFlags f g.1 g.2.1 g.2.2.1 g.2.2.2 i true

/-- A single finite circuit produces all the weighted flags, including the common
acceptance predicate, with additive cost for the shared stage programs. -/
theorem exists_fullFrame (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m) :
    Nonempty (CompleteFrame f addr) := by
  obtain ⟨st, stSize, stEval⟩ := exists_parallelFrames (stageFrame f)
  obtain ⟨vs, vsSize, vsEval⟩ := exists_parallelFrames (stateFrame f)
  let bus := parallelFrame (externalFrame f addr) (parallelFrame
    (st.select (fun k : Fin d × Bool => ⟨k.1,k.2⟩)) (vs.select (fun i => ⟨i,()⟩)))
  let F := bus.step (outputExpr (d := d) (p := p) (m := m))
  have hext r (j : FusionFlags.Output d p m) : bus.eval r (.inl j) =
      (FusionFlags.frame addr).eval ((Frame.initial (flagSource f)).eval r) j := by
    simp [bus, externalFrame]
  have hst r i sign : bus.eval r (.inr (.inl (i,sign))) = (stageFrame f i).eval r sign := by
    simp [bus, stEval]
  have hv r i : bus.eval r (.inr (.inr i)) = (stateFrame f i).eval r () := by
    simp only [bus, parallelFrame_eval_inr, Frame.select_eval, vsEval]
  have hmode r : (FusionFlags.frame addr).eval ((Frame.initial (flagSource f)).eval r) (.inr ()) = true ↔
      ∀ i, (readMode f r i).val < 2*leastEnergy m := by
    rw [FusionFlags.frame_modeValid]
    apply forall_congr'
    intro i
    have eq : (fun k => (Frame.initial (flagSource f)).eval r (.inr (.inl (i,k)))) =
        (fun k => r (.inr (.inl (i,k)))) := funext (fun _ => Frame.initial_eval _ _ _)
    rw [eq]
    rfl
  refine ⟨⟨F, ?_, ?_, ?_, ?_⟩⟩
  · have h := Frame.step_size_le bus outputExpr (30*(d+2)) outputExpr_size
    have hc : Fintype.card (Option (Labels d p m)) = 1+d+(d+p)*2^m := by simp [Labels]; omega
    simp only [bus, externalFrame, parallelFrame_size, Frame.select_size, Frame.subst_size,
      Frame.initial_size, zero_add, hc] at h
    apply h.trans
    omega
  · intro r
    simp only [F, Frame.step_eval, outputExpr, Expr.eval, Bool.and_eq_true, allExpr_eval, distinct_eval,
      hext, hst, hv, stateFrame_eval, hmode, legal]
    exact and_assoc.symm
  · intro g i z
    simp only [F, Frame.step_eval, outputExpr, Expr.eval, hext, external_encode, FusionFlags.frame_flag]
  · intro g i
    simp only [F, Frame.step_eval, outputExpr, Expr.eval, hst, stageFrame_encode]

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionBudget
section
/-! # Uniform sizes of the Boolean blocks in an iterated crossing

One envelope bounds the word lengths, cutoffs, and both resources of every
local signed checker. The resulting gate bounds are independent of the
orientations and of the chosen side.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

variable {m d : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

/-- Common bound on the scalar resource of any stage, expressed in the alphabet size. -/
def checkerCap (q : ℕ) : ℕ := (q+2)^420

/-- An envelope for all blocks before combining their Boolean outputs. -/
def blockCap (B : ℕ) : ℕ := 256*(B+1)^5

/-- The polynomial for local resource bounds has absolute degree and coefficient. -/
theorem checkerCap_polynomial : VPVNP.PolynomiallyBounded checkerCap :=
  (VPVNP.PolynomiallyBounded.id.add (.const 2)).pow 420

/-- The local resource envelope is closed under the shared word and state checks. -/
theorem blockCap_polynomial : VPVNP.PolynomiallyBounded blockCap :=
  (VPVNP.PolynomiallyBounded.const 256).mul (VPVNP.PolynomiallyBounded.succ.pow 5)

set_option exponentiation.threshold 512 in
private theorem square_le_cap (q : ℕ) : (q+2)^2 ≤ checkerCap q :=
  @Nat.pow_le_pow_right (q+2) (Nat.zero_lt_succ _) 2 420 (by decide)

/-- All the parameters used in the fusion blocks, in the case of the paper's
polynomial local checkers. -/
theorem checkerCap_dimensions {m d p : ℕ} (hd : d ≤ m) (hp : p ≤ 2^m)
    (hH : 2*leastEnergy m ≤ 2^m) :
    let q := 2^m; let B := checkerCap q
    d ≤ B ∧ p ≤ B ∧ m ≤ B ∧ q ≤ B ∧ 2*leastEnergy m ≤ B ∧
    Nat.clog 2 (2*leastEnergy m) ≤ B ∧ d*leastEnergy m ≤ B := by
  let q := 2^m
  have hm : m ≤ q := Nat.lt_two_pow_self.le
  have hq : q ≤ checkerCap q := by
    refine (Nat.le_add_right q 2).trans ?_
    simpa only [checkerCap, pow_one] using Nat.pow_le_pow_right
      (show 0 < q+2 by omega) (by decide : 1≤420)
  have hlog : Nat.clog 2 (2*leastEnergy m) ≤ 2*leastEnergy m :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  refine ⟨(hd.trans hm).trans hq, hp.trans hq, hm.trans hq, hq, hH.trans hq,
    hlog.trans (hH.trans hq), ?_⟩
  calc
    _ ≤ q*q := Nat.mul_le_mul (hd.trans hm) (by omega)
    _ ≤ (q+2)^2 := by rw [pow_two]; gcongr <;> omega
    _ ≤ checkerCap q := square_le_cap q

/-- Count the physical input bits, including one shared mask per stage boundary. -/
theorem raw_card_le (f : Checkers w left b) (B : ℕ) (hd : d ≤ B) (hm : m ≤ B)
    (hlog : Nat.clog 2 (2*leastEnergy m) ≤ B) (hE : d*leastEnergy m ≤ B)
    (hg : ∀ i, (f i).guesses ≤ B) : Fintype.card (Raw f) ≤ blockCap B := by
  have hstates : ∑ i : Fin (d+1), i.val*leastEnergy m ≤ (d+1)*B := by
    apply le_trans (Finset.sum_le_sum (g := fun _ => B) (fun i _ =>
      (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)).trans hE))
    simp
  have hgs : ∑ i : Fin d, (f i).guesses ≤ d*B := by
    apply le_trans (Finset.sum_le_sum (g := fun _ => B) (fun i _ => hg i))
    simp
  simp only [Raw, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
  calc
    _ ≤ d*m + (d*Nat.clog 2 (2*leastEnergy m) + ((d+1)*B + d*B)) := by gcongr
    _ ≤ B*B + (B*B + ((B+1)*B + B*B)) := by gcongr
    _ ≤ blockCap B := by unfold blockCap; ring_nf; omega

/-- Gate bound for one local checker after reading the shared query bits. -/
theorem stage_size_le (f : Checkers w left b) (i : Fin d) (B : ℕ)
    (hq : 2^m ≤ B) (hm : m ≤ B) (hH : 2*leastEnergy m ≤ B)
    (hlog : Nat.clog 2 (2*leastEnergy m) ≤ B) (hE : d*leastEnergy m ≤ B)
    (hs : (f i).frame.size ≤ B) (hg : (f i).guesses ≤ B) :
    (stageFrame f i).size ≤ blockCap B := by
  have h₁ : i.val*leastEnergy m ≤ B :=
    (Nat.mul_le_mul_right _ i.isLt.le).trans hE
  have h₂ : i.val*leastEnergy m + leastEnergy m ≤ B := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ i.isLt).trans hE
  calc
    _ ≤ _ := stageFrame_size f i
    _ ≤ B+(B+B+B+B+B)*(3*(B+B)+2) := by gcongr
    _ ≤ blockCap B := by unfold blockCap; ring_nf; omega

/-- Gate bound for one mask validity check. -/
theorem state_size_le (f : Checkers w left b) (i : Fin (d+1)) (B : ℕ)
    (hE : d*leastEnergy m ≤ B) : (stateFrame f i).size ≤ blockCap B := by
  have hi : i.val*leastEnergy m ≤ B :=
    (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)).trans hE
  rw [stateFrame_size]
  calc
    _ ≤ _ := StateIndex.validFrame_size _
    _ ≤ (B+(2*B+1)*(B+2))*(1+B*(4*B+17)) := by gcongr
    _ ≤ blockCap B := by unfold blockCap; ring_nf; omega

/-- Gate bound for the final ranking and all terminal and bridge one-hot flags. -/
theorem flags_size_le {M E p : ℕ} (addr : CutBit d M (stateCountAt E) ↪ Fin p × Fin m)
    (B : ℕ) (hd : d ≤ B) (hp : p ≤ B) (hm : m ≤ B) (hq : 2^m ≤ B)
    (hM : M ≤ B) (hlog : Nat.clog 2 M ≤ B) (hE : E ≤ B) :
    (FusionFlags.frame addr).size ≤ blockCap B := by
  calc
    _ ≤ _ := FusionFlags.frame_size addr
    _ ≤ (B+(2*B+1)*(B+2))*(1+B*(4*B+17)) +
      ((B+B)*B+B*B) + ((B+B)*B+1)*(B*3+2+B*(B*(B*3+3)+3)+2) := by gcongr
    _ ≤ blockCap B := by unfold blockCap; ring_nf; omega

/-- Resource allowance for the complete gate frame, including its final acceptance
and output-selection layer. -/
def fullCap (B : ℕ) : ℕ := 1024*(B+2)^7

/-- Source length at which the signed universal family has room for the weighted
Boolean transcript of any crossing orientation. -/
def sourceCap (q : ℕ) : ℕ := 100000000000 * (fullCap (checkerCap q) + 1)^6

/-- The orientation-independent source length is an absolute polynomial in the alphabet size. -/
theorem sourceCap_polynomial : VPVNP.PolynomiallyBounded sourceCap := by
  have h : VPVNP.PolynomiallyBounded fullCap :=
    (VPVNP.PolynomiallyBounded.const 1024).mul ((VPVNP.PolynomiallyBounded.id.add (.const 2)).pow 7)
  exact (VPVNP.PolynomiallyBounded.const 100000000000).mul
    (((h.comp checkerCap_polynomial).add (.const 1)).pow 6)

/-- The gate allowance for one block fits the complete-frame allowance. -/
theorem blockCap_le_fullCap (B : ℕ) : blockCap B ≤ fullCap B := by
  unfold blockCap fullCap
  ring_nf
  omega

/-- The output slots consist of the signed flags and the external one-hot bits. -/
theorem output_count_le_fullCap {B d p q : ℕ} (hd : d ≤ B) (hp : p ≤ B) (hq : q ≤ B) :
    d+(d+p)*q ≤ fullCap B := by
  calc
    _ ≤ B+(B+B)*B := by gcongr
    _ ≤ _ := by unfold fullCap; ring_nf; omega

/-- Sum the actual stage lists and include the cost of the final layer that reads
the shared status and output wires. -/
theorem total_size_le_fullCap {B d p q flags size : ℕ} (stage : Fin d → ℕ)
    (state : Fin (d+1) → ℕ) (hd : d ≤ B) (hp : p ≤ B) (hq : q ≤ B)
    (hf : flags ≤ blockCap B) (hg : ∀ i, stage i ≤ blockCap B)
    (hs : ∀ i, state i ≤ blockCap B)
    (hall : size ≤ flags + (1 + ∑ i, stage i) + (1 + ∑ i, state i) +
      (1+d+(d+p)*q) * (30*(d+2))) : size ≤ fullCap B := by
  have hstage : ∑ i, stage i ≤ d*blockCap B := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => blockCap B) (fun i _ => hg i)
  have hstate : ∑ i, state i ≤ (d+1)*blockCap B := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => blockCap B) (fun i _ => hs i)
  refine hall.trans ?_
  calc
    _ ≤ blockCap B + (1 + d*blockCap B) + (1 + (d+1)*blockCap B) +
      (1+d+(d+p)*q) * (30*(d+2)) := by gcongr
    _ ≤ blockCap B + (1 + B*blockCap B) + (1 + (B+1)*blockCap B) +
      (1+B+(B+B)*B) * (30*(B+2)) := by gcongr
    _ ≤ fullCap B := by unfold blockCap fullCap; ring_nf; omega

/-- The three resource premises of the weighted-frame projection, uniformly over
the crossing's orientation and side. The input is the physical shared-bit layout. -/
theorem side_resources {p size : ℕ} (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (hd : d ≤ m) (hp : p ≤ 2^m) (hH : 2*leastEnergy m ≤ 2^m)
    (locals : ∀ i, (f i).guesses ≤ checkerCap (2^m) ∧ (f i).frame.size ≤ checkerCap (2^m))
    (hall : size ≤ (FusionFlags.frame addr).size +
      (1 + ∑ i, (stageFrame f i).size) + (1 + ∑ i, (stateFrame f i).size) +
      (1+d+(d+p)*2^m) * (30*(d+2))) :
    let B := fullCap (checkerCap (2^m))
    Fintype.card (Raw f) ≤ B ∧ d+(d+p)*2^m ≤ B ∧ size ≤ B := by
  obtain ⟨hd', hp', hm', hq', hH', hlog, hE⟩ := checkerCap_dimensions hd hp hH
  refine ⟨(raw_card_le f _ hd' hm' hlog hE (fun i => (locals i).1)).trans
    (blockCap_le_fullCap _), output_count_le_fullCap hd' hp' hq', ?_⟩
  apply total_size_le_fullCap _ _ hd' hp' hq' _ _ _ hall
  · exact flags_size_le addr _ hd' hp' hm' hq' hH' hlog hE
  · exact fun i => stage_size_le f i _ hq' hm' hH' hlog hE (locals i).2 (locals i).1
  · exact fun i => state_size_le f i _ hE

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionProjection
section
/-!
# Specialization to the signed universal path polynomial

The complete Boolean frame emits one variable for each selected external
group label and a scalar `-1` for each negative local path. Its weighted
sum is exactly the side polynomial. A signed weighted-CNF query places
this sum in the universal family by literal projection at all sufficiently
large input lengths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP MvPolynomial
open scoped Classical

variable {m d p : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

/-- The variable weights of the external flags and the minus-one weight of each signed stage. -/
def labelWeights (R : Type*) [CommRing R] : Projection R (Labels d p m) ((Fin d ⊕ Fin p) × Fin (2^m)) :=
  Sum.elim Sum.inl (fun _ => Sum.inr (-1))

private theorem signProduct {i : Fin d} (s : Fin d → Bool → Bool) (h : s i false ≠ s i true) :
    signValue (s i) = if s i true then -1 else 1 := by
  cases hf : s i false <;> cases ht : s i true <;> simp_all [signValue]

private theorem flag_product (R : Type*) [CommRing R] {f : Checkers w left b}
    {addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m}
    (F : CompleteFrame f addr) (g : Data f) :
    (if F.circuit.eval (encode f g) none then
      ∏ j, if F.circuit.eval (encode f g) (some j) then (labelWeights R j).elim X C else 1 else 0) =
    (pathSign f g.1 g.2.1 g.2.2.1 g.2.2.2 : MvPolynomial _ R) *
      sideMonomial R g.1 (binaryBridge addr (g.2.1,maskIndex _ (g.2.2.1 (Fin.last d)))) := by
  let s := stageFlags f g.1 g.2.1 g.2.2.1 g.2.2.2
  have hlegal : legal f (encode f g) := (legal_iff f _).mpr ⟨g,rfl⟩
  have ha : F.circuit.eval (encode f g) none = true ↔ ∀ i, s i false ≠ s i true := by
    rw [F.accepted, and_iff_right hlegal]
    simp only [s, stageFrame_encode]
  by_cases hs : ∀ i, s i false ≠ s i true
  · rw [ite_eq_left (ha.mpr hs), Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp only [labelWeights, Sum.elim_inl, Sum.elim_inr, F.flag, F.negative, decide_eq_true_eq,
      Finset.prod_ite_eq, Finset.mem_univ, ↓reduceIte, map_neg, map_one, Fintype.prod_sum_type,
      sideMonomial]
    rw [mul_comm]
    congr 1
    rw [pathSign, Int.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    change (if s i true then -1 else 1) = (signValue (s i) : MvPolynomial _ R)
    rw [signProduct s (hs i)]
    split_ifs <;> norm_num
  · rw [ite_eq_right (ha.not.mpr hs)]
    obtain ⟨i,hi⟩ := not_forall.mp hs
    have hzero : signValue (s i) = 0 := by simp [signValue, not_not.mp hi]
    have hz : pathSign f g.1 g.2.1 g.2.2.1 g.2.2.2 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    simp [hz]

/-- The weighted Boolean-sum compiled by the signed-CNF machine is the
actual formal polynomial of the side array. -/
theorem fullFrame_polynomial (R : Type*) [CommRing R] {f : Checkers w left b}
    {addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m}
    (F : CompleteFrame f addr) :
    (∑ r : Raw f → Bool, if F.circuit.eval r none then
      ∏ j, if F.circuit.eval r (some j) then (labelWeights R j).elim X C else 1 else 0) =
      sidePolynomial (binarySideTensor R w addr left b) := by
  classical
  rw [polynomial_signed_paths R f addr,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (encode f))),
    Finset.sum_image (encode_injective f).injOn]
  · simp only [flag_product, Data, Fintype.sum_prod_type]
  · intro r _ hr
    have miss : r ∉ Set.range (encode f) := by simpa [Set.mem_range] using hr
    exact ite_eq_right (fun h => miss ((legal_iff f r).1 ((F.accepted r).1 h).1))

/-- Each sufficiently long `Pstar n` has a genuine variable/scalar projection
onto the complete side polynomial, over every coefficient ring. -/
theorem projection_at_length (R : Type*) [CommRing R] (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (F : CompleteFrame f addr) (B n : ℕ) (hr : Fintype.card (Raw f) ≤ B)
    (ht : Fintype.card (Labels d p m) ≤ B) (hF : F.circuit.size ≤ B)
    (hn : 100000000000 * (B+1)^6 ≤ n) :
    ∃ φ : Projection R (Fin n × Bool) ((Fin d ⊕ Fin p) × Fin (2^m)),
      φ.hom (MvPolynomial.map (Int.castRingHom R) (Pstar n)) =
        sidePolynomial (binarySideTensor R w addr left b) := by
  obtain ⟨φ,h⟩ := frame_projection_at_length F.circuit none some (labelWeights R) B n hr ht hF hn
  have allInputs : @Finset.univ (Raw f → Bool) (@Pi.instFintype _ _ (fun a b => Classical.propDecidable (a=b))
      (inferInstance : Fintype (Raw f)) (fun _ => Bool.fintype)) = (Finset.univ : Finset (Raw f → Bool)) := by
    ext a
    simp
  rw [allInputs] at h
  exact ⟨φ,h.trans (fullFrame_polynomial R F)⟩

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistogramNetwork
section
/-! # Two Batcher sorts and a shared segmented scan for weighted bucket queries -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- An input row has an address, a query tag, and one weight word. -/
abbrev Raw (b k w : ℕ) := Fin (2^b) × (Fin k ⊕ (Unit ⊕ Fin w))

/-- Expanded physical bit record, including the hardwired original ordinal. -/
abbrev Expanded (b k w : ℕ) := Pins b (((w+b)+1)+k)

variable {b k w : ℕ}

/-- Numerical value at the address pins of the raw input. -/
def keyValue (x : Raw b k w → Bool) (i : Fin (2^b)) : ℕ := value fun j => x (i,.inl j)

/-- Query bit distinguishes zero-weight requests from source rows. -/
def isQuery (x : Raw b k w → Bool) (i : Fin (2^b)) : Bool := x (i,.inr (.inl ()))

/-- Numerical payload of a source or query row. -/
def weightValue (x : Raw b k w → Bool) (i : Fin (2^b)) : ℕ := value fun j => x (i,.inr (.inr j))

/-- The fully expanded word for a physical row. -/
noncomputable def rawWord (x : Raw b k w → Bool) (i : Fin (2^b)) : Fin (((w+b)+1)+k) → Bool :=
  record (fun j => x (i,.inl j)) (isQuery x i) ((numberWords b).symm i)
    (fun j => x (i,.inr (.inr j)))

private noncomputable def prepare (i : Fin (2^b)) : Fin (((w+b)+1)+k) → Expr (Raw b k w) :=
  record (fun j => .input (i,.inl j)) (.input (i,.inr (.inl ()))) (fun j => .const ((numberWords b).symm i j))
    (fun j => .input (i,.inr (.inr j)))

/-- Address sort input, with a hardwired ordinal accompanying each row. -/
noncomputable def expanded (b k w : ℕ) : Frame (Raw b k w) (Expanded b k w) :=
  (Frame.initial id).step fun ij => prepare ij.1 ij.2

theorem expanded_eval (x : Raw b k w → Bool) (i : Fin (2^b)) (j : Fin (((w+b)+1)+k)) :
    (expanded b k w).eval x (i,j) = rawWord x i j := by
  have hid : (Frame.initial (id : Raw b k w → Raw b k w)).eval x = x :=
    funext fun i => Frame.initial_eval id x i
  simp only [expanded, Frame.step_eval, hid]
  exact congrFun (record_map (StatementCircuit.Expr.eval x) ..) j

private theorem prepare_size (i : Fin (2^b)) (j : Fin (((w+b)+1)+k)) : (prepare i j).size = 1 := by
  let he := record_map StatementCircuit.Expr.size
    (fun l : Fin k => (StatementCircuit.Expr.input (i,.inl l) : Expr (Raw b k w)))
    (StatementCircuit.Expr.input (i,.inr (.inl ())))
    (fun l : Fin b => StatementCircuit.Expr.const ((numberWords b).symm i l))
    (fun l : Fin w => StatementCircuit.Expr.input (i,.inr (.inr l)))
  exact congrFun (he.trans (record_const 1)) j

/-- Width of the expanded input is charged once per row. -/
theorem expanded_size (b k w : ℕ) : (expanded b k w).size ≤ 2^b*((w+b)+1+k) := by
  have h := Frame.step_size_le (Frame.initial (id : Raw b k w → Raw b k w))
    (fun ij : Expanded b k w => prepare ij.1 ij.2) 1 (fun ij => (prepare_size ij.1 ij.2).le)
  simpa [expanded, Pins] using h

/-- Totalized physical row address for the scan. All accessed rows are in range. -/
def lane (b i : ℕ) : Fin (2^b) := ⟨i % 2^b, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

@[simp] theorem lane_val (i : Fin (2^b)) : lane b i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- Address pins fed into the segmented scan after sorting. -/
def addressWires (b k w : ℕ) (i : ℕ) (j : Fin k) : Expanded b k w := (lane b i, addressPin b w j)

/-- Weight pins fed into the segmented scan after sorting. -/
def weightWires (b k w : ℕ) (i : ℕ) (j : Fin w) : Expanded b k w := (lane b i, weightPin k b j)

/-- One shared scan on all sorted weights. -/
noncomputable def totals (b k w : ℕ) : Frame (Expanded b k w) (Pins b w) :=
  PackedScan.scan (addressWires b k w) (weightWires b k w) (2^b)

/-- Combine ordinal and computed total by rewiring alone. -/
noncomputable def returnBlock (b k w : ℕ) : Frame (Expanded b k w) (Pins b (w+b)) :=
  (totals b k w).withInput.select fun ij =>
    prepend (fun j => Sum.inl (ij.1, ordinalPin k w j)) (fun j => Sum.inr (ij.1,j)) ij.2

theorem returnBlock_eval (s : Expanded b k w → Bool) (i : Fin (2^b)) (j : Fin (w+b)) :
    (returnBlock b k w).eval s (i,j) =
      prepend (fun d => s (i,ordinalPin k w d)) (fun d => (totals b k w).eval s (i,d)) j := by
  simp only [returnBlock, Frame.select_eval]
  rw [show (totals b k w).withInput.eval s (prepend (fun d => Sum.inl (i,ordinalPin k w d))
    (fun d => Sum.inr (i,d)) j) = _ from congrFun (prepend_map ((totals b k w).withInput.eval s) ..) j]
  simp [Function.comp_def]

/-- The inputs for the second sort are the ordinals of the first sort and the computed totals. -/
noncomputable def returnRows (b k w : ℕ) : Frame (Raw b k w) (Pins b (w+b)) :=
  (returnBlock b k w).subst (phases b le_rfl (expanded b k w))

/-- The output row at the original physical ordinal holds its total at the first sort. -/
noncomputable def frame (b k w : ℕ) : Frame (Raw b k w) (Pins b w) :=
  (phases b le_rfl (returnRows b k w)).select fun ij => (ij.1,lowPin b ij.2)

/-- Gate count for both shared sorts, all additions, and both ordinal wiring layers. -/
theorem frame_size (b k w : ℕ) : (frame b k w).size ≤ 2^b *
    (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+16*w+33) + b^2*(24*(w+b)+1)) := by
  have h₁ := expanded_size b k w
  have h₂ := phases_size b le_rfl (expanded b k w)
  have h₃ := PackedScan.scan_size (addressWires b k w) (weightWires b k w) (2^b)
  have h₄ := phases_size b le_rfl (returnRows b k w)
  change (totals b k w).size ≤ _ at h₃
  simp only [returnRows, Frame.subst_size, returnBlock, Frame.select_size, Frame.withInput_size] at h₄
  simp only [frame, Frame.select_size, returnRows, returnBlock]
  nlinarith only [h₁,h₂,h₃,h₄]

end PackedHistogram

end BorderVNP
end Computability
end OAI
end
