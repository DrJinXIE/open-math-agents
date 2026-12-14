-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0010
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Kronecker
import OAI.Fused.B0019x3
import OAI.Fused.B0006
import OAI.Fused.B0009x0
import Mathlib.Order.BooleanAlgebra.Basic
import OAI.Computability.VPVNP.RAMRecordBlocks
import OAI.Fused.B0005x0

-- SOURCE OAI.Computability.VPVNP.TensorFlattening
section
/-!
# Flattening across one tensor party

The row of the matrix is the basis index at the distinguished party and
the column consists of the basis indices at all other parties.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

variable {k J : Type*}

/-- Column indices for the flattening at party `a`. -/
abbrev OtherBasis (a : J) (B : J → Type*) := (j : {j : J // j ≠ a}) → B j

/-- Combine one row index and one column index into a full tensor index. -/
def joinBasis [DecidableEq J] (a : J) {B : J → Type*} (x : B a) (y : OtherBasis a B) :
    (j : J) → B j := (Equiv.piSplitAt a B).symm (x, y)

@[simp] theorem joinBasis_self [DecidableEq J] (a : J) {B : J → Type*}
    (x : B a) (y : OtherBasis a B) : joinBasis a x y a = x := by
  simp [joinBasis, Equiv.piSplitAt_symm_apply]

@[simp] theorem joinBasis_other [DecidableEq J] (a : J) {B : J → Type*}
    (x : B a) (y : OtherBasis a B) (j : {j : J // j ≠ a}) : joinBasis a x y j = y j := by
  simp [joinBasis, Equiv.piSplitAt_symm_apply, j.property]

/-- The matrix of a tensor across one party and its complement. -/
def flattening [DecidableEq J] (a : J) (T : Tensor k J) :
    Matrix (T.Basis a) (OtherBasis a T.Basis) k :=
  .of fun x y => T.coeff (joinBasis a x y)

section Rank

variable [DecidableEq J] [Fintype J] [Field k]

private theorem prod_separate (a : J) (f : J → k) :
    ∏ j, f j = f a * ∏ j : {j : J // j ≠ a}, f j := by
  rw [Fintype.prod_eq_mul_prod_compl a, Finset.prod_subtype _ (by simp : ∀ j, j ∈ ({a}ᶜ : Finset J) ↔ j ≠ a)]

/-- Applying local maps multiplies the flattening on the left and the right.
The right-hand matrix combines the local maps on the complementary parties. -/
theorem flattening_rank_mono (a : J) {T U : Tensor k J} (h : Restricts T U) :
    (flattening a U).rank ≤ (flattening a T).rank := by
  obtain ⟨L, hL⟩ := h
  let A : Matrix (U.Basis a) (T.Basis a) k := .of (L a)
  let B : Matrix (OtherBasis a T.Basis) (OtherBasis a U.Basis) k :=
    .of fun y z => ∏ j : {j : J // j ≠ a}, L j (z j) (y j)
  have heq : flattening a U = A * (flattening a T * B) := by
    ext x z
    change U.coeff (joinBasis a x z) = _
    rw [← hL]
    let f (b : (j : J) → T.Basis j) :=
      (∏ j, L j (joinBasis a x z j) (b j)) * T.coeff b
    unfold applyLocal
    convert_to! ∑ b, f b = _ using 2
    · ext
      simp
    rw [← (Equiv.piSplitAt a T.Basis).symm.sum_comp f, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro y _
    change (∏ j, L j (joinBasis a x z j) (joinBasis a i y j)) *
      T.coeff (joinBasis a i y) =
      L a x i * (T.coeff (joinBasis a i y) * ∏ j : {j : J // j ≠ a}, L j (z j) (y j))
    rw [prod_separate a]
    simp [mul_left_comm, mul_comm]
  rw [heq]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)

/-- Parallel tensor factors flatten to the Kronecker product after regrouping
the two column index tuples. -/
theorem flattening_product_rank (a : J) (T U : Tensor k J) :
    (flattening a (tensorProduct T U)).rank =
      (Matrix.kronecker (flattening a T) (flattening a U)).rank := by
  let e := Equiv.arrowProdEquivProdArrow {j : J // j ≠ a}
    (fun j => T.Basis j) (fun j => U.Basis j)
  have heq : flattening a (tensorProduct T U) =
      (Matrix.kronecker (flattening a T) (flattening a U)).submatrix (Equiv.refl _) e := by
    ext x y
    change T.coeff (fun j => (joinBasis a x y j).1) * U.coeff (fun j => (joinBasis a x y j).2) =
      T.coeff (joinBasis a x.1 (fun j => (y j).1)) * U.coeff (joinBasis a x.2 (fun j => (y j).2))
    congr 2 <;> funext j <;> by_cases hj : j = a
    all_goals first | subst j; simp | simp [joinBasis, Equiv.piSplitAt_symm_apply, hj]
  rw [heq]
  exact Matrix.rank_submatrix _ _ _

/-- A zero coefficient array has zero flattening rank. -/
theorem flattening_zero_rank (a : J) (T : Tensor k J) (h : T.coeff = 0) :
    (flattening a T).rank = 0 := by
  have hz : flattening a T = 0 := by
    ext
    simp [flattening, h]
  rw [hz, Matrix.rank_zero]

/-- Flattening the simple unit gives a one-by-one matrix of rank one. -/
theorem flattening_unit_rank (a : J) : (flattening a (unit (k := k) (J := J))).rank = 1 := by
  let e := Equiv.equivPUnit (OtherBasis a (fun _ => PUnit))
  let M := (1 : Matrix PUnit PUnit k)
  have heq : flattening a (unit (k := k) (J := J)) = M.submatrix (Equiv.refl _) e := by
    ext x y
    change PUnit at x
    change 1 = M x (e y)
    simp [M]
  rw [heq]
  exact (Matrix.rank_submatrix M (Equiv.refl _) e).trans (by simp [M])

end Rank

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TensorFlatteningSum
section
/-!
# Direct sums in one-party flattenings

Across a nontrivial cut, the pure columns form the block diagonal matrix of
the two summands. A column using both summands on the complementary parties
vanishes, so the full flattening and the block matrix have the same column span.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J] [Nontrivial J]

omit [Fintype J] [Nontrivial J] in
private theorem joinBasis_map {B C : J → Type*} (f : ∀ j, B j → C j)
    (a : J) (x : B a) (y : OtherBasis a B) :
    joinBasis a (f a x) (fun j ↦ f j (y j)) = fun j ↦ f j (joinBasis a x y j) := by
  funext j
  by_cases hj : j = a
  · subst j
    simp
  · exact (joinBasis_other a _ _ ⟨j, hj⟩).trans
      (congrArg (f j) (joinBasis_other a x y ⟨j, hj⟩)).symm

private theorem flattening_directSum_pureColumn (a : J) (T U : Tensor k J)
    (y : OtherBasis a T.Basis ⊕ OtherBasis a U.Basis) :
    (flattening a (directSum T U)).col
        (y.elim (fun l j ↦ Sum.inl (l j)) (fun r j ↦ Sum.inr (r j))) =
      (Matrix.fromBlocks (flattening a T) 0 0 (flattening a U)).col y := by
  obtain ⟨b, hb⟩ := exists_ne a
  funext x
  rcases x with l | r <;> rcases y with l' | r'
  · change (directSum T U).coeff (joinBasis a (.inl l) (fun j ↦ .inl (l' j))) = _
    exact (congrArg (directSum T U).coeff (joinBasis_map (C := (directSum T U).Basis)
      (fun _ ↦ Sum.inl) a l l')).trans (directSum_coeff_inl T U _)
  · apply directSum_coeff_mixed T U _ (a := a) (b := b) (i := l) (l := r' ⟨b, hb⟩)
    · exact joinBasis_self a _ _
    · exact joinBasis_other a _ _ ⟨b, hb⟩
  · apply directSum_coeff_mixed T U _ (a := b) (b := a) (i := l' ⟨b, hb⟩) (l := r)
    · exact joinBasis_other a _ _ ⟨b, hb⟩
    · exact joinBasis_self a _ _
  · change (directSum T U).coeff (joinBasis a (.inr r) (fun j ↦ .inr (r' j))) = _
    exact (congrArg (directSum T U).coeff (joinBasis_map (C := (directSum T U).Basis)
      (fun _ ↦ Sum.inr) a r r')).trans (directSum_coeff_inr T U _)

/-- Mixed columns are zero, so deleting them from the direct-sum flattening
preserves its rank. -/
theorem flattening_directSum_rank_block (a : J) (T U : Tensor k J) :
    (flattening a (directSum T U)).rank =
      (Matrix.fromBlocks (flattening a T) 0 0 (flattening a U)).rank := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  apply congrArg (fun p : Submodule k ((T.Basis a ⊕ U.Basis a) → k) ↦ Module.finrank k p)
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨y, rfl⟩
  · rcases sum_assignment_cases (A := fun j : {j : J // j ≠ a} ↦ T.Basis j)
        (B := fun j ↦ U.Basis j) y with ⟨l, rfl⟩ | ⟨r, rfl⟩ | ⟨i, j, l, r, hi, hj⟩
    · exact Submodule.subset_span (R := k) (M := (T.Basis a ⊕ U.Basis a) → k)
        ⟨.inl l, (flattening_directSum_pureColumn a T U (.inl l)).symm⟩
    · exact Submodule.subset_span (R := k) (M := (T.Basis a ⊕ U.Basis a) → k)
        ⟨.inr r, (flattening_directSum_pureColumn a T U (.inr r)).symm⟩
    · have hz : (flattening a (directSum T U)).col y = 0 := by
        funext x
        apply directSum_coeff_mixed T U _ (a := i.1) (b := j.1) (i := l) (l := r)
        · exact (joinBasis_other a x y i).trans hi
        · exact (joinBasis_other a x y j).trans hj
      rw [hz]
      exact Submodule.zero_mem _
  · exact Submodule.subset_span (R := k) (M := (directSum T U).Basis a → k)
      ⟨_, flattening_directSum_pureColumn a T U y⟩

/-- Flattening rank is additive under direct sum when there are at least two parties. -/
theorem flattening_directSum_rank (a : J) (T U : Tensor k J) :
    (flattening a (directSum T U)).rank = (flattening a T).rank + (flattening a U).rank :=
  (flattening_directSum_rank_block a T U).trans (rank_fromBlocks_zero _ _)

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortCorrect
section
/-!
# Correctness of the bitonic record sort

At any threshold a bitonic block has one cyclic interval of ones. Opposite
comparisons produce a smaller and a larger pulse. Recursing sorts these into
the two halves of the correct output, whose one counts are determined by
truncating the old one count at half the block size. Thresholding then lifts
the Boolean result to any linearly ordered record type.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

private theorem width_succ (b : ℕ) : 2 ^ (b + 1) = 2 * 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_comm]

private def pulseBlock (b s k : ℕ) : Wires b Bool := fun i ↦ pulse (2 ^ b) s k i

/-- The Boolean block with `k` ones in the specified order. -/
def orderedBits (b : ℕ) (up : Bool) (k : ℕ) : Wires b Bool :=
  fun i ↦ if up then decide (2 ^ b - k ≤ i.val) else decide (i.val < k)

private theorem min_bool (x y : Bool) : min x y = (x && y) := by cases x <;> cases y <;> rfl
private theorem max_bool (x y : Bool) : max x y = (x || y) := by cases x <;> cases y <;> rfl

private theorem splitMin (b s k : ℕ) :
    (fun i ↦ min (lo (pulseBlock (b+1) s k) i) (hi (pulseBlock (b+1) s k) i)) =
      pulseBlock b s (k - 2 ^ b) := by
  funext i
  change min (pulse (2 ^ (b+1)) s k i.val) (pulse (2 ^ (b+1)) s k (i.val + 2^b)) = _
  rw [min_bool, width_succ, pulse_and (Nat.pow_pos (by decide))]
  rfl

private theorem splitMax (b s k : ℕ) :
    (fun i ↦ max (lo (pulseBlock (b+1) s k) i) (hi (pulseBlock (b+1) s k) i)) =
      pulseBlock b s (min k (2 ^ b)) := by
  funext i
  change max (pulse (2 ^ (b+1)) s k i.val) (pulse (2 ^ (b+1)) s k (i.val + 2^b)) = _
  rw [max_bool, width_succ, pulse_or (Nat.pow_pos (by decide))]
  rfl

private theorem merge_pulse (b : ℕ) (up : Bool) (s k : ℕ) (hk : k ≤ 2 ^ b) :
    merge b up (pulseBlock b s k) = orderedBits b up k := by
  induction b generalizing k up with
  | zero =>
    funext i
    have hi : i.val = 0 := by have := i.isLt; simp at this; omega
    cases up <;> simp [merge, orderedBits, pulseBlock, pulse] <;> omega
  | succ b ih =>
    have hwidth := width_succ b
    have hsmall : k - 2 ^ b ≤ 2 ^ b := by omega
    have hlarge : min k (2 ^ b) ≤ 2 ^ b := min_le_right ..
    cases up <;> simp only [merge, lower, upper, Bool.false_eq_true, ite_false, ite_true,
      splitMin, splitMax, ih _ _ hsmall, ih _ _ hlarge]
    all_goals
      apply eq_of_halves <;> simp only [lo_join, hi_join]
      all_goals
        funext i
        have := i.isLt
        simp only [orderedBits, lo, hi, Bool.false_eq_true, ite_false, ite_true, decide_eq_decide]
        omega

private theorem bits_join_pulse (b k t : ℕ) (hk : k ≤ 2 ^ b) (ht : t ≤ 2 ^ b) :
    join (orderedBits b true k) (orderedBits b false t) =
      pulseBlock (b+1) (2 * 2 ^ b - (2 ^ b - k)) (k + t) := by
  funext i
  have hi := i.isLt
  have hw := width_succ b
  have hseg := pulse_of_segments (n := 2 ^ b) (a := 2 ^ b - k) (b := t)
    (Nat.sub_le ..) ht (i := i.val) (by omega)
  have hc : 2 ^ b - (2 ^ b - k) = k := by omega
  rw [hc] at hseg
  simp only [pulseBlock, hw, hseg, join, orderedBits, ite_true, Bool.false_eq_true, ite_false]
  split <;> rfl

/-- The network sorts every Boolean block into a single run of zeros and a
single run of ones in the requested order. -/
theorem sort_bits (b : ℕ) (up : Bool) (x : Wires b Bool) :
    ∃ k ≤ 2 ^ b, sort b up x = orderedBits b up k := by
  induction b generalizing up with
  | zero =>
    refine ⟨if x 0 then 1 else 0, ?_, ?_⟩
    · split <;> decide
    · funext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; simp at this; omega)
      rw [hi]
      cases h : x 0 <;> cases up <;> simp [sort, orderedBits, h]
  | succ b ih =>
    obtain ⟨k, hk, h₀⟩ := ih true (lo x)
    obtain ⟨t, ht, h₁⟩ := ih false (hi x)
    have hkt : k + t ≤ 2 ^ (b + 1) := by have := width_succ b; omega
    refine ⟨k + t, hkt, ?_⟩
    rw [sort, h₀, h₁, bits_join_pulse b k t hk ht, merge_pulse _ _ _ _ hkt]

private theorem cut_mono {α : Type*} [LinearOrder α] (a : α) :
    Monotone (fun x ↦ decide (a ≤ x)) := by
  intro x y h
  exact Bool.le_iff_imp.mpr (by simpa using fun hax : a ≤ x ↦ hax.trans h)

/-- Batcher's ascending network sorts the entire block. -/
theorem sort_monotone {α : Type*} [LinearOrder α] (b : ℕ) (x : Wires b α) :
    Monotone (sort b true x) := by
  intro i j hij
  let cut := fun a : α ↦ decide (sort b true x i ≤ a)
  have hmap := sort_map cut (cut_mono _) b true x
  obtain ⟨k, _, hbits⟩ := sort_bits b true (cut ∘ x)
  rw [hbits] at hmap
  have hi := congrFun hmap i
  have hj := congrFun hmap j
  simp [cut, orderedBits] at hi hj
  exact hj.mpr (hi.trans (Nat.add_le_add_right hij k))

/-- Odd-numbered intermediate blocks are sorted in descending order. -/
theorem sort_antitone {α : Type*} [LinearOrder α] (b : ℕ) (x : Wires b α) :
    Antitone (sort b false x) := by
  intro i j hij
  let cut := fun a : α ↦ decide (sort b false x j ≤ a)
  have hmap := sort_map cut (cut_mono _) b false x
  obtain ⟨k, _, hbits⟩ := sort_bits b false (cut ∘ x)
  rw [hbits] at hmap
  have hi := congrFun hmap i
  have hj := congrFun hmap j
  simp [cut, orderedBits] at hi hj
  exact hi.mpr (lt_of_le_of_lt hij hj)

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortedRecords
section
/-!
# Checking the reads after the addressed Batcher sort

The canonical call buckets supply `2^d` contiguous blocks, each of width
`4 * 2^e`. The globally addressed sorting layers permute these very records.
Consequently the predecessor check on the final array recovers the original
read semantics from the headers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory RAMSort

variable {w : ℕ}

/-- The padded records on the input wires. Outside the physical array the
wire function is extended by the empty slot. -/
def recordWires (header : ℕ → Word w) (d e : ℕ) (rs : List (Report w)) :
    ℕ → OrderedSlot (Word w) :=
  fun i => ⟨((canonicalRecordBlocks header (2^d) (2^e) rs).flatten[i]?).getD none⟩

private theorem record_block_width (e : ℕ) : 2 ^ (2 + e) = 4 * 2 ^ e := by
  rw [Nat.pow_add]

private theorem record_array_width (d e : ℕ) : 2 ^ ((2 + e) + d) = 2^d * (4 * 2^e) := by
  rw [Nat.pow_add, record_block_width, Nat.mul_comm]

/-- The finite input to the network is exactly the array produced by the
call buckets. Every comparison moves the full record. -/
theorem raw_recordWires (header : ℕ → Word w) {d e : ℕ} {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e)
    (hc : ∀ r ∈ rs, 1 + r.probes ≤ 2^e) :
    List.ofFn (block ((2 + e) + d) 0 (recordWires header d e rs)) =
      (canonicalRecordBlocks header (2^d) (2^e) rs).flatten.map OrderedSlot.mk := by
  have hlen := length_flatten_canonicalRecordBlocks header (Nat.two_pow_pos e) hcap hc
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_map, hlen, record_array_width]
  intro i _ hi
  simp only [List.length_map] at hi
  simp only [List.getElem_ofFn, block, recordWires, Nat.zero_mul, Nat.zero_add,
    List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_map]

/-- Reading the aligned input block at site `v` uses precisely the records
from that site's canonical call bucket. -/
theorem block_recordWires (header : ℕ → Word w) {d e : ℕ} {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e)
    (hc : ∀ r ∈ rs, 1 + r.probes ≤ 2^e) (v : Fin (2^d)) :
    List.ofFn (block (2 + e) v.val (recordWires header d e rs)) =
      ((canonicalRecordBlocks header (2^d) (2^e) rs)[v.val]'(by
        simp [length_canonicalRecordBlocks])).map OrderedSlot.mk := by
  let rows := canonicalRecordBlocks header (2^d) (2^e) rs
  have hw : ∀ row ∈ rows, row.length = 2 ^ (2 + e) := by
    rw [record_block_width]
    exact canonicalRecordBlocks_width header (Nat.two_pow_pos e) hcap hc
  have hv : v.val < rows.length := by simp [rows, length_canonicalRecordBlocks]
  have hrow := hw rows[v.val] (List.getElem_mem hv)
  apply List.ext_getElem
  · exact List.length_ofFn.trans ((List.length_map ..).trans hrow).symm
  intro j hj hj'
  have hjW : j < 2 ^ (2 + e) := by simpa only [List.length_ofFn] using hj
  have hjrow : j < rows[v.val].length := hrow.symm ▸ hjW
  simp only [List.getElem_ofFn, List.getElem_map, block, recordWires]
  change ⟨(rows.flatten[v.val * 2 ^ (2 + e) + j]?).getD none⟩ = OrderedSlot.mk rows[v.val][j]
  rw [getElem?_flatten_rect hw hv hjW, List.getElem?_eq_getElem hjrow]
  rfl

/-- The five-word slots after the last addressed layer of the network. -/
def sortedRecords (header : ℕ → Word w) (d e : ℕ) (rs : List (Report w)) :
    List (Option (Record (Word w))) :=
  let b := (2 + e) + d
  (List.ofFn (block b 0 (runPhases b (recordWires header d e rs)))).map OrderedSlot.record

/-- Concatenate the final blocks scanned by the physical site validators,
retaining every padding slot. -/
theorem flatten_sorted_record_blocks (header : ℕ → Word w) (d e : ℕ) (rs : List (Report w)) :
    let h := 2 + e
    let output := runPhases (h + d) (recordWires header d e rs)
    (List.ofFn fun v : Fin (2^d) =>
      (List.ofFn (block h v.val output)).map OrderedSlot.record).flatten =
      sortedRecords header d e rs := by
  let h := 2 + e
  let output := runPhases (h + d) (recordWires header d e rs)
  simpa only [sortedRecords, List.map_flatten, List.map_ofFn, Function.comp_def] using
    congrArg (List.map OrderedSlot.record) (flatten_ofFn_blocks h d output)

/-- The physical ascending output contains exactly the original padded records. -/
theorem sortedRecords_perm (header : ℕ → Word w) {d e : ℕ} {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e)
    (hc : ∀ r ∈ rs, 1 + r.probes ≤ 2^e) :
    (canonicalRecordBlocks header (2^d) (2^e) rs).flatten.Perm (sortedRecords header d e rs) := by
  let b := (2 + e) + d
  let x := recordWires header d e rs
  have hp := ((sort_perm b true (block b 0 x)).symm).map OrderedSlot.record
  rw [show List.ofFn (block b 0 x) = _ from raw_recordWires header hcap hc] at hp
  have hid : OrderedSlot.record ∘ (@OrderedSlot.mk (Word w)) = id := rfl
  simpa only [sortedRecords, block_runPhases, Nat.zero_mod, decide_true, b, x, List.map_map,
    hid, List.map_id_fun, id_eq] using hp

/-- The physical output is in the paper's padded-key order. -/
theorem sortedRecords_sorted (header : ℕ → Word w) (d e : ℕ) (rs : List (Report w)) :
    (sortedRecords header d e rs).Pairwise fun x y => paddedKey x ≤ paddedKey y := by
  simp only [sortedRecords, block_runPhases, Nat.zero_mod, decide_true, List.pairwise_map,
    List.pairwise_ofFn]
  intro i j hij
  exact paddedKey_mono (sort_monotone _ _ hij.le)

/-- The local predecessor rule applied to the actual sorting-network output
accepts exactly the correct read guesses of the original RAM events. -/
theorem sortedRecords_read_check (header : ℕ → Word w) {d e : ℕ} {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e)
    (hc : ∀ r ∈ rs, 1 + r.probes ≤ 2^e) :
    PaddedCheck none (sortedRecords header d e rs) ↔
      Correct (initialMemory (2^d) header) (rs.map Report.events).flatten :=
  (paddedCheck_iff_filter (sortedRecords_sorted ..) none).trans
    (padded_read_check (canonicalRecordBlocks_perm header hcap)
      (sortedRecords_perm header hcap hc) (sortedRecords_sorted ..))

end BurstRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMMemoryMessages
section
/-!
# The memory checks in a single site's transcript

Starting with its own padded records, a site verifies its outgoing messages,
replays the sorting layers using the prescribed partners, and checks reads
against preceding slots. Together these independent checks enforce the true
memory semantics and uniquely determine all sorting and last-record fields.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory RAMSort

/-- Blocks of ordered record slots sent by each site at each cross-site sorting layer. -/
abbrev SortSends (h d w : ℕ) :=
  RAMLayout.Layer d → Fin (2 ^ d) → Wires h (OrderedSlot (Word w))

/-- All outgoing sorting blocks and the last sorted records passed along successor links for
the memory check. -/
@[ext] structure MemoryMessages (h d w : ℕ) where
  /-- Claimed outgoing record block for every site at every cross-site sorting layer. -/
  sortSends : SortSends h d w
  /-- Claimed last record sent to each succeeding site for checking the boundary of its sorted
  block. -/
  lastRecords : RAMBoundary.Sends (2 ^ d) (Word w)

variable {h d w : ℕ}

private abbrev schedule (h d : ℕ) := phases (h + d) (h + d) le_rfl

/-- The final local block is computed from the local records and the incident
sort sends, with the receive for each cross-layer taken from its XOR partner. -/
def outputAt (m : MemoryMessages h d w) (v : Fin (2^d)) (input : Wires h (OrderedSlot (Word w))) :
    Wires h (Option (Record (Word w))) :=
  fun i => (replay v (schedule h d) (physicalFieldsEquiv.{0,0} h d _ m.sortSends) input i).record

/-- The site passes its sorting-layer message checks and verifies its output reads using the
predecessor record at its block boundary. -/
def MemoryAt (m : MemoryMessages h d w) (v : Fin (2^d)) (input : Wires h (OrderedSlot (Word w))) :
    Prop :=
  checks v (schedule h d) (physicalFieldsEquiv.{0,0} h d _ m.sortSends) input ∧
    RAMBoundary.checkAt (Nat.two_pow_pos h) m.lastRecords v (outputAt m v input)

/-- The site's block after running the full sorting network, with each ordered slot projected
to its optional memory record. -/
def sortedBlock (h d : ℕ) (x : ℕ → OrderedSlot (Word w)) (v : Fin (2^d)) :
    Wires h (Option (Record (Word w))) :=
  fun i => (block h v.val (runPhases (h + d) x) i).record

/-- The genuine sorting messages and predecessor records, computed in their
order of use. -/
def actualMemoryMessages (h d : ℕ) (x : ℕ → OrderedSlot (Word w)) : MemoryMessages h d w where
  sortSends := (physicalFieldsEquiv.{0,0} h d _).symm (actual (schedule h d) x)
  lastRecords := RAMBoundary.actual (Nat.two_pow_pos h) (sortedBlock h d x)

/-- Local checks force both families of messages. The only remaining test is
the immediate-predecessor rule in the sorted array. -/
theorem memoryAt_iff (m : MemoryMessages h d w) (x : ℕ → OrderedSlot (Word w)) :
    (∀ v, MemoryAt m v (block h v.val x)) ↔
      m = actualMemoryMessages h d x ∧
      PaddedCheck none (RAMBoundary.flat (sortedBlock h d x)) := by
  constructor
  · intro hm
    have hc := fun v => (hm v).1
    have hout (v) : outputAt m v (block h v.val x) = sortedBlock h d x v := by
      funext i
      exact congrArg (fun f : Wires h (OrderedSlot (Word w)) => (f i).record)
        (replay_phases _ x hc v)
    have hb := (RAMBoundary.checks_iff (Nat.two_pow_pos h) (sortedBlock h d x) m.lastRecords).mp
      (fun v => by change RAMBoundary.checkAt _ _ _ _; rw [← hout v]; exact (hm v).2)
    refine ⟨MemoryMessages.ext ?_ hb.2, hb.1⟩
    apply (physicalFieldsEquiv.{0,0} h d _).injective
    change _ = (physicalFieldsEquiv.{0,0} h d _) ((physicalFieldsEquiv.{0,0} h d _).symm _)
    rw [Equiv.apply_symm_apply]
    exact fields_eq_actual _ _ x hc
  · rintro ⟨rfl, hb⟩
    let msg := actualMemoryMessages h d x
    have hc (v) : checks v (schedule h d) (physicalFieldsEquiv.{0,0} h d _ msg.sortSends)
        (block h v.val x) := by
      change checks v _ ((physicalFieldsEquiv.{0,0} h d _) ((physicalFieldsEquiv.{0,0} h d _).symm _)) _
      rw [Equiv.apply_symm_apply]
      exact checks_actual ..
    intro v
    refine ⟨hc v, ?_⟩
    have hout : outputAt msg v (block h v.val x) = sortedBlock h d x v := by
      funext i
      exact congrArg (fun f : Wires h (OrderedSlot (Word w)) => (f i).record)
        (replay_phases _ x hc v)
    change RAMBoundary.checkAt _ _ _ (outputAt msg v _)
    rw [hout]
    exact (RAMBoundary.checks_iff _ _ _).mpr ⟨hb, rfl⟩ v

/-- The memory transcript for the actual RAM record blocks. -/
theorem report_memoryAt_iff (header : ℕ → Word w) {d e : ℕ} {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e)
    (hc : ∀ r ∈ rs, 1 + r.probes ≤ 2^e) (m : MemoryMessages (2+e) d w) :
    (∀ v, MemoryAt m v (block (2+e) v.val (recordWires header d e rs))) ↔
      m = actualMemoryMessages (2+e) d (recordWires header d e rs) ∧
      Correct (initialMemory (2^d) header) (rs.map Report.events).flatten := by
  rw [memoryAt_iff, ← sortedRecords_read_check header hcap hc]
  have hflat : RAMBoundary.flat (sortedBlock (2+e) d (recordWires header d e rs)) =
      sortedRecords header d e rs := by
    let x := runPhases ((2+e)+d) (recordWires header d e rs)
    have he := flatten_ofFn_blocks (2+e) d (fun i => (x i).record)
    unfold sortedRecords
    rw [List.map_ofFn]
    exact he
  rw [hflat]

end BurstRAM

end VPVNP
end Computability
end OAI
end
