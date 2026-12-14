-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0274
import OAI.Fused.B0285x1
import Mathlib.Data.List.Sort
import OAI.Fused.B0102x1
import OAI.Fused.B0155x0
import OAI.Fused.B0275

-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierLeavesSort
section
/-!
# Multiset comparison of two fixed-width bit arrays

The two Batcher sorts preserve multiplicities. A linear scan tests equality of
every output bit. All gates are deterministic, including the treatment of ties.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped Classical

variable {τ : Type*} [Fintype τ]

private def different (i : τ) : Expr (τ ⊕ τ) :=
  .or (.and (.input (.inl i)) (.not (.input (.inr i))))
    (.and (.not (.input (.inl i))) (.input (.inr i)))

private noncomputable def same : Expr (τ ⊕ τ) :=
  .not (StatementCircuit.Expr.disjoin (Finset.univ.toList.map different))

private theorem same_eval (z : τ ⊕ τ → Bool) :
    same.eval z = true ↔ ∀ i, z (.inl i) = z (.inr i) := by
  have hd (i : τ) : (different i).eval z = true ↔ z (.inl i) ≠ z (.inr i) := by
    cases hl : z (.inl i) <;> cases hr : z (.inr i) <;> simp [different, StatementCircuit.Expr.eval, hl, hr]
  simp only [same, StatementCircuit.Expr.eval, Bool.not_eq_true']
  rw [Bool.eq_false_iff]
  change (¬ _ = true) ↔ _
  simp only [StatementCircuit.Expr.eval_disjoin_true]
  simp [hd]

private theorem same_size : (same (τ := τ)).size ≤ 10 * Fintype.card τ + 2 := by
  have hd := StatementCircuit.Expr.size_disjoin_le (Finset.univ.toList.map (different (τ := τ))) 9
    (by rintro _ hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact (show 9 ≤ 9 from le_rfl))
  simp only [same, StatementCircuit.Expr.size]
  simp at hd
  omega

variable {b w : ℕ}

/-- Input wires of the two arrays, each padded to a power-of-two row count. -/
abbrev SortInputs (b w : ℕ) := Pins b w ⊕ Pins b w

private noncomputable def sortLeft (b w : ℕ) : Frame (SortInputs b w) (Pins b w) :=
  phases b le_rfl (Frame.initial Sum.inl)

private noncomputable def sortRight (b w : ℕ) : Frame (SortInputs b w) (Pins b w) :=
  phases b le_rfl (Frame.initial Sum.inr)

/-- Concrete Boolean network comparing the multisets of two word arrays. -/
noncomputable def compareFrame (b w : ℕ) : Frame (SortInputs b w) Unit :=
  (Crossing.parallelFrame (sortLeft b w) (sortRight b w)).step fun _ => same

private theorem sort_eq_iff (a c : Fin (2^b) → ℕ) :
    RAMSort.sort b true a = RAMSort.sort b true c ↔ (List.ofFn a).Perm (List.ofFn c) := by
  have ha := RAMSort.sort_perm b true a
  have hc := RAMSort.sort_perm b true c
  constructor
  · intro e
    rw [← e] at hc
    exact ha.symm.trans hc
  · intro e
    apply List.ofFn_injective
    apply ((ha.trans e).trans hc.symm).eq_of_pairwise' (r := (· ≤ ·))
    · exact List.pairwise_ofFn.mpr fun _ _ hij => RAMSort.sort_monotone _ _ hij.le
    · exact List.pairwise_ofFn.mpr fun _ _ hij => RAMSort.sort_monotone _ _ hij.le

/-- The frame accepts precisely equal multisets of the actual fixed-width words. -/
theorem compareFrame_eval (z : SortInputs b w → Bool) :
    (compareFrame b w).eval z () = true ↔
      (List.ofFn fun i : Fin (2^b) => value (fun j : Fin w => z (.inl (i,j)))).Perm
        (List.ofFn fun i : Fin (2^b) => value (fun j : Fin w => z (.inr (i,j)))) := by
  rw [compareFrame, Frame.step_eval, same_eval]
  simp only [Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr]
  have ha := phases_correct (Frame.initial (Sum.inl : Pins b w → SortInputs b w)) z
  have hc := phases_correct (Frame.initial (Sum.inr : Pins b w → SortInputs b w)) z
  simp only [Frame.initial_eval] at ha hc
  rw [← sort_eq_iff, ← ha, ← hc]
  constructor
  · intro h
    funext i
    exact congrArg value (funext fun j => h (i,j))
  · intro h i
    exact congrFun (value_injective w (congrFun h i.1)) i.2

/-- Two quadratic-depth sorting networks and a single linear scan suffice. -/
theorem compareFrame_size (b w : ℕ) : (compareFrame b w).size ≤
    2 * (b^2 * (2^b * (24*w+1))) + 10 * (2^b * w) + 2 := by
  have h₁ := phases_size b le_rfl (Frame.initial (Sum.inl : Pins b w → SortInputs b w))
  have h₂ := phases_size b le_rfl (Frame.initial (Sum.inr : Pins b w → SortInputs b w))
  have h₃ := Frame.step_size_le (Crossing.parallelFrame (sortLeft b w) (sortRight b w))
    (fun _ : Unit => same) (10 * Fintype.card (Pins b w) + 2) (fun _ => same_size)
  simp only [Crossing.parallelFrame_size, Fintype.card_unit, one_mul, Pins, Fintype.card_prod, Fintype.card_fin] at h₃
  simp only [Frame.initial_size, zero_add] at h₁ h₂
  change (sortLeft b w).size ≤ _ at h₁
  change (sortRight b w).size ≤ _ at h₂
  change (compareFrame b w).size ≤ _ at h₃
  omega

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierLeaves
section
/-!
# Circuit for the leaf check in Lemma 2.3

The free wires are the query and the guessed preorder record bits. Each sorting
lane selects just the tag, selected bit and position field of its record.
No bits are guessed for the padding or for the reference query array.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseRecords BorderVNP.ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

variable {m g n rows b : ℕ}

/-- Query bits followed by all guessed bits of the preorder records. -/
abbrev Inputs (m g n rows : ℕ) := Fin m ⊕ (Fin rows × BitSlot (recordWidth m g n))

private def rowExpr (m g n rows : ℕ) (i : Fin rows) :
    Fin (recordWidth m g n + 2) → Expr (Inputs m g n rows) :=
  Fin.cons (.input (.inr (i, .inl false)))
    (Fin.cons (.input (.inr (i, .inl true))) fun j => .input (.inr (i, .inr (5, j))))

private def queryExpr (g n rows : ℕ) (i : Fin m) :
    Fin (recordWidth m g n + 2) → Expr (Inputs m g n rows) :=
  Fin.cons (.const false) (Fin.cons (.input (.inl i)) fun j =>
    .const (RAMSerialization.wordBits _ ⟨i.val, position_lt g n i⟩ j))

private def dummyExpr (m g n rows : ℕ) :
    Fin (recordWidth m g n + 2) → Expr (Inputs m g n rows) :=
  fun j => .const (keyBits (m := m) g n none j)

private def prepare (m g n rows b : ℕ) :
    SortInputs b (recordWidth m g n + 2) → Expr (Inputs m g n rows)
  | .inl (i, j) => if h : i.val < rows then rowExpr m g n rows ⟨i.val,h⟩ j else dummyExpr m g n rows j
  | .inr (i, j) => if h : i.val < m then queryExpr g n rows ⟨i.val,h⟩ j else dummyExpr m g n rows j

/-- The shared-gate Boolean verifier for the leaf multiset. Its two sort arrays
are filled deterministically with record labels and the external query. -/
noncomputable def frame (m g n rows b : ℕ) : Frame (Inputs m g n rows) Unit :=
  (compareFrame b (recordWidth m g n + 2)).subst ((Frame.initial id).step (prepare m g n rows b))

/-- Canonical input values used to state the correspondence with typed records. -/
def inputBits (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n) : Inputs m g n rows → Bool :=
  Sum.elim q (fun a => packBits (r a.1) a.2)

private theorem rowExpr_eval (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n) (i : Fin rows) :
    (fun j => (rowExpr m g n rows i j).eval (inputBits q r)) = keyBits g n (terminal (r i)) := by
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j
  all_goals
    rcases hr : r i with ⟨a,v,bit⟩ | ⟨d,a,l,u,v⟩ <;>
      simp [rowExpr, StatementCircuit.Expr.eval, inputBits, hr, packBits, terminal, pack, keyBits,
        Fields.word, RAMSerialization.wordBits_zero]

private theorem queryExpr_eval (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n) (i : Fin m) :
    (fun j => (queryExpr g n rows i j).eval (inputBits q r)) = keyBits g n (some (i, q i)) := by
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j <;>
    simp [queryExpr, StatementCircuit.Expr.eval, inputBits, keyBits]

private theorem prepare_left (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n) (i : Fin (2^b)) :
    (fun j => (prepare m g n rows b (.inl (i,j))).eval (inputBits q r)) =
      keyBits g n (pad (terminal ∘ r) none i) := by
  by_cases h : i.val < rows
  · simpa only [prepare, h, ↓reduceDIte, pad, Function.comp_apply] using rowExpr_eval q r ⟨i.val,h⟩
  · simp [prepare, h, pad, dummyExpr, StatementCircuit.Expr.eval]

private theorem prepare_right (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n) (i : Fin (2^b)) :
    (fun j => (prepare m g n rows b (.inr (i,j))).eval (inputBits q r)) =
      keyBits g n (pad (fun t => some (t, q t)) none i) := by
  by_cases h : i.val < m
  · simpa only [prepare, h, ↓reduceDIte, pad] using queryExpr_eval q r ⟨i.val,h⟩
  · simp [prepare, h, pad, dummyExpr, StatementCircuit.Expr.eval]

/-- On canonical preorder records the concrete Boolean circuit accepts exactly the
multiset of leaves requested by the external query, with all multiplicities. -/
theorem frame_eval (d : Fin n) (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hd : rows = 2*d.val+1) (hm : m = d.val+1) (hcap : rows ≤ 2^b) :
    (frame m g n rows b).eval (inputBits q r) () = true ↔
      Matches d (fun i => (i, q i)) (List.ofFn r) := by
  have hinput : (Frame.initial id).eval (inputBits q r) = inputBits q r := by
    funext t
    simp
  simp only [frame, Frame.subst_eval, compareFrame_eval, Frame.step_eval, hinput]
  simp_rw [prepare_left, prepare_right]
  exact padded_keys_iff d (fun i => (i, q i)) r hd hm hcap

/-- Arbitrary guessed bit strings that pass the format checks agree with the
canonical input. In particular, unused bits create no extra accepting encodings. -/
theorem frame_eval_of_unpacked (d : Fin n) (x : Inputs m g n rows → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hr : ∀ i, unpack m g n (fieldsOfBits (fun j => x (.inr (i,j)))) = some (r i))
    (hd : rows = 2*d.val+1) (hm : m = d.val+1) (hcap : rows ≤ 2^b) :
    (frame m g n rows b).eval x () = true ↔
      Matches d (fun i => (i, x (.inl i))) (List.ofFn r) := by
  have hx : x = inputBits (fun i => x (.inl i)) r := by
    funext i
    rcases i with t | ⟨i,j⟩
    · rfl
    · exact congrFun (unpack_bits_iff.mp (hr i)) j
  conv_lhs => rw [hx]
  exact frame_eval d _ r hd hm hcap

private theorem prepare_size (t : SortInputs b (recordWidth m g n + 2)) :
    (prepare m g n rows b t).size ≤ 1 := by
  rcases t with ⟨i,j⟩ | ⟨i,j⟩ <;> simp only [prepare] <;> split
  all_goals
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j <;>
      simp [rowExpr, queryExpr, dummyExpr, StatementCircuit.Expr.size]

/-- Near-linear gate count at a power-of-two row bound. The additive cost is
the wiring of the two key blocks and the scan after sorting. -/
theorem frame_size (m g n rows b : ℕ) :
    let w := recordWidth m g n + 2
    (frame m g n rows b).size ≤ 2 * (b^2 * (2^b * (24*w+1))) + 12 * (2^b * w) + 2 := by
  let w := recordWidth m g n + 2
  have h := Frame.step_size_le (Frame.initial (id : Inputs m g n rows → Inputs m g n rows))
    (prepare m g n rows b) 1 (fun t => prepare_size t)
  simp only [Frame.initial_size, zero_add, mul_one, SortInputs, Pins, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin] at h
  have hs := compareFrame_size b w
  dsimp only
  rw [frame, Frame.subst_size]
  dsimp only [w] at hs
  omega

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierLeavesBatch
section
/-! # Near-linear leaf checks on a batch of coefficient queries -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseRecords

variable {m g n r : ℕ}

/-- The one-tree gate bound when the sorting lanes and record words fit the logarithmic
width of the query batch. -/
theorem frame_size_per_query (d : Fin n) (hm : m = d.val + 1) (hr : 0 < r)
    (hwidth : max m (max g n) + 1 ≤ 2*m*r) :
    (frame m g n (2*d.val+1) (Nat.clog 2 (2*d.val+1))).size ≤
      600*m*(Nat.clog 2 (2*m*r)+3)^3 := by
  let rows := 2*d.val+1
  let b := Nat.clog 2 rows
  let L := Nat.clog 2 (2*m*r)
  have hrows : rows ≤ 2*m := by dsimp [rows]; omega
  have hcap : 2^b ≤ 4*m :=
    (TeamSorting.padding_lt_twice (show 0 < rows by dsimp [rows]; omega)).le.trans
      ((Nat.mul_le_mul_left 2 hrows).trans_eq (by ring))
  have hb : b ≤ L := Nat.clog_mono_right 2 (hrows.trans (Nat.le_mul_of_pos_right _ hr))
  have hw : recordWidth m g n ≤ L := Nat.clog_mono_right 2 hwidth
  apply (frame_size m g n rows b).trans
  change 2 * (b^2 * (2^b * (24*(recordWidth m g n + 2)+1))) +
    12*(2^b*(recordWidth m g n + 2))+2 ≤ 600*m*(L+3)^3
  calc
    _ ≤ 2 * (L^2 * (4*m * (24*(L+2)+1))) + 12*(4*m*(L+2))+2 := by gcongr
    _ ≤ 600*m*(L+3)^3 := by ring_nf; omega

/-- A single shared-gate frame checks all r leaf multisets. For logarithmic-width
table fields, it uses at most 1 + 600 m r (⌈log₂(2mr)⌉+3)³ gates. Each query
sees only its own preorder block. -/
theorem exists_batch (d : Fin n) (hm : m = d.val+1) (hr : 0 < r)
    (hwidth : max m (max g n) + 1 ≤ 2*m*r) :
    ∃ f : Frame (Fin r × Inputs m g n (2*d.val+1)) (Fin r),
      f.size ≤ 1 + 600*(m*r)*(Nat.clog 2 (2*m*r)+3)^3 ∧
      ∀ x t (a : Fin (2*d.val+1) → GrammarLabel (Fin m × Bool) (Fin g) n),
        (∀ i, unpack m g n (fieldsOfBits (fun j => x (t,.inr (i,j)))) = some (a i)) →
        (f.eval x t = true ↔ Matches d (fun i => (i,x (t,.inl i))) (List.ofFn a)) := by
  let rows := 2*d.val+1
  let F := frame m g n rows (Nat.clog 2 rows)
  let one (t : Fin r) := F.subst (Frame.initial (fun i => (t,i)))
  obtain ⟨p, hp, he⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin r => Unit) one
  refine ⟨p.select (fun t => ⟨t,()⟩), ?_, ?_⟩
  · rw [Frame.select_size]
    simp only [one, Frame.subst_size, Frame.initial_size, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hp
    refine hp.trans (Nat.add_le_add_left ?_ 1)
    exact (Nat.mul_le_mul_left r (frame_size_per_query d hm hr hwidth)).trans_eq (by ring)
  · intro x t a ha
    rw [Frame.select_eval, he]
    let wire : Inputs m g n rows → Fin r × Inputs m g n rows := fun i => (t,i)
    have e : (Frame.initial wire).eval x = fun i => x (t,i) := by
      funext i; simp [wire]
    change (F.subst (Frame.initial wire)).eval x () = true ↔ _
    rw [Frame.subst_eval, e]
    exact frame_eval_of_unpacked (b := Nat.clog 2 rows) d (fun i => x (t,i)) a ha rfl hm
      (Nat.le_pow_clog (by decide) rows)

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierLeavesQuery
section
/-!
# Ordered parse choices after the physical leaf test

Successful decoding determines one word per row. Replacing the mathematical
multiset predicate by the compiled gate test thus preserves the parse bijection.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP VPVNP.ParseGrammar BorderVNP.ParseRecords

variable {m g n b : ℕ}

/-- After the raw records are decoded, the circuit tests the leaf predicate on their
actual decoded list. -/
theorem frame_eval_of_readBlock (d : Fin n) (q : Fin m → Bool)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool)
    {rs : List (GrammarLabel (Fin m × Bool) (Fin g) n)}
    (hread : readBlock m g n (List.ofFn bs) = some rs)
    (hm : m = d.val+1) (hcap : 2*d.val+1 ≤ 2^b) :
    (frame m g n (2*d.val+1) b).eval (Sum.elim q (fun ij => bs ij.1 ij.2)) () = true ↔
      Matches d (fun i => (i,q i)) rs := by
  have hc := readBlock_eq_some_iff.mp hread
  have hl : 2*d.val+1 = rs.length := by simpa using congrArg List.length hc
  let a (i : Fin (2*d.val+1)) := rs[i.val]'(hl ▸ i.isLt)
  have ha : List.ofFn a = rs := by
    apply List.ext_getElem
    · simpa using hl
    · intro j hj hk; simp only [List.getElem_ofFn, a]
  rw [← ha, List.map_ofFn] at hc
  have hraw : ∀ i, unpack m g n (fieldsOfBits (bs i)) = some (a i) := fun i =>
    unpack_bits_iff.mpr (congrFun (List.ofFn_injective hc) i)
  simpa only [ha, Sum.elim_inl] using frame_eval_of_unpacked d (Sum.elim q (fun ij => bs ij.1 ij.2))
    a hraw rfl hm hcap

/-- Valid raw guesses using the physical leaf check are counted once for each ordered
parse contributing the queried monomial. No sorting permutation is a witness. -/
noncomputable def queryEquiv (d : Fin n) (h : Fin g) (q : Fin m → Bool)
    (hm : m = d.val+1) (hcap : 2*d.val+1 ≤ 2^b) :
    ParseChoice (Fin g) d q ≃
      {bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool //
        ∃ rs, readBlock m g n (List.ofFn bs) = some rs ∧ Valid d h rs ∧
          (frame m g n (2*d.val+1) b).eval (Sum.elim q (fun ij => bs ij.1 ij.2)) () = true} := by
  refine (queryBitsEquiv d h q).trans (Equiv.subtypeEquivRight fun bs => ?_)
  constructor
  · rintro ⟨rs, hd, hv, hm'⟩
    exact ⟨rs, hd, hv, (frame_eval_of_readBlock d q bs hd hm hcap).mpr hm'⟩
  · rintro ⟨rs, hd, hv, hf⟩
    exact ⟨rs, hd, hv, (frame_eval_of_readBlock d q bs hd hm hcap).mp hf⟩

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierTreesAssembly
section
/-!
# Composing the structure and leaf verifiers

The root, interval and child-read checks have only raw records as inputs.
The leaf check also reads the external query. The conjunction rejects malformed
records before using any implication about the leaf labels on decoded records.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseRecords
open BorderVNP.ParseBatchLeaves (Inputs)
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m g n r : ℕ}

/-- Free bits of the structure verifier for one block. -/
abbrev RowPins (m g n : ℕ) (d : Fin n) := Fin (2*d.val+1) × BitSlot (recordWidth m g n)

/-- A single query and its raw preorder guesses. -/
abbrev TreePins (m g n : ℕ) (d : Fin n) := Inputs m g n (2*d.val+1)

/-- Apply the record-only verifier and the leaf multiset circuit to the same raw
bits, and conjoin their Boolean results. -/
noncomputable def checkTree (d : Fin n) (shape : Frame (RowPins m g n d) Unit) :
    Frame (TreePins m g n d) Unit :=
  (Crossing.parallelFrame (shape.subst (Frame.initial Sum.inr))
    (ParseBatchLeaves.frame m g n (2*d.val+1) (Nat.clog 2 (2*d.val+1)))).step
      fun _ => .and (.input (.inl ())) (.input (.inr ()))

/-- A raw assignment is structure-valid when its fields decode to a valid preorder block. -/
def Structure (d : Fin n) (h : Fin g) (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    Prop := ∃ rs, readBlock m g n (List.ofFn bs) = some rs ∧ Valid d h rs

/-- The entire one-tree test on arbitrary raw guesses. -/
theorem checkTree_eval (d : Fin n) (h : Fin g) (hm : m = d.val+1)
    (shape : Frame (RowPins m g n d) Unit)
    (hs : ∀ bs, shape.eval (fun ij => bs ij.1 ij.2) () = true ↔ Structure d h bs)
    (x : Fin m → Bool) (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    (checkTree d shape).eval (Sum.elim x (fun ij => bs ij.1 ij.2)) () = true ↔ CheckedBits d h x bs := by
  let z : TreePins m g n d → Bool := Sum.elim x (fun ij => bs ij.1 ij.2)
  have hz : (Frame.initial (Sum.inr : RowPins m g n d → TreePins m g n d)).eval z =
      fun ij => bs ij.1 ij.2 := by funext ij; simp [z]
  change (checkTree d shape).eval z () = true ↔ _
  simp only [checkTree, Frame.step_eval, StatementCircuit.Expr.eval, Bool.and_eq_true,
    Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr, Frame.subst_eval, hz, hs]
  constructor
  · rintro ⟨⟨rs, hd, hv⟩, hleaf⟩
    exact ⟨rs, hd, hv, (ParseBatchLeaves.frame_eval_of_readBlock d x bs hd hm
      (Nat.le_pow_clog (by decide) _)).mp hleaf⟩
  · rintro ⟨rs, hd, hv, hl⟩
    exact ⟨⟨rs, hd, hv⟩, (ParseBatchLeaves.frame_eval_of_readBlock d x bs hd hm
      (Nat.le_pow_clog (by decide) _)).mpr hl⟩

/-- The shared gates of the structure and leaf circuits are each charged once. -/
theorem checkTree_size (d : Fin n) (shape : Frame (RowPins m g n d) Unit) :
    (checkTree d shape).size ≤ shape.size +
      (ParseBatchLeaves.frame m g n (2*d.val+1) (Nat.clog 2 (2*d.val+1))).size + 3 := by
  unfold checkTree
  apply (Frame.step_size_le _ _ 3 (by intro i; exact le_rfl)).trans
  simp

/-- External query ports and private raw record ports of the whole batch. -/
abbrev BatchPins (m g n r : ℕ) (d : Fin n) :=
  (Fin r × Fin m) ⊕ (Fin r × RowPins m g n d)

/-- Boolean assignment to all external and private ports. -/
def batchInput (d : Fin n) (x : Fin r → Fin m → Bool) (bs : ParseBatch.Guess m g n r d) :
    BatchPins m g n r d → Bool :=
  Sum.elim (fun ij => x ij.1 ij.2) (fun ij => bs ij.1 ij.2.1 ij.2.2)

private def treeWire (d : Fin n) (i : Fin r) : TreePins m g n d → BatchPins m g n r d :=
  Sum.elim (fun j => .inl (i,j)) (fun j => .inr (i,j))

/-- Assemble one copy of the verifier per tree and conjoin all result bits. No new
private guesses are introduced. -/
theorem exists_batch_of_tree (d : Fin n) (h : Fin g)
    (tree : Frame (TreePins m g n d) Unit)
    (he : ∀ x bs, tree.eval (Sum.elim x (fun ij => bs ij.1 ij.2)) () = true ↔ CheckedBits d h x bs) :
    ∃ f : Frame (BatchPins m g n r d) Unit,
      f.size ≤ 2 + r*(tree.size+2) ∧
      ∀ x bs, f.eval (batchInput d x bs) () = true ↔ ParseBatch.Accepted d h x bs := by
  let one (i : Fin r) := tree.subst (Frame.initial (treeWire d i))
  obtain ⟨p, hp, hv⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin r => Unit) one
  let all (_ : Unit) := ParseBatchVerifier.every fun i : Fin r =>
    (.input ⟨i,()⟩ : Expr (Σ _ : Fin r, Unit))
  refine ⟨p.step all, ?_, ?_⟩
  · have ha : ∀ i, (all i).size ≤ 2*r+1 := fun _ =>
      ParseBatchVerifier.every_size _ 1 (fun _ => le_rfl)
    have ht := Frame.step_size_le p all (2*r+1) ha
    simp only [one, Frame.subst_size, Frame.initial_size, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hp
    simp only [Fintype.card_unit, one_mul] at ht
    rw [Nat.mul_add, Nat.mul_comm r 2]
    omega
  · intro x bs
    simp only [Frame.step_eval, all, ParseBatchVerifier.every_eval]
    change (∀ i, p.eval (batchInput d x bs) ⟨i,()⟩ = true) ↔ _
    simp_rw [hv]
    have hraw (i : Fin r) : (Frame.initial (treeWire (m := m) (g := g) d i)).eval (batchInput d x bs) =
        Sum.elim (x i) (fun ij => bs i ij.1 ij.2) := by
      funext j; cases j <;> simp [treeWire, batchInput]
    simp only [one, Frame.subst_eval, hraw, he, ParseBatch.Accepted]

end ParseBatchTrees

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierTreesStructure
section
/-! # Structure validity on raw bit arrays, field arrays and decoded record lists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open VPVNP BorderVNP.ParseRecords

variable {m g n rows : ℕ}

/-- The typed array produced by successful per-row decoding agrees with the decoded
record list in the same physical order. -/
theorem readBlock_of_rows (bs : Fin rows → BitSlot (recordWidth m g n) → Bool)
    (a : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n)
    (ha : ∀ i, unpack m g n (fieldsOfBits (bs i)) = some (a i)) :
    readBlock m g n (List.ofFn bs) = some (List.ofFn a) := by
  rw [readBlock_eq_some_iff, List.map_ofFn]
  exact congrArg List.ofFn (funext (fun i => unpack_bits_iff.mp (ha i)))

/-- Reading the raw bit block gives exactly the decoded typed array and its
per-slot canonical format checks. -/
theorem readBlock_iff_rows (bs : Fin rows → BitSlot (recordWidth m g n) → Bool)
    (rs : List (GrammarLabel (Fin m × Bool) (Fin g) n)) :
    readBlock m g n (List.ofFn bs) = some rs ↔
      ∃ a : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n,
        rs = List.ofFn a ∧ ∀ i, unpack m g n (fieldsOfBits (bs i)) = some (a i) := by
  constructor
  · intro h
    have hc := readBlock_eq_some_iff.mp h
    have hl : rows = rs.length := by simpa using congrArg List.length hc
    let a (i : Fin rows) := rs[i.val]'(hl ▸ i.isLt)
    have he : rs = List.ofFn a := by
      symm
      apply List.ext_getElem
      · simpa using hl
      · intro j hj hk; simp only [List.getElem_ofFn, a]
    rw [he, List.map_ofFn] at hc
    exact ⟨a, he, fun i => unpack_bits_iff.mpr (congrFun (List.ofFn_injective hc) i)⟩
  · rintro ⟨a, rfl, ha⟩
    exact readBlock_of_rows bs a ha

/-- The same structure predicate using an array of labels and explicit local
decoding instead of the list decoder. -/
theorem structure_iff_rows (d : Fin n) (h : Fin g)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    Structure d h bs ↔
      ∃ a : Fin (2*d.val+1) → GrammarLabel (Fin m × Bool) (Fin g) n,
        (∀ i, unpack m g n (fieldsOfBits (bs i)) = some (a i)) ∧ Valid d h (List.ofFn a) := by
  constructor
  · rintro ⟨rs, hd, hv⟩
    obtain ⟨a, rfl, ha⟩ := (readBlock_iff_rows bs rs).mp hd
    exact ⟨a, ha, hv⟩
  · rintro ⟨a, ha, hv⟩
    exact ⟨List.ofFn a, readBlock_of_rows bs a ha, hv⟩

private theorem read_fields (bits : List (BitSlot (recordWidth m g n) → Bool)) :
    unpackRows m g n (bits.map fieldsOfBits) = readBlock m g n bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, unpackRows, readBlock, List.mapM_cons] at ih ⊢
    rw [ih]
    cases unpack m g n (fieldsOfBits b) <;>
      cases bs.mapM (fun b => unpack m g n (fieldsOfBits b)) <;> rfl

/-- The executable packed structure checker has the precise raw-bit acceptance
predicate needed for composing with the leaf circuit. -/
theorem structure_iff_checkPacked (d : Fin n) (h : Fin g)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    Structure d h bs ↔ checkPacked m d h (List.ofFn (fieldsOfBits ∘ bs)) = true := by
  rw [checkPacked, ← List.map_ofFn, read_fields, Option.any_eq_true]
  simp only [check_iff_valid, Structure]

end ParseBatchTrees

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierTreesCost
section
/-! # Absolute gate bounds for the assembled batch verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open VPVNP VPVNP.VerifierNetwork

variable {m g n r : ℕ}

/-- A structure test of cost A m L^E, where L is the batch word width,
gives a complete circuit of cost (A+607) m r L^max(E,3).
The constant covers the two leaf sorts and the final conjunction. -/
theorem exists_acceptFrame_of_shape (d : Fin n) (h : Fin g) (hm : m = d.val+1)
    (hr : 0 < r) (hw : max m (max g n) + 1 ≤ 2*m*r)
    (shape : Frame (RowPins m g n d) Unit)
    (hs : ∀ bs, shape.eval (fun ij => bs ij.1 ij.2) () = true ↔ Structure d h bs)
    (A E : ℕ) (hc : shape.size ≤ A*m*(Nat.clog 2 (2*m*r)+3)^E) :
    ∃ f : Frame (BatchPins m g n r d) Unit,
      f.size ≤ (A+607)*(m*r)*(Nat.clog 2 (2*m*r)+3)^(max E 3) ∧
      ∀ x bs, f.eval (batchInput d x bs) () = true ↔ ParseBatch.Accepted d h x bs := by
  let L := Nat.clog 2 (2*m*r)+3
  let M := max E 3
  let P := m * L^M
  have hp : 1 ≤ P := Nat.mul_pos (by omega : 0 < m) (Nat.pow_pos (by dsimp [L]; omega : 0 < L))
  have hl : 0 < L := by dsimp [L]; omega
  have hshape : shape.size ≤ A*P := hc.trans <| by
    dsimp only [P, M]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (le_max_left ..))
  have hleaf : (ParseBatchLeaves.frame m g n (2*d.val+1) (Nat.clog 2 (2*d.val+1))).size ≤
      600*P := (ParseBatchLeaves.frame_size_per_query d hm hr hw).trans <| by
    dsimp only [P, M]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (le_max_right ..))
  have ht : (checkTree d shape).size+2 ≤ (A+605)*P := by
    have h₁ := checkTree_size d shape
    rw [Nat.add_mul]
    omega
  obtain ⟨f, hf, he⟩ := exists_batch_of_tree (r := r) d h (checkTree d shape) (checkTree_eval d h hm shape hs)
  refine ⟨f, hf.trans ?_, he⟩
  calc
    2 + r*((checkTree d shape).size+2) ≤ 2 + r*((A+605)*P) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left r ht) 2
    _ ≤ (A+607)*(r*P) := by
      have hpos : 1 ≤ r*P := Nat.mul_pos hr hp
      calc
        _ ≤ 2*(r*P) + (A+605)*(r*P) :=
          Nat.add_le_add (by omega) (le_of_eq (by ring))
        _ = _ := by ring
    _ = _ := by dsimp [P,M,L]; ring

end ParseBatchTrees

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierTreesPadding
section
/-!
# Word and lane bounds for the two child reads per production

Each tree uses one table row and two request lanes per record. Rounding this
array to a power of two leaves its capacity linear in the degree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open BorderVNP.ParseRecords

/-- Arithmetic work per raw row, the batch sort of requests, and final flag tests. -/
def childWork (J a b : ℕ) : ℕ :=
  J*(a+1)^3 + 2^b*(b+1)^2*(a+1) + (J+1)

/-- The power-of-two padding and widened address words give a linear-in-degree,
cubic-logarithmic bound for the structure verifier. -/
theorem childWork_le {m g n r : ℕ} (d : Fin n) (hm : m = d.val+1)
    (hr : 0 < r) (hw : max m (max g n)+1 ≤ 2*m*r) :
    let J := 2*d.val+1
    childWork J (recordWidth m g n+3) (Nat.clog 2 (3*J)) ≤
      100*m*(Nat.clog 2 (2*m*r)+3)^3 := by
  let J := 2*d.val+1
  let L := Nat.clog 2 (2*m*r)
  let b := Nat.clog 2 (3*J)
  let a := recordWidth m g n+3
  have hJ : J ≤ 2*m := by dsimp [J]; omega
  have hJpos : 0 < J := Nat.succ_pos _
  have hcap : 2^b ≤ 12*m :=
    (TeamSorting.padding_lt_twice (Nat.mul_pos (by decide : 0 < 3) hJpos)).le.trans (by omega)
  have hmr : 2*m ≤ 2*m*r := Nat.le_mul_of_pos_right _ hr
  have hblog : b ≤ L+2 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    have hL : 2*m*r ≤ 2^L := Nat.le_pow_clog (by decide) _
    omega
  have halog : a+1 ≤ 2*(L+3) := by
    have hh : recordWidth m g n ≤ L := Nat.clog_mono_right 2 hw
    dsimp only [a]; omega
  change J*(a+1)^3 + 2^b*(b+1)^2*(a+1) + (J+1) ≤ 100*m*(L+3)^3
  calc
    _ ≤ (2*m)*(2*(L+3))^3 + (12*m)*(L+3)^2*(2*(L+3)) + (2*m+1) := by
      have hb₁ : b+1 ≤ L+3 := by omega
      exact Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul hJ (Nat.pow_le_pow_left halog 3))
        (Nat.mul_le_mul (Nat.mul_le_mul hcap (Nat.pow_le_pow_left hb₁ 2)) halog))
        (Nat.add_le_add_right hJ 1)
    _ ≤ 100*m*(L+3)^3 := by ring_nf; omega

/-- The two row frames, input preparation, sorting phases and adjacency scan fit
a common constant times the three terms of the child-verifier work bound. -/
theorem child_layout_le (J a b : ℕ) :
    let p := a+a
    2*(J*(2+6*a)*(300*(a+1)^2)) + (2*J+1) + 2^b*((p+1)+a)*8 +
      b^2*(2^b*(24*((p+1)+a)+1)) + 2^b*(10*(a+p)+11) + 5 ≤ 10000 * childWork J a b := by
  dsimp [childWork]
  ring_nf
  omega

end ParseBatchTrees

end BorderVNP
end Computability
end OAI
end
