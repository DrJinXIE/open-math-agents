-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BinPacking.CookLevin.ConfigIndex
import OAI.Computability.VPVNP.UniversalMachine
import OAI.Fused.B0007x4
import Mathlib.Tactic.Ring
import OAI.Fused.B0007x2
import OAI.Computability.VPVNP.VerifierMachineDecodeCanonical

-- SOURCE OAI.Computability.VPVNP.VerifierMachineDecodeMatch
section
/-!
# Literal substring tests for the universal machine

The table interpreter tests an encoded field or row at a specified position
in its input. Every bit is checked by an input literal. An empty word can match
at the end of the input, and any test that extends past the input fails.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

private def literal {n : ℕ} (i : Fin n) (b : Bool) : Expr (Fin n) :=
  if b then .input i else .not (.input i)

private theorem eval_literal {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    (literal i b).eval x = true ↔ x i = b := by
  cases b <;> simp [literal, Expr.eval]

/-- Conjunction of the literals of `word`, starting at zero-based position `j`. -/
def matchAt (n j : ℕ) : Word → Expr (Fin n)
  | [] => .const (decide (j ≤ n))
  | b :: word =>
    if hj : j < n then .and (literal ⟨j, hj⟩ b) (matchAt n (j + 1) word)
    else .const false

theorem eval_matchAt_drop {n : ℕ} (x : Fin n → Bool) (j : ℕ) (word : Word) :
    (matchAt n j word).eval x = true ↔ j ≤ n ∧ ∃ t, (List.ofFn x).drop j = word ++ t := by
  induction word generalizing j with
  | nil => simp [matchAt, Expr.eval]
  | cons b word ih =>
    by_cases hj : j < n
    · have hj' : j < (List.ofFn x).length := by simpa using hj
      rw [List.drop_eq_getElem_cons hj']
      simp [matchAt, Expr.eval, hj, eval_literal, ih, hj.le, Nat.succ_le_of_lt hj]
    · have hd : (List.ofFn x).drop j = [] :=
        List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hj)
      simp [matchAt, hj, Expr.eval, hd]

/-- The input contains `word` after a prefix of length `j`. -/
def MatchAt (input : Word) (j : ℕ) (word : Word) : Prop :=
  ∃ s t, input = s ++ word ++ t ∧ s.length = j

theorem matchAt_iff_drop (input : Word) (j : ℕ) (word : Word) :
    MatchAt input j word ↔ j ≤ input.length ∧ ∃ t, input.drop j = word ++ t := by
  constructor
  · rintro ⟨s, t, rfl, rfl⟩
    exact ⟨by simp, t, by simp [List.append_assoc]⟩
  · rintro ⟨hj, t, ht⟩
    exact ⟨input.take j, t, by rw [List.append_assoc, ← ht, List.take_append_drop],
      by simp [hj]⟩

theorem MatchAt.end_le {input word : Word} {j : ℕ} (h : MatchAt input j word) :
    j + word.length ≤ input.length := by
  obtain ⟨s, t, rfl, rfl⟩ := h
  simp

/-- Matching two adjacent words is equivalent to matching their concatenation. -/
theorem matchAt_append_iff (input : Word) (j : ℕ) (a b : Word) :
    MatchAt input j (a ++ b) ↔ MatchAt input j a ∧ MatchAt input (j + a.length) b := by
  constructor
  · rintro ⟨s, t, rfl, rfl⟩
    exact ⟨⟨s, b ++ t, by simp [List.append_assoc], rfl⟩,
      ⟨s ++ a, t, by simp [List.append_assoc], by simp⟩⟩
  · rintro ⟨⟨s, rest, rfl, rfl⟩, hb⟩
    obtain ⟨_, t, ht⟩ := (matchAt_iff_drop _ _ _).mp hb
    have hrest : rest = b ++ t := by
      rw [← List.length_append, List.drop_left] at ht
      exact ht
    exact ⟨s, t, by simp [hrest, List.append_assoc], rfl⟩

/-- Acceptance is exactly occurrence of the specified word after a prefix of length `j`. -/
theorem eval_matchAt {n : ℕ} (x : Fin n → Bool) (j : ℕ) (word : Word) :
    (matchAt n j word).eval x = true ↔ MatchAt (List.ofFn x) j word := by
  rw [eval_matchAt_drop, matchAt_iff_drop, List.length_ofFn]

/-- Each bit contributes at most an input node, a negation, and a conjunction. -/
theorem size_matchAt (n j : ℕ) (word : Word) :
    (matchAt n j word).size ≤ 3 * word.length + 1 := by
  induction word generalizing j with
  | nil => simp [matchAt, Expr.size]
  | cons b word ih =>
    specialize ih (j + 1)
    by_cases hj : j < n
    · cases b <;> simp [matchAt, hj, literal, Expr.size] <;> omega
    · simp [matchAt, hj, Expr.size]

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineDecodeRows
section
/-!
# One row of the table interpreter

For each possible row ending at a specified input position, the expression
tests its literal encoding and the preceding position's reachability wire.
The row predicate can restrict the transition record for a particular lookup.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

/-- Concatenated unary fields of one machine row, including the branch count. -/
def rowBits {extra : ℕ} (b : Branches extra) : Word := (branchFields b).flatMap unary

theorem tableBits_rows (p : Program) (h : p.extra ≠ 0) :
    tableBits p = unary (p.extra - 1) ++ p.rows.flatMap rowBits := by
  simp only [tableBits, ite_eq_right h, List.flatMap_cons, List.flatMap_assoc]
  rfl

private def rowStart {n : ℕ} (j : Fin (n + 1)) (len : ℕ) : Fin (n + 1) :=
  ⟨j.val - len, lt_of_le_of_lt (Nat.sub_le ..) j.isLt⟩

private def rowOption {n extra : ℕ} (j : Fin (n + 1)) (keep : Branches extra → Bool)
    (b : Branches extra) : Expr (Fin n ⊕ Fin (n + 1)) :=
  if keep b = true ∧ (rowBits b).length ≤ j.val then
    let i := rowStart j (rowBits b).length
    .and (.input (.inr i)) ((matchAt n i.val (rowBits b)).rename Sum.inl)
  else .const false

private theorem rowOption_eval {n extra : ℕ} (j : Fin (n + 1)) (keep : Branches extra → Bool)
    (b : Branches extra) (x : Fin n → Bool) (prev : Fin (n + 1) → Bool) :
    (rowOption j keep b).eval (Sum.elim x prev) = true ↔
      ∃ i : Fin (n + 1), keep b = true ∧ prev i = true ∧
        i.val + (rowBits b).length = j.val ∧ MatchAt (List.ofFn x) i.val (rowBits b) := by
  by_cases h : keep b = true ∧ (rowBits b).length ≤ j.val
  · simp only [rowOption, ite_eq_left h, Expr.eval, Sum.elim_inr, Expr.eval_rename, Sum.elim_inl,
      Bool.and_eq_true, eval_matchAt]
    constructor
    · rintro ⟨hp, hm⟩
      exact ⟨rowStart j _, h.1, hp, Nat.sub_add_cancel h.2, hm⟩
    · rintro ⟨i, _, hp, hi, hm⟩
      have e : i = rowStart j (rowBits b).length := Fin.ext (by change i.val = j.val - _; omega)
      subst i
      exact ⟨hp, hm⟩
  · simp only [rowOption, ite_eq_right h, Expr.eval, Bool.false_eq_true, false_iff]
    rintro ⟨i, hk, _, hi, _⟩
    exact h ⟨hk, by omega⟩

/-- Reachability of a row endpoint, using the previous layer's start-position wires. -/
noncomputable def rowStep (n extra : ℕ) (j : Fin (n + 1)) (keep : Branches extra → Bool) :
    Expr (Fin n ⊕ Fin (n + 1)) :=
  Expr.disjoin (Finset.univ.toList.map (rowOption j keep))

theorem rowStep_eval (n extra : ℕ) (j : Fin (n + 1)) (keep : Branches extra → Bool)
    (x : Fin n → Bool) (prev : Fin (n + 1) → Bool) :
    (rowStep n extra j keep).eval (Sum.elim x prev) = true ↔
      ∃ (b : Branches extra) (i : Fin (n + 1)), keep b = true ∧ prev i = true ∧
        i.val + (rowBits b).length = j.val ∧ MatchAt (List.ofFn x) i.val (rowBits b) := by
  simp [rowStep, Expr.eval_disjoin_true, rowOption_eval]

private theorem size_rowOption {n extra : ℕ} (j : Fin (n + 1)) (keep : Branches extra → Bool)
    (b : Branches extra) : (rowOption j keep b).size ≤ 3 * n + 3 := by
  unfold rowOption
  split
  · rename_i h
    simp only [Expr.size, Expr.size_rename]
    have := size_matchAt n (rowStart j (rowBits b).length).val (rowBits b)
    have := j.isLt
    omega
  · simp [Expr.size]

/-- The number of possible rows is quadratic in the number of states. Each literal
test costs at most linearly many gates in the input length. -/
theorem rowStep_size_le (n extra : ℕ) (j : Fin (n + 1)) (keep : Branches extra → Bool)
    (h : extra ≤ n) : (rowStep n extra j keep).size ≤ 200000 * (n + 1) ^ 3 := by
  unfold rowStep
  have hb : ∀ e ∈ Finset.univ.toList.map (rowOption j keep), e.size ≤ 3 * n + 3 := by
    intro e he
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp he
    exact size_rowOption j keep b
  have hs := Expr.size_disjoin_le _ _ hb
  simp only [List.length_map, Finset.length_toList, Finset.card_univ, card_branches] at hs
  calc
    _ ≤ _ := hs
    _ ≤ (1 + ((n + 2) * 81) + ((n + 2) * 81)^2) * (3 * n + 3 + 1) + 1 := by gcongr
    _ ≤ _ := by ring_nf; omega

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineDecodeLanguage
section
/-!
# A dynamic program for reading the table

Fix the declared table length and the number of running states. After reading each row,
the parser marks the offsets at which the first rows could have ended. A requested slot
constrains just the indexed row. After the prescribed number of rows the marks stay fixed.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine

/-- Bits preceding the rows of a nonempty table, or the length field for an empty one. -/
def header (len extra : ℕ) : Word :=
  unary len ++ if extra = 0 then [] else unary (extra - 1)

theorem header_length (len extra : ℕ) : (header len extra).length = len + 1 + extra := by
  cases extra <;> simp [header, unary, Nat.add_assoc]
  omega

private theorem rowsKeep_snoc {n extra : ℕ} (q : DecoderWire n)
    (rows : List (Branches extra)) (b : Branches extra) :
    RowsKeep q (rows ++ [b]) ↔ RowsKeep q rows ∧ keepRow q rows.length b = true := by
  constructor
  · intro h
    refine ⟨?_, h rows.length b (by simp)⟩
    intro i b' hi
    exact h i b' (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1, hi])
  · rintro ⟨h, hlast⟩ i b' hi
    by_cases hlt : i < rows.length
    · exact h i b' (by rwa [List.getElem?_append_left hlt] at hi)
    · have hib := (List.getElem?_eq_some_iff.mp hi).1
      simp only [List.length_append, List.length_singleton] at hib
      have heq : i = rows.length := by omega
      subst i
      simp only [List.getElem?_concat_length, Option.some.injEq] at hi
      exact hi ▸ hlast

/-- Position reached by the first `min t (9*extra)` rows, when their bits agree with the input. -/
def Reach {n : ℕ} (input : Word) (q : DecoderWire n) (len extra t pos : ℕ) : Prop :=
  ∃ rows : List (Branches extra), rows.length = min t (9 * extra) ∧ RowsKeep q rows ∧
    pos = (header len extra ++ rows.flatMap rowBits).length ∧
    MatchAt input 0 (header len extra ++ rows.flatMap rowBits)

theorem Reach_zero {n : ℕ} {input : Word} (q : DecoderWire n) (len extra pos : ℕ) :
    Reach input q len extra 0 pos ↔
      pos = (header len extra).length ∧ MatchAt input 0 (header len extra) := by
  simp [Reach, RowsKeep]

theorem Reach_succ_of_le {n : ℕ} {input : Word} (q : DecoderWire n) (len extra t pos : ℕ)
    (h : 9 * extra ≤ t) :
    Reach input q len extra (t+1) pos ↔ Reach input q len extra t pos := by
  simp only [Reach, min_eq_right h, min_eq_right (Nat.le_succ_of_le h)]

theorem Reach_succ_of_lt {n : ℕ} {input : Word} (q : DecoderWire n) (len extra t pos : ℕ)
    (h : t < 9 * extra) :
    Reach input q len extra (t+1) pos ↔
      ∃ (b : Branches extra) (i : Fin (input.length+1)),
        keepRow q t b = true ∧ Reach input q len extra t i.val ∧
          i.val + (rowBits b).length = pos ∧ MatchAt input i.val (rowBits b) := by
  simp only [Reach, min_eq_left (Nat.succ_le_of_lt h), min_eq_left h.le]
  constructor
  · rintro ⟨allRows, hlen, hkeep, hpos, hword⟩
    obtain rfl | ⟨rows, b, rfl⟩ := List.eq_nil_or_concat' allRows
    · simp at hlen
    simp only [List.length_append, List.length_singleton] at hlen
    have hlen : rows.length = t := by omega
    obtain ⟨hrows, hb⟩ := (rowsKeep_snoc q rows b).mp hkeep
    let prefixWord := header len extra ++ rows.flatMap rowBits
    have he : header len extra ++ (rows ++ [b]).flatMap rowBits = prefixWord ++ rowBits b := by
      simp [prefixWord, List.flatMap_append, List.append_assoc]
    rw [he] at hpos hword
    obtain ⟨hp, hm⟩ := (matchAt_append_iff input 0 prefixWord (rowBits b)).mp hword
    have hbound := hp.end_le
    exact ⟨b, ⟨prefixWord.length, by omega⟩, hlen ▸ hb, ⟨rows, hlen, hrows, rfl, hp⟩,
      by simpa using hpos.symm, by simpa using hm⟩
  · rintro ⟨b, i, hb, ⟨rows, hlen, hrows, hi, hp⟩, hpos, hm⟩
    let prefixWord := header len extra ++ rows.flatMap rowBits
    have he : header len extra ++ (rows ++ [b]).flatMap rowBits = prefixWord ++ rowBits b := by
      simp [prefixWord, List.flatMap_append, List.append_assoc]
    refine ⟨rows ++ [b], by simp [hlen], (rowsKeep_snoc q rows b).mpr ⟨hrows, hlen ▸ hb⟩, ?_, ?_⟩
    · rw [he, List.length_append, ← hpos, hi]
    · apply (he ▸ (matchAt_append_iff input 0 prefixWord (rowBits b))).mpr
      exact ⟨hp, by simpa [hi, prefixWord] using hm⟩

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineDecodeFinish
section
/-!
# Correctness of the completed row scan

The final endpoint has to agree with both the number of bits actually scanned and the outer
unary length. Together these checks identify exactly the canonical prefix of a valid machine.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine

private theorem header_rows (len : ℕ) (p : Program) :
    header len p.extra ++ p.rows.flatMap rowBits = unary len ++ tableBits p := by
  by_cases h : p.extra = 0
  · have hrows : p.rows = [] := List.length_eq_zero_iff.mp (by simp [p.rows_length, h])
    simp [header, h, hrows, tableBits]
  · simp [header, h, tableBits_rows p h, List.append_assoc]

private theorem length_programPrefix (p : Program) :
    (programPrefix p).length = 2 * (tableBits p).length + 1 := by
  simp [programPrefix, unary]
  omega

/-- Finishing at the end of the announced table length is equivalent to successful decoding
of a program satisfying the requested wire. -/
theorem finished_iff {n : ℕ} (x : Fin n → Bool) (q : DecoderWire n) :
    (∃ len extra : Fin (n + 1), queryAllowed q extra ∧ ∃ pos : Fin (n + 1),
      pos.val = 2 * len.val + 1 ∧ Reach (List.ofFn x) q len extra (9 * n) pos) ↔
      ∃ p, decode (List.ofFn x) = some p ∧ wireHolds p q := by
  constructor
  · rintro ⟨len, extra, hq, pos, hend, rows, hcount, hkeep, hpos, hmatch⟩
    have he : extra.val ≤ n := Nat.lt_succ_iff.mp extra.isLt
    have hr : rows.length = extra.val * 9 := by
      rw [hcount, min_eq_right (Nat.mul_le_mul_left 9 he), Nat.mul_comm]
    let p : Program := ⟨extra.val, rows, hr⟩
    have hword : header len extra ++ rows.flatMap rowBits = unary len ++ tableBits p :=
      header_rows len p
    rw [hword, List.length_append] at hpos
    have hul : (unary len).length = len.val + 1 := by simp [unary]
    have hlen : len.val = (tableBits p).length := by omega
    rw [hword, hlen] at hmatch
    obtain ⟨_, payload, hp⟩ := (matchAt_iff_drop _ _ _).mp hmatch
    exact ⟨p, decode_eq_some_iff.mpr ⟨payload, by simpa [programPrefix] using hp⟩,
      (query_iff q p).mpr ⟨hq, hkeep⟩⟩
  · rintro ⟨p, hd, hq⟩
    obtain ⟨payload, hinput⟩ := decode_eq_some_iff.mp hd
    have hprefix : (programPrefix p).length ≤ n := by
      have h := congrArg List.length hinput
      simp only [List.length_ofFn, List.length_append] at h
      omega
    have hbits : (tableBits p).length ≤ n := by rw [length_programPrefix] at hprefix; omega
    have he : p.extra ≤ n := by simpa using decoded_extra_le_length hd
    obtain ⟨hallowed, hkeep⟩ := (query_iff q p).mp hq
    refine ⟨⟨_, Nat.lt_succ_of_le hbits⟩, ⟨_, Nat.lt_succ_of_le he⟩, hallowed,
      ⟨_, Nat.lt_succ_of_le hprefix⟩, length_programPrefix p, p.rows, ?_, hkeep, ?_, ?_⟩
    · rw [p.rows_length, min_eq_right (Nat.mul_le_mul_left 9 he), Nat.mul_comm]
    · rw [header_rows]
      rfl
    · rw [header_rows]
      exact ⟨[], payload, hinput, rfl⟩

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end
