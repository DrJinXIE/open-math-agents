-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0038x2
import Mathlib.Tactic
import OAI.LinearAlgebra.SpectralBooks.SignedWitness

-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedMachine.SignedTableauExecution
section
/-! # Local execution rules for the clocked signed computation tableau

One bit is available at every clock tick. Forced ticks require a zero bit.
Padding a halted computation by zero bits gives exactly one assignment per
halting path, including when both successors of a branch coincide. Tape cells
are addressed relative to their current head, so a step reads three adjacent
columns of the preceding tape row.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedMachine

/-- The offset of the new head from the old one. -/
def Direction.offset : Direction → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- The symbol at any relative position, including unvisited blank cells. -/
def Tape.atCell (t : Tape) : ℤ → Symbol
  | .ofNat 0 => t.head
  | .ofNat (n+1) => t.right.getD n .blank
  | .negSucc n => t.left.getD n .blank

@[simp] theorem Tape.atCell_zero (t : Tape) : t.atCell 0 = t.head := rfl

private def shiftCell : Direction → ℤ → ℤ
  | .stay, i => i
  | .left, .ofNat 0 => .negSucc 0
  | .left, .ofNat (n+1) => .ofNat n
  | .left, .negSucc n => .negSucc (n+1)
  | .right, .ofNat n => .ofNat (n+1)
  | .right, .negSucc 0 => .ofNat 0
  | .right, .negSucc (n+1) => .negSucc n

private theorem shiftCell_eq (d : Direction) (i : ℤ) : shiftCell d i = i + d.offset := by
  cases d <;> cases i with
  | ofNat n => cases n <;> simp [shiftCell, Direction.offset]
  | negSucc n => cases n <;> simp [shiftCell, Direction.offset] <;> omega

/-- Every new cell is copied from the cell offset by the head move. -/
theorem Tape.atCell_move (t : Tape) (d : Direction) (i : ℤ) :
    (t.move d).atCell i = t.atCell (i + d.offset) := by
  rw [← shiftCell_eq]
  obtain ⟨l, h, r⟩ := t
  cases d <;> cases i with
  | ofNat n =>
    cases n with
    | zero => cases l <;> cases r <;> rfl
    | succ n => cases n <;> cases l <;> cases r <;> simp only [shiftCell, Tape.move, Tape.atCell] <;> simp
  | negSucc n => cases n <;> cases l <;> cases r <;> simp only [shiftCell, Tape.move, Tape.atCell] <;> simp

/-- A work tape performs the indicated write at the old head only. -/
theorem Tape.atCell_writeMove (t : Tape) (s : Symbol) (d : Direction) (i : ℤ) :
    (t.writeMove (s,d)).atCell i =
      if i + d.offset = 0 then s else t.atCell (i + d.offset) := by
  rw [Tape.writeMove, Tape.atCell_move]
  generalize i + d.offset = j
  cases j with
  | ofNat k => cases k <;> rfl
  | negSucc k => rfl

/-- A deterministic tick of the tableau, given the bit chosen for this time. -/
def tableauStep {C : Type*} (next : C → Outcome C) (bit : Bool) : Output ⊕ C → Output ⊕ C
  | .inl out => .inl (if bit then .zero else out)
  | .inr c =>
    match next c with
    | .fail => .inl .zero
    | .halt out => .inl (if bit then .zero else out)
    | .step y => if bit then .inl .zero else .inr y
    | .branch a b => .inr (if bit then b else a)

/-- Read the bits of a fixed-length tableau in chronological order. -/
def tableauOutput {C : Type*} (next : C → Outcome C) :
    (fuel : ℕ) → (Fin fuel → Bool) → Output ⊕ C → Output
  | 0, _, c => c.elim id fun _ => .zero
  | n+1, bits, c => tableauOutput next n (Fin.tail bits) (tableauStep next (bits 0) c)

/-- Summing the unique padded presentations of all runs gives the original
clocked signed path sum on a live configuration, and the sign on a halted one. -/
theorem sum_tableauOutput {C : Type*} (next : C → Outcome C) (fuel : ℕ) (c : Output ⊕ C) :
    ∑ bits : Fin fuel → Bool, (tableauOutput next fuel bits c).value =
      c.elim Output.value (run next fuel) := by
  induction fuel generalizing c with
  | zero =>
    cases c <;> simp [tableauOutput, run, Output.value]
  | succ n ih =>
    let e := Fin.consEquiv fun _ : Fin (n+1) => Bool
    rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    change (∑ tail : Fin n → Bool, (tableauOutput next n tail (tableauStep next true c)).value) +
      (∑ tail : Fin n → Bool, (tableauOutput next n tail (tableauStep next false c)).value) = _
    rw [ih, ih]
    rcases c with o | c
    · simp [tableauStep, Output.value]
    · cases h : next c <;> simp [tableauStep, run, h, Output.value, add_comm]

end SignedMachine

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ProgramCode.SignedProgramDecoding
section
/-! # Canonical framed programs

A successful parse consumes exactly the canonical encoding of the program it
returns. The remaining input is unconstrained. Repeated rule keys and
incorrect work-tape arities cannot yield a partial or alternative parse.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace ProgramCode

open SignedMachine
open private Parser readNat natField readFields three symbol direction transition action rule table
  symbolBits directionBits outputBits moveBits transitionBits actionBits ruleBits bodyBits
  from OAI.LinearAlgebra.SpectralBooks.SignedWitness

private abbrev Parses {α : Type} (f : Parser α) (enc : α → List Bool) (good : α → Prop) :=
  ∀ {input x rest}, f.run input = some (x, rest) → input = enc x ++ rest ∧ good x

private theorem nat_parses : Parses natField unary (fun _ ↦ True) := by
  intro input k rest h
  change readNat input = some (k,rest) at h
  induction input generalizing k rest with
  | nil => simp [readNat] at h
  | cons b bs ih =>
    cases b with
    | false =>
      obtain ⟨rfl, rfl⟩ := (by simpa [readNat] using h : 0 = k ∧ bs = rest)
      exact ⟨rfl,trivial⟩
    | true =>
      cases he : readNat bs with
      | none => simp [readNat,he] at h
      | some p =>
        obtain ⟨l, tail⟩ := p
        simp [readNat,he] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨congrArg (List.cons true) (ih he).1, trivial⟩

local macro "parse_bind" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] $loc)

private theorem three_parses {α : Type} (a b c : α) (enc : α → List Bool)
    (ha : enc a = unary 0) (hb : enc b = unary 1) (hc : enc c = unary 2) :
    Parses (three a b c) enc (fun _ ↦ True) := by
  intro inp x rest h
  unfold three at h
  parse_bind at h
  obtain ⟨⟨l, tail⟩, hl, h⟩ := h
  have hpre := (nat_parses hl).1
  cases l with
  | zero =>
    change some (a, tail) = some (x,rest) at h
    cases h
    exact ⟨ha ▸ hpre,trivial⟩
  | succ l =>
    cases l with
    | zero =>
      change some (b, tail) = some (x,rest) at h
      cases h
      exact ⟨hb ▸ hpre,trivial⟩
    | succ l =>
      cases l with
      | zero =>
        change some (c, tail) = some (x,rest) at h
        cases h
        exact ⟨hc ▸ hpre,trivial⟩
      | succ => contradiction

private theorem symbol_parses : Parses symbol symbolBits (fun _ ↦ True) :=
  three_parses Symbol.blank Symbol.zero Symbol.one symbolBits rfl rfl rfl

private theorem direction_parses : Parses direction directionBits (fun _ ↦ True) :=
  three_parses Direction.left Direction.stay Direction.right directionBits rfl rfl rfl

private theorem output_parses : Parses (three .zero .pos .neg) outputBits (fun _ ↦ True) :=
  three_parses .zero .pos .neg outputBits rfl rfl rfl

private theorem fields_parses {α : Type} {f : Parser α} {enc : α → List Bool} {good : α → Prop}
    (hf : Parses f enc good) (n : ℕ) : Parses (readFields f n) (List.flatMap enc)
      (fun xs ↦ xs.length = n ∧ ∀ x ∈ xs, good x) := by
  induction n with
  | zero =>
    intro inp xs rest h
    change some ([],inp) = some (xs, rest) at h
    cases h
    simp
  | succ n ih =>
    intro inp xs rest h
    rw [readFields] at h
    parse_bind at h
    obtain ⟨⟨x, mid⟩, hx, ⟨ys, tail⟩, hy, rfl, rfl⟩ := h
    obtain ⟨rfl, hg⟩ := hf hx
    obtain ⟨rfl, hl, hgs⟩ := ih hy
    simpa [hl, hg, List.append_assoc] using hgs

private theorem move_parses : Parses (Prod.mk <$> symbol <*> direction) moveBits (fun _ ↦ True) := by
  intro inp x rest h
  simp only [StateT.run_seq, StateT.run_map, Option.bind_eq_bind, Option.map_eq_map,
    Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨_,_⟩, ⟨⟨s,mid⟩, hs, rfl,rfl⟩, ⟨d, tail⟩, hd, rfl,rfl⟩ := h
  obtain ⟨rfl, _⟩ := symbol_parses hs
  obtain ⟨rfl, _⟩ := direction_parses hd
  simp [moveBits, List.append_assoc]

private theorem transition_parses (k : ℕ) :
    Parses (transition k) transitionBits (fun t ↦ t.workMoves.length = k) := by
  intro inp t rest h
  unfold transition at h
  parse_bind at h
  obtain ⟨⟨st, _⟩, hs, ⟨d, _⟩, hd, ⟨ms, _⟩, hm, rfl, rfl⟩ := h
  obtain ⟨rfl, _⟩ := nat_parses hs
  obtain ⟨rfl, _⟩ := direction_parses hd
  obtain ⟨rfl, hl, _⟩ := fields_parses move_parses k hm
  exact ⟨by simp [transitionBits, List.append_assoc],hl⟩

private theorem action_parses (k : ℕ) : Parses (action k) actionBits (ActionArity k) := by
  intro inp a rest h
  unfold action at h
  parse_bind at h
  obtain ⟨⟨tag, mid⟩, hn, h⟩ := h
  obtain ⟨rfl, _⟩ := nat_parses hn
  cases tag with
  | zero =>
    dsimp only at h
    parse_bind at h
    obtain ⟨⟨o, _⟩, ho, rfl, rfl⟩ := h
    obtain ⟨rfl,_⟩ := output_parses ho
    exact ⟨by simp [actionBits, List.append_assoc],trivial⟩
  | succ tag =>
    cases tag with
    | zero =>
      dsimp only at h
      parse_bind at h
      obtain ⟨⟨t, _⟩, ht, rfl, rfl⟩ := h
      obtain ⟨rfl,hgt⟩ := transition_parses k ht
      exact ⟨by simp [actionBits, List.append_assoc],hgt⟩
    | succ tag =>
      cases tag with
      | zero =>
        dsimp only at h
        parse_bind at h
        obtain ⟨⟨s,_⟩, hs, ⟨t,_⟩, ht, rfl,rfl⟩ := h
        obtain ⟨rfl,hgs⟩ := transition_parses k hs
        obtain ⟨rfl,hgt⟩ := transition_parses k ht
        exact ⟨by simp [actionBits, List.append_assoc],hgs,hgt⟩
      | succ => contradiction

private theorem rule_parses (k : ℕ) : Parses (rule k) ruleBits
    (fun r ↦ r.workSymbols.length = k ∧ ActionArity k r.action) := by
  intro inp r rest h
  unfold rule at h
  parse_bind at h
  obtain ⟨⟨st,_⟩, hs, ⟨s,_⟩, hsy, ⟨ss,_⟩, hrs, ⟨a,_⟩, ha, rfl,rfl⟩ := h
  obtain ⟨rfl,_⟩ := nat_parses hs
  obtain ⟨rfl,_⟩ := symbol_parses hsy
  obtain ⟨rfl,hlen,_⟩ := fields_parses symbol_parses k hrs
  obtain ⟨rfl,hga⟩ := action_parses k ha
  exact ⟨by simp [ruleBits,List.append_assoc],hlen,hga⟩

private theorem table_parses (k : ℕ) : Parses (table k)
    (fun rs ↦ unary rs.length ++ rs.flatMap ruleBits) (fun rs ↦ WellFormed ⟨k,rs⟩) := by
  intro inp rs rest h
  unfold table at h
  parse_bind at h
  obtain ⟨⟨l,_⟩, hl, ⟨xs,tail⟩, hxs, ⟨u,s⟩, hu, rfl,rfl⟩ := h
  obtain ⟨rfl,_⟩ := nat_parses hl
  obtain ⟨rfl,hlen, hall⟩ := fields_parses (rule_parses k) l hxs
  by_cases hn : (xs.map (fun r ↦ (r.state,r.inputSymbol,r.workSymbols))).Nodup
  · simp [guard,hn] at hu
    obtain ⟨rfl, rfl⟩ := hu
    exact ⟨by simp [hlen,List.append_assoc],hn,hall⟩
  · simp [guard,hn] at hu

private theorem decodeBody_sound {b : List Bool} {p : Program} (h : decodeBody b = some p) :
    b = bodyBits p ∧ WellFormed p := by
  unfold decodeBody at h
  cases he : readNat b with
  | none => simp [he] at h
  | some pair =>
    obtain ⟨k,mid⟩ := pair
    cases hf : (table k).run mid with
    | none => simp [he,hf] at h
    | some pair =>
      obtain ⟨rs,rest⟩ := pair
      cases rest with
      | nil =>
        simp [he,hf] at h
        subst p
        obtain ⟨rfl, _⟩ := nat_parses (show natField.run b = _ from he)
        obtain ⟨h1,h2⟩ := table_parses k hf
        exact ⟨by simp [h1,bodyBits,List.append_assoc],h2⟩
      | cons => simp [he,hf] at h

/-- Exact inverse of the parser, including rejection of repeated keys. -/
theorem decode_eq_some_iff {bits : List Bool} {p : Program} :
    decode bits = some p ↔ WellFormed p ∧ ∃ data, bits = encode p ++ data := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases he : readNat bits with
    | none => simp [decode,he] at h
    | some pair =>
      obtain ⟨k,rest⟩ := pair
      by_cases hk : k ≤ rest.length
      · simp [decode,he,hk] at h
        obtain ⟨hb,hg⟩ := decodeBody_sound h
        obtain ⟨hp,_⟩ := nat_parses (show natField.run bits = _ from he)
        have hlen := congrArg List.length hb
        simp [Nat.min_eq_left hk] at hlen
        refine ⟨hg, rest.drop k, ?_⟩
        rw [hp, encode, ← hlen, ← hb, List.append_assoc, List.take_append_drop]
      · simp [decode,he,hk] at h
  · rintro ⟨hg, data,rfl⟩
    exact decode_encode_append _ hg _

end ProgramCode

end SpectralBooks
end LinearAlgebra
end OAI
end
