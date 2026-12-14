-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0258x11
import OAI.Fused.B0255x3
import OAI.Fused.B0236x0

-- SOURCE OAI.Computability.BorderVNP.FiniteScalarRounds
section
/-! # One ordinary packed burst for all finite-field subtotals

The private scalar routine receives the same packed Boolean format already
written by the team RAM. Digits occur in bit-major order, so one full round
visits every scalar at a common binary place. The current base for each
position belongs to finite control and is squared when the round finishes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteScalarRounds

open TeamPrivateTape TeamPrivateValue RoutingISA
open scoped Classical BigOperators

/-- Field-position number, current bases at every position, and product so far. -/
structure Registers (k : ℕ) where
  /-- Scalar whose binary digit is being read. -/
  position : Fin k
  /-- Current power of each field element, encoded by its ordinal. -/
  bases : Fin k → Fin k
  /-- Accumulated field product, encoded by its ordinal. -/
  product : Fin k
  deriving DecidableEq, Fintype

/-- The routine expects either the next presence bit or the following data bit. -/
inductive Phase (k : ℕ) where
  | tag (r : Registers k)
  | data (r : Registers k)
  deriving DecidableEq, Fintype

variable (F : Type*) [Field F] [Fintype F]
/-- An ordinal in the fixed enumeration of the coefficient field. -/
abbrev Index (F : Type*) [Fintype F] := Fin (Fintype.card F)
private noncomputable abbrev number (a : F) := Fintype.equivFin F a
private noncomputable abbrev element (a : Index F) := (Fintype.equivFin F).symm a
private def zero : Index F := ⟨0,Fintype.card_pos⟩

/-- Encode mathematical field registers as finite control labels. -/
noncomputable def regs (i : Index F) (bases : Index F → F) (acc : F) : Registers (Fintype.card F) :=
  ⟨i,fun j => number F (bases j),number F acc⟩

/-- Visit the next scalar and square every current base on wraparound. -/
noncomputable def advance (r : Registers (Fintype.card F)) (bit : Bool) : Registers (Fintype.card F) :=
  let acc := element F r.product * (if bit then element F (r.bases r.position) else 1)
  if h : r.position.val+1 < Fintype.card F then ⟨⟨r.position.val+1,h⟩,r.bases,number F acc⟩
  else ⟨zero F,fun j => number F ((element F (r.bases j))^2),number F acc⟩

private def move (next : Phase (Fintype.card F)) (sym : Fin 1 → Option Bool) :
    TapeChoice (Phase (Fintype.card F)) (Option Bool) 1 := .one ⟨next,sym,fun _ => some true⟩

/-- The single fixed native table used at the scalar macro identifier. A terminator
in a partial round rejects, and the final padding of a packed RAM word is ignored. -/
noncomputable def table : TapeTable (Phase (Fintype.card F)) (Option Bool) 1
  | .tag r, sym => match sym 0 with
    | none => .halt false false
    | some false => .halt (decide (r.position.val = 0)) false
    | some true => move F (.data r) sym
  | .data r, sym => match sym 0 with
    | none => .halt false false
    | some b => move F (.tag (advance F r b)) sym

/-- The authentic return value in an accepting final control. -/
noncomputable def result : FieldSelect.Return (Phase (Fintype.card F)) (Option Bool) F 1
  | .tag r, _, _ => element F r.product
  | .data _, _, _ => 0

/-- A single three-symbol, one-tape private opcode computes all scalar classes. -/
noncomputable def routine : TeamSite.Macro (Phase (Fintype.card F)) (Option Bool) 1 (Fintype.card (Option Bool)) :=
  ⟨Alphabet.ofFintype none,some,0,table F,.tag (regs F (zero F) (element F) 1)⟩

/-- Claims on the real external bank in bit-major order. -/
def stream {d : ℕ} (c : Index F → Fin d → Bool) : List Bool :=
  (List.ofFn fun j : Fin d => List.ofFn fun i : Index F => c i j).flatten

omit [Field F] in
/-- The source interval for the ordinary compact writer has exactly one bit per
scalar and binary place. -/
theorem stream_length {d : ℕ} (c : Index F → Fin d → Bool) :
    (stream F c).length = d*Fintype.card F := by
  simp [stream,List.length_flatten,List.map_ofFn,Function.comp_def]

private noncomputable def partialRow (j : ℕ) (hj : j ≤ Fintype.card F) (values : Index F → F)
    (acc : F) (bits : Index F → Bool) : Registers (Fintype.card F) :=
  let total := acc * ∏ i : Fin j, if bits (i.castLE hj) then values (i.castLE hj) else 1
  if h : j < Fintype.card F then regs F ⟨j,h⟩ values total
  else regs F (zero F) (fun i => (values i)^2) total

private theorem fold_prefix (j : ℕ) (hj : j ≤ Fintype.card F) (values : Index F → F) (acc : F)
    (bits : Index F → Bool) :
    (List.ofFn fun i : Fin j => bits (i.castLE hj)).foldl (advance F) (regs F (zero F) values acc) =
      partialRow F j hj values acc bits := by
  induction j with
  | zero => simp [partialRow,zero, Fintype.card_pos]
  | succ j ih =>
    let hle : j ≤ Fintype.card F := by omega
    have hlt : j < Fintype.card F := by omega
    let i : Index F := ⟨j,hlt⟩
    let subtot := ∏ k : Fin j, if bits (k.castLE hle) then values (k.castLE hle) else 1
    rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change advance F ((List.ofFn fun z : Fin j => bits (z.castLE hle)).foldl (advance F) _) (bits i) = _
    rw [ih hle]
    unfold partialRow
    rw [dite_eq_left hlt,Fin.prod_univ_castSucc]
    change advance F (regs F i values (acc*subtot)) (bits i) =
      if h : j+1 < Fintype.card F then regs F ⟨j+1,h⟩ values (acc*(subtot*(if bits i then values i else 1)))
      else regs F (zero F) (fun z => (values z)^2) (acc*(subtot*(if bits i then values i else 1)))
    simp only [advance,regs,i,number,element,Equiv.symm_apply_apply,mul_assoc]

private theorem fold_line (values : Index F → F) (acc : F) (bs : Index F → Bool) :
    (List.ofFn bs).foldl (advance F) (regs F (zero F) values acc) =
      regs F (zero F) (fun i => values i^2) (acc * ∏ i, if bs i then values i else 1) := by
  simpa only [partialRow,lt_self_iff_false,dite_false,Fin.castLE_refl] using
    fold_prefix F (Fintype.card F) le_rfl values acc bs

/-- Processing a rectangular stream returns to the first scalar position. Every
reported little-endian count has contributed the indicated power, including zero bases. -/
theorem fold_stream {d : ℕ} (c : Index F → Fin d → Bool) (values : Index F → F) (acc : F) :
    (stream F c).foldl (advance F) (regs F (zero F) values acc) =
      regs F (zero F) (fun i => values i^(2^d))
        (acc*∏ i, values i ^ FieldPowers.digits (List.ofFn (c i))) := by
  induction d generalizing values acc with
  | zero => simp [stream,FieldPowers.digits]
  | succ d ih =>
    change (List.ofFn (fun j : Fin (d+1) => List.ofFn (fun i => c i j))).flatten.foldl _ _ = _
    rw [List.ofFn_succ,List.flatten_cons,List.foldl_append,fold_line]
    let tail (i : Index F) (j : Fin d) := c i j.succ
    change (stream F tail).foldl _ _ = _
    rw [ih]
    have ex (i : Index F) : values i ^ FieldPowers.digits (List.ofFn (c i)) =
        (if c i 0 then values i else 1) * (values i^2) ^ FieldPowers.digits (List.ofFn (tail i)) := by
      rw [List.ofFn_succ,FieldPowers.digits,pow_add,pow_mul]
      cases c i 0 <;> simp [tail]
    have sq (i) : (values i^2)^(2^d) = values i^(2^(d+1)) := by
      rw [←pow_mul,pow_succ (2:ℕ) d,Nat.mul_comm 2 (2^d)]
    simp only [ex,Finset.prod_mul_distrib,mul_assoc,sq]

private def view (left : List (Option Bool)) (xs : List Bool) : Fin 1 → SymbolTape (Option Bool) :=
  fun _ => ⟨left,(xs.map some).head?.getD none,(xs.map some).tail⟩

private theorem raw_read (bits pad choices : List Bool) (left : List (Option Bool)) (slack : ℕ)
    (r : Registers (Fintype.card F)) :
    let out := bits.foldl (advance F) r
    FieldSelect.nativeReturn (table F) none (result F) (2*bits.length+1+slack) (.tag r)
      (view left (CompactFrame.frameBits bits ++ pad)) choices =
      if out.position.val=0 ∧ choices.isEmpty then some (element F out.product) else none := by
  intro out
  induction bits generalizing r left with
  | nil =>
    rw [show 2*List.length ([] : List Bool)+1+slack = slack+1 by simp;omega]
    simp [out,FieldSelect.nativeReturn,CompactFrame.frameBits,CellMacro.FieldDecoder.frame,view,table,result]
  | cons b bs ih =>
    rw [show 2*(b::bs).length+1+slack = (2*bs.length+1+slack)+1+1 by simp;omega]
    simp only [FieldSelect.nativeReturn,CompactFrame.frameBits,CellMacro.FieldDecoder.frame,List.cons_append,
      view,List.map_cons,List.head?_cons,Option.getD_some,table,move]
    exact ih (some b::some true::left) (advance F r b)

/-- The native team routine reads the existing ISA writer's exact contiguous
word burst. On its only choice string it returns the field product of the claims. -/
theorem event_value {w d : ℕ} (hw : 0<w) (c : Index F → Fin d → Bool) (e : TeamRAM.Event w) (fuel : ℕ)
    (words : e.old = CompactFrame.pack w (stream F c)) (budget : 2*d*Fintype.card F < fuel) :
    FieldProcessor.returned (routine F) (result F) fuel e =
      if e.choices.isEmpty then some (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (c i))) else none := by
  let bs := stream F c
  have he : 2*bs.length+1 + (fuel-(2*bs.length+1)) = fuel := by
    dsimp only [bs]; rw [stream_length,←Nat.mul_assoc];omega
  have hx := CompactFrame.inputBits_pack hw bs
  let raw := CompactFrame.frameBits bs ++ List.replicate (CompactFrame.padding w bs) false
  have head : input none some (0 : Fin 1) raw = view [] raw := by funext i; simp [input,view,Subsingleton.elim i 0]
  unfold FieldProcessor.returned
  rw [words,hx,←he]
  change FieldSelect.nativeReturn (table F) none (result F) _ (.tag (regs F (zero F) (element F) 1)) (input none some 0 raw) e.choices = _
  rw [head,raw_read,fold_stream]
  simp [zero,regs,number,element]

private theorem bounded_view (fuel : ℕ) (q : Phase (Fintype.card F))
    (left : List (Option Bool)) (xs : List Bool) (fits : xs.length < fuel) :
    TapeStops (table F) none fuel q (view left xs) := by
  induction fuel generalizing q left xs with
  | zero => omega
  | succ f ih =>
    cases xs with
    | nil => cases q <;> simp [TapeStops,table,view]
    | cons x xs =>
      have bound : xs.length < f := by simpa using fits
      cases q with
      | tag r =>
        cases x with
        | false => simp [TapeStops,table,view]
        | true => exact ih (.data r) (some true::left) xs bound
      | data r => exact ih (.tag (advance F r x)) (some x::left) xs bound

/-- The private boundedness guard holds on every possible word burst as soon as
there is one native tick beyond its bit length. Malformed tables and incomplete
final rounds therefore cannot overrun the clock. -/
theorem bounded {w : ℕ} (vs : List (VPVNP.BurstRAM.Word w)) (fuel : ℕ) (fits : vs.length*w < fuel) :
    (routine F).bounded fuel vs := by
  let xs := TeamPrivateCall.inputBits vs
  have he : input none some (0 : Fin 1) xs = view [] xs := by funext i; simp [input,view,Subsingleton.elim i 0]
  change TapeStops (table F) none fuel (.tag _) (input none some 0 xs)
  rw [he]
  exact bounded_view F fuel _ [] xs (by simpa only [xs,TeamPrivateCall.inputBits_length] using fits)

end FiniteScalarRounds

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteScalarRoundCell
section
/-! # Finite-field cell return from the checked compact input writer

The suffix of the actual external assignment contains one Boolean word per
subtotal digit. The already installed compact word writer reads that entire
suffix once. Its field-valued private call supplies precisely the coefficient
needed by the original local bit network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteScalarRounds

open Crossing FieldDirectory.Copies VPVNP.BurstRAM RoutingISA
open scoped Classical BigOperators

variable {F : Type*} [Field F] [Fintype F] {w d : ℕ}

omit [Field F] in
/-- The physical subtotal array is exactly the bit-major word supplied to the
existing compact writer, at every index of the source interval. -/
theorem stream_eq_ofFn (c : Index F → Fin d → Bool) :
    stream F c = List.ofFn fun i : Fin (d*Fintype.card F) => claimBits d c i.val := by
  rw [List.ofFn_mul]
  unfold stream
  congr 2
  funext j
  apply congrArg List.ofFn
  funext v
  have he : j.val*Fintype.card F+v.val = (finProdFinEquiv (j,v)).val := by
    change _ = v.val+Fintype.card F*j.val
    ring
  change c v j = claimBits d c (j.val*Fintype.card F+v.val)
  rw [he]
  simp only [claimBits,(finProdFinEquiv (j,v)).isLt,dite_true,Fin.eta,Equiv.symm_apply_apply]

omit [Field F] in
/-- An exact source directory suffices for the existing physical word writer. -/
theorem source (m : Memory w) (start : ℕ) (c : Index F → Fin d → Bool)
    (read : ∀ j : Fin (d*Fintype.card F), (m (start+j.val)).val = (claimBits d c j.val).toNat) :
    CompactWrite.Source m start (stream F c) := by
  rw [stream_eq_ofFn]
  intro i hi
  have h := read ⟨i,by simpa using hi⟩
  simpa only [List.getElem_ofFn] using h

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) {copies : ℕ}

/-- After the true subtotal suffix has been packed by the native writer, the
one private callback contributes the entire field multiplier for this cell. -/
theorem returned_cell (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Index F → Fin d → Bool)
    (hw : 0<w) (e : TeamRAM.Event w) (fuel : ℕ)
    (words : e.old = CompactFrame.pack w (stream F c)) (choices : e.choices = [])
    (fits : 2*d*Fintype.card F < fuel) :
    let B := directory N sites table copies d
    let z := bank N a x (claimBits d c)
    (B.weight z : F) * (FieldProcessor.returned (routine F) (result F) fuel e).getD 0 =
      scan N sites table d a x c := by
  intro B z
  rw [event_value F hw c e fuel words fits,choices]
  exact FieldScalar.checked_product N sites table a x c

/-- Summing the joint reports in the actual field callback recovers precisely
the repeated local tensor product, with no factor for rejected reports. -/
theorem sum_returns (sites : List N.Site) (table : N.Tables F) (hw : 0<w)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (fuel : ℕ) :
    let d := Nat.clog 2 (copies*sites.length+1)
    ∀ e : (Index F → Fin d → Bool) → TeamRAM.Event w,
      (∀ c, (e c).old = CompactFrame.pack w (stream F c) ∧ (e c).choices = []) →
      2*d*Fintype.card F < fuel →
      (∑ c, ((directory N sites table copies d).weight (bank N a x (claimBits d c)) : F) *
        (FieldProcessor.returned (routine F) (result F) fuel (e c)).getD 0) =
      ∏ i, (sites.map (N.read table (a i) (x i))).prod := by
  intro d e he hf
  exact (Finset.sum_congr rfl fun c _ => returned_cell N sites table a x c hw (e c) fuel (he c).1 (he c).2 hf).trans
    (sum_scan N sites table a x)

end FiniteScalarRounds

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteScalarLibrary
section
/-! # A common native library for the signed cell and its field output

The ordinary cell interpreter and the finite-field scalar scanner both use
blank/zero/one symbols. Their controls embed disjointly in one finite state
type. The scalar routine scans one of the cell interpreter's tapes and leaves
every other tape stationary, preserving its bounded running time and original
choice strings.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteScalarLibrary

open TeamPrivateTape TeamPrivateValue TeamSite VPVNP.BurstRAM
open scoped Classical

variable {Q R Γ : Type} {m g : ℕ} {F : Type*} [Field F] [Fintype F]

private def changeControl (f : Q → R) (c : TapeCommand Q Γ m) : TapeCommand R Γ m :=
  ⟨f c.next,c.write,c.direction⟩

private theorem changed_next (f : Q → R) (c : TapeCommand Q Γ m) : (changeControl f c).next = f c.next := rfl

private theorem changed_apply (f : Q → R) (c : TapeCommand Q Γ m) (blank : Γ) (ts : Fin m → SymbolTape Γ) :
    (changeControl f c).apply blank ts = c.apply blank ts := rfl

private def changeChoice (f : Q → R) : TapeChoice Q Γ m → TapeChoice R Γ m
  | .halt a b => .halt a b
  | .one c => .one (changeControl f c)
  | .two l r => .two (changeControl f l) (changeControl f r)

/-- Install the original native cell table on the left summand. -/
def leftTable (P : TapeTable Q Γ m) : TapeTable (Q ⊕ R) Γ m
  | .inl q, x => changeChoice Sum.inl (P q x)
  | .inr _, _ => .halt false false

/-- The original private routine uses the same symbols, input, head arrangement,
and signed halt convention on the common control. -/
def leftMacro (M : Macro Q Γ m g) : Macro (Q ⊕ R) Γ m g :=
  ⟨M.alphabet,M.digit,M.inputTape,leftTable M.table,.inl M.start⟩

/-- Include an original field-return convention on the corresponding control summand. -/
def leftReturn (w : FieldSelect.Return Q Γ F m) : FieldSelect.Return (Q ⊕ R) Γ F m
  | .inl q, x, b => w q x b
  | .inr _, _, _ => 0

omit [Fintype F] in
/-- All original field-returning paths survive the embedding with identical
terminal outputs, cutoff and private bits. -/
theorem left_value (P : TapeTable Q Γ m) (blank : Γ) (w : FieldSelect.Return Q Γ F m)
    (f : ℕ) (q : Q) (ts : Fin m → SymbolTape Γ) (bs : List Bool) :
    FieldSelect.nativeReturn (leftTable (R := R) P) blank (leftReturn w) f (.inl q) ts bs =
      FieldSelect.nativeReturn P blank w f q ts bs := by
  induction f generalizing q ts bs with
  | zero => rfl
  | succ f ih =>
    cases h : P q (fun i => (ts i).head) with
    | halt a b => simp [FieldSelect.nativeReturn,leftTable,changeChoice,leftReturn,h]
    | one c => simpa only [FieldSelect.nativeReturn,leftTable,changeChoice,h,changed_next,changed_apply] using ih c.next (c.apply blank ts) bs
    | two l r => cases bs with
      | nil => simp [FieldSelect.nativeReturn,leftTable,changeChoice,h]
      | cons b bs => cases b <;> simp [FieldSelect.nativeReturn,leftTable,changeChoice,h,changed_next,changed_apply,ih]

/-- The unchanged signed cell routine satisfies exactly the same native bound. -/
theorem left_bounded (P : TapeTable Q Γ m) (blank : Γ) (f : ℕ) (q : Q) (ts : Fin m → SymbolTape Γ) :
    TapeStops (leftTable (R := R) P) blank f (.inl q) ts ↔ TapeStops P blank f q ts := by
  induction f generalizing q ts with
  | zero => rfl
  | succ f ih =>
    cases h : P q (fun i => (ts i).head) <;> simp only [TapeStops,leftTable,changeChoice,h,changed_next,changed_apply,ih]

private def trackControl (f : Q → R) (c : Command Q m) : Command R m := ⟨f c.next,c.write,c.direction⟩

private theorem track_left (a : Alphabet Γ g) (P : TapeTable Q Γ m) (q : Q) (bs : Fin (m*g) → Bool) :
    trackTable a (leftTable (R := R) P) (.inl q) bs =
      match trackTable a P q bs with
      | .halt x y => .halt x y
      | .one c => .one (trackControl Sum.inl c)
      | .two l r => .two (trackControl Sum.inl l) (trackControl Sum.inl r) := by
  simp only [trackTable,leftTable]
  cases P q (fun i => a.read (fun j => bs (finProdFinEquiv (i,j)))) <;> rfl

private theorem left_eval (M : Macro Q Γ m g) (f : ℕ) (q : Q) (ts : Fin (m*g) → Track) (bs : List Bool) :
    TeamPrivateCall.evaluate (trackTable M.alphabet (leftTable (R := R) M.table)) f (.inl q) ts bs =
      TeamPrivateCall.evaluate (trackTable M.alphabet M.table) f q ts bs := by
  induction f generalizing q ts bs with
  | zero => rfl
  | succ f ih =>
    rw [TeamPrivateCall.evaluate,TeamPrivateCall.evaluate,track_left]
    cases op : trackTable M.alphabet M.table q (heads ts) with
    | halt x y => rfl
    | one c => exact ih c.next (c.apply ts) bs
    | two l r => cases bs with
      | nil => rfl
      | cons b bs => cases b <;> apply ih

/-- The originally issued signed RAM call returns its same sign, including zero
and invalid or timed-out arguments, after embedding in the combined library. -/
theorem left_eval_eq {w : ℕ} (M : Macro Q Γ m g) (f : ℕ) (vs : List (Word w)) (bs : List Bool) :
    (leftMacro (R := R) M).eval f vs bs = M.eval f vs bs := by
  unfold Macro.eval
  exact congrArg (Option.map _) (left_eval (R := R) M f M.start (M.initial vs) bs)

/-- Widen a command of the one-tape field routine to the fixed caller
architecture. The other scanned symbols and head positions are preserved. -/
def rightCommand (tape : Fin m) (sym : Fin m → Γ) (c : TapeCommand R Γ 1) : TapeCommand (Q ⊕ R) Γ m :=
  ⟨.inr c.next,Function.update sym tape (c.write 0),fun i => if i=tape then c.direction 0 else none⟩

private theorem right_next (tape : Fin m) (sym : Fin m → Γ) (c : TapeCommand R Γ 1) :
    (rightCommand (Q := Q) tape sym c).next = Sum.inr c.next := rfl

/-- Use one designated tape for all native field-input symbols. -/
def rightTable (tape : Fin m) (P : TapeTable R Γ 1) : TapeTable (Q ⊕ R) Γ m
  | .inl _, _ => .halt false false
  | .inr q, sym => match P q (fun _ => sym tape) with
    | .halt a b => .halt a b
    | .one c => .one (rightCommand tape sym c)
    | .two l r => .two (rightCommand tape sym l) (rightCommand tape sym r)

/-- Recover the scalar return from the one active symbol tape and right control. -/
def rightReturn (tape : Fin m) (out : FieldSelect.Return R Γ F 1) : FieldSelect.Return (Q ⊕ R) Γ F m
  | .inr q, sym, b => out q (fun _ => sym tape) b
  | .inl _, _, _ => 0

private theorem active_move (tape : Fin m) (blank : Γ) (ts : Fin m → SymbolTape Γ) (c : TapeCommand R Γ 1) :
    (fun _ : Fin 1 => ((rightCommand (Q := Q) tape (fun i => (ts i).head) c).apply blank ts) tape) =
      c.apply blank (fun _ => ts tape) := by
  funext i
  have hi : i=0 := Subsingleton.elim ..
  simp [rightCommand,TapeCommand.apply,hi]

omit [Fintype F] in
/-- Widening the scalar routine preserves its field result on all choice strings. -/
theorem right_value (tape : Fin m) (P : TapeTable R Γ 1) (blank : Γ) (out : FieldSelect.Return R Γ F 1)
    (fuel : ℕ) (q : R) (ts : Fin m → SymbolTape Γ) (choices : List Bool) :
    FieldSelect.nativeReturn (rightTable (Q := Q) tape P) blank (rightReturn tape out) fuel (.inr q) ts choices =
      FieldSelect.nativeReturn P blank out fuel q (fun _ => ts tape) choices := by
  induction fuel generalizing q ts choices with
  | zero => rfl
  | succ f ih =>
    cases op : P q (fun _ => (ts tape).head) with
    | halt a b => simp [FieldSelect.nativeReturn,rightTable,rightReturn,op]
    | one c => simp only [FieldSelect.nativeReturn,rightTable,op,right_next,ih,active_move]
    | two l r =>
      cases choices with
      | nil => simp [FieldSelect.nativeReturn,rightTable,op]
      | cons b bs => cases b <;> simp only [FieldSelect.nativeReturn,rightTable,op,Bool.false_eq_true,
          ite_false,ite_true,right_next,ih,active_move]

/-- All branches of the widened routine still halt at the same native cutoff. -/
theorem right_bounded (tape : Fin m) (P : TapeTable R Γ 1) (blank : Γ) (f : ℕ) (q : R) (ts : Fin m → SymbolTape Γ) :
    TapeStops (rightTable (Q := Q) tape P) blank f (.inr q) ts ↔ TapeStops P blank f q (fun _ => ts tape) := by
  induction f generalizing q ts with
  | zero => rfl
  | succ f ih =>
    cases op : P q (fun _ => (ts tape).head) <;> simp only [TapeStops,rightTable,op,right_next,ih,active_move]

end FiniteScalarLibrary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteScalarLibraryCalls
section
/-! # Two real private opcodes in the finite-field team

The compact signed validator stays at its original identifiers. Identifier one
runs the bit-major field reader on one tape of the same architecture. It gives a
positive signed RAM return and supplies the genuine field value to the weighted
processor when its actual count word burst is valid.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteScalarLibrary

open TeamSite TeamPrivateTape TeamPrivateValue VPVNP.BurstRAM
open scoped Classical

/-- Number of binary tracks for blank, zero, and one on a native tape. -/
abbrev AlphabetWidth := Fintype.card (Option Bool)
variable {Q : Type} {m w d : ℕ} (F : Type*) [Field F] [Fintype F]
/-- The finite control labels of both installed kinds of private routine. -/
abbrev Control (Q : Type) (F : Type*) [Fintype F] := Q ⊕ FiniteScalarRounds.Phase (Fintype.card F)

/-- Widen the scalar routine to the cell's existing tape count and symbol width. -/
noncomputable def scalarMacro (tape : Fin m) : Macro (Control Q F) (Option Bool) m AlphabetWidth :=
  let M := FiniteScalarRounds.routine F
  ⟨M.alphabet,M.digit,tape,rightTable tape M.table,.inr M.start⟩

/-- Overlay the scalar routine at identifier one without changing any existing
cell validation or administrative routine at the other identifiers. -/
noncomputable def combine (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth) :
    Fin 8 → Macro (Control Q F) (Option Bool) m AlphabetWidth :=
  fun i => if i=1 then scalarMacro F (lib i).inputTape else leftMacro (lib i)

/-- The installed field terminals on the exact same combined library. -/
noncomputable def returns (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth)
    (old : FieldProcessor.Returns Q (Option Bool) F m 8) :
    FieldProcessor.Returns (Control Q F) (Option Bool) F m 8 :=
  fun i => if i=1 then rightReturn (lib i).inputTape (FiniteScalarRounds.result F) else leftReturn (old i)

/-- A call at any original signed opcode retains its old RAM result. -/
theorem original_eval (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth) (j : Fin 8) (hj : j ≠ 1)
    (fuel : ℕ) (vs : List (Word w)) (choices : List Bool) :
    (combine F lib j).eval fuel vs choices = (lib j).eval fuel vs choices := by
  rw [combine,ite_eq_right hj,left_eval_eq]

/-- All non-scalar routine cutoffs still use the original native clock. -/
theorem original_bounded (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth) (j : Fin 8) (hj : j ≠ 1)
    (fuel : ℕ) (vs : List (Word w)) :
    (combine F lib j).bounded fuel vs ↔ (lib j).bounded fuel vs := by
  rw [combine,ite_eq_right hj]
  exact left_bounded ..

private theorem one_input (tape : Fin m) (bs : List Bool) :
    (fun _ : Fin 1 => input none some tape bs tape) = input none some (0 : Fin 1) bs := by
  funext i
  have hi : i=0 := Subsingleton.elim ..
  simp [input,hi]

/-- The added private opcode halts within one native tick per available input bit. -/
theorem scalar_bounded (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth)
    (fuel : ℕ) (vs : List (Word w)) (fits : vs.length*w < fuel) :
    (combine F lib 1).bounded fuel vs := by
  rw [combine,ite_eq_left rfl]
  unfold Macro.bounded scalarMacro
  rw [right_bounded]
  change TapeStops (FiniteScalarRounds.table F) none fuel _ (fun _ => input none some (lib 1).inputTape (TeamPrivateCall.inputBits vs) (lib 1).inputTape)
  rw [one_input]
  exact FiniteScalarRounds.bounded F vs fuel fits

/-- The field return of the actual combined opcode reads precisely the word
array produced by the existing compact writer. -/
theorem scalar_return (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth)
    (old : FieldProcessor.Returns Q (Option Bool) F m 8)
    (c : FiniteScalarRounds.Index F → Fin d → Bool) (hw : 0<w) (event : TeamRAM.Event w) (fuel : ℕ)
    (words : event.old = RoutingISA.CompactFrame.pack w (FiniteScalarRounds.stream F c))
    (fits : 2*d*Fintype.card F < fuel) :
    FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel event =
      if event.choices.isEmpty then some (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (c i))) else none := by
  simp only [combine,returns,ite_true,scalarMacro,FieldProcessor.returned,right_value]
  change FieldSelect.nativeReturn (FiniteScalarRounds.table F) none (FiniteScalarRounds.result F) fuel _
    (fun _ => input none some (lib 1).inputTape (TeamPrivateCall.inputBits event.old) (lib 1).inputTape) event.choices = _
  rw [one_input]
  exact FiniteScalarRounds.event_value F hw c event fuel words fits

/-- Non-scalar field outputs, even outside the prime field, are left unchanged. -/
theorem original_return (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth)
    (old : FieldProcessor.Returns Q (Option Bool) F m 8) (j : Fin 8) (hj : j≠1) (fuel : ℕ) (event : TeamRAM.Event w) :
    FieldProcessor.returned (combine F lib j) (returns F lib old j) fuel event =
      FieldProcessor.returned (lib j) (old j) fuel event := by
  simp only [combine,returns,hj,ite_false,FieldProcessor.returned,leftMacro,left_value]

end FiniteScalarLibrary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteScalarLibrarySign
section
/-! # Exact signed path of the finite-field scalar opcode

The word-RAM still asks its private routine for a signed outcome. On the
canonically packed count interval the field-returning opcode has one accepting
empty choice string, positive in that signed control, even if its actual scalar
output is zero. Every nonempty choice tape is rejected.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteScalarLibrary

open TeamPrivateTape TeamSite VPVNP.BurstRAM

variable {F : Type*} [Field F] [Fintype F] {Q : Type} {m w d : ℕ}

/-- A deterministic bit-track table with a positive sign at every accepting halt. -/
private def Positive {S : Type} {k : ℕ} (P : Table S k) := ∀ q heads,
  match P q heads with
  | .halt _ sign => sign = false
  | .one _ => True
  | .two .. => False

private def positiveSymbol {S Γ : Type} {k : ℕ} : TapeChoice S Γ k → Prop
  | .halt _ b => b=false
  | .one _ => True
  | .two .. => False

private theorem round_rows (q : FiniteScalarRounds.Phase (Fintype.card F)) (h : Fin 1 → Option Bool) :
    positiveSymbol (FiniteScalarRounds.table F q h) := by
  cases q <;> cases val : h 0 <;> first
    | (simp only [FiniteScalarRounds.table,val,positiveSymbol]; trivial)
    | (rename_i b; cases b <;> simp only [FiniteScalarRounds.table,val,positiveSymbol] <;> trivial)

private theorem scalar_rows (tape : Fin m) :
    let M := scalarMacro (Q := Q) F tape
    Positive (trackTable M.alphabet M.table) := by
  intro M q heads
  have rule (v : Control Q F) (sym : Fin m → Option Bool) : positiveSymbol (M.table v sym) := by
    cases v with
    | inl _ => rfl
    | inr z =>
      change positiveSymbol (rightTable _ (FiniteScalarRounds.table F) (.inr z) sym)
      have hs := round_rows z (fun _ => sym tape)
      cases h : FiniteScalarRounds.table F z (fun _ => sym tape) <;> simp only [rightTable,h,positiveSymbol] at hs ⊢; exact hs
  let sym := fun i => M.alphabet.read (fun j => heads (finProdFinEquiv (i,j)))
  have hs := rule q sym
  unfold trackTable
  cases h : M.table q sym <;> simp only [sym,h,positiveSymbol] at hs ⊢; exact hs

private theorem nonempty_rejected {S : Type} {k : ℕ} (P : Table S k) (pos : Positive P)
    (f : ℕ) (q : S) (t : Fin k → Track) (b : Bool) (bs : List Bool) :
    TeamPrivateCall.evaluate P f q t (b::bs) = none := by
  induction f generalizing q t with
  | zero => rfl
  | succ f ih =>
    have pp := pos q (heads t)
    cases h : P q (heads t) with
    | halt ok sg => simp [TeamPrivateCall.evaluate,h]
    | one c => simpa only [TeamPrivateCall.evaluate,h] using ih c.next (c.apply t)
    | two l r => simp [h] at pp

omit [Field F] [Fintype F] in
private theorem positive_halt {S : Type} {k : ℕ} (P : Table S k) (pos : Positive P)
    (weight : S → (Fin k → Bool) → Bool → F) (fuel : ℕ) (q : S) (ts : Fin k → Track) (v : F)
    (accept : FieldProcessor.trackReturn P weight fuel q ts [] = some v) :
    ∃ u, TeamPrivateCall.evaluate P fuel q ts [] = some (some false,u) := by
  induction fuel generalizing q ts with
  | zero => simp [FieldProcessor.trackReturn] at accept
  | succ fuel ih =>
    have pp := pos q (heads ts)
    cases h : P q (heads ts) with
    | halt ok sg =>
      have sign : sg=false := by simpa only [h] using pp
      cases ok with
      | false => simp [FieldProcessor.trackReturn,h] at accept
      | true => exact ⟨ts,by simp [TeamPrivateCall.evaluate,h,sign]⟩
    | one c => simpa only [TeamPrivateCall.evaluate,h] using ih c.next (c.apply ts) (by simpa only [FieldProcessor.trackReturn,h] using accept)
    | two l r => simp [h] at pp

/-- Exact signed acceptance of the fetched scalar routine on the authentic
word-RAM interval. Surplus bits cannot create a second accepted path. -/
theorem scalar_eval (F : Type*) [Field F] [Fintype F]
    (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth) (c : FiniteScalarRounds.Index F → Fin d → Bool)
    (hw : 0<w) (fuel : ℕ) (budget : 2*d*Fintype.card F < fuel) (bs : List Bool) :
    (combine F lib 1).eval fuel (RoutingISA.CompactFrame.pack w (FiniteScalarRounds.stream F c)) bs =
      if bs.isEmpty then some .plus else none := by
  let M := scalarMacro (Q := Q) F (lib 1).inputTape
  let T := trackTable M.alphabet M.table
  let vs := RoutingISA.CompactFrame.pack w (FiniteScalarRounds.stream F c)
  have hp : Positive T := scalar_rows _
  rw [combine,ite_eq_left rfl]
  change (TeamPrivateCall.evaluate T fuel M.start (M.initial vs) bs).map _ = _
  cases bs with
  | cons b bs => rw [nonempty_rejected T hp]; rfl
  | nil =>
    let ew := rightReturn (Q := Q) (lib 1).inputTape (FiniteScalarRounds.result F)
    let E : TeamRAM.Event w := ⟨.burst 0 vs.length,vs,[],.plus⟩
    have hr := scalar_return F lib (fun _ _ _ _ => 1) c hw E fuel rfl budget
    change FieldSelect.nativeReturn M.table M.alphabet.blank ew fuel M.start
      (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits vs)) [] = some _ at hr
    have ht := (FieldProcessor.trackReturn_eq M ew fuel M.start
      (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits vs)) []).trans hr
    obtain ⟨u,h⟩ := positive_halt T hp _ fuel M.start (M.initial vs) _ ht
    rw [h]
    rfl

/-- The actual library passed to the finite team instruction at slot one. -/
theorem macro_one (F : Type*) [Field F] [Fintype F]
    (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth) (c : FiniteScalarRounds.Index F → Fin d → Bool)
    (hw : 0<w) (fuel : ℕ) (budget : 2*d*Fintype.card F < fuel) (bs : List Bool) :
    TeamSiteEvents.macros (combine F lib) fuel 1 (RoutingISA.CompactFrame.pack w (FiniteScalarRounds.stream F c)) bs =
      if bs.isEmpty then some .plus else none :=
  scalar_eval F lib c hw fuel budget bs

end FiniteScalarLibrary

end BorderVNP
end Computability
end OAI
end
