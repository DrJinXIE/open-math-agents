-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0210x3
import OAI.Fused.B0194x2
import OAI.Fused.B0210x2
import OAI.Fused.B0209x2

-- SOURCE OAI.Computability.BorderVNP.FiniteScalarMacro
section
/-! # Native field output from binary multiplicity reports

A single symbol tape scans little-endian exponents for the fixed list of field
elements. Each exponent digit is preceded by a one bit and each exponent ends
with a zero bit. The finite control squares its current base and accumulates
the product. Thus a single deterministic team private call can return the
field value even outside its prime subfield.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldScalar

open TeamPrivateTape TeamPrivateValue
open scoped BigOperators

/-- Control label for dispatching a fixed field position or scanning its exponent. -/
inductive State (k : ℕ) where
  | visit (remaining : Fin (k+1)) (acc : Fin k)
  | tag (idx base acc : Fin k)
  | bit (idx base acc : Fin k)
  deriving DecidableEq, Fintype

variable (F : Type*) [Field F] [Fintype F]
/-- An ordinal in the fixed enumeration of the coefficient field. -/
abbrev Index (F : Type*) [Fintype F] := Fin (Fintype.card F)
private noncomputable abbrev index (v : F) : Index F := Fintype.equivFin F v
private noncomputable abbrev val (i : Index F) : F := (Fintype.equivFin F).symm i

private def step (next : State (Fintype.card F)) (sym : Fin 1 → Option Bool) (right : Bool) :
    TapeChoice (State (Fintype.card F)) (Option Bool) 1 :=
  .one ⟨next,sym,fun _ => if right then some true else none⟩

/-- The finite native symbol table, with no private guesses. -/
noncomputable def table : TapeTable (State (Fintype.card F)) (Option Bool) 1
  | .visit j a, sym => if h : j.val = 0 then .halt true false else
      let i : Index F := ⟨j.val-1,by have := j.isLt; omega⟩
      step F (.tag i i a) sym false
  | .tag i b a, sym => match sym 0 with
    | none => .halt false false
    | some false => step F (.visit i.castSucc a) sym true
    | some true => step F (.bit i b a) sym true
  | .bit i b a, sym => match sym 0 with
    | none => .halt false false
    | some use => step F (.tag i (index F ((val F b)^2))
        (if use then index F (val F a * val F b) else a)) sym true

/-- Only a successful end of the field-position loop returns its accumulated scalar. -/
noncomputable def output : FieldSelect.Return (State (Fintype.card F)) (Option Bool) F 1
  | .visit _ a, _, _ => val F a
  | _, _, _ => 0

/-- The common fixed team private routine, with one input tape and three symbol tracks. -/
noncomputable def routine : TeamSite.Macro (State (Fintype.card F)) (Option Bool) 1 (Fintype.card (Option Bool)) :=
  ⟨Alphabet.ofFintype none,some,0,table F,.visit (Fin.last _) (index F 1)⟩

/-- Delimit all the digits of a single exponent; the resulting bits can be
concatenated and padded to whole addressed RAM words. -/
def encode : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: encode bs

/-- Exactly two payload bits per digit and one end marker. -/
theorem encode_length (bs : List Bool) : (encode bs).length = 2*bs.length+1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [encode,ih]; omega

/-- Tape contents at the current input head. All already-scanned cells stay behind it. -/
private def view (left : List (Option Bool)) (xs : List Bool) : Fin 1 → SymbolTape (Option Bool) :=
  fun _ => ⟨left,(xs.map some).head?.getD none,(xs.map some).tail⟩

omit [Field F] in
private theorem stay_view (q : State (Fintype.card F)) (left : List (Option Bool)) (xs : List Bool) :
    (⟨q,fun i => (view left xs i).head,fun _ => none⟩ : TapeCommand _ _ _).apply none (view left xs) =
      view left xs := rfl

private theorem read_value (i : Index F) (bs extra : List Bool) (left : List (Option Bool))
    (a b : F) (fuel : ℕ) (choices : List Bool) :
    FieldSelect.nativeReturn (table F) none (output F) (2*bs.length+1+fuel) (.tag i (index F b) (index F a))
      (view left (encode bs ++ extra)) choices =
    FieldSelect.nativeReturn (table F) none (output F) fuel (.visit i.castSucc (index F (a*b^FieldPowers.digits bs)))
      (view ((encode bs).reverse.map some ++ left) extra) choices := by
  induction bs generalizing a b left with
  | nil =>
    rw [show 2*List.length ([] : List Bool)+1+fuel = fuel+1 by simp; omega]
    simp only [encode,List.cons_append,List.nil_append,FieldSelect.nativeReturn,table,view,step,List.map_cons,
      List.head?_cons,Option.getD_some,ite_true,FieldPowers.digits,pow_zero,mul_one,List.reverse_cons,
      List.reverse_nil,List.map_nil,List.nil_append]
    rfl
  | cons use bs ih =>
    rw [show 2*(use::bs).length+1+fuel = (2*bs.length+1+fuel)+1+1 by simp; omega]
    simp only [encode,List.cons_append,FieldSelect.nativeReturn,table,step,view,List.map_cons,List.head?_cons,
      Option.getD_some,ite_true,Equiv.symm_apply_apply]
    change FieldSelect.nativeReturn (table F) none (output F) (2*bs.length+1+fuel) (.tag i (index F (b^2)) (if use then index F (a*b) else index F a))
      (view (some use::some true::left) (encode bs++extra)) choices = _
    have power : (if use then a*b else a)*(b^2)^FieldPowers.digits bs = a*b^FieldPowers.digits (use::bs) := by
      cases use <;> simp [FieldPowers.digits,pow_add,pow_mul,mul_assoc]
    have lab : (if use then index F (a*b) else index F a) = index F (if use then a*b else a) := by cases use <;> rfl
    rw [lab,ih,power]
    simp only [List.reverse_cons,List.map_append,List.append_assoc]
    rfl

/-- Data and exact native time for a finite prefix of the field-position loop,
enumerated from the highest numbered position down. -/
def packet (counts : Index F → List Bool) : (j : ℕ) → j ≤ Fintype.card F → List Bool
  | 0, _ => []
  | j+1, h => encode (counts ⟨j,by omega⟩) ++ packet counts j (by omega)

private theorem visit_value (counts : Index F → List Bool) (j : ℕ) (hj : j ≤ Fintype.card F)
    (left : List (Option Bool)) (pad : List Bool) (a : F) (slack : ℕ) (choices : List Bool) :
    FieldSelect.nativeReturn (table F) none (output F) ((packet F counts j hj).length+j+1+slack)
      (.visit ⟨j,by omega⟩ (index F a)) (view left (packet F counts j hj ++ pad)) choices =
      if choices.isEmpty then some (a * ∏ i : Fin j, val F (i.castLE hj)^FieldPowers.digits (counts (i.castLE hj))) else none := by
  induction j generalizing a left with
  | zero =>
    simp only [packet,List.length_nil,zero_add,List.nil_append]
    rw [show 1+slack=slack+1 by omega]
    simp [FieldSelect.nativeReturn,table,output,index,val]
  | succ j ih =>
    let i : Index F := ⟨j,by omega⟩
    let prev : j ≤ Fintype.card F := by omega
    let bs := counts i
    let rest := packet F counts j prev
    let fuel := rest.length+j+1+slack
    change FieldSelect.nativeReturn (table F) none (output F) ((encode bs ++ rest).length+(j+1)+1+slack)
      (.visit i.succ (index F a)) (view left ((encode bs ++ rest)++pad)) choices = _
    rw [show (encode bs++rest).length+(j+1)+1+slack = (2*bs.length+1+fuel)+1 by rw [List.length_append,encode_length]; dsimp [fuel]; omega]
    simp only [FieldSelect.nativeReturn,table,Fin.val_succ,Nat.succ_ne_zero,dite_false,Nat.add_sub_cancel,
      step,Bool.false_eq_true,ite_false,stay_view,List.append_assoc,Fin.eta]
    rw [show i = index F (val F i) from ((Fintype.equivFin F).apply_symm_apply i).symm] at ⊢
    rw [read_value]
    simp only [index,val,Equiv.apply_symm_apply]
    change FieldSelect.nativeReturn (table F) none (output F) ((packet F counts j prev).length+j+1+slack)
      (.visit ⟨j,by omega⟩ (index F (a*val F i^FieldPowers.digits bs))) (view _ (packet F counts j prev++pad)) choices = _
    rw [ih,Fin.prod_univ_castSucc]
    by_cases hh : choices.isEmpty
    · simp only [hh,ite_true,Option.some.injEq]
      let z := ∏ k : Fin j, val F (k.castLE prev)^FieldPowers.digits (counts (k.castLE prev))
      change a * val F i ^ FieldPowers.digits bs * z = a * (z * val F i ^ FieldPowers.digits bs)
      rw [mul_assoc,mul_comm (val F i^FieldPowers.digits bs) z]
    · simp [hh]

/-- On its literal, whole-word-padded private input the field routine has one
choice string and returns the true product, in time linear in the payload. -/
theorem native_value (counts : Index F → List Bool) (pad : List Bool) (slack : ℕ) (choices : List Bool) :
    let raw := packet F counts (Fintype.card F) le_rfl
    FieldSelect.nativeReturn (routine F).table (routine F).alphabet.blank (output F)
      (raw.length+Fintype.card F+1+slack) (routine F).start (input none some 0 (raw++pad)) choices =
      if choices.isEmpty then some (∏ i, val F i ^ FieldPowers.digits (counts i)) else none := by
  intro raw
  have he : input none some (0 : Fin 1) (raw++pad) = view [] (raw++pad) := by
    funext i
    have hi : i=0 := Subsingleton.elim ..
    simp [input,view,hi]
  rw [he]
  have h := visit_value F counts (Fintype.card F) le_rfl [] pad 1 slack choices
  have idx : (⟨Fintype.card F,by omega⟩ : Fin (Fintype.card F+1)) = Fin.last _ := Fin.ext rfl
  rw [idx] at h
  simpa only [routine,Alphabet.ofFintype,raw,one_mul,Fin.castLE_refl] using h

/-- Number of class dispatch steps still possible. Each non-dispatch step
consumes one input bit or stops immediately at the blank. -/
def remaining {k : ℕ} : State k → ℕ
  | .visit j _ => j.val
  | .tag i _ _ | .bit i _ _ => i.val

private theorem bounded_view (fuel : ℕ) (q : State (Fintype.card F))
    (left : List (Option Bool)) (xs : List Bool) (budget : xs.length + remaining q < fuel) :
    TapeStops (table F) none fuel q (view left xs) := by
  induction fuel generalizing q left xs with
  | zero => omega
  | succ fuel ih =>
    cases q with
    | visit j a =>
      by_cases h : j.val = 0
      · simp [TapeStops,table,h]
      · simp only [TapeStops,table,h,dite_false,step,Bool.false_eq_true,ite_false,stay_view]
        apply ih
        simp only [remaining] at budget ⊢
        omega
    | tag i b a =>
      cases xs with
      | nil => simp [TapeStops,table,view]
      | cons x xs =>
        cases x <;> simp only [TapeStops,table,view,List.map_cons,List.head?_cons,Option.getD_some,
          step,ite_true] <;> apply ih _ (some _::left) xs <;> simp only [List.length_cons,remaining,Fin.val_castSucc] at budget ⊢ <;> omega
    | bit i b a =>
      cases xs with
      | nil => simp [TapeStops,table,view]
      | cons x xs =>
        simp only [TapeStops,table,view,List.map_cons,List.head?_cons,Option.getD_some,step,ite_true]
        apply ih _ (some x::left) xs
        simp only [List.length_cons,remaining] at budget ⊢
        omega

/-- Every raw input burst, including a malformed exponent record, halts within
one transition per input bit plus a fixed number of class dispatches. -/
theorem bounded {w : ℕ} (vs : List (VPVNP.BurstRAM.Word w)) (fuel : ℕ)
    (fits : (TeamPrivateCall.inputBits vs).length + Fintype.card F < fuel) :
    (routine F).bounded fuel vs := by
  let xs := TeamPrivateCall.inputBits vs
  have he : input none some (0 : Fin 1) xs = view [] xs := by
    funext i
    have hi : i=0 := Subsingleton.elim ..
    simp [input,view,hi]
  change TapeStops (table F) none fuel (.visit (Fin.last _) (index F 1)) (input none some 0 xs)
  rw [he]
  exact bounded_view F fuel _ [] xs fits

omit [Field F] in
/-- If every reported scalar count has the same bit width, the entire encoded
argument length is linear in that width at fixed field, even with zero scalars. -/
theorem packet_length (counts : Index F → List Bool) (w : ℕ) (h : ∀ i, (counts i).length = w) :
    ∀ j (hj : j ≤ Fintype.card F), (packet F counts j hj).length = j*(2*w+1) := by
  intro j
  induction j with
  | zero => intro _; simp [packet]
  | succ j ih => intro hj; rw [packet,List.length_append,encode_length,h,ih]; ring

end FieldScalar

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteEvents
section
/-! # Exact choice streams for the signed processor's instruction events

The physical processor guesses a previous word from high bit to low bit. It consumes
all consecutive old words before taking an instruction or private routine's own
choices. The decoder below realizes this order, including for zero-length bursts
and zero-weight private halts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteEvents

open VPVNP RAMTape BurstRAM TeamSiteChoices TeamPrivateTape

variable {Q Γ : Type} {w p r a m g d : ℕ}

/-- Whether a finite list is the initial segment consumed from the given supply. -/
def Prefix (s : Supply) (bs : List Bool) : Prop := takeBits s bs.length = bs

theorem prefix_nil (s : Supply) : Prefix s [] := rfl

@[simp] theorem prefix_cons_iff (s : Supply) (b : Bool) (bs : List Bool) :
    Prefix s (b::bs) ↔ s 0 = b ∧ Prefix (drop s 1) bs := by
  simp only [Prefix, List.length_cons, prefix_succ, List.cons.injEq]

/-- Split the branch supply at the end of an encoded segment. -/
theorem prefix_append (s : Supply) (x y : List Bool) :
    Prefix s (x ++ y) ↔ Prefix s x ∧ Prefix (drop s x.length) y := by
  simp only [Prefix, List.length_append, prefix_add]
  exact ⟨fun h => List.append_inj h (prefix_length s _), fun ⟨hx,hy⟩ => congrArg₂ List.append hx hy⟩

/-- Decode one fixed-width word in the actual order of the nondeterministic rows. -/
def readWord (w : ℕ) (s : Supply) : Word w :=
  ⟨TapeWord.value (takeBits s w).reverse, by
    simpa only [List.length_reverse, prefix_length] using TapeWord.value_lt (takeBits s w).reverse⟩

@[simp] theorem readWord_bits (s : Supply) :
    (wordBits (readWord w s)).reverse = takeBits s w := by
  have eq : wordBits (readWord w s) = (takeBits s w).reverse := TapeWord.eq_of_length_value
    (by simp) (TapeWord.value_wordBits _)
  simp [eq]

/-- Decode a consecutive sequence of probe guesses, including the empty sequence. -/
def readWords (w : ℕ) : ℕ → Supply → List (Word w)
  | 0, _ => []
  | q+1, s => readWord w s :: readWords w q (drop s w)

@[simp] theorem readWords_length (s : Supply) (q : ℕ) : (readWords w q s).length = q := by
  induction q generalizing s <;> simp [readWords, *]

/-- Each word occupies exactly its advertised width on the physical branch stream. -/
theorem choices_length (vs : List (Word w)) : (TeamBurstProbe.choices vs).length = vs.length*w := by
  induction vs with
  | nil => simp [TeamBurstProbe.choices]
  | cons v vs ih =>
    change ((wordBits v).reverse ++ TeamBurstProbe.choices vs).length = (vs.length+1)*w
    simp only [List.length_append, List.length_reverse, length_wordBits, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Reading words consumes exactly the physical guess prefix. -/
theorem readWords_prefix (s : Supply) (q : ℕ) : Prefix s (TeamBurstProbe.choices (readWords w q s)) := by
  induction q generalizing s with
  | zero => rfl
  | succ q ih =>
    rw [readWords, TeamBurstProbe.choices, List.flatMap_cons, prefix_append]
    constructor
    · simp only [Prefix, readWord_bits, prefix_length]
    · change Prefix (drop s (wordBits (readWord w s)).reverse.length) (TeamBurstProbe.choices _)
      simpa only [List.length_reverse, length_wordBits] using ih (drop s w)

/-- A well-sized list of claimed words is uniquely determined by its encoded prefix. -/
theorem readWords_eq (s : Supply) (vs : List (Word w)) (h : Prefix s (TeamBurstProbe.choices vs)) :
    readWords w vs.length s = vs := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨head, tail⟩ := (prefix_append s (wordBits v).reverse (TeamBurstProbe.choices vs)).mp h
    have bits : (wordBits (readWord w s)).reverse = (wordBits v).reverse := by
      simpa only [readWord_bits, Prefix, List.length_reverse, length_wordBits] using head
    have eq : readWord w s = v := by
      apply Fin.ext
      simpa only [List.reverse_reverse, TapeWord.value_wordBits] using
        congrArg TapeWord.value (congrArg List.reverse bits)
    rw [List.length_cons, readWords, eq, ih (drop s w) (by simpa only [List.length_reverse, length_wordBits] using tail)]

/-- Run a private table on a supply, collecting only the bits at actual choice rows. -/
def readPrivate (P : Table Q d) : ℕ → Q → (Fin d → Track) → Supply →
    Option (List Bool × Option Bool × (Fin d → Track))
  | 0, _, _, _ => none
  | fuel+1, q, t, s => match P q (heads t) with
    | .halt accept neg => some ([], if accept then some neg else none, t)
    | .one c => readPrivate P fuel c.next (c.apply t) s
    | .two l r =>
      let b := s 0
      let c := if b then r else l
      (readPrivate P fuel c.next (c.apply t) (drop s 1)).map (fun z => (b :: z.1, z.2))

/-- The supply evaluator follows exactly the finite native path, with no surplus
or missing choice allowed. This also covers rejecting private halts. -/
theorem readPrivate_iff (P : Table Q d) (fuel : ℕ) (q : Q) (t : Fin d → Track)
    (s : Supply) (bs : List Bool) (out : Option Bool) (u : Fin d → Track) :
    readPrivate P fuel q t s = some (bs,out,u) ↔
      TeamPrivateCall.evaluate P fuel q t bs = some (out,u) ∧ Prefix s bs := by
  induction fuel generalizing q t bs s with
  | zero => simp [readPrivate, TeamPrivateCall.evaluate]
  | succ fuel ih =>
    cases h : P q (heads t) with
    | halt acc neg =>
      cases bs <;> simp [readPrivate, TeamPrivateCall.evaluate, h, prefix_nil]
    | one c => simpa [readPrivate, TeamPrivateCall.evaluate, h] using ih c.next (c.apply t) s bs
    | two l r =>
      cases bs with
      | nil => simp [readPrivate, TeamPrivateCall.evaluate, h, Option.map_eq_some_iff]
      | cons b bs =>
        by_cases hb : s 0 = b
        · simp only [readPrivate, TeamPrivateCall.evaluate, h, hb, prefix_cons_iff, true_and]
          rw [Option.map_eq_some_iff]
          constructor
          · rintro ⟨⟨cs,z,v⟩, he, heq⟩
            obtain ⟨rfl,rfl,rfl⟩ : cs = bs ∧ z = out ∧ v = u := by simpa using heq
            exact (ih ..).mp he
          · intro he; exact ⟨(bs,out,u), (ih ..).mpr he, rfl⟩
        · simp [readPrivate, TeamPrivateCall.evaluate, h, hb, Option.map_eq_some_iff]

/-- The native signed macros appearing in the instruction model. -/
noncomputable def macros (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ) : TeamOpcode.Macros w a :=
  fun j => (lib j).eval fuel

/-- Instruction-level branch prefix after reading every guessed word. -/
noncomputable def branches (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (out : TeamOpcode.Exit p r a) (vs : List (Word w)) (s : Supply) : Option (List Bool) :=
  match out with
  | .native (.choose ..) => some [s 0]
  | .call j .. =>
    let M := lib j
    (readPrivate (trackTable M.alphabet M.table) fuel M.start (M.initial vs) s).map Prod.fst
  | _ => some []

/-- Number of old-word guesses required by a fetched action. -/
def probes : TeamTranscript.Action (Word w) → ℕ
  | .ordinary none => 0
  | .ordinary (some _) => 1
  | .burst _ q => q

/-- A generated event and its successor architectural state. -/
structure Next (w p r : ℕ) where
  /-- Full external action, claimed previous words, native choices and returned sign. -/
  event : TeamRAM.Event w
  /-- Architectural continuation selected by this instruction. -/
  state : TeamOpcode.State w p r

/-- Concatenate the processor's word-guess choices and the instruction's native choices. -/
def Next.bits (z : Next w p r) := TeamBurstProbe.choices z.event.old ++ z.event.choices

/-- Decode the actual signed RAM event on a branch supply. The cap and address range
are checked before any guess. Native halts and invalid instructions have no event. -/
noncomputable def generate (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (s : Supply) : Option (Next w p r) := do
  let i := out.action (macros lib fuel) bank
  let act ← i.action
  guard (act.extra ≤ cap)
  let vs := readWords w (probes act) s
  let bs ← branches lib fuel out vs (drop s (probes act * w))
  let (next, sign) ← i.advance bs vs
  return ⟨⟨act, vs, bs, sign⟩, next⟩


/-- The external action fixes the number of old words of every enabled transition. -/
theorem old_length {S : Type*} {i : TeamRAM.Instr w S} {act bs vs t sg}
    (action : i.action = some act) (adv : i.advance bs vs = some (t, sg)) :
    vs.length = probes act := by
  cases i with
  | accept | reject => contradiction
  | localStep | choose | load | store =>
    obtain rfl := Option.some.inj action
    rcases vs with _ | ⟨v, _ | ⟨u,vs⟩⟩ <;> rcases bs with _ | ⟨b, _ | ⟨c,bs⟩⟩ <;>
      first | rfl | contradiction
  | call addr q run next =>
    by_cases h : addr.val+q ≤ 2^w
    · obtain rfl : TeamTranscript.Action.burst addr.val q = act := by simpa [TeamRAM.Instr.action,h] using action
      by_contra hq
      change vs.length ≠ q at hq
      simp [TeamRAM.Instr.advance, hq] at adv
    · simp [TeamRAM.Instr.action,h] at action

private theorem private_branches_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (j : Fin a) (addr len : Fin r) (pc : Fin p) (vs : List (Word w)) (s : Supply) (bs : List Bool) :
    branches lib fuel (.call j addr len pc) vs s = some bs ↔
      (∃ sign, (lib j).eval fuel vs bs = some sign) ∧ Prefix s bs := by
  change ((readPrivate _ _ _ _ _).map Prod.fst = some _) ↔ _
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨cs,out,u⟩, hr, rfl⟩
    obtain ⟨he,hp⟩ := (readPrivate_iff ..).mp hr
    exact ⟨⟨TeamPrivateCall.sign out, by simp [TeamSite.Macro.eval,he]⟩,hp⟩
  · rintro ⟨⟨sign, he⟩, hp⟩
    obtain ⟨⟨out,u⟩,hr,_⟩ := Option.map_eq_some_iff.mp he
    exact ⟨(bs,out,u), (readPrivate_iff ..).mpr ⟨hr,hp⟩,rfl⟩

private theorem branches_prefix (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (out : TeamOpcode.Exit p r a) (vs : List (Word w)) (s : Supply) (bs : List Bool)
    (h : branches lib fuel out vs s = some bs) : Prefix s bs := by
  cases out with
  | sign => obtain rfl := Option.some.inj h; rfl
  | call j addr len pc => exact ((private_branches_iff ..).mp h).2
  | native cb =>
    cases cb <;> obtain rfl := Option.some.inj h <;> rfl

private theorem branches_of_advance (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (vs : List (Word w))
    (s : Supply) (bs : List Bool) {t sg}
    (ha : (out.action (macros lib fuel) bank).advance bs vs = some (t,sg))
    (hp : Prefix s bs) : branches lib fuel out vs s = some bs := by
  cases out with
  | call j addr len pc =>
    apply (private_branches_iff ..).mpr
    change (if vs.length = _ then ((lib j).eval fuel vs bs).map _ else none) = some (t,sg) at ha
    split at ha
    · obtain ⟨z,he,_⟩ := Option.map_eq_some_iff.mp ha
      exact ⟨⟨z,he⟩,hp⟩
    · contradiction
  | sign =>
    cases bs <;> first | rfl | contradiction
  | native cb =>
    cases cb with
    | choose =>
      rcases bs with _ | ⟨b, _ | ⟨c,bs⟩⟩
      · contradiction
      · change some [s 0] = some [b]
        rw [(prefix_cons_iff ..).mp hp |>.1]
      · contradiction
    | next | read | write | accept | reject | returnState =>
      cases bs <;> first | rfl | contradiction

/-- A successful event follows the fetched transition and the exact physical choice
prefix. Conversely each event with those properties is the decoder's unique result. -/
theorem generate_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (s : Supply) (z : Next w p r) :
    generate lib fuel cap bank out s = some z ↔
      (out.action (macros lib fuel) bank).action = some z.event.action ∧
      (out.action (macros lib fuel) bank).advance z.event.choices z.event.old = some (z.state,z.event.sign) ∧
      z.event.action.extra ≤ cap ∧ Prefix s z.bits := by
  constructor
  · intro hg
    simp only [generate, bind, Option.bind_eq_some_iff] at hg
    obtain ⟨act,ha,u,guardOk,bs,hb,⟨t,sg⟩,hn,hz⟩ := hg
    have hc : act.extra ≤ cap := by by_contra h; simp [h] at guardOk
    obtain rfl := Option.some.inj hz
    refine ⟨ha,hn,hc,(prefix_append ..).mpr ⟨readWords_prefix ..,?_⟩⟩
    simpa only [choices_length, readWords_length] using branches_prefix lib fuel out _ _ bs hb
  · rintro ⟨ha,hn,hc,hp⟩
    obtain ⟨hw,hb⟩ := (prefix_append ..).mp hp
    have hl := old_length ha hn
    have hv : readWords w (probes z.event.action) s = z.event.old := hl ▸ readWords_eq s z.event.old hw
    have hb' := branches_of_advance lib fuel bank out z.event.old
      (drop s (probes z.event.action * w)) z.event.choices hn (by simpa only [choices_length, hl] using hb)
    rcases z with ⟨⟨act,vs,bs,sg⟩,t⟩
    simp only at ha hn hc hv hb'
    simp [generate, ha, hc, hv, hb', hn]

/-- Any locally valid event within the burst cap can be replayed with its own finite
choice list as a prefix; the extension contributes no extra choices. -/
theorem generate_extend (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (z : Next w p r)
    (act : (out.action (macros lib fuel) bank).action = some z.event.action)
    (adv : (out.action (macros lib fuel) bank).advance z.event.choices z.event.old = some (z.state,z.event.sign))
    (bounded : z.event.action.extra ≤ cap) :
    generate lib fuel cap bank out (extend z.bits) = some z :=
  (generate_iff ..).mpr ⟨act,adv,bounded,prefix_extend _⟩


/-- For an admissibly clocked private machine, a call produces an event on every
supply exactly when both its size and its address interval pass the physical checks. -/
theorem call_isSome_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (j : Fin a) (addr len : Fin r) (pc : Fin p) (s : Supply)
    (bound : (bank.reg len).val ≤ cap → (bank.reg addr).val + (bank.reg len).val ≤ 2^w →
      (lib j).bounded fuel (readWords w (bank.reg len).val s)) :
    (generate lib fuel cap bank (.call j addr len pc) s).isSome ↔
      (bank.reg len).val ≤ cap ∧ (bank.reg addr).val + (bank.reg len).val ≤ 2^w := by
  let q := (bank.reg len).val
  let x := (bank.reg addr).val
  let vs := readWords w q s
  let rest := drop s (q*w)
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨ha,_,hc,_⟩ := (generate_iff ..).mp hz
    change (if x+q ≤ 2^w then some (.burst x q) else none) = some z.event.action at ha
    split at ha
    · rename_i valid
      rw [← Option.some.inj ha] at hc
      exact ⟨hc,valid⟩
    · contradiction
  · rintro ⟨hq,hx⟩
    obtain ⟨b,n,_,_,out,u,_,he⟩ := (lib j).prefix_run vs (bound hq hx) rest
    let bs := takeBits rest b
    let sg := TeamPrivateCall.sign out
    let event : TeamRAM.Event w := ⟨.burst x q,vs,bs,sg⟩
    refine ⟨⟨event, ⟨pc, bank.reg⟩⟩,(generate_iff ..).mpr ⟨?_,?_,hq,?_⟩⟩
    · change (if x+q ≤ 2^w then some (TeamTranscript.Action.burst (Word := Word w) x q) else none) = some (.burst x q)
      exact ite_eq_left hx
    · change (if vs.length = q then ((lib j).eval fuel vs bs).map _ else none) = _
      simp only [show vs.length = q from readWords_length .., ↓reduceIte]
      rw [show (lib j).eval fuel vs bs = some sg from he]; rfl
    · apply (prefix_append ..).mpr
      refine ⟨readWords_prefix ..,?_⟩
      change Prefix (drop s (TeamBurstProbe.choices vs).length) bs
      simp only [Prefix, bs, prefix_length, choices_length, vs, readWords_length, rest]

/-- An ordinary instruction produces an event precisely when it admits an external action;
invalid and terminal callbacks consume no event choices. -/
theorem native_isSome_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (cb : ISA.Callback p r) (s : Supply) :
    (generate lib fuel cap bank (.native cb) s).isSome ↔
      ((TeamOpcode.Exit.native cb).action (macros lib fuel) bank).action.isSome := by
  cases cb <;> simp [generate, TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action,
    TeamRAM.Instr.action, TeamRAM.Instr.advance, TeamTranscript.Action.extra, probes, readWords, branches]

/-- Any reachable clocked macro gets an event whenever the fetched action exists and
its extra charge fits the cap. The test applies equally to every supplied choice stream. -/
theorem generate_isSome_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (s : Supply)
    (bound : ∀ j vs, vs.length ≤ cap → (lib j).bounded fuel (vs : List (Word w))) :
    (generate lib fuel cap bank out s).isSome ↔
      ∃ act, (out.action (macros lib fuel) bank).action = some act ∧ act.extra ≤ cap := by
  cases out with
  | call j addr len pc =>
    rw [call_isSome_iff lib fuel cap bank j addr len pc s (fun h _ => bound _ _ (by simpa using h))]
    by_cases h : (bank.reg addr).val + (bank.reg len).val ≤ 2^w <;>
      simp [TeamOpcode.Exit.action, TeamRAM.Instr.action, TeamTranscript.Action.extra,h]
  | sign =>
    simp [generate, TeamOpcode.Exit.action, TeamRAM.Instr.action, TeamRAM.Instr.advance,
      TeamTranscript.Action.extra, probes, readWords, branches]
  | native cb =>
    rw [native_isSome_iff]
    cases cb <;> simp [TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action,
      TeamRAM.Instr.action, TeamTranscript.Action.extra]

end TeamSiteEvents

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteWitness
section
/-! # Recovering the unique finite choice prefix from a physical terminal witness

The RAM can be followed on any infinite branch supply. The deterministic replay
of a finite site witness is unaffected by appending unused choices. Two terminal
witnesses which start on prefixes of the same supply therefore have exactly the
same consumed bits, physical time, control and final stacks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteWitness

open VPVNP.RAMTape TeamPrivateFragment TeamSiteChoices TeamSiteEvents
open TeamContraction.Replay (terminal_unique)

variable {K Q : Type} [DecidableEq K]

/-- Extending a choice list changes neither the instruction sequence nor any stack,
and the added bits all survive into the returned suffix. -/
theorem append_choices {C : StackCode K Q} {n q choices s t rest out}
    (h : StackRuns (replay C) n (q,choices) s (t,rest) out) (xs : List Bool) :
    StackRuns (replay C) n (q,choices++xs) s (t,rest++xs) out := by
  let labels (z : Q × List Bool) := (z.1, z.2++xs)
  have lifted := h.lift id Function.injective_id labels s (target := replay C) (by
    rintro ⟨q,bs⟩ hc
    rw [replay, replay]
    cases row : C q with
    | choose l r =>
      cases bs with
      | nil => simp [replay,row] at hc
      | cons b tail => simp only [labels,List.cons_append,StackOp.rename]
    | _ => simp [labels,StackOp.rename,Function.comp_def])
  have eq (v : Stacks K) : installStacks id s v = v := funext fun u => installStacks_at Function.injective_id ..
  simpa only [labels,eq] using lifted

private theorem extension (u : Supply) (xs : List Bool) (hp : Prefix u xs) {n : ℕ} (hn : xs.length ≤ n) :
    xs ++ takeBits (drop u xs.length) (n-xs.length) = takeBits u n := by
  rw [← show takeBits u xs.length = xs from hp, prefix_length, ← prefix_add]
  congr 1; omega

/-- Successful or rejecting genuine halts reached on one infinite choice supply consume
the same finite prefix. The outputs, actual elapsed time and entire banks agree. -/
theorem prefix_unique {C : StackCode K Q} (supply : Supply) {x y : List Bool}
    (hx : Prefix supply x) (hy : Prefix supply y) {q s q₁ s₁ q₂ s₂ m n a b}
    (rx : StackRuns (replay C) m (q,x) s (q₁,[]) s₁)
    (ry : StackRuns (replay C) n (q,y) s (q₂,[]) s₂) (h₁ : C q₁ = .halt a) (h₂ : C q₂ = .halt b) :
    x = y ∧ m = n ∧ q₁ = q₂ ∧ s₁ = s₂ := by
  let N := max x.length y.length
  let xx := takeBits (drop supply x.length) (N-x.length)
  let yy := takeBits (drop supply y.length) (N-y.length)
  have one := append_choices rx xx
  have two := append_choices ry yy
  rw [show x++xx = takeBits supply N from extension supply x hx (le_max_left ..)] at one
  rw [show y++yy = takeBits supply N from extension supply y hy (le_max_right ..)] at two
  have halt₁ : replay C (q₁, []++xx) = .halt a := by simp [replay, h₁, StackOp.rename]
  have halt₂ : replay C (q₂, []++yy) = .halt b := by simp [replay, h₂, StackOp.rename]
  obtain ⟨time, labels, bank⟩ := terminal_unique one two halt₁ halt₂
  obtain ⟨controls,suffix⟩ := Prod.mk.inj labels
  have hl := congrArg List.length suffix
  simp only [List.nil_append,xx,yy,prefix_length] at hl
  have len : x.length = y.length := by have h := le_max_left x.length y.length; have h' := le_max_right x.length y.length; dsimp [N] at hl; omega
  exact ⟨hx.symm.trans (len ▸ hy), time, controls, bank⟩

end TeamSiteWitness

end BorderVNP
end Computability
end OAI
end
