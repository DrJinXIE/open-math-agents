-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.VPVNP.RAMTapeSortGather
import OAI.Computability.VPVNP.RAMTapeSuccessorRecord
import OAI.Fused.B0134
import OAI.Fused.B0074x0
import OAI.Fused.B0138
import OAI.Fused.B0137
import OAI.Fused.B0015x3
import Mathlib.Tactic.DeriveFintype

-- SOURCE OAI.Computability.VPVNP.RAMTapeSortGatherPreserve
section
/-! # Indexed sort lookup preserving the row counter

Copy the live row tally into the gather routine's private offset register
before fetching the record. The gather's width scratch is free during this
copy, and the original row tally is available to the next row instruction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortGather

variable {K : Type}

/-- Copy the live unary row index into private scratch before fetching the record, preserving
the caller's index for the next operation. -/
def fetchPreserving (ports : Port → K) (index : K) : FiniteRoutine K :=
  (SuccessorFields.prependCopy index (ports .offset) (ports .widthBack)).followedBy
    (fetch.onPorts ports)

variable [DecidableEq K]

theorem fetchPreserving_runs (ports : Port → K) (hp : Function.Injective ports) (index : K)
    (hdist : ∀ j, index ≠ ports j) (w i : ℕ) (s : Stacks K) (pre data tail : List Bool)
    (hpre : pre.length = i*(5*w)) (hdata : data.length = 5*w)
    (hb : s (ports .block) = pre ++ data ++ tail) (hi : s index = List.replicate i true)
    (ho : s (ports .offset) = []) (hw : s (ports .width) = List.replicate w true)
    (ht : s (ports .widthBack) = []) (hs : s (ports .saved) = []) (hr : s (ports .recordBack) = []) :
    (fetchPreserving ports index).Runs (5*i+2 + cost i w) s
      (Function.update s (ports .output) (data++s (ports .output))) := by
  let m := Function.update s (ports .offset) (List.replicate i true)
  have copy := SuccessorFields.prependCopy_runs index (ports .offset) (ports .widthBack)
    (hdist _) (hdist _) (hp.ne (by decide)) s ht
  rw [hi, ho, List.append_nil, List.length_replicate] at copy
  have neq (p : Port) (h : p ≠ .offset) : m (ports p) = s (ports p) :=
    Function.update_of_ne (hp.ne h) ..
  have run := fetch_runs w i (m ∘ ports) pre data tail hpre hdata
    ((neq _ (by decide)).trans hb) (Function.update_self ..) ((neq _ (by decide)).trans hw)
    ((neq _ (by decide)).trans ht) ((neq _ (by decide)).trans hs) ((neq _ (by decide)).trans hr)
  have lifted : (fetch.onPorts ports).Runs (cost i w) m
      (Function.update s (ports .output) (data++s (ports .output))) := by
    apply fetch.runs_onPorts_framed hp run (fun _ => rfl)
    · intro j
      cases j <;> simp [m, Function.comp_def, hp.eq_iff, ho]
    · intro j hj
      simp [m, Ne.symm (hj .output), Ne.symm (hj .offset)]
  exact FiniteRoutine.Runs.followedBy copy lifted

end RAMTape.SortGather

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowPorts
section
/-!
# Fetching comparison operands at one physical sorting row

The row traversal retains its unary row offset. A local stride additionally
fetches its XOR partner from the same materialized block. At a cross-site
stride the two remote fields are instead consumed as record streams.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open Boundary RAMSort RAMBoundary

/-- Stacks for a sorting row, including the current and next blocks, remote streams, row
offsets, comparator orientation, and validity flags. -/
inductive Port
  | current | next | crossSend | crossReceive | width | row | partner | orientation | localFlag
  | lookup | saved | widthBack | recordBack | left | right | savedLeft | savedRight | selectTmp | flags
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Which locally fetched record to stage, the current row's record or its partner's. -/
inductive Operand | first | other
  deriving DecidableEq

/-- Select the unary row offset or partner offset used to fetch this operand. -/
def Operand.index : Operand → Port | .first => .row | .other => .partner
/-- Select the left or right staging stack for the fetched operand. -/
def Operand.destination : Operand → Port | .first => .left | .other => .right

/-- Connect the block reader to the current block, scratch stacks, and this operand's
destination. -/
def fetchPorts (operand : Operand) : SortGather.Port → Port
  | .block => .current
  | .offset => .lookup
  | .width => .width
  | .widthBack => .widthBack
  | .saved => .saved
  | .recordBack => .recordBack
  | .output => operand.destination

/-- Fetch the indexed record from the current block while preserving the operand's offset. -/
def fetch (operand : Operand) : FiniteRoutine Port :=
  SortGather.fetchPreserving (fetchPorts operand) operand.index

/-- Scratch and the word-width register required by a materialized array lookup. -/
structure FetchReady (w : ℕ) (s : Stacks Port) : Prop where
  width : s .width = List.replicate w true
  lookup : s .lookup = []
  widthBack : s .widthBack = []
  saved : s .saved = []
  recordBack : s .recordBack = []

theorem fetch_runs {w B : ℕ} (o : Operand) (s : Stacks Port) (block : Fin B → RawSlot w)
    (i : Fin B) (hready : FetchReady w s) (hblock : s .current = blockBytes (List.ofFn block))
    (hidx : s o.index = List.replicate i.val true) :
    (fetch o).Runs (5*i.val+2+SortGather.cost i.val w) s
      (Function.update s o.destination (recordBytes (block i) ++ s o.destination)) := by
  let rows := List.ofFn block
  have hi : i.val < rows.length := by simp [rows]
  have hs := List.take_append_drop i.val rows
  rw [List.drop_eq_getElem_cons hi] at hs
  have he : s .current = blockBytes (rows.take i.val) ++ recordBytes (block i) ++
      blockBytes (rows.drop (i.val+1)) := by
    rw [hblock]
    have h := congrArg blockBytes hs
    simpa only [blockBytes, List.flatMap_append, List.flatMap_cons, rows, List.getElem_ofFn,
      List.append_assoc] using h.symm
  have hinj : Function.Injective (fetchPorts o) := by cases o <;> decide
  have hdis : ∀ j, o.index ≠ fetchPorts o j := by cases o <;> decide
  apply SortGather.fetchPreserving_runs _ hinj _ hdis w i.val s
    (blockBytes (rows.take i.val)) (recordBytes (block i)) (blockBytes (rows.drop (i.val+1)))
  · simp [rows]
  · exact length_recordBytes _
  · exact he
  · exact hidx
  · exact hready.lookup
  · exact hready.width
  · exact hready.widthBack
  · exact hready.saved
  · exact hready.recordBack

/-- The computed partner offset is private to one row. Discard it when
returning control to the outer traversal. -/
def clearPartner : FiniteRoutine Port :=
  .ofRoutine (Routine.popLoop Port.partner (fun _ => true) Routine.ret Routine.ret)

theorem clearPartner_runs (s : Stacks Port) :
    clearPartner.Runs (2*(s .partner).length+1) s (Function.update s .partner []) := by
  generalize hx : s .partner = xs
  induction xs generalizing s with
  | nil =>
    have he : Function.update s .partner [] = s := by rw [← hx, Function.update_eq_self]
    rw [he]
    simpa [clearPartner, FiniteRoutine.ofRoutine, FiniteRoutine.Runs] using Routine.Runs.popLoop_empty Port.partner (fun _ => true) Routine.ret Routine.ret hx
  | cons b xs ih =>
    let mid := Function.update s Port.partner xs
    have h := Routine.Runs.popLoop_continue Port.partner (fun _ => true) Routine.ret Routine.ret hx rfl
      (mid := mid) (n := 1) (by cases b <;> exact Routine.runs_ret mid)
      (ih mid (Function.update_self ..))
    rw [show 1+1+(2*xs.length+1) = 2*(xs.length+1)+1 by omega] at h
    simpa only [clearPartner, FiniteRoutine.ofRoutine, FiniteRoutine.Runs, List.length_cons,
      mid, Function.update_idem] using h

end RAMTape.SortRow

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.EvaluatorRadixDivision
section
/-!
# Binary-to-radix conversion for the streamed evaluator

The input exponent is a most-significant-bit-first binary stack. A fixed
restoring division table handles a divisor of any positive value, independently
of the dividend width. One division round returns the quotient in the original
input format and prepends a divisor-width little-endian remainder to the digit
stack. The loop count is supplied on a unary stack. Hence the output starts
with the most significant requested digit, including leading zero digits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace EvaluatorRadixDivision

open RAMTape TapeWord

/-- The restoring-division registers, the unary count of remaining divisions and the stack of
accumulated radix digits. -/
inductive Port where
  | word (k : DivisionStack.Port)
  | rounds
  | digits
  deriving DecidableEq, Fintype

/-- The control consumes the source in head order, pushing onto the destination. -/
def reverseOnto {K : Type} (src dst : K) : FiniteRoutine K :=
  .ofRoutine (Routine.popLoop src (fun _ => true) (Routine.push dst false) (Routine.push dst true))

theorem reverseOnto_runs {K : Type} [DecidableEq K] {src dst : K} (hne : src ≠ dst)
    (s u : Stacks K) (hs : u src = []) (hd : u dst = (s src).reverse ++ s dst)
    (hframe : ∀ k, k ≠ src → k ≠ dst → u k = s k) :
    (reverseOnto src dst).Runs (2 * (s src).length + 1) s u := by
  generalize hx : s src = xs at *
  induction xs generalizing s with
  | nil =>
    have hu : u = s := by
      funext k
      by_cases h : k = src
      · subst k; exact hs.trans hx.symm
      by_cases h' : k = dst
      · subst k; simpa using hd
      exact hframe k h h'
    rw [hu]
    exact Routine.Runs.popLoop_empty src (fun _ => true) (Routine.push dst false) (Routine.push dst true) hx
  | cons b xs ih =>
    let a := Function.update s src xs
    let v := Function.update a dst (b :: s dst)
    have va : v src = xs := by simp [v, a, hne]
    have ad : a dst = s dst := Function.update_of_ne hne.symm ..
    have hpush : (Routine.push dst b).Runs 1 a v := by
      simpa only [v, ad] using Routine.runs_push dst b a
    have hrest : (reverseOnto src dst).Runs (2 * xs.length + 1) v u := by
      apply ih v
      all_goals first
        | exact va
        | simpa [v, List.reverse_cons, List.append_assoc] using hd
        | exact fun k hk hk' => by simpa [v, a, hk, hk'] using hframe k hk hk'

    have run := Routine.Runs.popLoop_continue src (fun _ => true) (Routine.push dst false)
      (Routine.push dst true) hx rfl (by cases b <;> exact hpush) hrest
    rw [show 2 * (b :: xs).length + 1 = 1 + 1 + (2 * xs.length + 1) by
      simp only [List.length_cons]; omega]
    exact run

/-- The machine's integer inputs and scratch are precisely the division word
ports. The counter and the growing digit string belong to the caller's loop. -/
def bank (rounds : ℕ) (w : DivisionStack.Data) (acc : List Bool) : Stacks Port
  | .word k => w.stacks k
  | .rounds => List.replicate rounds true
  | .digits => acc

/-- The bank at a division-round boundary, containing the reversed dividend, divisor,
remaining-round tally and accumulated digits. -/
def ready (rounds : ℕ) (x d acc : List Bool) : Stacks Port :=
  bank rounds ⟨[], x.reverse, d, [], [], [], [], []⟩ acc

private def divRoutine : FiniteRoutine Port :=
  .ofStackCode DivisionStack.code Port.word .reverseInput (· == .done)

/-- One radix-conversion round. Divide the dividend, install the quotient for the next round
and prepend the remainder bits to the digit stack. -/
def digitRoutine : FiniteRoutine Port :=
  let input := reverseOnto (.word .feed) (.word .input)
  let quot := reverseOnto (.word .quotient) (.word .feed)
  let save := reverseOnto (.word .remainder) (.word .original)
  let emit := reverseOnto (.word .original) .digits
  (((input.followedBy divRoutine).followedBy quot).followedBy save).followedBy emit

/-- Positive-divisor division accepts arbitrary, possibly unequal widths. -/
theorem divide_spec (x d : List Bool) (h : 0 < value d) :
    let t := divideWords x d
    t.1.length = x.length ∧ t.2.length = d.length ∧
    value t.1 = value x / value d ∧ value t.2 = value x % value d := by
  have hd := (anyBit_iff d).mpr h
  obtain ⟨h₁, h₂, hlt, he⟩ := dividePass_spec d x h
  simp only [divideWords, hd, ↓reduceIte]
  refine ⟨h₁, h₂, ?_, ?_⟩
  · rw [← he, Nat.mul_add_div h, Nat.div_eq_of_lt hlt, Nat.add_zero]
  · rw [← he, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- One complete divide-and-emit pass, measured in elementary bit instructions. -/
def digitTicks (z w : ℕ) := z * (10*w+10) + 9*w + 8

private theorem framed_divide (rounds : ℕ) (x d acc : List Bool) :
    let out := divideWords x d
    divRoutine.Runs (DivisionStack.ticks x d) (bank rounds ⟨x,[],d,[],[],[],[],[]⟩ acc)
      (bank rounds ⟨[],[],d,out.2,out.1,[],[],[]⟩ acc) := by
  have hh (q : DivisionStack.State) (h : (q == DivisionStack.State.done) = true) :
      (DivisionStack.code q).returns = true := by
    have : q = DivisionStack.State.done := by simpa using h
    subst q; rfl
  apply FiniteRoutine.runs_ofStackCode_framed (normal := (· == DivisionStack.State.done))
    (ports := Port.word) (fun _ _ => Port.word.inj) (by decide) (by decide) hh (DivisionStack.divideRun x d)
  · intro k; rfl
  · intro k; rfl
  · intro k hk
    cases k with
    | word j => exact (hk j rfl).elim
    | rounds | digits => rfl

local macro "frame_cases" : tactic =>
  `(tactic| (intro k hk hk'; cases k with
    | word j => cases j <;> first | rfl | exact (hk rfl).elim | exact (hk' rfl).elim
    | rounds | digits => first | rfl | exact (hk rfl).elim | exact (hk' rfl).elim))

theorem digitRoutine_runs (rounds : ℕ) (x d acc : List Bool) (hd : 0 < value d) :
    let out := divideWords x d
    digitRoutine.Runs (digitTicks x.length d.length) (ready rounds x d acc)
      (ready rounds out.1 d (out.2 ++ acc)) := by
  let out := divideWords x d
  let a := bank rounds ⟨x,[],d,[],[],[],[],[]⟩ acc
  let b := bank rounds ⟨[],[],d,out.2,out.1,[],[],[]⟩ acc
  let c := bank rounds ⟨[],out.1.reverse,d,out.2,[],[],[],[]⟩ acc
  let e := bank rounds ⟨[],out.1.reverse,d,[],[],[],out.2.reverse,[]⟩ acc
  have h₁ := reverseOnto_runs (src := Port.word .feed) (dst := .word .input) (by decide)
    (ready rounds x d acc) a rfl
    (show x = x.reverse.reverse ++ [] by simp) (by frame_cases)
  have h₂ : divRoutine.Runs (DivisionStack.ticks x d) a b := framed_divide rounds x d acc
  have h₃ := reverseOnto_runs (src := Port.word .quotient) (dst := .word .feed) (by decide)
    b c rfl (show out.1.reverse = out.1.reverse ++ [] by simp) (by frame_cases)
  have h₄ := reverseOnto_runs (src := Port.word .remainder) (dst := .word .original) (by decide)
    c e rfl (show out.2.reverse = out.2.reverse ++ [] by simp) (by frame_cases)
  have h₅ := reverseOnto_runs (src := Port.word .original) (dst := .digits) (by decide)
    e (ready rounds out.1 d (out.2 ++ acc)) rfl
    (show out.2 ++ acc = out.2.reverse.reverse ++ acc by simp) (by frame_cases)
  obtain ⟨hq, hr, _, _⟩ := divide_spec x d hd
  have ht := (((h₁.followedBy h₂).followedBy h₃).followedBy h₄).followedBy h₅
  have hc : digitTicks x.length d.length =
      2 * x.reverse.length + 1 + DivisionStack.ticks x d + (2*out.1.length+1) +
      (2*out.2.length+1) + (2*out.2.reverse.length+1) := by
    simp only [digitTicks, DivisionStack.ticks, (anyBit_iff d).mpr hd, ↓reduceIte, out,
      List.length_reverse, hq, hr]
    ring
  dsimp only
  rw [hc]
  exact ht

/-- A fixed number of base-`Q` digits, ordered from the most to the least
significant, as in the Frobenius evaluator. -/
def radixDigits (Q : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, e => radixDigits Q k (e / Q) ++ [e % Q]

/-- The digit in place `j` is the residue of the quotient by `Q ^ j`. The
stack exposes the highest place first. -/
theorem radixDigits_eq (Q rounds e : ℕ) :
    radixDigits Q rounds e =
      (List.range rounds).reverse.map (fun j => e / Q^j % Q) := by
  induction rounds generalizing e with
  | zero => rfl
  | succ k ih =>
    simp [radixDigits, ih, List.range_succ_eq_map, List.map_reverse, List.map_map,
      Function.comp_def, Nat.div_div_eq_div_mul, pow_succ']

/-- Fixed-width little-endian encoding of each digit, concatenated without
separators. A reader knows the field width from the divisor. -/
def encodedDigits (w Q rounds e : ℕ) :=
  (radixDigits Q rounds e).flatMap (PrimedCounter.digits w)

@[simp] theorem encodedDigits_length (w Q rounds e : ℕ) :
    (encodedDigits w Q rounds e).length = rounds * w := by
  induction rounds generalizing e with
  | zero => simp [encodedDigits, radixDigits]
  | succ k ih =>
    simp only [encodedDigits, radixDigits, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, PrimedCounter.digits, BurstRAM.length_wordBits]
    rw [← encodedDigits, ih, Nat.succ_mul]

theorem digit_lt {Q : ℕ} (hq : 0 < Q) (rounds e : ℕ) {a : ℕ} (ha : a ∈ radixDigits Q rounds e) :
    a < Q := by
  induction rounds generalizing e with
  | zero => simp [radixDigits] at ha
  | succ k ih =>
    simp only [radixDigits, List.mem_append, List.mem_singleton] at ha
    exact ha.elim (ih _) (fun he => he ▸ Nat.mod_lt _ hq)

private theorem bits_value (x : List Bool) :
    PrimedCounter.digits x.length (value x) = x := by
  apply eq_of_length_value
  · simp [PrimedCounter.digits]
  · simp only [PrimedCounter.digits, value_wordBits, Fin.ofNat, Nat.mod_eq_of_lt (value_lt x)]

/-- Positive counter marks launch a divide-and-emit pass. Empty input to
the loop returns immediately. -/
def radixRoutine : FiniteRoutine Port :=
  .ofRoutine (Routine.popLoop .rounds (fun _ => true) (Routine.halt false) digitRoutine.body)

/-- Instruction count for the specified number of restoring-division rounds on a z-bit dividend
with a w-bit divisor. -/
def radixTicks (rounds z w : ℕ) := rounds * (digitTicks z w + 1) + 1

private theorem pop_round (rounds : ℕ) (x d acc : List Bool) :
    Function.update (ready (rounds + 1) x d acc) Port.rounds (List.replicate rounds true) =
      ready rounds x d acc := by
  funext k
  cases k <;> rfl

/-- Exact normal return of the fixed finite routine. It preserves the divisor,
retains the high quotient after the requested rounds, and emits exactly one
fixed-width binary block per round. -/
theorem radixRoutine_runs (rounds : ℕ) (x d acc : List Bool) (hd : 0 < value d) :
    radixRoutine.Runs (radixTicks rounds x.length d.length) (ready rounds x d acc)
      (ready 0 (PrimedCounter.digits x.length (value x / value d ^ rounds)) d
        (encodedDigits d.length (value d) rounds (value x) ++ acc)) := by
  induction rounds generalizing x acc with
  | zero =>
    simp only [pow_zero, Nat.div_one, bits_value]
    simpa [radixRoutine, FiniteRoutine.Runs, FiniteRoutine.ofRoutine, radixTicks, encodedDigits, radixDigits] using
      (Routine.Runs.popLoop_empty Port.rounds (fun _ => true) (Routine.halt false) digitRoutine.body
        (s := ready 0 x d acc) rfl)
  | succ k ih =>
    let t := divideWords x d
    obtain ⟨hq, hr, hvq, hvr⟩ := divide_spec x d hd
    have hdigit : t.2 = PrimedCounter.digits d.length (value x % value d) := by
      simpa only [t, hr, hvr] using (bits_value t.2).symm
    have hb := digitRoutine_runs k x d acc hd
    have h := Routine.Runs.popLoop_true_continue Port.rounds (fun _ => true)
      (Routine.halt false) digitRoutine.body
      (s := ready (k+1) x d acc) (mid := ready k t.1 d (t.2 ++ acc))
      (show ready (k+1) x d acc .rounds = true :: List.replicate k true from List.replicate_succ ..)
      rfl (by rw [pop_round]; exact hb) (ih t.1 (t.2 ++ acc))
    have hcost : radixTicks (k+1) x.length d.length =
        1 + digitTicks x.length d.length + radixTicks k t.1.length d.length := by
      simp only [radixTicks, t, hq, Nat.succ_mul]
      omega
    rw [hcost]
    simpa only [radixRoutine, FiniteRoutine.Runs, FiniteRoutine.ofRoutine, encodedDigits, radixDigits,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc, hdigit, t, hq, hvq, Nat.div_div_eq_div_mul, pow_succ'] using h

/-- A full input bit width of base-`Q` rounds suffices whenever `Q ≥ 2`.
Every such run leaves a zero quotient and all the digits of the exponent. -/
theorem full_radixRoutine_runs (x d acc : List Bool) (hq : 2 ≤ value d) :
    radixRoutine.Runs (radixTicks x.length x.length d.length) (ready x.length x d acc)
      (ready 0 (PrimedCounter.digits x.length 0) d
        (encodedDigits d.length (value d) x.length (value x) ++ acc)) := by
  have hfit := (value_lt x).trans_le (Nat.pow_le_pow_left hq x.length)
  simpa only [Nat.div_eq_of_lt hfit] using radixRoutine_runs x.length x d acc (by omega)

end EvaluatorRadixDivision

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortBoundary
section
/-! # The physical block moves between sorting layers

Before a cross-site layer, split the outgoing block off the incident stream.
The received block and all later fields stay in order on the incident stack.
After the row loop, release the previous local block and expose the accumulated
next block in increasing row order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortBoundary

open EvaluatorRadixDivision (reverseOnto reverseOnto_runs)

/-- Stacks holding the current and next blocks, sent and received incident data, word width,
slot count and two temporary buffers. -/
inductive Port where
  | current | next | crossSend | crossReceive | width | slots | scratch1 | scratch2
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

private def gatherPorts : SortGather.Port → Port
  | .block => .crossReceive
  | .offset => .scratch1
  | .width => .width
  | .widthBack => .crossSend
  | .saved => .scratch2
  | .recordBack => .current
  | .output => .next

private theorem injective_gatherPorts : Function.Injective gatherPorts := by
  intro i j h
  cases i <;> cases j <;> first | rfl | cases h

private def copySlots := SuccessorFields.prependCopy Port.slots .scratch1 .scratch2

/-- Separate the leading block of the incident stream in forward bit order. -/
def splitCross : FiniteRoutine Port :=
  (copySlots.followedBy (SortGather.skip.onPorts gatherPorts)).followedBy
    (reverseOnto .scratch2 .crossSend)

/-- Tick cost for separating a complete outgoing block of five-word records from the incident
stream and restoring it in forward bit order. -/
def splitCost (slots w : ℕ) := slots*(40*w+17)+4

theorem splitCross_runs (n w : ℕ) (s : Stacks Port) (data tail : List Bool)
    (hlen : data.length = n*(5*w)) (hb : s .crossReceive = data ++ tail)
    (hc : s .crossSend = []) (hw : s .width = List.replicate w true)
    (hn : s .slots = List.replicate n true) (ht : s .scratch1 = []) (hu : s .scratch2 = []) :
    splitCross.Runs (splitCost n w) s
      (Function.update (Function.update s .crossReceive tail) .crossSend data) := by
  let m := Function.update s Port.scratch1 (List.replicate n true)
  have copy := SuccessorFields.prependCopy_runs Port.slots .scratch1 .scratch2
    (by decide) (by decide) (by decide) s hu
  rw [hn, ht, List.append_nil, List.length_replicate] at copy
  let u := Function.update (Function.update s Port.crossReceive tail) .scratch2 data.reverse
  have move := SortGather.skip_runs w n data tail [] (s .current) (s .next) hlen
  simp only [List.append_nil] at move
  have lifted : (SortGather.skip.onPorts gatherPorts).Runs (n*(30*w+12)+1) m u := by
    apply SortGather.skip.runs_onPorts_framed injective_gatherPorts move
    · intro j
      cases j <;> simp [gatherPorts, SortGather.store, m, hb, hw, hu, hc]
    · intro j
      cases j <;> simp [gatherPorts, SortGather.store, u, ht, hw, hc]
    · intro j hj
      have h₁ := Ne.symm (hj .block)
      have h₂ := Ne.symm (hj .saved)
      have h₃ := Ne.symm (hj .offset)
      simp only [gatherPorts] at h₁ h₂ h₃
      simp [u, m, h₁, h₂, h₃]
  let out := Function.update (Function.update s Port.crossReceive tail) .crossSend data
  have rewind := reverseOnto_runs (src := Port.scratch2) (dst := .crossSend) (by decide) u out
    (by simp [out, hu]) (by simp [u, out, hc]) (by
      intro j h₁ h₂
      simp [u, out, h₁, h₂])
  simp only [u, Function.update_self, List.length_reverse, hlen] at rewind
  have h := (FiniteRoutine.Runs.followedBy copy lifted).followedBy rewind
  unfold splitCross copySlots
  convert h using 1
  unfold splitCost
  ring

private def clearCurrent : FiniteRoutine Port := .ofRoutine {
  entry := ()
  code := fun _ => .pop .current fun b => b.map fun _ => () }

private theorem clearCurrent_runs (s : Stacks Port) :
    clearCurrent.Runs ((s .current).length+1) s (Function.update s .current []) := by
  generalize hx : s Port.current = xs
  induction xs generalizing s with
  | nil =>
    have hp := StackStep.pop (s := s) (code := clearCurrent.body.standalone)
      (q := some clearCurrent.body.entry)
      (show clearCurrent.body.standalone (some clearCurrent.body.entry) =
          .pop .current (fun b => b.map fun _ => ()) from rfl)
    rw [hx] at hp
    exact .cons hp (.nil ..)
  | cons b xs ih =>
    have hp := StackStep.pop (s := s) (code := clearCurrent.body.standalone)
      (q := some clearCurrent.body.entry)
      (show clearCurrent.body.standalone (some clearCurrent.body.entry) =
          .pop .current (fun b => b.map fun _ => ()) from rfl)
    rw [hx] at hp
    have hr := ih (Function.update s .current xs) (Function.update_self ..)
    rw [Function.update_idem] at hr
    exact .cons hp hr

/-- Install the completed row outputs as the input of the following layer. -/
def advance : FiniteRoutine Port := clearCurrent.followedBy (reverseOnto .next .current)

theorem advance_runs (s : Stacks Port) :
    advance.Runs ((s .current).length + 2*(s .next).length + 2) s
      (Function.update (Function.update s .next []) .current (s .next).reverse) := by
  let m := Function.update s Port.current []
  let out := Function.update (Function.update s Port.next []) .current (s .next).reverse
  have move := reverseOnto_runs (src := Port.next) (dst := .current) (by decide) m out
    (by simp [out]) (by simp [out, m]) (by intro j h₁ h₂; simp [m, out, h₁, h₂])
  have h := FiniteRoutine.Runs.followedBy (clearCurrent_runs s) move
  change advance.Runs ((s .current).length+1+(2*(s .next).length+1)) s out at h
  exact (show (s .current).length+1+(2*(s .next).length+1) = (s .current).length+2*(s .next).length+2
    by omega) ▸ h

end RAMTape.SortBoundary

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.AdviceInterpreter
section
/-!
# A fixed bit-stack interpreter for Boolean circuit advice

The stream contains a gate tag followed by one or two unary operand addresses.
Each lookup preserves the valuation stack. The gate body removes its operand
bits from scratch and prepends its result to the valuation stack. The control
and the four stacks are fixed independently of the circuit, input and gate count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AdviceInterpreter

open AdviceCircuit
open AdviceBitLookup (Port store)

private def reject : Routine Port Unit := Routine.halt false
private def put (v : Bool) : Routine Port Unit := Routine.push .values v

private def unaryBody := Routine.popCase .result reject (put true) (put false)
private def second (v : Bool) := Routine.popCase .result reject (put false) (put v)
private def binaryBody := Routine.popCase .result reject (second false) (second true)

private def unaryGate : FiniteRoutine Port :=
  AdviceBitLookup.routine.followedBy (.ofRoutine unaryBody)

private def binaryGate : FiniteRoutine Port :=
  (AdviceBitLookup.routine.followedBy AdviceBitLookup.routine).followedBy (.ofRoutine binaryBody)

/-- Executable instruction loop. An exhausted advice stream returns to the caller. -/
def routine : FiniteRoutine Port :=
  .ofRoutine (Routine.popLoop .stream (fun _ ↦ true) unaryGate.body binaryGate.body)

private theorem update_stream (a v s r t : List Bool) :
    Function.update (store a v s r) .stream t = store t v s r := by funext i; cases i <;> simp [store]

private theorem update_values (a v s r t : List Bool) :
    Function.update (store a v s r) .values t = store a t s r := by funext i; cases i <;> simp [store]

private theorem update_result (a v s r t : List Bool) :
    Function.update (store a v s r) .result t = store a v s t := by funext i; cases i <;> simp [store]

private theorem put_runs (b : Bool) (s v : List Bool) :
    (put b).Runs 1 (store s v [] []) (store s (b :: v) [] []) := by
  simpa only [put, update_values, store] using Routine.runs_push Port.values b (store s v [] [])

private theorem unary_runs (b : Bool) (s v : List Bool) :
    unaryBody.Runs 2 (store s v [] [b]) (store s ((!b) :: v) [] []) := by
  cases b
  · apply Routine.runs_popCase_false (s := store s v [] [false]) (t := 1) .result reject
      (put true) (put false) rfl
    rw [update_result]; exact put_runs _ _ _
  · apply Routine.runs_popCase_true (s := store s v [] [true]) (t := 1) .result reject
      (put true) (put false) rfl
    rw [update_result]; exact put_runs _ _ _

private theorem second_runs (a b : Bool) (s v : List Bool) :
    (second b).Runs 2 (store s v [] [a]) (store s ((a && b) :: v) [] []) := by
  cases a
  · apply Routine.runs_popCase_false (s := store s v [] [false]) (t := 1) .result reject
      (put false) (put b) rfl
    rw [update_result]; exact put_runs _ _ _
  · apply Routine.runs_popCase_true (s := store s v [] [true]) (t := 1) .result reject
      (put false) (put b) rfl
    rw [update_result]; exact put_runs _ _ _

private theorem binary_runs (a b : Bool) (s v : List Bool) :
    binaryBody.Runs 3 (store s v [] [b,a]) (store s ((a && b) :: v) [] []) := by
  cases b
  · apply Routine.runs_popCase_false (s := store s v [] [false, a]) (t := 2) .result reject
      (second false) (second true) rfl
    rw [update_result]; exact second_runs _ _ _ _
  · apply Routine.runs_popCase_true (s := store s v [] [true, a]) (t := 2) .result reject
      (second false) (second true) rfl
    rw [update_result]; exact second_runs _ _ _ _

private theorem unaryGate_runs (a : ℕ) (s v : List Bool) (ha : a < v.length) :
    unaryGate.Runs (5*a+7) (store (unary a ++ s) v [] []) (store s ((!v[a]) :: v) [] []) := by
  simpa only [unaryGate, unary, List.append_assoc, List.singleton_append, Nat.add_assoc] using
    FiniteRoutine.Runs.followedBy (AdviceBitLookup.routine_runs v s [] a ha)
      (show (FiniteRoutine.ofRoutine unaryBody).Runs 2 _ _ from unary_runs v[a] s v)

private theorem binaryGate_runs (a b : ℕ) (s v : List Bool) (ha : a < v.length) (hb : b < v.length) :
    binaryGate.Runs (5*a+5+(5*b+5)+3) (store (unary a ++ unary b ++ s) v [] [])
      (store s ((v[a] && v[b]) :: v) [] []) := by
  simpa only [binaryGate, unary, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
    FiniteRoutine.Runs.followedBy
      (FiniteRoutine.Runs.followedBy (AdviceBitLookup.routine_runs v (unary b ++ s) [] a ha)
        (by simpa only [unary, List.append_assoc, List.singleton_append] using
          AdviceBitLookup.routine_runs v s [v[a]] b hb))
      (show (FiniteRoutine.ofRoutine binaryBody).Runs 3 _ _ from binary_runs v[a] v[b] s v)

/-- A successful abstract execution is implemented by at most sixteen stack
instructions per advice bit, including the final end-of-stream test. -/
theorem routine_runs (p : List Instruction) (v u : List Bool) (hu : run p v = some u) :
    ∃ t ≤ 16 * ((encode p).length + 1), routine.Runs t (store (encode p) v [] []) (store [] u [] []) := by
  induction p generalizing v with
  | nil =>
    obtain rfl : v = u := Option.some.inj hu
    refine ⟨1, by simp [encode], ?_⟩
    change (Routine.popLoop Port.stream (fun _ ↦ true) unaryGate.body binaryGate.body).Runs
      1 (store [] v [] []) (store [] v [] [])
    exact Routine.Runs.popLoop_empty (s := store [] v [] []) Port.stream (fun _ ↦ true)
      unaryGate.body binaryGate.body rfl
  | cons i p ih =>
    cases i with
    | not a =>
      by_cases ha : a < v.length
      · have val : (Instruction.not a).value v = some (!v[a]) := by
          simp [Instruction.value, List.getElem?_eq_getElem ha]
        rw [run_cons val] at hu
        obtain ⟨t, ht, hh⟩ := ih _ hu
        refine ⟨1+(5*a+7)+t, ?_, ?_⟩
        · simp only [encode, List.flatMap_cons, Instruction.encode, unary, List.length_append,
            List.length_cons, List.length_nil, List.length_replicate] at *
          omega
        · refine Routine.Runs.popLoop_false_continue (s := store (encode (.not a :: p)) v [] [])
            (tail := unary a ++ encode p) .stream (fun _ ↦ true) unaryGate.body binaryGate.body
            rfl rfl ?_ hh
          rw [update_stream]
          exact unaryGate_runs a (encode p) v ha
      · simp [run, Instruction.value, List.getElem?_eq_none_iff.mpr (by omega : v.length ≤ a)] at hu
    | and a b =>
      by_cases ha : a < v.length
      · by_cases hb : b < v.length
        · have val : (Instruction.and a b).value v = some (v[a] && v[b]) := by
            simp [Instruction.value, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
          rw [run_cons val] at hu
          obtain ⟨t, ht, hh⟩ := ih _ hu
          refine ⟨1+(5*a+5+(5*b+5)+3)+t, ?_, ?_⟩
          · simp only [encode, List.flatMap_cons, Instruction.encode, unary, List.length_append,
              List.length_cons, List.length_nil, List.length_replicate] at *
            omega
          · refine Routine.Runs.popLoop_true_continue (s := store (encode (.and a b :: p)) v [] [])
              (tail := (unary a ++ unary b) ++ encode p) .stream (fun _ ↦ true) unaryGate.body binaryGate.body
              rfl rfl ?_ hh
            rw [update_stream]
            exact binaryGate_runs a b (encode p) v ha hb
        · simp [run, Instruction.value, List.getElem?_eq_getElem ha,
            List.getElem?_eq_none_iff.mpr (by omega : v.length ≤ b)] at hu
      · simp [run, Instruction.value, List.getElem?_eq_none_iff.mpr (by omega : v.length ≤ a)] at hu

end RAMTape.AdviceInterpreter

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.EvaluatorInputBank
section
/-!
# Loading evaluator advice and exponents from a binary input

Each fixed port receives a separate field. A zero tag ends the field and a one
tag precedes a payload bit. Sending payloads in reverse order puts the original
lists on their stacks with one push per bit. The parser's finite control is
fixed by the ordered port names, independently of field lengths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Evaluator.InputBank

open RAMTape

private def tagged : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagged bs

/-- A self-delimiting raw input field. -/
def fieldBits (bs : List Bool) : List Bool := tagged bs.reverse

private theorem length_tagged (bs : List Bool) : (tagged bs).length = 2*bs.length+1 := by
  induction bs <;> simp [tagged, *]
  omega

theorem length_fieldBits (bs : List Bool) : (fieldBits bs).length = 2*bs.length+1 := by
  simp [fieldBits, length_tagged]

private theorem tagged_pair (xs : List Bool) (i : Fin xs.length) :
    (tagged xs)[2*i.val]'(by rw [length_tagged]; omega) = true ∧
      (tagged xs)[2*i.val+1]'(by rw [length_tagged]; omega) = xs[i.val] := by
  induction xs with
  | nil => exact i.elim0
  | cons b bs ih =>
    cases i using Fin.cases with
    | zero => exact ⟨rfl, rfl⟩
    | succ j =>
      simp only [Fin.val_succ, Nat.mul_succ, tagged, List.getElem_cons_succ]
      exact ih j

private theorem tagged_end (xs : List Bool) :
    (tagged xs)[2*xs.length]'(by rw [length_tagged]; omega) = false := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simpa only [List.length_cons, Nat.mul_succ, tagged, List.getElem_cons_succ] using ih

theorem fieldBits_tag (xs : List Bool) (i : Fin xs.length) :
    (fieldBits xs)[2*i.val]'(by rw [length_fieldBits]; omega) = true :=
  (tagged_pair xs.reverse ⟨i.val, by simp⟩).1

theorem fieldBits_payload (xs : List Bool) (i : Fin xs.length) :
    (fieldBits xs)[2*i.val+1]'(by rw [length_fieldBits]; omega) = xs.reverse[i.val]'(by simp) :=
  (tagged_pair xs.reverse ⟨i.val, by simp⟩).2

theorem fieldBits_end (xs : List Bool) :
    (fieldBits xs)[2*xs.length]'(by rw [length_fieldBits]; omega) = false := by
  simpa only [fieldBits, List.length_reverse] using tagged_end xs.reverse

/-- Finite control for reading tagged input fields and pushing each payload bit onto its named
stack. -/
inductive Phase where
  | tag | bit | push (b : Bool) | reject
  deriving DecidableEq, Fintype

/-- Port `none` contains the raw input. All output ports have the form
`some k`, so reading a field never overwrites an unread input bit. -/
def readField {K : Type} (k : K) : Routine (Option K) Phase where
  entry := .tag
  code
    | .tag => .pop none fun b ↦ match b with
      | none => some .reject | some false => none | some true => some .bit
    | .bit => .pop none fun b ↦ some (b.elim .reject .push)
    | .push b => .push (some k) b (some .tag)
    | .reject => .halt false

/-- Place the raw stream on the input stack and a bank on the output stacks. -/
def frame {K : Type} (raw : List Bool) (bank : Stacks K) : Stacks (Option K)
  | none => raw
  | some k => bank k

variable {K : Type} [DecidableEq K]

private theorem put_raw (raw raw' : List Bool) (bank : Stacks K) :
    Function.update (frame raw bank) none raw' = frame raw' bank := by
  funext k
  cases k <;> simp [frame]

private theorem put_port (raw bs : List Bool) (bank : Stacks K) (k : K) :
    Function.update (frame raw bank) (some k) bs = frame raw (Function.update bank k bs) := by
  funext j
  cases j with
  | none => simp [frame]
  | some i => by_cases h : i = k <;> simp [frame, h]

private theorem read_tagged (k : K) (bits tail : List Bool) (bank : Stacks K) :
    (readField k).Runs (3*bits.length+1) (frame (tagged bits ++ tail) bank)
      (frame tail (Function.update bank k (bits.reverse ++ bank k))) := by
  induction bits generalizing bank with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.reverse_nil, List.nil_append,
      Function.update_eq_self]
    apply StackRuns.cons (StackStep.pop (code := (readField k).standalone) rfl)
    simp only [frame, tagged, List.cons_append, List.nil_append, List.head?_cons, List.tail_cons, put_raw]
    exact .nil ..
  | cons b bits ih =>
    rw [show 3*(b::bits).length+1 = ((3*bits.length+1)+1)+1+1 by simp; omega]
    apply StackRuns.cons (StackStep.pop (code := (readField k).standalone) rfl)
    simp only [tagged, List.cons_append, frame, List.head?_cons, List.tail_cons, put_raw]
    apply StackRuns.cons (StackStep.pop (code := (readField k).standalone) rfl)
    simp only [frame, List.head?_cons, List.tail_cons, put_raw, Option.elim_some]
    apply StackRuns.cons (StackStep.push (code := (readField k).standalone) rfl)
    have h := ih (Function.update bank k (b::bank k))
    simp only [Function.update_self, Function.update_idem] at h
    simp only [frame, put_port, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact h

/-- Reading one field consumes its terminator and leaves the next field at
the top of the input. It uses three instructions per bit and one for the tag. -/
theorem readField_runs (k : K) (bs tail : List Bool) (bank : Stacks K) :
    (readField k).Runs (3*bs.length+1) (frame (fieldBits bs ++ tail) bank)
      (frame tail (Function.update bank k (bs ++ bank k))) := by
  simpa [fieldBits] using read_tagged k bs.reverse tail bank

/-- The ordered fields are fixed when the input parser is compiled. -/
def reader : List K → FiniteRoutine (Option K)
  | [] => .ret
  | k :: ks => (FiniteRoutine.ofRoutine (readField k)).followedBy (reader ks)

/-- Raw binary serialization of the selected ports, in their specified order. -/
def rawInput (ks : List K) (data : Stacks K) : List Bool :=
  ks.flatMap (fun k ↦ fieldBits (data k))

private def load (data : Stacks K) : List K → Stacks K → Stacks K
  | [], bank => bank
  | k :: ks, bank => load data ks (Function.update bank k (data k ++ bank k))

private theorem reader_runs (ks : List K) (data bank : Stacks K) (tail : List Bool) :
    (reader ks).Runs ((ks.map (fun k ↦ 3*(data k).length+1)).sum+1)
      (frame (rawInput ks data ++ tail) bank) (frame tail (load data ks bank)) := by
  induction ks generalizing bank with
  | nil => exact Routine.runs_ret _
  | cons k ks ih =>
    have h := FiniteRoutine.Runs.followedBy (a := .ofRoutine (readField k))
      (readField_runs k (data k) (rawInput ks data ++ tail) bank) (ih _)
    simpa only [reader, rawInput, load, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.append_assoc, Nat.add_assoc] using h

private theorem load_apply (ks : List K) (data bank : Stacks K) (hks : ks.Nodup) (k : K) :
    load data ks bank k = if k ∈ ks then data k ++ bank k else bank k := by
  induction ks generalizing bank with
  | nil => simp [load]
  | cons j ks ih =>
    rw [load, ih _ hks.of_cons]
    by_cases he : k = j
    · subst k
      simp [hks.notMem]
    · simp [he]

/-- From the raw input alone, restore the complete named evaluator bank.
Advice fields and runtime exponent fields have independent data and lengths. -/
theorem load_input_runs (ks : List K) (hks : ks.Nodup) (hall : ∀ k, k ∈ ks) (data : Stacks K) :
    (reader ks).Runs ((ks.map (fun k ↦ 3*(data k).length+1)).sum+1)
      (frame (rawInput ks data) (fun _ ↦ [])) (frame [] data) := by
  have h : load data ks (fun _ ↦ []) = data := by
    funext k
    simp only [load_apply ks data _ hks k, hall k, ite_true, List.append_nil]
  simpa only [List.append_nil, h] using reader_runs ks data (fun _ ↦ []) []

/-- Initially empty scratch stacks need no fields in the raw stream. -/
theorem load_selected_runs (ks : List K) (hks : ks.Nodup) (data : Stacks K)
    (outside : ∀ k, k ∉ ks → data k = []) :
    (reader ks).Runs ((ks.map (fun k ↦ 3*(data k).length+1)).sum+1)
      (frame (rawInput ks data) (fun _ ↦ [])) (frame [] data) := by
  have h : load data ks (fun _ ↦ []) = data := by
    funext k
    rw [load_apply ks data _ hks k]
    by_cases hk : k ∈ ks <;> simp [hk, outside]
  simpa only [List.append_nil, h] using reader_runs ks data (fun _ ↦ []) []

omit [DecidableEq K] in
/-- Encoding the advice block and the exponent block separately concatenates
their raw streams; changing an exponent does not change any advice field. -/
theorem rawInput_append (advice exponents : List K) (data : Stacks K) :
    rawInput (advice ++ exponents) data = rawInput advice data ++ rawInput exponents data :=
  List.flatMap_append ..

end Evaluator.InputBank

end VPVNP
end Computability
end OAI
end
