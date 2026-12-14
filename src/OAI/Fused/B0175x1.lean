-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0137
import OAI.Fused.B0134
import OAI.Computability.VPVNP.RAMTapeInputParametersPower
import OAI.Fused.B0007x4
import OAI.Computability.VPVNP.RAMTapeUnaryWord
import OAI.Fused.B0159x2
import OAI.Fused.B0158b
import OAI.Fused.B0157

-- SOURCE OAI.Computability.VPVNP.RAMTapeInputParametersFromSize
section
/-!
# Computing the live bucket from the unary input length

The fixed rational exponent has numerator `p` and positive denominator `q`.
The potentially large integer `n^p` stays in a padded binary word. Only its
binary logarithm and the final bucket size are expanded as unary tallies.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputBucketFromSize

open BurstRAM

/-- Stack labels for converting unary size to a padded word, exponentiating, taking its
logarithm, and producing the unary bucket. -/
inductive Port
  | size | bucket | base | acc | log | tmp | pending | factor | product | shifted | sum
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Initialize the named size, base, power accumulator, logarithm, and bucket stacks with empty
arithmetic scratch. -/
def store (size base acc log bucket : List Bool) : Stacks Port
  | .size => size
  | .base => base
  | .acc => acc
  | .log => log
  | .bucket => bucket
  | _ => []

/-- Connect unary-to-word conversion to the size, pending marks, base, initial unit, and
temporary stack of bucket preparation. -/
def unaryPort : UnaryWord.Port → Port
  | .src => .size
  | .pending => .pending
  | .number => .base
  | .unit => .acc
  | .tmp => .tmp

/-- Connect repeated multiplication to the base, accumulator, factor, product, shifted factor,
sum, and temporary stack. -/
def powerPort : InputPower.Port → Port
  | .base => .base
  | .tmp => .tmp
  | .mul .multiplier => .acc
  | .mul .multiplicand => .factor
  | .mul .accumulator => .product
  | .mul .shifted => .shifted
  | .mul .sum => .sum

/-- Feed the power accumulator to the word ceiling-log scan and collect its marks on the
logarithm stack. -/
def logPort : WordCeilLog.Port → Port
  | .word => .acc
  | .tmp => .tmp
  | .out => .log

/-- Feed logarithm marks into the block-doubling routine and collect the resulting unary
bucket. -/
def bucketPort : InputBucket.Port → Port
  | .src => .log
  | .out => .bucket
  | .tmp => .tmp

private def unary (p : ℕ) := FiniteRoutine.ofStackCode (UnaryWord.code p) unaryPort
  (.alloc (Fin.last (p+1))) (· == .done)
private def power (p : ℕ) := FiniteRoutine.ofStackCode (InputPower.code p) powerPort
  (.round (Fin.last p) .test) (· == .done)
private def logarithm := FiniteRoutine.ofStackCode WordCeilLog.code logPort .reverse (· == .done)
private def bucket (q : ℕ) (hq : 0 < q) := FiniteRoutine.ofStackCode (InputBucket.code q hq)
  bucketPort .init (· == .done)

private def clearCode : StackCode Unit Bool
  | false => .pop () Option.isNone
  | true => .halt true

private def clearBase := FiniteRoutine.ofStackCode clearCode (fun _ => Port.base) false id

/-- One finite control per fixed rational parameter, independent of input length. -/
def routine (p q : ℕ) (hq : 0 < q) : FiniteRoutine Port :=
  ((((unary p).followedBy (power p)).followedBy clearBase).followedBy logarithm).followedBy (bucket q hq)

private theorem unary_run (p n : ℕ) :
    (unary p).Runs (UnaryWord.work p n) (store (List.replicate n true) [] [] [] [])
      (store [] (wordBits (UnaryWord.inputWord p n)) (wordBits (UnaryWord.unitWord p n)) [] []) := by
  apply FiniteRoutine.runs_ofStackCode_framed (by decide) rfl rfl (fun z h => by simp only [beq_iff_eq] at h; subst z; rfl)
    (UnaryWord.runs p n)
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro i hi
    cases i <;> first | rfl | exact (hi .src rfl).elim | exact (hi .number rfl).elim | exact (hi .unit rfl).elim

/-- The allocated width suffices even when the rational numerator is large. -/
theorem power_fits (p n : ℕ) : n^p < 2^(UnaryWord.width p n) := by
  have h : n ≤ 2^(n+1) := (Nat.lt_pow_self (by decide : 1 < 2)).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
  calc
    n^p ≤ (2^(n+1))^p := Nat.pow_le_pow_left h p
    _ = 2^(p*(n+1)) := by rw [← pow_mul, Nat.mul_comm]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by simp [UnaryWord.width, Nat.succ_mul])

private def powerWord (p n : ℕ) : Word (UnaryWord.width p n) := ⟨n^p, power_fits p n⟩

private theorem power_run (p n : ℕ) :
    let w := UnaryWord.width p n
    let x := wordBits (UnaryWord.inputWord p n)
    (power p).Runs (p*(8*w^2+18*w+10)+1) (store [] x (wordBits (UnaryWord.unitWord p n)) [] [])
      (store [] x (wordBits (powerWord p n)) [] []) := by
  have h := InputPower.power_run (Fin.last p) (UnaryWord.inputWord p n) (UnaryWord.unitWord p n)
  simp only [Fin.val_last, UnaryWord.inputWord_val, UnaryWord.unitWord_val, Nat.mul_one] at h
  have he : Fin.ofNat (2 ^ UnaryWord.width p n) (n^p) = powerWord p n :=
    Fin.ext (Nat.mod_eq_of_lt (power_fits p n))
  rw [he] at h
  apply FiniteRoutine.runs_ofStackCode_framed (by decide) rfl rfl (fun z hh => by simp only [beq_iff_eq] at hh; subst z; rfl) h
  · intro k; cases k with
    | base | tmp => rfl
    | mul r => cases r <;> rfl
  · intro k; cases k with
    | base | tmp => rfl
    | mul r => cases r <;> rfl
  · intro i hi; cases i <;> first | rfl | exact (hi (.mul .multiplier) rfl).elim

private theorem clear_run (x a : List Bool) :
    clearBase.Runs (x.length+1) (store [] x a [] []) (store [] [] a [] []) := by
  have loop (l : List Bool) : StackRuns clearCode (l.length+1) false (fun _ => l) true (fun _ => []) := by
    induction l with
    | nil => exact .cons (.pop rfl) (.nil ..)
    | cons b l ih =>
      refine .cons (.pop rfl) ?_
      convert ih using 1
      · rfl
      · funext u; cases u; simp
  apply FiniteRoutine.runs_ofStackCode_framed (by decide) rfl rfl (by intro b h; cases b <;> simp_all [clearCode]) (loop x)
  · intro u; cases u; rfl
  · intro u; cases u; rfl
  · intro i hi; cases i <;> first | rfl | exact (hi () rfl).elim

private theorem log_run (p n : ℕ) :
    ∃ t ≤ 4*(UnaryWord.width p n)+3, logarithm.Runs t (store [] [] (wordBits (powerWord p n)) [] [])
      (store [] [] [] (List.replicate (Nat.clog 2 (n^p)) true) []) := by
  obtain ⟨t, ht, h⟩ := WordCeilLog.runs (wordBits (powerWord p n)) []
  simp only [length_wordBits, TapeWord.value_wordBits, powerWord, List.append_nil] at ht h
  refine ⟨t, ht, ?_⟩
  apply FiniteRoutine.runs_ofStackCode_framed (by decide) rfl rfl (fun z hh => by simp only [beq_iff_eq] at hh; subst z; rfl) h
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro i hi; cases i <;> first | rfl | exact (hi .word rfl).elim | exact (hi .out rfl).elim

private theorem bucket_run (p q n : ℕ) (hq : 0 < q) :
    let k := Nat.clog 2 (n^p)
    let H := 2^(roundedUp p q n)
    ∃ t ≤ (k+1)*(q+10)*(H+1)+1, (bucket q hq).Runs t (store [] [] [] (List.replicate k true) [])
      (store [] [] [] [] (List.replicate H true)) := by
  obtain ⟨t, ht, h⟩ := InputBucket.bucket_run q (Nat.clog 2 (n^p)) hq
  dsimp only
  rw [roundedUp, Nat.clog_pow_left]
  refine ⟨t, ht, ?_⟩
  apply FiniteRoutine.runs_ofStackCode_framed (by decide) rfl rfl (fun z hh => by simp only [beq_iff_eq] at hh; subst z; rfl) h
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro i hi; cases i <;> first | rfl | exact (hi .src rfl).elim | exact (hi .out rfl).elim

/-- With exponent at most one, rounding to a binary power costs at most a
factor of two in the live bucket size. -/
theorem bucket_le {p q n : ℕ} (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n) :
    2^(roundedUp p q n) ≤ 2*n := by
  have e : roundedUp p q n ≤ Nat.clog 2 n := by
    rw [roundedUp, Nat.clog_le_iff_le_pow (Nat.one_lt_pow hq.ne' (by decide))]
    calc
      n^p ≤ n^q := Nat.pow_le_pow_right (by omega) hpq
      _ ≤ (2^(Nat.clog 2 n))^q := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) e).trans
  by_cases h : 1 < n
  · have he := Nat.clog_pos (by decide : 1 < 2) h
    have ht := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    calc
      2^(Nat.clog 2 n) = 2^(Nat.clog 2 n).pred*2 := by
        rw [← pow_succ]
        exact congrArg (2^·) (Nat.succ_pred_eq_of_pos he).symm
      _ ≤ 2*n := by omega
  · have : n = 1 := by omega
    subst n
    decide

/-- The clock's coefficient depends on the fixed rational. Its degree in
the input length is two for all numerators and denominators. -/
def clockCoefficient (p q : ℕ) : ℕ :=
  12*(p+1) + (36*p+1)*(p+1)^2 + 9*(p+1) + (6*(p+1)*(q+10)+1)

theorem runs (p q n : ℕ) (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n) :
    ∃ t ≤ clockCoefficient p q * (n+1)^2,
      (routine p q hq).Runs t (store (List.replicate n true) [] [] [] [])
        (store [] [] [] [] (List.replicate (2^(roundedUp p q n)) true)) := by
  let w := UnaryWord.width p n
  let H := 2^(roundedUp p q n)
  let k := Nat.clog 2 (n^p)
  obtain ⟨t₁, ht₁, hlog⟩ := log_run p n
  obtain ⟨t₂, ht₂, hbucket⟩ := bucket_run p q n hq
  have hclear := clear_run (wordBits (UnaryWord.inputWord p n)) (wordBits (powerWord p n))
  rw [length_wordBits] at hclear
  have hrun := ((((unary_run p n).followedBy (power_run p n)).followedBy hclear).followedBy hlog).followedBy hbucket
  refine ⟨_, ?_, hrun⟩
  have hw : 1 ≤ w := UnaryWord.width_pos p n
  have hsq : w ≤ w^2 := by nlinarith
  have hnsq : n+1 ≤ (n+1)^2 := by nlinarith
  have ha := UnaryWord.work_le p n
  have hb : p*(8*w^2+18*w+10)+1 ≤ (36*p+1)*(p+1)^2*(n+1)^2 := calc
    _ ≤ p*(36*w^2)+w^2 := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ = _ := by simp only [w, UnaryWord.width]; ring
  have hc : (w+1)+t₁ ≤ 9*(p+1)*(n+1)^2 := calc
    _ ≤ 9*w := by change t₁ ≤ 4*w+3 at ht₁; omega
    _ ≤ 9*((p+1)*(n+1)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hnsq)
    _ = _ := by ring
  have hk : k ≤ w := Nat.clog_le_of_le_pow (power_fits p n).le
  have hH : H+1 ≤ 3*(n+1) := by have := bucket_le hq hpq hn; dsimp [H]; omega
  have hd : t₂ ≤ (6*(p+1)*(q+10)+1)*(n+1)^2 := calc
    _ ≤ (k+1)*(q+10)*(H+1)+1 := ht₂
    _ ≤ (2*w)*(q+10)*(3*(n+1))+(n+1)^2 :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hH) (by omega)
    _ = _ := by simp only [w, UnaryWord.width]; ring
  change UnaryWord.work p n + (p*(8*w^2+18*w+10)+1) + (w+1) + t₁ + t₂ ≤ _
  rw [clockCoefficient, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  omega

end RAMTape.InputBucketFromSize

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowModel
section
/-!
# Register layout and outcomes for a physical compare-exchange row

A local partner is fetched from the current block. At a cross-site layer
the outgoing block is compared with the site’s current records and the
incoming partner record supplies the other comparator operand. The flags
are retained in reverse chronological order, just as the output records are.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

/-- Source of the right comparison operand, either the fetched local partner, the outgoing
record, or the incoming record. -/
inductive RightSource | localRegister | outgoing | incoming
  deriving DecidableEq

/-- Select the row stack holding the right operand for this source. -/
def RightSource.port : RightSource → Port
  | .localRegister => .right
  | .outgoing => .crossSend
  | .incoming => .crossReceive

/-- Wire a record comparator into the row stacks, sending its output to the next block and its
validity bit to the flags stack. -/
def comparePorts (src : RightSource) : Sorter.Port → Port
  | .left => .left
  | .right => src.port
  | .width => .width
  | .widthBack => .widthBack
  | .savedLeft => .savedLeft
  | .savedRight => .savedRight
  | .tmp => .selectTmp
  | .next => .next
  | .valid => .flags

theorem comparePorts_injective (src : RightSource) : Function.Injective (comparePorts src) := by
  cases src <;> decide

variable {w B : ℕ}

/-- Choose the smaller or larger raw record according to the comparator orientation, choosing
the first on a minimum tie and the second on a maximum tie. -/
def chosen (keepMin : Bool) (a b : RawSlot w) : RawSlot w :=
  if Sorter.leDecision (Sorter.expected a b) == keepMin then a else b

/-- Test that both raw slots have canonical record tags. -/
def selectOK (a b : RawSlot w) : Bool :=
  Sorter.canonical (fun i => SuccessorTags.Tag.ofNat (a i).val) &&
    Sorter.canonical (fun i => SuccessorTags.Tag.ofNat (b i).val)

/-- Test canonicality of both slots and equality according to the record comparator. -/
def verifyOK (a b : RawSlot w) : Bool := selectOK a b && Sorter.equalDecision (Sorter.expected a b)

/-- All sources of a prepared row except the two cross-site streams. -/
structure Ready (s : Stacks Port) (block : Fin B → RawSlot w) (i j : Fin B)
    (localStride keepMin : Bool) : Prop extends FetchReady w s where
  block_eq : s .current = blockBytes (List.ofFn block)
  row_eq : s .row = List.replicate i.val true
  partner_eq : s .partner = List.replicate j.val true
  orientation : s .orientation = [keepMin]
  localFlag : s .localFlag = [localStride]
  left : s .left = []
  right : s .right = []
  savedLeft : s .savedLeft = []
  savedRight : s .savedRight = []
  selectTmp : s .selectTmp = []

/-- Terminal register values of one row. A cross-site row pushes its verify
flag first and its select flag second. -/
def result (s : Stacks Port) (keepMin : Bool) (a b : RawSlot w)
    (sent : Option (RawSlot w)) (sendTail receiveTail : List Bool) : Stacks Port
  | .partner | .orientation | .localFlag => []
  | .next => (recordBytes (chosen keepMin a b)).reverse ++ s .next
  | .flags => selectOK a b :: (sent.elim (s .flags) (fun x => verifyOK a x :: s .flags))
  | .crossSend => sendTail
  | .crossReceive => receiveTail
  | p => s p

end RAMTape.SortRow

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRecordCode
section
/-! # Returning stack routines for sorting, selecting and validating two complete records -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

open BurstRAM RAMBoundary

/-- Select either a record-equality check or a sorting comparison that retains the designated
minimum or maximum. -/
inductive Mode where
  | verify | select (keepMin : Bool)
  deriving DecidableEq, Fintype

/-- Post-comparison transfer through the saved operands, temporary staging and next-block
output, including the discard and verification cases. -/
inductive Route where
  | verifyLeft | verifyRight | discardOther (takeLeft : Bool) | saved (takeLeft : Bool) | staged
  deriving DecidableEq, Fintype

/-- The stack to drain at this cleanup or transfer step. -/
def Route.src : Route → Port
  | .verifyLeft => .savedLeft
  | .verifyRight => .savedRight
  | .discardOther left => if left then .savedRight else .savedLeft
  | .saved left => if left then .savedLeft else .savedRight
  | .staged => .tmp

/-- Destination for a moved bit, using staging and then the next block for the selected
operand. Verification and discard routes drop the bit. -/
def Route.dst : Route → Option Port
  | .saved _ => some .tmp
  | .staged => some .next
  | _ => none

/-- Control of a five-field comparator, retaining the observed fields, cleanup route and
Boolean verdict through the final return. -/
inductive State where
  | field (i : Fin 5) (info : RecordInfo) (s : FieldState)
  | clean (route : Route) (ok : Bool)
  | put (route : Route) (ok bit : Bool)
  | emit (ok : Bool)
  | done
  deriving DecidableEq, Fintype

/-- Choose the next cleanup, staging or verdict state after exhausting the current route's
source stack. -/
def Route.after (ok : Bool) : Route → State
  | .verifyLeft => .clean .verifyRight ok
  | .verifyRight | .staged => .emit ok
  | .discardOther left => .clean (.saved left) ok
  | .saved _ => .clean .staged ok

/-- Check that each scanned five-word operand is a canonical encoded record. -/
def bothCanonical (info : RecordInfo) : Bool :=
  canonical (fun i ↦ (info i).left) && canonical (fun i ↦ (info i).right)

/-- After all fields are scanned, choose the operand-transfer route and verdict for equality
checking or minimum/maximum selection. -/
def cleanup (mode : Mode) (info : RecordInfo) : State :=
  match mode with
  | .verify => .clean .verifyLeft (bothCanonical info && equalDecision info)
  | .select keepMin => .clean (.discardOther (leDecision info == keepMin)) (bothCanonical info)

private def emptyInfo : RecordInfo := fun _ ↦ ⟨.zero,.zero,.eq⟩

/-- Save the observation for the completed field, then start the next field or proceed to
cleanup after field five. -/
def fieldExit (mode : Mode) (j : Fin 5) (f : RecordInfo) (s : WordState) : State :=
  let newInfo := Function.update f j (observe s)
  if h : j.val + 1 < 5 then .field ⟨j.val+1,h⟩ newInfo (.tick WordState.start)
  else cleanup mode newInfo

/-- Execute the field comparisons, drain or transfer the saved records, and emit the validity
bit for the selected mode. -/
def recordCode (mode : Mode) : StackCode Port State
  | .field j info (.done s) => .goto (fieldExit mode j info s)
  | .field j info s => (fieldCode s).rename id (.field j info)
  | .clean route ok => .pop route.src fun x ↦ x.elim (route.after ok) fun bit ↦
      if route.dst.isSome then .put route ok bit else .clean route ok
  | .put route ok bit => .push (route.dst.getD .tmp) bit (.clean route ok)
  | .emit ok => .push .valid ok .done
  | .done => .halt true

/-- Start at field zero with empty field observations and an initial word comparison state. -/
def entry : State := .field 0 emptyInfo (.tick WordState.start)

/-- Package the five-field record comparator as a returning finite routine for the chosen mode. -/
def routine (mode : Mode) : FiniteRoutine Port :=
  FiniteRoutine.ofStackCode (recordCode mode) id entry (fun s ↦ decide (s = .done))

/-- Sort two raw records and stage the requested minimum or maximum with a canonical-format
verdict. -/
def select (keepMin : Bool) : FiniteRoutine Port := routine (.select keepMin)
/-- Consume both records and emit the verdict that they are canonical and equal in all fields. -/
def verify : FiniteRoutine Port := routine .verify

/-- Validity flag for a sorting selection, requiring both operands to be canonically encoded. -/
def selectOK {w : ℕ} (a b : RawSlot w) : Bool := bothCanonical (expected a b)
/-- Validity flag for checking a transmitted copy, requiring canonical encodings and equal
words in all five fields. -/
def verifyOK {w : ℕ} (a b : RawSlot w) : Bool := selectOK a b && equalDecision (expected a b)

/-- The raw operand selected by the record order and the wire's minimum-or-maximum direction. -/
def chosen {w : ℕ} (keepMin : Bool) (a b : RawSlot w) : RawSlot w :=
  if leDecision (expected a b) == keepMin then a else b

/-- The returned validity bit for a comparison checks both five-word encodings. -/
theorem selectOK_iff {w : ℕ} (hw : 2 ≤ w) (a b : RawSlot w) :
    selectOK a b = true ↔ (∃ r, (RAMSerialization.recordFormat hw).words r = a) ∧
      ∃ r, (RAMSerialization.recordFormat hw).words r = b := by
  simp only [selectOK, bothCanonical, expected, Bool.and_eq_true, canonical_iff hw]

/-- The outgoing field must be exactly the same canonical five words as
the staged local record. -/
theorem verifyOK_iff {w : ℕ} (hw : 2 ≤ w) (a b : RawSlot w) :
    verifyOK a b = true ↔ (∃ r, (RAMSerialization.recordFormat hw).words r = a) ∧ a = b := by
  rw [verifyOK, Bool.and_eq_true, selectOK_iff hw, equalDecision_eq, decide_eq_true_iff]
  constructor
  · exact fun h ↦ ⟨h.1.1, h.2⟩
  · rintro ⟨h,rfl⟩; exact ⟨⟨h,h⟩,rfl⟩

/-- The selected bit string represents the requested comparator output
even when a malformed slot was presented and its validity bit is false. -/
theorem chosen_parsed {w : ℕ} (hw : 2 ≤ w) (keepMin : Bool) (a b : RawSlot w) :
    RAMSort.parsedSlot hw (chosen keepMin a b) =
      if keepMin then min (RAMSort.parsedSlot hw a) (RAMSort.parsedSlot hw b)
      else max (RAMSort.parsedSlot hw a) (RAMSort.parsedSlot hw b) := by
  unfold chosen
  rw [leDecision_eq hw]
  by_cases he : RAMSort.parsedSlot hw a ≤ RAMSort.parsedSlot hw b
  · cases keepMin <;> simp [he]
  · have hr := le_of_not_ge he
    cases keepMin <;> simp [he,min_eq_right hr,max_eq_left hr]

private theorem install_id (base small : Stacks Port) : installStacks id base small = small := by
  funext p
  exact installStacks_at Function.injective_id base small p

private def prefixInfo (n : ℕ) (f : RecordInfo) : RecordInfo :=
  fun i ↦ if i.val < n then f i else emptyInfo i

private def position (mode : Mode) (f : RecordInfo) (n : ℕ) : State :=
  if h : n < 5 then .field ⟨n,h⟩ (prefixInfo n f) (.tick WordState.start) else cleanup mode f

private theorem fieldExit_eq {w : ℕ} (mode : Mode) (j : Fin 5) (a b : RawSlot w) (s : WordState)
    (hobs : observe s = expected a b j) :
    fieldExit mode j (prefixInfo j.val (expected a b)) s = position mode (expected a b) (j.val+1) := by
  let f := expected a b
  have hf : Function.update (prefixInfo j.val f) j (observe s) = prefixInfo (j.val+1) f := by
    funext k
    by_cases he : k = j
    · subst k; simp [prefixInfo, hobs, f]
    · have hn : k.val ≠ j.val := fun hv ↦ he (Fin.ext hv)
      have hlt : k.val < j.val + 1 ↔ k.val < j.val := by omega
      simp [Function.update_of_ne he, prefixInfo, hlt]
  change fieldExit mode j (prefixInfo j.val f) s = position mode f (j.val+1)
  unfold fieldExit
  rw [hf]
  unfold position
  split
  · rfl
  · have hall : prefixInfo (j.val+1) f = f := by
      funext k
      have hk := k.isLt
      simp [prefixInfo, show k.val < j.val+1 by omega]
    simp [hall]

private theorem field_run (mode : Mode) {w : ℕ} (a b : RawSlot w) (j : Fin 5) (base : Bank) :
    StackRuns (recordCode mode) (8*w+3) (position mode (expected a b) j.val)
      {base with left := wordBits (a j) ++ base.left, right := wordBits (b j) ++ base.right, width := List.replicate w true, widthBack := []}.stacks
      (position mode (expected a b) (j.val+1))
      {base with width := List.replicate w true, widthBack := [], savedLeft := (wordBits (a j)).reverse ++ base.savedLeft, savedRight := (wordBits (b j)).reverse ++ base.savedRight}.stacks := by
  let f := expected a b
  have hr := field_runs WordState.start base (wordBits (a j)) (wordBits (b j)) (by simp)
  have hl := hr.lift (target := recordCode mode) id Function.injective_id (.field j (prefixInfo j.val f))
    (fun _ ↦ []) (fun q hq ↦ by cases q <;> first | rfl | contradiction)
  simp only [install_id, length_wordBits] at hl
  rw [position, dite_eq_left j.isLt]
  have hx := fieldExit_eq mode j a b _ (observe_fold a b j)
  exact hl.trans (.cons (.goto (show recordCode mode _ = .goto _ from congrArg StackOp.goto hx)) (.nil ..))

private theorem bytes_fields {w : ℕ} (a : RawSlot w) :
    Boundary.recordBytes a = wordBits (a 0) ++ (wordBits (a 1) ++ (wordBits (a 2) ++
      (wordBits (a 3) ++ wordBits (a 4)))) := by
  rw [Boundary.recordBytes, Boundary.recordWords, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

/-- The five-word pass consumes exactly two records and preserves their
complete bit strings on the two save stacks. -/
theorem record_run (mode : Mode) {w : ℕ} (a b : RawSlot w) (base : Bank) :
    StackRuns (recordCode mode) (5*(8*w+3)) entry
      {base with left := Boundary.recordBytes a ++ base.left, right := Boundary.recordBytes b ++ base.right, width := List.replicate w true, widthBack := []}.stacks
      (cleanup mode (expected a b))
      {base with width := List.replicate w true, widthBack := [], savedLeft := (Boundary.recordBytes a).reverse ++ base.savedLeft, savedRight := (Boundary.recordBytes b).reverse ++ base.savedRight}.stacks := by
  let go (j : Fin 5) (lt rt ls rs : List Bool) :=
    field_run mode a b j {base with left := lt, right := rt, savedLeft := ls, savedRight := rs}
  let n := 8*w+3
  rw [show 5*(8*w+3) = n+(n+(n+(n+n))) by omega]
  simp only [bytes_fields, List.append_assoc, List.reverse_append]
  refine (go 0 _ _ base.savedLeft base.savedRight).trans ?_
  refine (go 1 _ _ _ _).trans ?_
  refine (go 2 _ _ _ _).trans ?_
  refine (go 3 _ _ _ _).trans ?_
  let saved (z : RawSlot w) (s : List Bool) := (wordBits (z 3)).reverse ++
    ((wordBits (z 2)).reverse ++ ((wordBits (z 1)).reverse ++ ((wordBits (z 0)).reverse ++ s)))
  exact go 4 base.left base.right (saved a base.savedLeft) (saved b base.savedRight)

end RAMTape.Sorter

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortCompare
section
/-! # Return values and exact costs of the physical sorting comparator -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

open RAMBoundary

private theorem discard_run (mode : Mode) (r : Route) (ok : Bool) (hd : r.dst = none)
    (s : Stacks Port) (xs : List Bool) :
    StackRuns (recordCode mode) (xs.length + 1) (.clean r ok) (Function.update s r.src xs)
      (r.after ok) (Function.update s r.src []) := by
  induction xs with
  | nil =>
    refine StackRuns.cons (.pop rfl) ?_
    simp only [Function.update_self, List.head?_nil, List.tail_nil, Option.elim_none, Function.update_idem]
    exact .nil ..
  | cons x xs ih =>
    refine StackRuns.cons (.pop rfl) ?_
    simp only [Function.update_self, List.head?_cons, List.tail_cons, Option.elim_some,
      Function.update_idem, hd, Option.isSome_none, Bool.false_eq_true, ite_false]
    exact ih

private def pair (s : Stacks Port) (src dst : Port) (x y : List Bool) : Stacks Port :=
  Function.update (Function.update s src x) dst y

private theorem move_run (mode : Mode) (r : Route) (ok : Bool) (dst : Port)
    (hd : r.dst = some dst) (hne : r.src ≠ dst) (s : Stacks Port) (xs ys : List Bool) :
    StackRuns (recordCode mode) (2*xs.length+1) (.clean r ok) (pair s r.src dst xs ys)
      (r.after ok) (pair s r.src dst [] (xs.reverse ++ ys)) := by
  have getSrc (a b : List Bool) : pair s r.src dst a b r.src = a := by simp [pair, hne]
  have getDst (a b : List Bool) : pair s r.src dst a b dst = b := by simp [pair]
  have setSrc (a b c : List Bool) : Function.update (pair s r.src dst a b) r.src c =
      pair s r.src dst c b := by simp only [pair]; rw [Function.update_comm hne.symm, Function.update_idem]
  have setDst (a b c : List Bool) : Function.update (pair s r.src dst a b) dst c =
      pair s r.src dst a c := by simp [pair]
  induction xs generalizing ys with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, List.reverse_nil, List.nil_append]
    refine StackRuns.cons (.pop rfl) ?_
    simp only [getSrc, List.head?_nil, List.tail_nil, Option.elim_none, setSrc]
    exact .nil ..
  | cons x xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    refine StackRuns.cons (.pop rfl) ?_
    simp only [getSrc, List.head?_cons, List.tail_cons, Option.elim_some, setSrc,
      hd, Option.isSome_some, ite_true]
    refine StackRuns.cons (.push rfl) ?_
    simp only [hd, Option.getD_some, getDst, setDst]
    exact ih (x :: ys)

private theorem discard_bank (mode : Mode) (r : Route) (ok : Bool) (hd : r.dst = none) (s : Bank) :
    StackRuns (recordCode mode) ((s.stacks r.src).length+1) (.clean r ok) s.stacks
      (r.after ok) (s.update r.src []).stacks := by
  simpa only [Function.update_eq_self, Bank.update_stacks] using discard_run mode r ok hd s.stacks (s.stacks r.src)

private theorem move_bank (mode : Mode) (r : Route) (ok : Bool) (dst : Port)
    (hd : r.dst = some dst) (hne : r.src ≠ dst) (s : Bank) :
    StackRuns (recordCode mode) (2*(s.stacks r.src).length+1) (.clean r ok) s.stacks
      (r.after ok) ((s.update r.src []).update dst ((s.stacks r.src).reverse ++ s.stacks dst)).stacks := by
  simpa only [pair, Function.update_eq_self, Bank.update_stacks] using
    move_run mode r ok dst hd hne s.stacks (s.stacks r.src) (s.stacks dst)

private theorem emit_run (mode : Mode) (ok : Bool) (b : Bank) :
    StackRuns (recordCode mode) 1 (.emit ok) b.stacks .done {b with valid := ok :: b.valid}.stacks := by
  refine StackRuns.cons (.push rfl) ?_
  rw [Bank.update_stacks]; exact .nil ..

/-- Isolate two records, leaving the supplied tails and destination history
untouched until they are needed. -/
def ready {w : ℕ} (a b : RawSlot w) (s : Bank) : Bank :=
  {s with left := Boundary.recordBytes a ++ s.left, right := Boundary.recordBytes b ++ s.right,
          width := List.replicate w true, widthBack := [], savedLeft := [], savedRight := [], tmp := []}

/-- A clean return bank with the new validity bit. The caller may latch
this bit or reject as soon as it is false. -/
def returned (w : ℕ) (s : Bank) (ok : Bool) (bytes : List Bool) : Bank :=
  {s with width := List.replicate w true, widthBack := [], savedLeft := [], savedRight := [], tmp := [],
          next := bytes ++ s.next, valid := ok :: s.valid}

private def saved {w : ℕ} (a b : RawSlot w) (s : Bank) : Bank :=
  {s with width := List.replicate w true, widthBack := [], savedLeft := (Boundary.recordBytes a).reverse,
          savedRight := (Boundary.recordBytes b).reverse, tmp := []}

private theorem scan_saved (mode : Mode) {w : ℕ} (a b : RawSlot w) (s : Bank) :
    StackRuns (recordCode mode) (5*(8*w+3)) entry (ready a b s).stacks
      (cleanup mode (expected a b)) (saved a b s).stacks := by
  simpa only [ready,saved,List.append_nil] using
    record_run mode a b {s with savedLeft := [], savedRight := [], tmp := []}

private theorem returning (mode : Mode) (k : ℕ) (s t : Bank)
    (h : StackRuns (recordCode mode) k entry s.stacks .done t.stacks) :
    (routine mode).Runs k s.stacks t.stacks := by
  apply FiniteRoutine.runs_ofStackCode_framed (ports := id) Function.injective_id
    (normal := fun q ↦ decide (q = State.done)) (entry := entry) (exit := .done)
    (by rfl) (by rfl) (fun q hq ↦ by obtain rfl := of_decide_eq_true hq; rfl) h
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact fun j hj ↦ (hj j rfl).elim

/-- Verifying an outgoing slot compares all five raw words and rejects
noncanonical records through the returned bit. No input values affect its clock. -/
theorem verify_runs {w : ℕ} (a b : RawSlot w) (s : Bank) :
    verify.Runs (50*w+18) (ready a b s).stacks (returned w s (verifyOK a b) []).stacks := by
  let ok := verifyOK a b
  let start := saved a b s
  let x := start.update .savedLeft []
  let y := x.update .savedRight []
  have h₀ := scan_saved .verify a b s
  have h₁ := discard_bank .verify .verifyLeft ok rfl start
  have h₂ := discard_bank .verify .verifyRight ok rfl x
  have h₃ := emit_run .verify ok y
  have hh := h₀.trans (h₁.trans (h₂.trans h₃))
  simp only [Route.src, start, x, saved, Bank.update, Bank.stacks, List.length_reverse,
    Boundary.length_recordBytes] at hh
  apply returning
  convert hh using 1 <;> first | rfl | omega

private theorem select_left {w : ℕ} (keepMin ok : Bool) (a b : RawSlot w) (s : Bank) :
    StackRuns (recordCode (.select keepMin)) (25*w+4) (.clean (.discardOther true) ok) (saved a b s).stacks
      .done (returned w s ok (Boundary.recordBytes a).reverse).stacks := by
  let mode := Mode.select keepMin
  let start := saved a b s
  let x := start.update .savedRight []
  let y := (x.update .savedLeft []).update .tmp ((x.stacks .savedLeft).reverse ++ x.stacks .tmp)
  let z := (y.update .tmp []).update .next ((y.stacks .tmp).reverse ++ y.stacks .next)
  have hd := discard_bank mode (.discardOther true) ok rfl start
  have hm := move_bank mode (.saved true) ok .tmp rfl (by decide) x
  have hn := move_bank mode .staged ok .next rfl (by decide) y
  have he := emit_run mode ok z
  have hh := hd.trans (hm.trans (hn.trans he))
  simp only [start,x,y,z,saved,Bank.update,Bank.stacks,Route.src,ite_true,List.length_reverse,
    List.reverse_reverse,List.append_nil,Boundary.length_recordBytes] at hh
  convert hh using 1 <;> first | rfl | omega

private theorem select_right {w : ℕ} (keepMin ok : Bool) (a b : RawSlot w) (s : Bank) :
    StackRuns (recordCode (.select keepMin)) (25*w+4) (.clean (.discardOther false) ok) (saved a b s).stacks
      .done (returned w s ok (Boundary.recordBytes b).reverse).stacks := by
  let mode := Mode.select keepMin
  let start := saved a b s
  let x := start.update .savedLeft []
  let y := (x.update .savedRight []).update .tmp ((x.stacks .savedRight).reverse ++ x.stacks .tmp)
  let z := (y.update .tmp []).update .next ((y.stacks .tmp).reverse ++ y.stacks .next)
  have hd := discard_bank mode (.discardOther false) ok rfl start
  have hm := move_bank mode (.saved false) ok .tmp rfl (by decide) x
  have hn := move_bank mode .staged ok .next rfl (by decide) y
  have he := emit_run mode ok z
  have hh := hd.trans (hm.trans (hn.trans he))
  simp only [start,x,y,z,saved,Bank.update,Bank.stacks,Route.src,Bool.false_eq_true,ite_false,
    List.length_reverse,List.reverse_reverse,List.append_nil,Boundary.length_recordBytes] at hh
  convert hh using 1 <;> first | rfl | omega

/-- Select the comparator output and append its reversed five-word encoding
to the backward destination block. All scratch stacks are empty on return. -/
theorem select_runs {w : ℕ} (keepMin : Bool) (a b : RawSlot w) (s : Bank) :
    (select keepMin).Runs (65*w+19) (ready a b s).stacks
      (returned w s (selectOK a b) (Boundary.recordBytes (chosen keepMin a b)).reverse).stacks := by
  apply returning
  rw [show 65*w+19 = 5*(8*w+3)+(25*w+4) by omega]
  apply (scan_saved (.select keepMin) a b s).trans
  by_cases h : (leDecision (expected a b) == keepMin) = true
  · simpa [cleanup,h,chosen,selectOK] using select_left keepMin (selectOK a b) a b s
  · have hf := Bool.eq_false_iff.mpr h
    simpa [cleanup,hf,chosen,selectOK] using select_right keepMin (selectOK a b) a b s

end RAMTape.Sorter

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowProgram
section
/-!
# The fixed finite stack control for one sorting row

The public address routine delivers the local-stride and orientation bits.
A local row fetches both operands from the current array. A cross-site row
verifies the sent copy and then combines a freshly fetched local record
with the receive. The two physical incident streams are consumed only by
the corresponding cross-site operations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

/-- Run the row comparator on the chosen right operand and retain the minimum or maximum as
directed. -/
def select (src : RightSource) (keepMin : Bool) : FiniteRoutine Port :=
  (Sorter.select keepMin).onPorts (comparePorts src)

/-- Compare the staged local record with the outgoing record and emit the verification flag. -/
def verify : FiniteRoutine Port := Sorter.verify.onPorts (comparePorts .outgoing)

/-- Pop the public comparator orientation and consume the two staged
records. A missing address decision rejects. -/
def oriented (src : RightSource) : FiniteRoutine Port :=
  .ofRoutine (Routine.popCase Port.orientation (Routine.halt false) (select src false).body
    (select src true).body)

/-- Fetch the current row and its local partner, then apply the comparison in the requested
orientation. -/
def localPass : FiniteRoutine Port :=
  (fetch .first).followedBy ((fetch .other).followedBy (oriented .localRegister))

/-- Verify the outgoing copy against the current row, fetch that row again, and compare it with
the incoming partner. -/
def crossPass : FiniteRoutine Port :=
  (fetch .first).followedBy (verify.followedBy ((fetch .first).followedBy (oriented .incoming)))

private def branch : FiniteRoutine Port :=
  .ofRoutine (Routine.popCase Port.localFlag (Routine.halt false) crossPass.body localPass.body)

/-- Dispatch on the local-stride flag, execute the corresponding row pass, and clear the
partner offset. -/
def program : FiniteRoutine Port := branch.followedBy clearPartner

end RAMTape.SortRow

end VPVNP
end Computability
end OAI
end
