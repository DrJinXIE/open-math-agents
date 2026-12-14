-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0254
import OAI.Fused.B0255x0
import OAI.Fused.B0208
import OAI.Fused.B0233x2
import OAI.Fused.B0252x0
import Mathlib.Algebra.Order.Floor.Div
import OAI.Fused.B0222

-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMCode
section
/-!
# The tally stage of the common team evaluator

The frame at public argument zero supplies the ten words in slots 32–41. The
routine first accumulates its verified local record stream, then decodes the
common bit broadcast, verifies the team's row, and writes all global totals.
The same finite table runs at every width and on every team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- Slots 32–35 give the local tally base, dimension, record base and record count. -/
def scatterSetup : Code := .block [
  readFrame 48 60 61 32, readFrame 49 60 61 33, readFrame 50 60 61 34,
  readFrame 52 60 61 35, .binary .add 51 52 52, .binary .add 51 50 51,
  .constant 63 1]

/-- Slots 36–38,40 give the input bit address, decoded base, team count, and bit width. -/
def packSetup : Code := .block [
  readFrame 50 60 61 36, readFrame 53 60 61 37, readFrame 51 60 61 38,
  readFrame 54 60 61 33, .binary .mul 51 51 54, readFrame 52 60 61 40, .constant 63 1]

/-- Compute the beginning of the current team's row using its public number in slot 39. -/
def verifySetup : Code := .block [
  readFrame 48 60 61 32, readFrame 49 60 61 33, readFrame 50 60 61 37,
  readFrame 54 60 61 39, .binary .mul 54 54 49, .binary .add 50 50 54,
  .binary .add 49 48 49, .constant 63 1]

/-- Start the column scan at coordinate zero. The final output bank is in slot 41. -/
def aggregateSetup : Code := .block [
  readFrame 49 60 61 33, readFrame 50 60 61 38, readFrame 58 60 61 41,
  readFrame 59 60 61 37, .constant 56 0, .constant 63 1]

/-- The complete fixed native subprogram for the two subtotal vectors. -/
def stage : Code := .block [
  scatterSetup, DiagonalTallyScatter.scatter, packSetup, DiagonalTallyBits.pack,
  verifySetup, verifyRow, aggregateSetup, aggregate]

/-- All tally instructions are deterministic. -/
theorem stage_deterministic : stage.deterministic = true := by decide

/-- Each successful path returns to its caller, where the Fourier reader can use the
computed coordinates. No internal instruction accepts early. -/
theorem stage_withoutAccept : stage.withoutAccept = true := by decide

/-- Distinct RAM histories never multiply the contribution of a valid subtotal row. -/
theorem stage_unique {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t u : Bank w} {m mt mu : Memory w} {es fs}
    (a : Runs pub macros stage s m es t mt) (b : Runs pub macros stage s m fs u mu) :
    es = fs ∧ t = u ∧ mt = mu := a.unique_of_deterministic stage_deterministic b

/-- A run of the assembled table has exactly its recorded choice tape and trace. -/
theorem stage_execute_iff {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t : Bank w} {m mt : Memory w} {es} (h : Runs pub macros stage s m es t mt)
    (bits : List (List Bool)) (fs : List (TeamRAM.Event w)) :
    TeamRAM.execute (stage.program.fetch pub macros) ⟨0,s⟩ m bits = some fs ↔
      fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  rw [Code.execute_iff_runs (c := stage) stage_withoutAccept]
  constructor
  · rintro ⟨⟨z,mz,run⟩,rfl⟩
    obtain ⟨rfl,_,_⟩ := stage_unique h run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,h⟩,rfl⟩

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMFrame
section
/-! # The ten public frame words of the tally stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- The fixed directory positions supplying the tally kernels. -/
structure Frame extends TotalsFrame where
  /-- Base of this team's local count array. -/
  localBase : ℕ
  /-- Start of the sparse coordinate/increment record stream. -/
  records : ℕ
  /-- Number of sparse records. -/
  count : ℕ
  /-- First input bit of the subtotal part of the common prefix. -/
  rawBits : ℕ
  /-- Number of this team in the common team order. -/
  team : ℕ
  /-- Number of binary places in each broadcast subtotal. -/
  width : ℕ

/-- Public argument zero identifies the directory. Its ten physical words encode
the addresses and dimensions used by all four fixed fragments. -/
def Frame.resident (f : Frame) {w : ℕ} (pub : Arg → Word w) (m : Memory w) : Prop :=
  let a := (pub 0).val
  (m (a+32)).val = f.localBase ∧ (m (a+33)).val = f.dim ∧ (m (a+34)).val = f.records ∧
  (m (a+35)).val = f.count ∧ (m (a+36)).val = f.rawBits ∧ (m (a+37)).val = f.claims ∧
  (m (a+38)).val = f.teams ∧ (m (a+39)).val = f.team ∧ (m (a+40)).val = f.width ∧
  (m (a+41)).val = f.totals

/-- Sufficient word-address space for the finite directory and every array cursor,
including the one-past-the-end cursor used in a terminating test. -/
def Frame.addressesFit (f : Frame) (w base : ℕ) : Prop :=
  base+41 < 2^w ∧ f.localBase+f.dim < 2^w ∧ f.records+2*f.count < 2^w ∧
    f.rawBits+(f.teams*f.dim)*f.width < 2^w ∧
    f.claims+f.teams*f.dim+f.dim < 2^w ∧ f.totals+f.dim < 2^w ∧
    f.team < f.teams ∧ f.teams < 2^w ∧ f.width ≤ w

private theorem fit_index (f : Frame) {w a : ℕ} (hf : f.addressesFit w a) :
    f.team*f.dim < 2^w ∧ f.claims+f.team*f.dim < 2^w ∧
      f.claims+f.team*f.dim+f.dim < 2^w := by
  obtain ⟨_,_,_,_,hc,_,ht,_,_⟩ := hf
  have hh := Nat.mul_le_mul_right f.dim ht.le
  omega

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (m : Memory w)
  (s : Bank w) (f : Frame)

private abbrev safe (c : Code) (w : ℕ) (pub : Arg → Word w) (m : Memory w) (s : Bank w) :=
  c.safeReadOnly w (readings pub) (readings m) (readings s)

private abbrev result (c : Code) {w : ℕ} (pub : Arg → Word w) (m : Memory w) (s : Bank w) :=
  c.evalNat (readings pub) (readings m) (readings s)

set_option maxRecDepth 3000 in
private theorem scatterSetup_spec (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    safe scatterSetup w pub m s ∧
    let t := result scatterSetup pub m s
    t 48 = f.localBase ∧ t 49 = f.dim ∧ t 50 = f.records ∧ t 51 = f.records+2*f.count ∧ t 63 = 1 := by
  obtain ⟨h32,h33,h34,h35,_,_,_,_,_,_⟩ := hr
  obtain ⟨hdir,_,hstop,_,_,_,_,_,_⟩ := hf
  have hw : w ≠ 0 := by intro hw; subst w; simp at hdir
  simp [safe,result,scatterSetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
    addressOpFits,addressOp,readings,Function.update,h32,h33,h34,h35]; omega

/-- Read the directory, calculate the record end pointer, and load the scatter ABI. -/
theorem scatterSetup_runs (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    ∃ es t, Runs pub mac scatterSetup s m es t m ∧ traceCost es ≤ scatterSetup.slots ∧
      DiagonalTallyScatter.Loaded t f.localBase f.dim f.records (f.records+2*f.count) := by
  obtain ⟨safe, he⟩ := scatterSetup_spec pub m s f hr hf
  obtain ⟨es,t,r,c,ht⟩ := Code.runReadOnly scatterSetup pub mac m s safe
  refine ⟨es,t,r,c,?_⟩
  change readings t 48 = _ ∧ readings t 49 = _ ∧ readings t 50 = _ ∧ readings t 51 = _ ∧
    readings t 63 = _
  rw [ht]
  exact he

set_option maxRecDepth 3000 in
private theorem packSetup_spec (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    safe packSetup w pub m s ∧
    let t := result packSetup pub m s
    t 50 = f.rawBits ∧ t 51 = f.teams*f.dim ∧ t 52 = f.width ∧ t 53 = f.claims ∧ t 63 = 1 := by
  obtain ⟨_,h33,_,_,h36,h37,h38,_,h40,_⟩ := hr
  obtain ⟨hdir,_,_,_,hclaim,_,_,_,_⟩ := hf
  have hw : w ≠ 0 := by intro hw; subst w; simp at hdir
  simp [safe,result,packSetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
    addressOpFits,addressOp,readings,Function.update,h33,h36,h37,h38,h40]; omega

/-- Read the input and output cursors and the fixed-length broadcast encoding. -/
theorem packSetup_runs (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    ∃ es t, Runs pub mac packSetup s m es t m ∧ traceCost es ≤ packSetup.slots ∧
      (t 50).val = f.rawBits ∧ (t 51).val = f.teams*f.dim ∧ (t 52).val = f.width ∧
      (t 53).val = f.claims ∧ (t 63).val = 1 := by
  obtain ⟨safe, he⟩ := packSetup_spec pub m s f hr hf
  obtain ⟨es,t,r,c,ht⟩ := Code.runReadOnly packSetup pub mac m s safe
  dsimp only [result] at he
  rw [← ht] at he
  exact ⟨es,t,r,c,he⟩

set_option maxRecDepth 3000 in
private theorem verifySetup_spec (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    safe verifySetup w pub m s ∧
    let t := result verifySetup pub m s
    t 48 = f.localBase ∧ t 49 = f.localBase+f.dim ∧ t 50 = f.claims+f.team*f.dim ∧ t 63 = 1 := by
  obtain ⟨h32,h33,_,_,_,h37,_,h39,_,_⟩ := hr
  have h := fit_index f hf
  obtain ⟨hdir,hlocal,_,_,_,_,_,_,_⟩ := hf
  have hw : w ≠ 0 := by intro hw; subst w; simp at hdir
  simp [safe,result,verifySetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
    addressOpFits,addressOp,readings,Function.update,h32,h33,h37,h39]; omega

private theorem eq_word_of_val {n : ℕ} {v : Word w} (h : v.val = n) : v = word w n := by
  subst n
  exact Fin.ext (word_val _ _ v.isLt).symm

/-- The local verifier is positioned on the exact row selected by its public team number. -/
theorem verifySetup_runs (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    ∃ es t, Runs pub mac verifySetup s m es t m ∧ traceCost es ≤ verifySetup.slots ∧
      t 48 = word w f.localBase ∧ t 49 = word w (f.localBase+f.dim) ∧
      t 50 = word w (f.claims+f.team*f.dim) ∧ t 63 = 1 := by
  obtain ⟨safe, he⟩ := verifySetup_spec pub m s f hr hf
  obtain ⟨es,t,r,c,ht⟩ := Code.runReadOnly verifySetup pub mac m s safe
  dsimp only [result] at he
  rw [← ht] at he
  exact ⟨es,t,r,c, eq_word_of_val he.1, eq_word_of_val he.2.1,
    eq_word_of_val he.2.2.1, eq_word_of_val he.2.2.2⟩

set_option maxRecDepth 3000 in
private theorem aggregateSetup_spec (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    safe aggregateSetup w pub m s ∧
    let t := result aggregateSetup pub m s
    t 49 = f.dim ∧ t 50 = f.teams ∧ t 58 = f.totals ∧ t 59 = f.claims ∧ t 63 = 1 ∧ t 56 = 0 := by
  obtain ⟨_,h33,_,_,_,h37,h38,_,_,h41⟩ := hr
  obtain ⟨hdir,_,_,_,_,_,_,_,_⟩ := hf
  have hw : w ≠ 0 := by intro hw; subst w; simp at hdir
  simp [safe,result,aggregateSetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
    addressOpFits,addressOp,readings,Function.update,h33,h37,h38,h41]; omega

/-- The aggregation reads every team in the same order and stores into the public output bank. -/
theorem aggregateSetup_runs (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    ∃ es t, Runs pub mac aggregateSetup s m es t m ∧ traceCost es ≤ aggregateSetup.slots ∧
      f.toTotalsFrame.loaded t ∧ t 56 = 0 := by
  obtain ⟨safe, he⟩ := aggregateSetup_spec pub m s f hr hf
  obtain ⟨es,t,r,c,ht⟩ := Code.runReadOnly aggregateSetup pub mac m s safe
  dsimp only [result] at he
  rw [← ht] at he
  exact ⟨es,t,r,c, ⟨eq_word_of_val he.1, eq_word_of_val he.2.1, eq_word_of_val he.2.2.1,
    eq_word_of_val he.2.2.2.1, eq_word_of_val he.2.2.2.2.1⟩, eq_word_of_val he.2.2.2.2.2⟩

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMTrace
section
/-! # Ordinary ticks in the tally stage

Tally assembly uses neither signed returns, private calls nor branch guesses.
Consequently every genuine tick contributes one positive factor and costs exactly
one tick, including each individual shared word probe.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA

/-- Only ordinary deterministic operations occur on either side of every control branch. -/
def ordinary : Code → Bool
  | .sign _ | .call .. | .choose .. => false
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b => ordinary a && ordinary b
  | .whileLt _ _ body => ordinary body
  | _ => true

private def ordinaryInstruction {w : ℕ} {S : Type*} : TeamRAM.Instr w S → Prop
  | .accept | .reject | .localStep _ .plus | .load .. | .store .. => True
  | _ => False

private theorem ordinary_atom {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {act bs words sign} (h : ordinary c = true)
    (ha : (c.atom pub mac s).action = some act)
    (hb : (c.atom pub mac s).advance bs words = some (t,sign)) :
    bs = [] ∧ sign = .plus ∧ act.extra = 0 := by
  have ok : ordinaryInstruction (c.atom pub mac s) := by
    cases c <;> try contradiction
    all_goals dsimp only [Code.atom]
    all_goals first | trivial | (split <;> trivial)
  generalize hh : c.atom pub mac s = i at ok ha hb
  cases i with
  | accept | reject => cases ha
  | call | choose => contradiction
  | localStep next z =>
    cases z <;> try contradiction
    cases ha
    cases bs <;> cases words <;> simp [TeamRAM.Instr.advance] at hb
    rcases hb with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  | load | store =>
    cases ha
    cases bs <;> cases words <;> simp [TeamRAM.Instr.advance] at hb
    all_goals rename_i tail; cases tail <;> simp at hb
    all_goals rcases hb with ⟨rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩

/-- On any ordinary assembly run, every event costs one native tick and has sign +1. -/
theorem ordinary_run {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {m mt : Memory w} {es} (hc : ordinary c = true)
    (r : Runs pub mac c s m es t mt) :
    ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0 := by
  induction r with
  | atom _ ha hb =>
    obtain ⟨rfl,rfl,hex⟩ := ordinary_atom hc ha hb
    simp [hex]
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hc
    exact fun e he => (List.mem_append.mp he).elim (ih₁ h₁ e) (ih₂ h₂ e)
  | ifEq _ ih | ifLt _ ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hc
    have hh := ih (by split <;> assumption)
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨rfl,rfl,rfl⟩
    · exact hh e h
  | choose => contradiction
  | whileDone => simp [tick,TeamTranscript.Action.extra]
  | whileStep _ _ _ ih₁ ih₂ =>
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨rfl,rfl,rfl⟩
    · exact (List.mem_append.mp h).elim (ih₁ hc e) (ih₂ hc e)

/-- The chronological trace length equals the full burst-accounting cost on such a run. -/
theorem ordinary_cost {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {m mt : Memory w} {es} (hc : ordinary c = true)
    (r : Runs pub mac c s m es t mt) : traceCost es = es.length := by
  have h := ordinary_run hc r
  clear hc r
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := (h e List.mem_cons_self).2.2
    simp only [traceCost, VPVNP.RAMBuckets.cost, he, Nat.add_zero, List.length_cons]
    change 1+traceCost es = _
    rw [ih (fun x hx => h _ (.tail _ hx))]
    omega

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyBitsPack
section
/-! # Exact native trace and output words of the broadcast decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK)
open VPVNP.TapeWord (value value_lt)

variable {w : ℕ}

/-- Outside the destination interval the final memory agrees with its input. -/
theorem outputMemory_outside (m : Memory w) (d a : ℕ) (xs : List (List Bool))
    (h : a < d ∨ d+xs.length ≤ a) : outputMemory m d xs a = m a := by
  induction xs generalizing d m with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at h
    rw [outputMemory, ih _ _ (by omega),Function.update_of_ne (by omega)]

/-- The output word at each coordinate is the decoded little-endian value of exactly
its own `width` bits, including when the width is zero. -/
theorem outputMemory_word (m : Memory w) (d : ℕ) (xs : List (List Bool)) (i : ℕ) (hi : i < xs.length) :
    outputMemory m d xs (d+i) = word w (value xs[i]) := by
  induction xs generalizing m d i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => simp [outputMemory,outputMemory_outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
    | succ i =>
      have hi' : i < bs.length := by simpa using hi
      simpa [outputMemory,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        ih (Function.update m d (word w (value b))) (d+1) i hi'

/-- The raw value fits without truncation under the checked machine-width condition. -/
theorem outputMemory_word_val (m : Memory w) (d : ℕ) (xs : List (List Bool)) (i : ℕ)
    (hi : i < xs.length) (hfit : xs[i].length ≤ w) :
    (outputMemory m d xs (d+i)).val = value xs[i] := by
  rw [outputMemory_word m d xs i hi]
  exact word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide) hfit))

/-- The exact number of ticks through the width guard, setup, and both packing loops. -/
def ticks (count width : ℕ) := widthTicks width + 1 + (count*(8*width+8)+1)

/-- The decoder has linear cost in the number of input bits and output words. -/
theorem ticks_le (count width : ℕ) : ticks count width ≤ 8*count*(width+1)+8 := by
  unfold ticks widthTicks
  split <;> nlinarith

/-- On a disjoint bounded layout and a canonical bit stream the physical instruction
table decodes every broadcast word. Registers outside the documented ABI scratch
are preserved and the event record has no private guesses or sign changes. -/
theorem pack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (xs : List (List Bool)) {p d width : ℕ} (hp : (s 50).val = p) (hd : (s 53).val = d)
    (hc : (s 51).val = xs.length) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hwidth : width ≤ w) (hwords : ∀ b ∈ xs, b.length = width)
    (hfit : p+xs.length*width < 2^w) (hdfit : d+xs.length < 2^w)
    (hsep : p+xs.length*width ≤ d ∨ d+xs.length ≤ p) (hb : WordsAt m p xs) :
    ∃ es t, Runs pub mac pack s m es t (outputMemory m d xs) ∧
      TraceOK es [] (ticks xs.length width) ∧ Preserves scratch s t ∧
      (t 50).val = p+xs.length*width ∧ (t 53).val = d+xs.length := by
  obtain ⟨es,t,guard,ht,hp₁⟩ := widthGuard_runs pub mac s m hone (hw ▸ hwidth)
  let u := Function.update t (54 : Reg) (0 : Word w)
  have init : Runs pub mac (.constant 54 0) t m [tick w] u m := Runs.localStep _ rfl rfl
  have hu (j : Reg) (h : j ∉ [54,60,61]) : u j = s j := by
    simp at h
    simp [u,h,hp₁ j (by simp [h])]
  obtain ⟨fs,z,run,hfs,hp₂,hz,hz'⟩ := wordsLoop_runs pub mac u m xs
    ((congrArg Fin.val (hu 50 (by decide))).trans hp) ((congrArg Fin.val (hu 53 (by decide))).trans hd)
    (i := 0) (by simp [u]) ((congrArg Fin.val (hu 51 (by decide))).trans hc)
    ((congrArg Fin.val (hu 52 (by decide))).trans hw) ((congrArg Fin.val (hu 63 (by decide))).trans hone)
    (Nat.zero_add _) hwords hfit hdfit hsep hb
  refine ⟨_,z,.seq guard (.seq init run),?_,?_,hz,hz'⟩
  · have h₁ : TraceOK [tick w] [] 1 := by simp [TraceOK,tick]
    simpa [ticks,hw,Nat.add_assoc] using ht.append (h₁.append hfs)
  · intro j hj
    apply (hp₂ j hj).trans
    apply hu
    simp [scratch] at hj
    simp [hj]

/-- Native acceptance at any choice tape is unique for a returning pack execution. -/
theorem pack_execute_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt}
    (h : Runs pub mac pack s m es t mt) (bits : List (List Bool)) (fs : List (TeamRAM.Event w)) :
    TeamRAM.execute (pack.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
      fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  rw [Code.execute_iff_runs (c := pack) (by decide)]
  constructor
  · rintro ⟨⟨z,mz,run⟩,rfl⟩
    obtain ⟨rfl,_,_⟩ := h.unique_of_deterministic (by decide) run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,h⟩,rfl⟩

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMStage
section
/-! # Linked execution of the complete distributed tally stage

The only comparison with the candidate common prefix is the check of the current
team's own row. Every entry of the global output is computed from that prefix. Once
all teams pass their checks, the broadcast therefore has one possible value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ}

/-- The encoded subtotal proposed at a given team and coordinate. -/
def claimWord (f : Frame) (xs : List (List Bool)) (i j : ℕ) : Word w :=
  word w (VPVNP.TapeWord.value (xs[j+f.dim*i]?.getD []))

/-- The directory and input words immediately before and after decoding the broadcast. -/
structure Input {w : ℕ} (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (rs : List (ℕ × ℕ)) (xs : List (List Bool)) : Prop where
  /-- All pointers and dimensions including end sentinels fit. -/
  fits : f.addressesFit w (pub 0).val
  /-- The original directory. -/
  initialFrame : f.resident pub m
  /-- The sparse record stream occupies its prescribed interval. -/
  recordsAt : DiagonalTallyScatter.RecordsAt m f.records rs
  /-- The record count agrees with the installed frame. -/
  recordCount : rs.length = f.count
  /-- Every coordinate is in the combined tally bank. -/
  coords : ∀ r ∈ rs, r.1 < f.dim
  /-- No partial sum wraps at any physical counter address. -/
  sumsFit : ∀ a, (m a).val + DiagonalTallyScatter.incrementAt f.localBase a rs < 2^w
  /-- Scatter does not overwrite its yet-unread records. -/
  separate : DiagonalTallyScatter.Separate f.localBase f.dim f.records (f.records+2*f.count)
  /-- The scalar directory remains readable after the local updates. -/
  afterLocalFrame : f.resident pub (DiagonalTallyScatter.after f.localBase rs m)
  /-- The bit stream of common, fixed-width subtotal words remains readable after scatter. -/
  bitsAt : DiagonalTallyBits.WordsAt (DiagonalTallyScatter.after f.localBase rs m) f.rawBits xs
  /-- The broadcast has one word for every team and coordinate. -/
  claimCount : xs.length = f.teams*f.dim
  /-- Every subtotal has its exact fixed binary length. -/
  wordLengths : ∀ b ∈ xs, b.length = f.width
  /-- The raw and decoded intervals do not overlap. -/
  packSeparate : f.rawBits+(f.teams*f.dim)*f.width ≤ f.claims ∨
    f.claims+f.teams*f.dim ≤ f.rawBits
  /-- The scalar directory is readable at both final subroutines. -/
  decodedFrame : f.resident pub (DiagonalTallyBits.outputMemory (DiagonalTallyScatter.after f.localBase rs m) f.claims xs)
  /-- The global output follows the decoded claim array. -/
  totalsSeparate : f.claims+f.dim*f.teams ≤ f.totals
  /-- The decoded subtotal words are separate from the local count bank. -/
  localSeparate : f.localBase+f.dim ≤ f.claims ∨ f.claims+f.teams*f.dim ≤ f.localBase

/-- The linked routine returns after the four directory reads and the sparse
update, bit decode, one row check, and all column sums. -/
def costBound (f : Frame) : ℕ :=
  scatterSetup.slots + packSetup.slots + verifySetup.slots + aggregateSetup.slots +
    (13*f.count+3) + (8*(f.teams*f.dim)*(f.width+1)+8) + (6*f.dim+1) +
    ((5*f.teams+8)*f.dim+1)

/-- Every encoded word appears at its prescribed rectangular address in the decoded memory. -/
theorem contains_claimWord (f : Frame) (xs : List (List Bool)) (m : Memory w)
    (hx : xs.length = f.teams*f.dim) :
    f.toTotalsFrame.contains (claimWord f xs) (DiagonalTallyBits.outputMemory m f.claims xs) := by
  intro i hi j hj
  have hj' : j+f.dim*i < xs.length := by
    rw [hx, Nat.mul_comm f.teams f.dim]
    have h := Nat.mul_le_mul_left f.dim (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at h
    omega
  rw [Nat.add_assoc, DiagonalTallyBits.outputMemory_word _ _ _ _ hj']
  simp [claimWord, List.getElem?_eq_getElem hj']

/-- The actual linked table has a positive, choice-free path for a valid assignment
and a broadcast agreeing with its own row. At the output it has written precisely the
sums of the individual decoded subtotal words. -/
theorem stage_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (h : Input f pub m rs xs)
    (hm : ∀ j < f.dim, DiagonalTallyScatter.after f.localBase rs m (f.localBase+j) =
      claimWord f xs f.team j) :
    let packed := DiagonalTallyBits.outputMemory (DiagonalTallyScatter.after f.localBase rs m) f.claims xs
    ∃ es t, Runs pub mac stage s m es t (writeTotals f.toTotalsFrame
        (fun j => ∑ i : Fin f.teams, claimWord f xs i.val j) packed 0 f.dim) ∧
      traceCost es ≤ costBound f ∧ ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0 := by
  let localMem := DiagonalTallyScatter.after f.localBase rs m
  let packed := DiagonalTallyBits.outputMemory localMem f.claims xs
  have hh := h.fits
  obtain ⟨dir,localFit,recordFit,rawFit,claimFit,totalFit,teamFit,teamsFit,widthFit⟩ := hh
  obtain ⟨a,s₁,r₁,c₁,loaded⟩ := scatterSetup_runs pub mac m s f h.initialFrame h.fits
  obtain ⟨b,s₂,r₂,_,_,c₂⟩ := DiagonalTallyScatter.scatter_runs pub mac s₁ m rs loaded (by rw [h.recordCount])
    localFit.le h.separate h.recordsAt h.coords h.sumsFit
  obtain ⟨c,s₃,r₃,c₃,p₅₀,p₅₁,p₅₂,p₅₃,p₆₃⟩ := packSetup_runs pub mac localMem s₂ f h.afterLocalFrame h.fits
  obtain ⟨d,s₄,r₄,c₄,_,_,_⟩ := DiagonalTallyBits.pack_runs pub mac s₃ localMem xs p₅₀ p₅₃
    (p₅₁.trans h.claimCount.symm) p₅₂ p₆₃ widthFit h.wordLengths
    (h.claimCount ▸ rawFit) (by rw [h.claimCount]; omega)
    (h.claimCount ▸ h.packSeparate) h.bitsAt
  obtain ⟨e,s₅,r₅,c₅,h₄₈,h₄₉,h₅₀,h₆₃⟩ := verifySetup_runs pub mac packed s₄ f h.decodedFrame h.fits
  have table := contains_claimWord f xs localMem h.claimCount
  have indexFit := Nat.mul_le_mul_right f.dim (Nat.succ_le_of_lt teamFit)
  rw [Nat.succ_mul] at indexFit
  obtain ⟨g,s₆,r₆,c₆,_,_,_,_⟩ := verifyRow_runs (pub := pub) (macros := mac) f.dim f.localBase
    (f.claims+f.team*f.dim) s₅ packed localFit (by omega) h₄₈ h₄₉ h₅₀ h₆₃ (by
      intro j hj
      have outside : f.localBase+j < f.claims ∨ f.claims+xs.length ≤ f.localBase+j := by
        rw [h.claimCount]
        rcases h.localSeparate with h | h <;> omega
      have he := DiagonalTallyBits.outputMemory_outside localMem f.claims (f.localBase+j) xs outside
      have hx := table f.team teamFit j hj
      exact he.trans ((hm j hj).trans (by simpa [Nat.mul_comm, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hx.symm)))
  obtain ⟨k,s₇,r₇,c₇,hf,hj⟩ := aggregateSetup_runs pub mac packed s₆ f h.decodedFrame h.fits
  obtain ⟨l,t,r₈,c₈,_,_⟩ := aggregate_runs (pub := pub) (macros := mac) f.toTotalsFrame
    ⟨by simpa [Nat.mul_comm] using claimFit,totalFit,teamsFit⟩ h.totalsSeparate
    (claimWord f xs) 0 f.dim (Nat.zero_add _) s₇ packed hf (by simpa using hj) table
  have run := r₁.seq (r₂.seq (r₃.seq (r₄.seq (r₅.seq (r₆.seq (r₇.seq r₈))))))
  refine ⟨_,t,run, ?_, ordinary_run (show ordinary stage = true by decide) run⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append]
  change traceCost a + (traceCost b + (traceCost c + (traceCost d + (traceCost e +
    (traceCost g + (traceCost k + traceCost l)))))) ≤ _
  rw [ordinary_cost (by decide) r₂, ordinary_cost (by decide) r₄, ordinary_cost (by decide) r₆,
    ordinary_cost (by decide) r₈, c₂.1, c₄.1, c₆.1, c₈.1, h.claimCount,h.recordCount]
  have hx := DiagonalTallyBits.ticks_le (f.teams*f.dim) f.width
  unfold costBound
  omega

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMPayload
section
/-! # The finite payload of gate records, public operands, and query addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- The six word operands consumed by the fixed entry evaluator. -/
def headerWords (w : ℕ) (d : Frame) : List (Word w) :=
  [word w d.gates,word w d.guesses,word w d.advice,word w d.base,word w d.output,word w d.query]

/-- The single packed literal payload: frame words, gate records, gather addresses. -/
def payload (w base start : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) (src : Fin u → ℕ) : List (Word w) :=
  headerWords w (frame base (start+6) c) ++
    adviceData (List.ofFn (rows base c.program)) ++ List.ofFn (word w ∘ src)

/-- Literal length is independent of query values and private guesses. -/
theorem payload_length (base start : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) (src : Fin u → ℕ) :
    (payload w base start c src).length = 6+3*k+u := by
  simp [payload,headerWords,adviceData_length]; omega

/-- All words are present in memory at successive addresses. -/
def Words (m : Memory w) (start : ℕ) (xs : List (Word w)) : Prop :=
  ∀ i : Fin xs.length, m (start+i.val) = xs[i.val]

/-- Split a contiguous word array at the known first-block length. -/
theorem Words.append {m : Memory w} {start : ℕ} {xs ys : List (Word w)}
    (h : Words m start (xs++ys)) : Words m start xs ∧ Words m (start+xs.length) ys := by
  constructor
  · intro i
    exact (h ⟨i.val,by simp; omega⟩).trans (List.getElem_append_left i.isLt)
  · intro i
    have hx := h ⟨xs.length+i.val, by simp⟩
    simpa [Nat.add_assoc,List.getElem_append_right] using hx

/-- The bit packing routine reproduces the original word array. -/
theorem words_after_pack (m : Memory w) (start : ℕ) (xs : List (Word w)) :
    Words (DiagonalTallyBits.outputMemory m start (xs.map BurstRAM.wordBits)) start xs := by
  intro i
  rw [DiagonalTallyBits.outputMemory_word m start _ i.val (by simp), List.getElem_map,
    TapeWord.value_wordBits]
  exact Fin.ext (word_val w _ xs[i.val].isLt)

/-- The advised words split into a valid six-word header, the circuit's
three-word records, and the address of each public bit. -/
theorem payload_parts {m : Memory w} {base start : ℕ} {c : Circuit (Fin u ⊕ Fin v) k}
    {src : Fin u → ℕ} (h : Words m start (payload w base start c src)) :
    Words m start (headerWords w (frame base (start+6) c)) ∧ hasAdvice m base (start+6) c ∧
      (∀ i, m (start+6+3*k+i.val) = word w (src i)) := by
  obtain ⟨h₁,hs⟩ := h.append
  obtain ⟨hh,hg⟩ := h₁.append
  refine ⟨hh,hg,?_⟩
  intro i
  have h' := hs ⟨i.val, by simp⟩
  simp [headerWords,adviceData_length] at h'
  convert h' using 2; omega

/-- The list of address/bit pairs is independent of private branch choices. -/
def pairs (src : Fin u → ℕ) (x : Fin u → Bool) : List (ℕ × Bool) :=
  List.ofFn (fun i => (src i,x i))

/-- Reconstruct the semantic source-list contract from real memory words. -/
theorem sourcesAt_of_words (m : Memory w) (ip : ℕ) (xs : List (ℕ × Bool))
    (ha : Words m ip (xs.map (word w ∘ Prod.fst)))
    (hb : ∀ t ∈ xs, t.1 < 2^w ∧ m t.1 = wordBit w t.2) : sourcesAt m ip xs := by
  induction xs generalizing ip with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨a,b⟩ := t
    have h₀ := ha ⟨0,by simp⟩
    have h := hb (a,b) (by simp)
    refine ⟨by simpa using h₀,h.1,h.2,ih (ip+1) ?_ (fun t ht => hb _ (by simp [ht]))⟩
    intro i
    have h' := ha ⟨i.val+1,by simpa using i.isLt⟩
    simpa [Nat.add_assoc,Nat.add_comm 1] using h'

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryAdviceStripe
section
/-! # Distributed geometry advice in the processors' actual literal fields

Bits of the geometry circuit are stored consecutively in a fixed stripe of each
processor literal. The finite RAM table reads only the occupied prefix of these
stripes. Its destination is a dense sequence of bit words for the shared gate reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Runtime locations and public sizes of the striped advice. -/
structure Stripe where
  /-- Offset of the geometry bits within each processor's literal. -/
  offset : ℕ
  /-- Bits reserved per processor. -/
  width : ℕ
  /-- First dense scratch address. -/
  dense : ℕ
  /-- Total number of native words in the encoded advice. -/
  words : ℕ

/-- Public scalar arguments are actual shared-memory words in the extended frame. -/
def Stripe.At (a : Stripe) (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop :=
  frameField pub mem 96 = a.offset ∧ frameField pub mem 97 = a.width ∧
    frameField pub mem 98 = a.dense ∧ frameField pub mem 100 = a.words ∧ frameField pub mem 101 = w

/-- Source word for the `i`-th bit of the serialized geometry advice. -/
def Stripe.src (a : Stripe) (stride i : ℕ) := i/a.width*stride+a.offset+i%a.width

/-- Source and destination fit the real physical processor fields and memory word. -/
structure Stripe.Fits (a : Stripe) (f : BroadcastFrame) (w frame : ℕ) : Prop where
  /-- Nonempty stripe for Euclidean division. -/
  positive : 0 < a.width
  /-- The literal prefix of each processor contains its assigned stripe. -/
  literal : a.offset+a.width ≤ f.literal
  /-- Only initialized source bits are read. -/
  capacity : a.words*w ≤ f.processors*a.width
  /-- Dense storage is disjoint from physical input and the extended frame. -/
  afterFrame : frame+112 ≤ a.dense
  /-- The dense end sentinel fits the machine word. -/
  denseFit : a.dense+a.words*w < 2^w

/-- Every requested bit is in the literal of the indicated processor. -/
theorem Stripe.src_lt {a : Stripe} {f : BroadcastFrame} {w b i : ℕ} (h : a.Fits f w b)
    (hi : i < a.words*w) : a.src f.stride i < f.processors*f.stride := by
  have hp := (Nat.div_lt_iff_lt_mul h.positive).mpr (hi.trans_le h.capacity)
  have hh := Nat.mul_le_mul_right f.stride (show i/a.width+1 ≤ f.processors from hp)
  have hj := Nat.mod_lt i h.positive
  have hl := h.literal
  have hstride : f.literal ≤ f.stride := by unfold BroadcastFrame.stride; omega
  rw [Nat.succ_mul] at hh
  unfold src; omega

/-- Read geometry locations and form the processor stride and occupied bit count. -/
def beginStripe : Code := .block [
  .constant 0 0,.constant 1 1,.constant 17 2,
  readFrame 2 62 63 1,readFrame 3 62 63 2,readFrame 4 62 63 3,readFrame 5 62 63 4,
  readFrame 6 62 63 96,readFrame 7 62 63 97,readFrame 8 62 63 98,
  readFrame 9 62 63 100,readFrame 10 62 63 101,
  .binary .sub 11 2 1,.binary .mul 11 11 5,.binary .mul 16 4 17,.binary .add 11 16 11,
  .binary .mul 12 9 10,.copy 13 0]

/-- Decode the source processor and bit offset, copy the actual word, and advance. -/
def copyStripeBit : Code := .block [
  .binary .div 14 13 7,.binary .mul 14 14 11,.binary .add 14 14 6,
  .binary .mod 15 13 7,.binary .add 14 14 15,.load 16 14,
  .binary .add 15 8 13,.store 15 16,.binary .add 13 13 1]

/-- Fixed table, independent of the graph, its profiles and its Boolean circuit. -/
def readStripe : Code := .seq beginStripe (.whileLt 13 12 copyStripeBit)

/-- Memory after the first `n` geometry-advice bits have been copied. -/
def Stripe.image (a : Stripe) (stride : ℕ) {α : Type*} (m : ℕ → α) (n j : ℕ) : α :=
  if a.dense ≤ j ∧ j-a.dense < n then m (a.src stride (j-a.dense)) else m j

/-- Read the deinterleaved bit from its dense position. -/
theorem Stripe.image_at {a : Stripe} {stride n i : ℕ} {α : Type*} (m : ℕ → α) (hi : i<n) :
    a.image stride m n (a.dense+i) = m (a.src stride i) := by simp [image,hi]

/-- Other words survive the entire advice-copy prefix. -/
theorem Stripe.image_outside {a : Stripe} {stride n j : ℕ} {α : Type*} (m : ℕ → α)
    (h : j < a.dense ∨ a.dense+n ≤ j) : a.image stride m n j = m j := by
  simp [image, show ¬ (a.dense ≤ j ∧ j-a.dense<n) by omega]

private theorem image_succ (a : Stripe) (stride n : ℕ) {α : Type*} (m : ℕ → α) :
    Function.update (a.image stride m n) (a.dense+n) (m (a.src stride n)) = a.image stride m (n+1) := by
  funext j
  by_cases he : j = a.dense+n
  · subst j
    simp [Stripe.image]
  · rw [Function.update_of_ne he]
    unfold Stripe.image
    split_ifs <;> first | rfl | omega

private structure State (a : Stripe) (stride w : ℕ) (m : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop where
  one : z.reg 1 = 1
  offset : z.reg 6 = a.offset
  width : z.reg 7 = a.width
  dest : z.reg 8 = a.dense
  strideEq : z.reg 11 = stride
  count : z.reg 12 = a.words*w
  cursor : z.reg 13 = i
  mem : z.mem = a.image stride m i

private theorem read_fit {w : ℕ} (d : Reg) (field : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) : (readFrame d 62 63 field).safeReadOnly w pub mem s ↔ pub 0 + field.val < 2^w := by
  simp (config := { decide := true }) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

private theorem setup_run {w : ℕ} (a : Stripe) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (frame : f.At (readings pub) (readings m))
    (given : a.At w (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) :
    BoundedRun pub mac beginStripe s m beginStripe.slots (State a f.stride w (readings m) 0) := by
  obtain ⟨_,R,r,lit,link,_,_⟩ := frame
  obtain ⟨o,b,d,c,v⟩ := given
  have frameRoom : readings pub 0+101 < 2^w := by change (pub 0).val+101 < _; have := space.afterFrame; have := space.denseFit; omega
  have sr : 2*f.literal+(f.teams-1)*f.link < 2^w :=
    (Nat.le_mul_of_pos_left f.stride fit.procs).trans_lt (fit.input.trans_lt (pub 0).isLt)
  have hw : w ≠ 0 := by rintro rfl; simp at frameRoom
  have safe : beginStripe.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [beginStripe,Code.block,Code.safeReadOnly,Code.evalNat,
      read_fit,readFrameFixed,addressOpFits,addressOp,R,lit,link,c,v,hw]
    have := fit.three
    have := space.denseFit
    omega
  obtain ⟨es,z,run,ct,hz⟩ := beginStripe.runReadOnly pub mac m s safe
  refine ⟨es,z,m,run,ct,?_⟩
  constructor
  case mem => funext i; simp [Stripe.image,NatState.ofWords]
  all_goals
    change readings z _ = _
    rw [hz]
    simp (config := {decide := true}) [beginStripe,Code.block,Code.evalNat,readFrameFixed,addressOp,
      BroadcastFrame.stride,R,lit,link,o,b,d,c,v,Nat.mul_comm]

private theorem copy_run {w : ℕ} (a : Stripe) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (original : ℕ → ℕ) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) (i : ℕ) (hi : i<a.words*w) (s : Bank w) (m : Memory w)
    (h : State a f.stride w original i (.ofWords s m)) :
    BoundedRun pub mac copyStripeBit s m copyStripeBit.slots (State a f.stride w original (i+1)) := by
  let z := NatState.ofWords s m
  change State a f.stride w original i z at h
  obtain ⟨hone,hoff,hb,hd,hs,hn,hi',hm⟩ := h
  have before := (a.src_lt space hi).trans_le fit.input
  have atSource : z.mem (a.src f.stride i) = original (a.src f.stride i) :=
    (congrFun hm _).trans (a.image_outside original (Or.inl (by have := space.afterFrame; omega)))
  have srcRoom := lt_trans before (pub 0).isLt
  have destRoom := space.denseFit
  have safe : copyStripeBit.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [copyStripeBit,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,hi',hs,hoff,hb,hd,hone,space.positive]
    dsimp only [Stripe.src] at srcRoom
    omega
  apply (copyStripeBit.runFixed pub mac s m safe).mono le_rfl
  intro z' hz
  rw [hz]
  change State a f.stride w original (i+1) (copyStripeBit.fixedEval (readings pub) z)
  constructor
  case mem =>
    simp (config := {decide := true}) [copyStripeBit,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      hi',hs,hoff,hb,hd]
    change Function.update z.mem (a.dense+i) (z.mem (a.src f.stride i)) = _
    rw [atSource,hm,image_succ]
  all_goals
    simp (config := {decide := true}) [copyStripeBit,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      hi',hs,hoff,hb,hd,hone,hn]

/-- A caller with a different startup frame can reuse the same native stripe loop.
The seven registers give unit, offset, stripe width, dense base, processor stride,
bit count and the initial zero index. -/
theorem copyStripeLoop_runs {w : ℕ} (a : Stripe) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) (one : (s 1).val = 1) (off : (s 6).val = a.offset)
    (width : (s 7).val = a.width) (dst : (s 8).val = a.dense) (stride : (s 11).val = f.stride)
    (count : (s 12).val = a.words*w) (zero : (s 13).val = 0) :
    ∃ es z, Runs pub mac (.whileLt 13 12 copyStripeBit) s m es z (a.image f.stride m (a.words*w)) ∧
      traceCost es ≤ (a.words*w)*(copyStripeBit.slots+1)+1 := by
  let I := State a f.stride w (readings m)
  have init : I 0 (.ofWords s m) := ⟨one,off,width,dst,stride,count,zero,by
    funext i; simp [Stripe.image,NatState.ofWords]⟩
  obtain ⟨es,z,mz,run,ct,h⟩ := run_counted_loop pub mac 13 12 copyStripeBit (a.words*w) copyStripeBit.slots I
    (fun _ _ h => ⟨h.cursor,h.count⟩) (fun i hi => copy_run a f pub mac _ fit space i hi) 0 (Nat.zero_le _) s m init
  have out : mz = a.image f.stride m (a.words*w) := by
    funext i
    apply Fin.ext
    simpa only [NatState.ofWords,readings,Stripe.image,apply_ite Fin.val] using congrFun h.mem i
  exact ⟨es,z,out ▸ run,by simpa only [Nat.sub_zero] using ct⟩

/-- Actual word loads deinterleave the complete serialized advice with nine ordinary
instructions and one loop guard per bit. The postcondition gives every memory word. -/
theorem readStripe_runs {w : ℕ} (a : Stripe) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (frame : f.At (readings pub) (readings m))
    (given : a.At w (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) :
    ∃ es t, Runs pub mac readStripe s m es t (a.image f.stride m (a.words*w)) ∧
      traceCost es ≤ beginStripe.slots+(a.words*w)*(copyStripeBit.slots+1)+1 := by
  obtain ⟨es,t,mt,setup,ct,h⟩ := setup_run a f pub mac s m frame given fit space
  have same : mt = m := by
    funext j
    apply Fin.ext
    simpa only [NatState.ofWords,readings,Stripe.image,Nat.not_lt_zero,and_false,ite_false] using congrFun h.mem j
  subst mt
  obtain ⟨fs,z,loop,ft⟩ := copyStripeLoop_runs a f pub mac t m fit space h.one h.offset h.width h.dest
    h.strideEq h.count h.cursor
  refine ⟨_,z,setup.seq loop,?_⟩
  rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
  omega

end GeometryAdvice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMAcceptance
section
/-!
# Returning from the tally validator forces the claimed row

This is the converse to the constructed run. It uses the actual deterministic prefixes of
the emitted table, so a false claim cannot contribute a second successful continuation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem seq_tail {a b : Code} {s u z : Bank w} {m mu mz : Memory w} {es fs}
    (ra : Runs pub mac a s m es u mu) (hd : a.deterministic = true)
    (r : Runs pub mac (.seq a b) s m fs z mz) : ∃ gs, Runs pub mac b u mu gs z mz := by
  cases r with
  | atom h _ _ => cases h
  | seq first second =>
    obtain ⟨_,rfl,rfl⟩ := ra.unique_of_deterministic hd first
    exact ⟨_,second⟩

/-- A successful run on a well-formed input forces agreement of all coordinates
in this team's claimed row with its true local increments. -/
theorem stage_sound (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (h : Input f pub m rs xs) {es t mt} (r : Runs pub mac stage s m es t mt) :
    ∀ j < f.dim, DiagonalTallyScatter.after f.localBase rs m (f.localBase+j) =
      claimWord f xs f.team j := by
  let localMem := DiagonalTallyScatter.after f.localBase rs m
  let packed := DiagonalTallyBits.outputMemory localMem f.claims xs
  obtain ⟨_,localFit,_,rawFit,claimFit,_,teamFit,_,widthFit⟩ := h.fits
  obtain ⟨_,s₁,r₁,_,loaded⟩ := scatterSetup_runs pub mac m s f h.initialFrame h.fits
  obtain ⟨_,s₂,r₂,_,_,_⟩ := DiagonalTallyScatter.scatter_runs pub mac s₁ m rs loaded
    (by rw [h.recordCount]) localFit.le h.separate h.recordsAt h.coords h.sumsFit
  obtain ⟨_,s₃,r₃,_,p₅₀,p₅₁,p₅₂,p₅₃,p₆₃⟩ := packSetup_runs pub mac localMem s₂ f h.afterLocalFrame h.fits
  obtain ⟨_,s₄,r₄,_,_,_,_⟩ := DiagonalTallyBits.pack_runs pub mac s₃ localMem xs p₅₀ p₅₃
    (p₅₁.trans h.claimCount.symm) p₅₂ p₆₃ widthFit h.wordLengths
    (h.claimCount ▸ rawFit) (by rw [h.claimCount]; omega)
    (h.claimCount ▸ h.packSeparate) h.bitsAt
  obtain ⟨_,s₅,r₅,_,h48,h49,h50,h63⟩ := verifySetup_runs pub mac packed s₄ f h.decodedFrame h.fits
  obtain ⟨_,rt₁⟩ := seq_tail r₁ (by decide) r
  obtain ⟨_,rt₂⟩ := seq_tail r₂ (by decide) rt₁
  obtain ⟨_,rt₃⟩ := seq_tail r₃ (by decide) rt₂
  obtain ⟨_,rt₄⟩ := seq_tail r₄ (by decide) rt₃
  obtain ⟨_,rt₅⟩ := seq_tail r₅ (by decide) rt₄
  cases rt₅ with
  | atom h _ _ => cases h
  | seq check _ =>
    have hIndex := Nat.mul_le_mul_right f.dim (Nat.succ_le_of_lt teamFit)
    rw [Nat.succ_mul] at hIndex
    have sound := verifyRow_sound (pub := pub) (macros := mac) f.dim f.localBase
      (f.claims+f.team*f.dim) s₅ packed localFit (by omega) h48 h49 h50 h63 check
    intro j hj
    have outside : f.localBase+j < f.claims ∨ f.claims+xs.length ≤ f.localBase+j := by
      rw [h.claimCount]
      rcases h.localSeparate with h | h <;> omega
    have left := DiagonalTallyBits.outputMemory_outside localMem f.claims (f.localBase+j) xs outside
    have right := contains_claimWord f xs localMem h.claimCount f.team teamFit j hj
    exact left.symm.trans ((sound j hj).trans (by
      simpa [Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using right))

/-- The fixed native table has an accepting choice tape exactly for matching claims. -/
theorem stage_accepts_iff (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (h : Input f pub m rs xs) :
    (∃ bits es, TeamRAM.execute (stage.program.fetch pub mac) ⟨0,s⟩ m bits = some es) ↔
      ∀ j < f.dim, DiagonalTallyScatter.after f.localBase rs m (f.localBase+j) =
        claimWord f xs f.team j := by
  constructor
  · rintro ⟨bits,es,run⟩
    obtain ⟨⟨t,mt,hr⟩,_⟩ := (Code.execute_iff_runs (c := stage) stage_withoutAccept).mp run
    exact stage_sound pub mac s m f rs xs h hr
  · intro hm
    obtain ⟨es,t,run,_,_⟩ := stage_runs pub mac s m f rs xs h hm
    exact ⟨_,_,(stage_execute_iff run _ _).mpr ⟨rfl,rfl⟩⟩

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyUnpack
section
/-! # Bit serialization of the global tally words

The Fourier query circuit consumes one word per Boolean input. A fixed loop takes
the quotient and remainder of the output offset by the bit width, reads the named
counter, then shifts and masks it. The least significant bit occupies offset zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyUnpack

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- Select the source word and digit corresponding to the current output offset. -/
def selectBit : Code := .block [.binary .div 54 52 49, .binary .mod 55 52 49,
  .binary .add 54 48 54, .load 56 54, .binary .add 57 50 52]

/-- Read the selected bit using one shift and one mask, then write it. -/
def storeBit : Code := .block [.binary .shiftRight 56 56 55, .binary .bitAnd 56 56 63,
  .store 57 56, .binary .add 52 52 63]

/-- One iteration has a fixed instruction count. -/
def body : Code := .seq selectBit storeBit

/-- Flatten the coordinate-major, little-endian bit array. Registers 48,49,50,51,52
hold the source base, bit width, destination base, total bit count, and current offset. -/
def unpack : Code := .whileLt 52 51 body

variable {w : ℕ}

/-- The chosen word, its bit width, and both physical memory intervals. -/
structure Frame where
  /-- Word address of the first input tally. -/
  src : ℕ
  /-- Bit width to be supplied per coordinate. -/
  width : ℕ
  /-- Word address of the first Boolean output bit. -/
  dst : ℕ
  /-- Number of coordinates times the bit width. -/
  total : ℕ

/-- Registers fixed throughout the loop. -/
def Frame.loaded (f : Frame) (s : Bank w) : Prop :=
  (s 48).val = f.src ∧ (s 49).val = f.width ∧ (s 50).val = f.dst ∧
    (s 51).val = f.total ∧ (s 63).val = 1

/-- In-bounds disjoint layout, including the final sentinel. -/
def Frame.fits (f : Frame) (w : ℕ) : Prop :=
  0 < f.width ∧ f.width ≤ w ∧ f.src+f.total/f.width+1 < 2^w ∧ f.dst+f.total < 2^w ∧
    (f.src+f.total/f.width+1 ≤ f.dst ∨ f.dst+f.total ≤ f.src)

/-- Bit at a flattened coordinate of the output array, expressed in the original memory. -/
def Frame.digit (f : Frame) (m : Memory w) (i : ℕ) : Bool :=
  (m (f.src+i/f.width)).val.testBit (i%f.width)

private theorem storedBit_value (a b one : Word w) (hb : b.val < w) (ho : one.val = 1) :
    BinaryOp.bitAnd.eval (BinaryOp.shiftRight.eval a b) one =
      word w ((a.val.testBit b.val).toNat) := by
  have hd : (a.val >>> b.val) < 2^w :=
    (by rw [Nat.shiftRight_eq_div_pow]; exact (Nat.div_le_self ..).trans_lt a.isLt)
  rw [Nat.shiftRight_eq_div_pow] at hd
  simp only [BinaryOp.eval, hb, ite_true, Fin.val_ofNat, ho, Nat.and_one_is_mod,
    Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hd]
  by_cases h : a.val / 2^b.val % 2 = 1
  · simp [h,word]
  · have he : a.val / 2^b.val % 2 = 0 := by omega
    simp [he,word]

private theorem body_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (f : Frame) (hl : f.loaded s) (hf : f.fits w) {i : ℕ} (hi : i < f.total) (hs : (s 52).val = i) :
    ∃ es t, Runs pub mac body s m es t
        (Function.update m (f.dst+i) (word w (f.digit m i).toNat)) ∧ traceCost es ≤ 9 ∧
      f.loaded t ∧ (t 52).val = i+1 := by
  obtain ⟨s48,s49,s50,s51,s63⟩ := hl
  obtain ⟨hw,hw',hsrc,hdst,_⟩ := hf
  have hdiv : i/f.width ≤ f.total/f.width := Nat.div_le_div_right hi.le
  have hsrc' : f.src+i/f.width < 2^w := by omega
  have hdst' : f.dst+i < 2^w := by omega
  have his : i+1 < 2^w := by omega
  have ha : selectBit.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [selectBit,Code.block,Code.safeReadOnly,Code.evalNat,readings,addressOpFits,addressOp,
      Function.update,s48,s49,s50,hs,hw,hsrc',hdst']
  obtain ⟨es,t,hr,hc,ht⟩ := Code.runReadOnly selectBit pub mac m s ha
  have H : (t 55).val = i%f.width ∧ t 56 = m (f.src+i/f.width) ∧ (t 57).val = f.dst+i ∧
      f.loaded t ∧ (t 52).val = i := by
    have hh : readings t 55 = i%f.width ∧ readings t 56 = (m (f.src+i/f.width)).val ∧
        readings t 57 = f.dst+i ∧ readings t 48 = f.src ∧ readings t 49 = f.width ∧
        readings t 50 = f.dst ∧ readings t 51 = f.total ∧ readings t 63 = 1 ∧ readings t 52 = i := by
      rw [ht]
      simp [selectBit,Code.block,Code.evalNat,readings,addressOp,Function.update,s48,s49,s50,s51,s63,hs]
    exact ⟨hh.1, Fin.ext hh.2.1, hh.2.2.1, ⟨hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1,
      hh.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.1⟩,hh.2.2.2.2.2.2.2.2⟩
  obtain ⟨t55,t56,t57,tFrame,t52⟩ := H
  obtain ⟨t48,t49,t50,t51,t63⟩ := tFrame
  have he : BinaryOp.bitAnd.eval (BinaryOp.shiftRight.eval (t 56) (t 55)) (t 63) =
      word w (f.digit m i).toNat := by
    rw [storedBit_value _ _ _ (by rw [t55]; exact (Nat.mod_lt _ hw).trans_le hw') t63, t56,t55]
    rfl
  let e := effect false t m storeBit
  have run := effect_runs pub mac false t m storeBit (by decide)
  have info : e.mem = Function.update m (f.dst+i) (word w (f.digit m i).toNat) ∧
      f.loaded e.bank ∧ (e.bank 52).val = i+1 ∧ TraceOK e.trace [] 4 := by
    have hadd : (t 52+t 63).val = i+1 := by rw [Fin.val_add,t52,t63,Nat.mod_eq_of_lt his]
    simp [e,storeBit,Code.block,effect,Frame.loaded,Function.update,t48,t49,t50,t51,t63,t57,
      TraceOK,tick,BinaryOp.eval] at hadd ⊢
    all_goals first | exact hadd | simp_all [BinaryOp.eval,Frame.digit]
  change Runs pub mac storeBit t m e.trace e.bank e.mem at run
  rw [info.1] at run
  refine ⟨_,_,.seq hr run, ?_, info.2.1, info.2.2.1⟩
  rw [show traceCost (es++e.trace) = traceCost es+traceCost e.trace from VPVNP.RAMBuckets.cost_append ..,
    DiagonalTallyRAM.ordinary_cost (by decide) run,info.2.2.2.1]
  have hslt : selectBit.slots = 5 := by decide
  omega

/-- Memory after writing a consecutive slice of the flattened Boolean output. -/
def writeSlice (dst : ℕ) (g : ℕ → Bool) (m : Memory w) (i : ℕ) : ℕ → Memory w
  | 0 => m
  | n+1 => writeSlice dst g (Function.update m (dst+i) (word w (g i).toNat)) (i+1) n

/-- Decode any suffix of the coordinate-major bit array. It costs at most ten
native ticks per bit and one final test, with all previous words recorded. -/
theorem unpack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (f : Frame)
    (s : Bank w) (m : Memory w) (i n : ℕ) (hf : f.fits w) (hl : f.loaded s)
    (hi : (s 52).val = i) (hlen : i+n = f.total) :
    ∃ es t, Runs pub mac unpack s m es t (writeSlice f.dst (f.digit m) m i n) ∧
      traceCost es ≤ 10*n+1 ∧ f.loaded t ∧ (t 52).val = f.total := by
  induction n generalizing i s m with
  | zero =>
    have ht := hl.2.2.2.1
    have hid : i = f.total := by omega
    refine ⟨_,_, .whileDone (by change ¬(s 52).val < (s 51).val; omega), ?_, hl, hi.trans hid⟩
    simp [traceCost,VPVNP.RAMBuckets.cost,tick,TeamTranscript.Action.extra]
  | succ n ih =>
    have hj : i < f.total := by omega
    have hg : s 52 < s 51 := by
      change (s 52).val < (s 51).val
      rw [hi,hl.2.2.2.1]
      exact hj
    obtain ⟨es,t,step,hc,ht,hti⟩ := body_runs pub mac s m f hl hf hj hi
    let m' := Function.update m (f.dst+i) (word w (f.digit m i).toNat)
    obtain ⟨fs,z,loop,hc',hz,hzi⟩ := ih t m' (i+1) ht hti (by omega)
    have he (j : ℕ) (h : j < f.total) : f.digit m' j = f.digit m j := by
      have hdiv : j/f.width ≤ f.total/f.width := Nat.div_le_div_right h.le
      have hsep := hf.2.2.2.2
      have hne : f.src+j/f.width ≠ f.dst+i := by
        rcases hsep with h₁ | h₂
        · exact ((Nat.lt_succ_of_le (Nat.add_le_add_left hdiv _)).trans_le
            (h₁.trans (Nat.le_add_right _ _))).ne
        · exact ((Nat.add_lt_add_left hj _).trans_le (h₂.trans (Nat.le_add_right _ _))).ne'
      simp [Frame.digit,m',hne]
    have congrSlice (start len : ℕ) (hbound : start+len ≤ f.total) (mem : Memory w) :
        writeSlice f.dst (f.digit m') mem start len = writeSlice f.dst (f.digit m) mem start len := by
      induction len generalizing start mem with
      | zero => rfl
      | succ len ih' => rw [writeSlice,writeSlice,he start (by omega),ih' (start+1) (by omega)]
    rw [congrSlice (i+1) n (by omega) m'] at loop
    refine ⟨_,_, .whileStep hg step loop, ?_, hz, hzi⟩
    change 1 + traceCost (es++fs) ≤ _
    rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega

/-- The native output at each named coordinate and bit has the required Boolean value. -/
theorem writeSlice_at (dst : ℕ) (g : ℕ → Bool) (m : Memory w) (i n j : ℕ)
    (hi : i ≤ j) (hj : j < i+n) : writeSlice dst g m i n (dst+j) = word w (g j).toNat := by
  have outside (mem : Memory w) (a len b : ℕ) (hb : b < a ∨ a+len ≤ b) :
      writeSlice dst g mem a len (dst+b) = mem (dst+b) := by
    induction len generalizing a mem with
    | zero => rfl
    | succ len ih => rw [writeSlice,ih _ _ (by omega),Function.update_of_ne (by omega)]
  induction n generalizing m i with
  | zero => omega
  | succ n ih =>
    rw [writeSlice]
    rcases Nat.eq_or_lt_of_le hi with rfl | h
    · rw [outside _ _ _ _ (.inl (by omega)), Function.update_self]
    · exact ih _ _ (by omega) (by omega)

/-- Output offset `c*width+j` reads bit `j` of counter `c`, in the original memory. -/
theorem digit_at (f : Frame) (m : Memory w) {c j : ℕ} (hj : j < f.width) :
    f.digit m (c*f.width+j) = (m (f.src+c)).val.testBit j := by
  have hp : 0 < f.width := by omega
  rw [Frame.digit, Nat.mul_comm c f.width, Nat.mul_add_div hp, Nat.div_eq_of_lt hj, Nat.add_zero,
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hj]

end DiagonalTallyUnpack

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMSerialize
section
/-! # Passing the computed subtotals to the Fourier query

The instruction table reads the result bank, bit destination and common word width
from frame slots 41–43. The serialized coordinate-major buffer is the input to
the index and scalar assembly, which can extend each word by zero bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Load the word array and requested bit width, then compute the flat bit count. -/
def serializeSetup : Code := .block [
  readFrame 48 60 61 41, readFrame 49 60 61 43, readFrame 50 60 61 42,
  readFrame 51 60 61 33, .binary .mul 51 51 49, .constant 52 0, .constant 63 1]

/-- Read every global word and write its low-to-high bits for the residue entry. -/
def serialize : Code := .seq serializeSetup DiagonalTallyUnpack.unpack

/-- The complete local routine for subtotals, global sums, and the Boolean input layout. -/
def complete : Code := .seq stage serialize

variable {w : ℕ}

/-- Contents of the four directory words used by the bit output stage. -/
def serializeFrame (pub : Arg → Word w) (m : Memory w)
    (f : DiagonalTallyUnpack.Frame) (dim : ℕ) : Prop :=
  let a := (pub 0).val
  (m (a+41)).val = f.src ∧ (m (a+42)).val = f.dst ∧ (m (a+43)).val = f.width ∧
    (m (a+33)).val = dim ∧ f.total = dim*f.width

set_option maxRecDepth 3000 in
private theorem serializeSetup_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : DiagonalTallyUnpack.Frame) (dim : ℕ)
    (hframe : serializeFrame pub m f dim) (hf : f.fits w) (hdir : (pub 0).val+43 < 2^w) :
    ∃ es t, Runs pub mac serializeSetup s m es t m ∧ traceCost es ≤ serializeSetup.slots ∧
      f.loaded t ∧ (t 52).val = 0 := by
  obtain ⟨src,dst,width,hDim,hCount⟩ := hframe
  have hspace := hf.2.2.2.1
  have hw : w ≠ 0 := by intro he; subst w; simp at hdir
  have hsafe : serializeSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [serializeSetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,readings,
      addressOp,addressOpFits,Function.update,width,hDim]; omega
  obtain ⟨es,t,r,hc,ht⟩ := Code.runReadOnly serializeSetup pub mac m s hsafe
  refine ⟨es,t,r,hc,?_⟩
  change (readings t 48 = _ ∧ readings t 49 = _ ∧ readings t 50 = _ ∧ readings t 51 = _ ∧
    readings t 63 = _) ∧ readings t 52 = _
  rw [ht]
  simp [serializeSetup,readFrame,Code.block,Code.evalNat,readings,addressOp,Function.update,
    src,dst,width,hDim,hCount]

/-- The serialized image of the total words is obtained by genuine instructions.
Bit `j` of word `c` is placed at `dst+c*width+j`. -/
theorem serialize_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : DiagonalTallyUnpack.Frame) (dim : ℕ)
    (hframe : serializeFrame pub m f dim) (hf : f.fits w) (hdir : (pub 0).val+43 < 2^w) :
    ∃ es t m', Runs pub mac serialize s m es t m' ∧
      traceCost es ≤ serializeSetup.slots+10*f.total+1 ∧
      ∀ c < dim, ∀ j < f.width,
        m' (f.dst+(c*f.width+j)) = word w ((m (f.src+c)).val.testBit j).toNat := by
  obtain ⟨a,u,ra,ha,hload,hi⟩ := serializeSetup_runs pub mac s m f dim hframe hf hdir
  obtain ⟨b,t,rb,hb,_,_⟩ :=
    DiagonalTallyUnpack.unpack_runs pub mac f u m 0 f.total hf hload hi (Nat.zero_add _)
  refine ⟨a++b,t,_,.seq ra rb,?_,?_⟩
  · rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]
    omega
  · intro c hc j hj
    have hbound : c*f.width+j < f.total := by
      have hh := Nat.mul_le_mul_right f.width (Nat.succ_le_of_lt hc)
      rw [Nat.succ_mul] at hh
      rw [hframe.2.2.2.2]; omega
    rw [DiagonalTallyUnpack.writeSlice_at _ _ _ _ _ _ (Nat.zero_le _) (by omega),
      DiagonalTallyUnpack.digit_at f m hj]

/-- The final serialized stage is deterministic through every private and public word probe. -/
theorem complete_unique {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s t u : Bank w} {m mt mu : Memory w} {es fs}
    (a : Runs pub mac complete s m es t mt) (b : Runs pub mac complete s m fs u mu) :
    es = fs ∧ t = u ∧ mt = mu := a.unique_of_deterministic (by decide) b

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMResult
section
/-! # The compiled distributed tally table and its literal output bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ}

/-- Result bank obtained before bit serialization. -/
def resultBank (f : Frame) (rs : List (ℕ × ℕ)) (xs : List (List Bool)) (m : Memory w) :
    Memory w :=
  let packed := DiagonalTallyBits.outputMemory (DiagonalTallyScatter.after f.localBase rs m) f.claims xs
  writeTotals f.toTotalsFrame (fun j => ∑ i : Fin f.teams, claimWord f xs i.val j) packed 0 f.dim

/-- The linked native program checks the current team's common row, sums *every* team
on each coordinate, and returns the literal bits of the resulting word totals. -/
theorem complete_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (g : DiagonalTallyUnpack.Frame)
    (rs : List (ℕ × ℕ)) (xs : List (List Bool)) (hi : Input f pub m rs xs)
    (hm : ∀ j < f.dim, DiagonalTallyScatter.after f.localBase rs m (f.localBase+j) =
      claimWord f xs f.team j)
    (hf : g.fits w) (hdir : (pub 0).val+43 < 2^w) (hs : g.src = f.totals)
    (hg : serializeFrame pub (resultBank f rs xs m) g f.dim) :
    ∃ es t m', Runs pub mac complete s m es t m' ∧
      traceCost es ≤ costBound f + serializeSetup.slots+10*g.total+1 ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) ∧
      ∀ c < f.dim, ∀ j < g.width, m' (g.dst+(c*g.width+j)) =
        word w (((∑ i : Fin f.teams, claimWord (w := w) f xs i.val c).val.testBit j).toNat) := by
  obtain ⟨a,u,ra,ha,_⟩ := stage_runs pub mac s m f rs xs hi hm
  obtain ⟨b,t,mt,rb,hb,bits⟩ := serialize_runs pub mac u (resultBank f rs xs m) g f.dim hg hf hdir
  have run : Runs pub mac complete s m (a++b) t mt := ra.seq rb
  refine ⟨a++b,t,mt,run,?_,ordinary_run (by decide) run,?_⟩
  · unfold traceCost
    rw [VPVNP.RAMBuckets.cost_append]; change traceCost a+traceCost b ≤ _; omega
  · intro c hc j hj
    rw [bits c hc j hj, hs, resultBank, writeTotals_at _ _ _ _ _ _ (Nat.zero_le _) (by omega)]

/-- In every accepting execution, including executions of the subsequent bit encoder,
each claim of the current team agrees with the actual subtotal. -/
theorem complete_sound (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (hi : Input f pub m rs xs) {es t mt} (r : Runs pub mac complete s m es t mt) :
    ∀ j < f.dim, DiagonalTallyScatter.after f.localBase rs m (f.localBase+j) =
      claimWord f xs f.team j := by
  cases r with
  | atom h _ _ => cases h
  | seq check _ => exact stage_sound pub mac s m f rs xs hi check

/-- Under the machine-word bound the produced bit is the corresponding bit of the
natural sum, even when the final index offset uses many more bits. -/
theorem claimSum_val (f : Frame) (xs : List (List Bool)) (c : ℕ)
    (a : Fin f.teams → ℕ) (h : ∀ i, claimWord (w := w) f xs i.val c = word w (a i))
    (hfit : ∑ i, a i < 2^w) :
    (∑ i : Fin f.teams, claimWord (w := w) f xs i.val c).val = ∑ i, a i := by
  simp_rw [h]
  exact congrArg Fin.val (word_sum a) |>.trans (word_val _ _ hfit)

/-- The complete compiled table admits exactly its chronological tape of empty
choice lists. Every instruction event on a constructed run has positive sign. -/
theorem complete_execute_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s t : Bank w} {m mt : Memory w} {es} (r : Runs pub mac complete s m es t mt)
    (bits : List (List Bool)) (fs : List (TeamRAM.Event w)) :
    TeamRAM.execute (complete.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
      fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  rw [Code.execute_iff_runs (c := complete) (by decide)]
  constructor
  · rintro ⟨⟨z,mz,run⟩,rfl⟩
    obtain ⟨rfl,_,_⟩ := complete_unique r run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,r⟩,rfl⟩

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMLayout
section
/-!
# Installing the native tally stage on disjoint word intervals

Only the input memory and the numerical interval endpoints need to be checked by the
caller. The emitted instructions preserve their directory, the still unread common bits,
and every local count outside a written interval.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyScatter

variable {w : ℕ}

/-- Disjoint half-open physical intervals, allowing either physical ordering. -/
def separated (base len base' len' : ℕ) : Prop :=
  base+len ≤ base' ∨ base'+len' ≤ base

private theorem outside_of_separated {a b x y i : ℕ} (hs : separated a b x y)
    (hl : x ≤ i) (hu : i < x+y) : i < a ∨ a+b ≤ i := by
  rcases hs with h | h <;> omega

private theorem scatter_outside (m : Memory w) (base dim i : ℕ) (rs : List (ℕ × ℕ))
    (hs : ∀ r ∈ rs, r.1 < dim) (ho : i < base ∨ base+dim ≤ i) : after base rs m i = m i := by
  have hz : incrementAt base i rs = 0 := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have hc := hs r List.mem_cons_self
      have he : base+r.1 ≠ i := by omega
      simp only [incrementAt,he,ite_false,zero_add]
      exact ih (fun x hx => hs x (.tail _ hx))
  simp [DiagonalTallyScatter.after,hz,word]

private theorem resident_congr (f : Frame) (pub : Arg → Word w) (m m' : Memory w)
    (hr : f.resident pub m)
    (he : ∀ j, (pub 0).val+32 ≤ j → j < (pub 0).val+44 → m' j = m j) :
    f.resident pub m' := by
  dsimp [Frame.resident] at *
  repeat' rw [he _ (by omega) (by omega)]
  exact hr

/-- Build the execution input from the initial directory, records, and common bit buffer,
using disjoint address intervals. No proof about an intermediate instruction state is needed. -/
theorem Input.of_disjoint (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (fit : f.addressesFit w (pub 0).val) (resident : f.resident pub m)
    (records : RecordsAt m f.records rs) (count : rs.length = f.count)
    (coords : ∀ r ∈ rs, r.1 < f.dim)
    (valuesFit : ∀ a, (m a).val + incrementAt f.localBase a rs < 2^w)
    (raw : DiagonalTallyBits.WordsAt m f.rawBits xs)
    (num : xs.length = f.teams*f.dim) (lengths : ∀ b ∈ xs, b.length = f.width)
    (recordsDisjoint : separated f.records (2*f.count) f.localBase f.dim)
    (localDir : separated f.localBase f.dim ((pub 0).val+32) 12)
    (claimDir : separated f.claims (f.teams*f.dim) ((pub 0).val+32) 12)
    (rawLocal : separated f.localBase f.dim f.rawBits ((f.teams*f.dim)*f.width))
    (rawClaim : separated f.rawBits ((f.teams*f.dim)*f.width) f.claims (f.teams*f.dim))
    (claimLocal : separated f.localBase f.dim f.claims (f.teams*f.dim))
    (claimBeforeTotal : f.claims+f.dim*f.teams ≤ f.totals) :
    Input f pub m rs xs := by
  let localMem := after f.localBase rs m
  have keep j (hl : (pub 0).val+32 ≤ j) (hu : j < (pub 0).val+44) :
      localMem j = m j :=
    scatter_outside m f.localBase f.dim j rs coords (outside_of_separated localDir hl (by omega))
  have localFrame := resident_congr f pub m localMem resident keep
  refine ⟨fit,resident,records,count,coords,valuesFit,?_,localFrame,?_,num,lengths,rawClaim,?_,
    claimBeforeTotal,claimLocal⟩
  · intro i hi
    exact outside_of_separated recordsDisjoint (Nat.le_add_right ..) (by omega)
  · apply DiagonalTallyBits.words_congr m localMem f.rawBits f.width xs raw lengths
    intro i hl hu
    rw [num] at hu
    exact scatter_outside m _ _ _ rs coords (outside_of_separated rawLocal hl hu)
  · apply resident_congr f pub localMem _ localFrame
    intro j hl hu
    apply DiagonalTallyBits.outputMemory_outside
    rw [num]
    exact outside_of_separated claimDir hl (by omega)

private theorem total_outside (f : TotalsFrame) (a : ℕ → Word w) (m : Memory w) (j len p : ℕ)
    (h : p < f.totals+j ∨ f.totals+(j+len) ≤ p) : writeTotals f a m j len p = m p := by
  induction len generalizing m j with
  | zero => rfl
  | succ len ih =>
    rw [writeTotals,ih _ _ (by omega)]
    exact Function.update_of_ne (by omega) ..

/-- The final bit encoder can use the original directory in every ordinary layout. -/
theorem resultBank_serializeFrame (f : Frame) (g : DiagonalTallyUnpack.Frame) (pub : Arg → Word w)
    (m : Memory w) (rs : List (ℕ × ℕ)) (xs : List (List Bool))
    (hi : Input f pub m rs xs) (hg : serializeFrame pub m g f.dim)
    (localDir : separated f.localBase f.dim ((pub 0).val+32) 12)
    (claimDir : separated f.claims (f.teams*f.dim) ((pub 0).val+32) 12)
    (totalDir : separated f.totals f.dim ((pub 0).val+32) 12) :
    serializeFrame pub (resultBank f rs xs m) g f.dim := by
  have he (i : ℕ) (hl : (pub 0).val+32 ≤ i) (hu : i < (pub 0).val+44) :
      resultBank f rs xs m i = m i := by
    have ht := outside_of_separated totalDir hl (by omega : i < (pub 0).val+32+12)
    have hc := outside_of_separated claimDir hl (by omega : i < (pub 0).val+32+12)
    have hh := outside_of_separated localDir hl (by omega : i < (pub 0).val+32+12)
    rw [resultBank,total_outside _ _ _ _ _ _ (by simpa using ht),
      DiagonalTallyBits.outputMemory_outside _ _ _ _ (hi.claimCount ▸ hc)]
    exact scatter_outside m _ _ _ rs hi.coords hh
  dsimp [serializeFrame] at *
  repeat' rw [he _ (by omega) (by omega)]
  exact hg

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMBroadcast
section
/-! # Uniqueness of the actual common bit prefix

Each team constrains a different row in a row-major encoding. A fixed field width gives
each bounded subtotal a unique little-endian representation, so the physical broadcast
has multiplicity one for a fully assigned substituted contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM VPVNP.TapeWord

variable {w b R d : ℕ}

/-- Flatten a table of subtotal words to their literal little-endian fields. -/
def broadcast (b : ℕ) (a : Fin R → Fin d → ℕ) : List (List Bool) :=
  List.ofFn fun k : Fin (R*d) => wordBits (word b (a k.divNat k.modNat))

/-- Native input word at a row and coordinate. -/
def fieldWord (w : ℕ) (xs : List (List Bool)) (i : Fin R) (j : Fin d) : Word w :=
  word w (value (xs[(finProdFinEquiv (i,j)).val]?.getD []))

/-- The native reader and the rectangular array use the same flattening order. -/
theorem claimWord_fieldWord (f : Frame) (hd : f.dim = d) (xs : List (List Bool))
    (i : Fin R) (j : Fin d) : claimWord (w := w) f xs i.val j.val = fieldWord w xs i j := by
  simp only [claimWord,fieldWord,hd,finProdFinEquiv_apply_val]

private theorem encoded_field (a : Fin R → Fin d → ℕ) (b : ℕ) (i : Fin R) (j : Fin d) :
    (broadcast b a)[(finProdFinEquiv (i,j)).val]?.getD [] = wordBits (word b (a i j)) := by
  let k := finProdFinEquiv (i,j)
  have hh : k.val < (broadcast b a).length := by simp [broadcast]
  change (broadcast b a)[k.val]?.getD [] = _
  rw [List.getElem?_eq_getElem hh]
  simp only [Option.getD_some,broadcast,List.getElem_ofFn]
  have he : (k.divNat,k.modNat) = (i,j) := finProdFinEquiv.symm_apply_apply _
  exact congrArg (fun p => wordBits (word b (a p.1 p.2))) he

/-- The actual width-limited decode of a generated word gives the specified subtotal. -/
theorem fieldWord_broadcast (a : Fin R → Fin d → ℕ) (hfit : ∀ i j, a i j < 2^b)
    (i : Fin R) (j : Fin d) : fieldWord w (broadcast b a) i j = word w (a i j) := by
  rw [fieldWord,encoded_field,value_wordBits,word_val _ _ (hfit i j)]

private theorem force_field (a : Fin R → Fin d → ℕ) (hb : b ≤ w)
    (hfit : ∀ i j, a i j < 2^b) (xs : List (List Bool)) (hlen : xs.length = R*d)
    (hw : ∀ z ∈ xs, z.length = b)
    (hclaim : ∀ i j, fieldWord w xs i j = word w (a i j)) :
    xs = broadcast b a := by
  apply List.ext_getElem (by simpa [broadcast] using hlen)
  intro k h1 h2
  let l : Fin (R*d) := ⟨k,hlen ▸ h1⟩
  let i := l.divNat
  let j := l.modNat
  have hp : (finProdFinEquiv (i,j)).val = k :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply l)
  have hb' : xs[k].length = b := hw _ (List.getElem_mem h1)
  have hcap : 2^b ≤ 2^w := Nat.pow_le_pow_right (by decide) hb
  have hv := value_lt xs[k]
  rw [hb'] at hv
  have hword := hclaim i j
  rw [fieldWord,hp,List.getElem?_eq_getElem h1,Option.getD_some] at hword
  have hval := congrArg Fin.val hword
  rw [word_val _ _ (hv.trans_le hcap),word_val _ _ ((hfit i j).trans_le hcap)] at hval
  have hdest := encoded_field a b i j
  rw [hp,List.getElem?_eq_getElem h2,Option.getD_some] at hdest
  rw [hdest]
  apply eq_of_length_value
  · simpa using hb'
  · rwa [value_wordBits,word_val _ _ (hfit i j)]

/-- Exactly one fixed-width common bit buffer passes all numeric row constraints. -/
theorem unique_broadcast (a : Fin R → Fin d → ℕ) (hb : b ≤ w) (hfit : ∀ i j, a i j < 2^b) :
    ∃! xs : List (List Bool), xs.length = R*d ∧ (∀ z ∈ xs, z.length = b) ∧
      ∀ i j, fieldWord w xs i j = word w (a i j) := by
  refine ⟨broadcast b a, ⟨by simp [broadcast], ?_, fieldWord_broadcast a hfit⟩, ?_⟩
  · intro z hz
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
    exact length_wordBits _
  · rintro xs ⟨hl,hw,hc⟩
    exact force_field a hb hfit xs hl hw hc

/-- A common broadcast accepted by every native team table equals the literal encoding
of its actual local count words, regardless of the traces and ending states. -/
theorem broadcast_of_complete_runs (a : Fin R → Fin d → ℕ) (hb : b ≤ w)
    (hfit : ∀ i j, a i j < 2^b) (xs : List (List Bool)) (hlen : xs.length = R*d)
    (hw : ∀ z ∈ xs, z.length = b) (f : Fin R → Frame)
    (pub : Fin R → Arg → Word w) (mac : Fin R → TeamOpcode.Macros w 8)
    (s : Fin R → Bank w) (m : Fin R → Memory w) (rs : Fin R → List (ℕ × ℕ))
    (hf : ∀ i, (f i).dim = d ∧ (f i).team = i.val)
    (input : ∀ i, Input (f i) (pub i) (m i) (rs i) xs)
    (localCounts : ∀ i (j : Fin d),
      DiagonalTallyScatter.after (f i).localBase (rs i) (m i) ((f i).localBase+j.val) = word w (a i j))
    (accepted : ∀ i, ∃ es t mt, Runs (pub i) (mac i) complete (s i) (m i) es t mt) :
    xs = broadcast b a := by
  apply force_field a hb hfit xs hlen hw
  intro i j
  obtain ⟨es,t,mt,r⟩ := accepted i
  have hm := complete_sound (pub i) (mac i) (s i) (m i) (f i) (rs i) xs (input i) r
    j.val ((hf i).1 ▸ j.isLt)
  rw [(hf i).2,claimWord_fieldWord (f i) (hf i).1 xs i j,localCounts] at hm
  exact hm.symm

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMClear
section
/-! # Initializing the local counter array through the actual instruction table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Locate the team's fresh counter bank and initialize the clear-loop cursor. -/
def clearSetup : Code := .block [readFrame 48 60 61 32,readFrame 49 60 61 33,
  .constant 50 0,.constant 51 0,.constant 63 1]

/-- Explicitly write one zero word and advance the coordinate number. -/
def clearStep : Code := .block [.binary .add 52 48 50,.store 52 51,.binary .add 50 50 63]

/-- The scratch contents before the routine may be arbitrary. -/
def clear : Code := .seq clearSetup (.whileLt 50 49 clearStep)

/-- Memory after resetting a prefix of the team's local counters. -/
def cleared {α : Type*} [Zero α] (m : ℕ → α) (base n a : ℕ) : α :=
  if base≤a ∧ a<base+n then 0 else m a

private theorem cleared_succ {α : Type*} [Zero α] (m : ℕ → α) (base n : ℕ) :
    Function.update (cleared m base n) (base+n) 0 = cleared m base (n+1) := by
  funext a
  by_cases h : a=base+n
  · subst a; simp [cleared]
  · rw [Function.update_of_ne h]
    unfold cleared; split_ifs <;> first | rfl | omega

private structure ClearState (base dim i : ℕ) (orig : ℕ → ℕ) (z : NatState) : Prop where
  baseEq : z.reg 48=base
  limit : z.reg 49=dim
  cursor : z.reg 50=i
  zeroEq : z.reg 51=0
  oneEq : z.reg 63=1
  mem : z.mem=cleared orig base i

variable {w : ℕ}

private theorem clear_step_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base dim i : ℕ) (orig : ℕ → ℕ)
    (hi : i<dim) (room : base+dim<2^w) (hs : ClearState base dim i orig (.ofWords s m)) :
    BoundedRun pub mac clearStep s m clearStep.slots (ClearState base dim (i+1) orig) := by
  let z := NatState.ofWords s m
  change ClearState base dim i orig z at hs
  obtain ⟨b,d,c,zeroEq,oneEq,mem⟩ := hs
  have safe : clearStep.fixedSafe w (readings pub) z := by
    simp [clearStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,b,c,oneEq]; omega
  apply (clearStep.runFixed pub mac s m safe).mono le_rfl
  intro z' eq
  rw [eq]
  change ClearState base dim (i+1) orig (clearStep.fixedEval (readings pub) z)
  constructor
  case mem =>
    simp [clearStep,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,b,c,zeroEq,mem,
      cleared_succ]
  all_goals simp [clearStep,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,b,d,c,zeroEq,oneEq]

/-- Every local coordinate starts at zero after the native routine, independently of
old memory. All other addresses retain their preceding values. -/
theorem clear_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (hr : f.resident pub m) (fit : f.addressesFit w (pub 0).val) :
    ∃ es t, Runs pub mac clear s m es t (cleared m f.localBase f.dim) ∧
      traceCost es ≤ clearSetup.slots+4*f.dim+1 := by
  obtain ⟨base,dim,_,_,_,_,_,_,_,_⟩ := hr
  obtain ⟨dir,room,_,_,_,_,_,_,_⟩ := fit
  have hw : w≠0 := by rintro rfl; simp at dir
  have safe : clearSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [clearSetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,
      addressOpFits,readings,hw]; omega
  obtain ⟨a,t,ra,ha,ht⟩ := clearSetup.runReadOnly pub mac m s safe
  have init : ClearState f.localBase f.dim 0 (readings m) (.ofWords t m) := by
    constructor
    case mem => funext i; simp [cleared,NatState.ofWords]
    all_goals
      change readings t _ = _
      rw [ht]
      simp [clearSetup,readFrame,Code.block,Code.evalNat,readings,Function.update,addressOp,base,dim]
  obtain ⟨b,z,mz,rb,hb,hz⟩ := run_counted_loop pub mac 50 49 clearStep f.dim clearStep.slots
    (fun i => ClearState f.localBase f.dim i (readings m)) (fun _ _ h => ⟨h.cursor,h.limit⟩)
    (fun i hi su mu h => clear_step_runs pub mac su mu f.localBase f.dim i _ hi room h)
    0 (by omega) t m init
  have hm : mz=cleared m f.localBase f.dim := by
    funext j
    apply Fin.ext
    simpa only [cleared,NatState.ofWords,readings,apply_ite Fin.val,Fin.val_zero] using congrFun hz.mem j
  refine ⟨_,_,ra.seq (hm ▸ rb),?_⟩
  rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]
  simp only [Nat.sub_zero,show clearStep.slots = 3 by decide] at hb; omega

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMStage
section
/-!
# Unpacking residue advice supplied as distributed literal bits

Frame fields 28, 19, 29 and 30 supply the dense input-bit base, packed
output base, number of words and physical word width. The first six
decoded words are loaded into registers 32–37 using individual probes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.BooleanTranscript RoutingISA

/-- Load a shared frame word through register 47, using 60 as address scratch. -/
def readField (dst : Reg) (f : Word 8) : Code := .block [
  .constant 60 f, .binary .add 60 47 60, .load dst 60]

/-- Complete register initialization for the existing ordinary bit-packing routine. -/
def packRegisters : Code := .block [
  readField 50 28, readField 53 19, readField 51 29, readField 52 30,
  .copy 48 53, .constant 63 1]

/-- Get the public frame address before reading any shared header word. -/
def beginPack : Code := .seq (.publicWord 47 0) packRegisters

/-- Load one decoded operand, retaining the pointer to the next operand. -/
def operand (r : Reg) : Code := .seq (.load r 48) (.binary .add 48 48 63)

/-- Read the six operands from the front of the packed literal data. -/
def loadHeader : Code := .block [operand 32, operand 33, operand 34, operand 35, operand 36, operand 37]

/-- Before entry evaluation the team runs only fixed finite operations. -/
def prepare : Code := .seq beginPack (.seq DiagonalTallyBits.pack (.seq loadHeader gather))

/-- The complete staged reader, including its residue query's final true-bit guard. -/
def stagedReader : Code := .seq prepare reader

variable {w u v k : ℕ}

/-- Physical memory frame operands for the packed, delivered bit payload. -/
def packFrame (pub : Arg → Word w) (m : Memory w) (dense start count : ℕ) : Prop :=
  let b := (pub 0).val
  m (b+28) = word w dense ∧ m (b+19) = word w start ∧
    m (b+29) = word w count ∧ m (b+30) = word w w

/-- Read the four actual physical frame words and preserve the packed base
for the next stage. This takes fifteen instructions on any starting bank. -/
theorem beginPack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense start count : ℕ) (h : packFrame pub m dense start count)
    (hb : (pub 0).val+30 < 2^w) :
    ∃ z, Exact pub mac beginPack s m [] 15 z m ∧ z 50 = word w dense ∧ z 53 = word w start ∧
      z 51 = word w count ∧ z 52 = word w w ∧ z 63 = 1 ∧ z 48 = word w start := by
  let t := Function.update s (47 : Reg) (pub 0)
  let e := effect false t m packRegisters
  have hpub : Exact pub mac (.publicWord 47 0) s m [] 1 t m :=
    ⟨[tick w],Runs.localStep _ rfl rfl,by simp [TraceOK,tick]⟩
  have htrace : TraceOK e.trace [] 14 := by simp [e,packRegisters,readField,Code.block,effect,TraceOK,tick]
  have hrest : Exact pub mac packRegisters t m [] 14 e.bank m :=
    ⟨_,effect_runs pub mac false t m packRegisters (by decide),htrace⟩
  refine ⟨e.bank,hpub.seq hrest,?_⟩
  rcases h with ⟨h₀,h₁,h₂,h₃⟩
  have val (n : ℕ) (hn : n ≤ 30) :
      ((pub 0) + word w n).val = (pub 0).val + n := by
    have hv := word_val w n (by omega)
    change ((pub 0).val + (word w n).val) % 2^w = _
    rw [hv,Nat.mod_eq_of_lt (by omega)]
  simp only [e,packRegisters,readField,Code.block,effect]
  simp [BinaryOp.eval, t, Function.update]
  change m ((pub 0)+word w 28).val = _ ∧ m ((pub 0)+word w 19).val = _ ∧
    m ((pub 0)+word w 29).val = _ ∧ m ((pub 0)+word w 30).val = _ ∧ _ ∧ _
  rw [val 28 (by decide),val 19 (by decide),val 29 (by decide),val 30 (by decide)]
  refine ⟨h₀,h₁,h₂,h₃,rfl,?_⟩
  change m ((pub 0)+word w 19).val = _
  rw [val 19 (by decide)]; exact h₁

/-- Directly reading the six known header words yields precisely the register
frame accepted by the generic native entry evaluator. -/
theorem loadHeader_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (start : ℕ) (d : Frame)
    (hp : s 48 = word w start) (hone : s 63 = 1) (hf : start+5 < 2^w)
    (h : Words m start (headerWords w d)) :
    ∃ z, Exact pub mac loadHeader s m [] 12 z m ∧ d.loaded z := by
  let e := effect false s m loadHeader
  refine ⟨e.bank,⟨e.trace,effect_runs pub mac false s m loadHeader (by decide),?_⟩,?_⟩
  · simp [e,loadHeader,operand,Code.block,effect,TraceOK,tick]
  · have atField (n : ℕ) (hn : n<6) := h ⟨n,hn⟩
    have step (a : ℕ) : word w a+1 = word w (a+1) := (word_add w a 1).symm
    simp only [Frame.loaded,e,loadHeader,operand,Code.block,effect]
    simp [BinaryOp.eval, Function.update, hp,hone,step,-word_add,Nat.add_assoc]
    simp only [word_val w start (by omega),word_val w (start+1) (by omega),
      word_val w (start+2) (by omega),word_val w (start+3) (by omega),
      word_val w (start+4) (by omega),word_val w (start+5) hf]
    exact ⟨atField 0 (by decide),atField 1 (by decide),atField 2 (by decide),
      atField 3 (by decide),atField 4 (by decide),atField 5 (by decide)⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end
