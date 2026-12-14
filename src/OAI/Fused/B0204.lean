-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0159x2
import OAI.Fused.B0196
import OAI.Computability.VPVNP.RAMTapeSiteSizes
import OAI.Fused.B0159x0
import OAI.Fused.B0075x0
import OAI.Fused.B0157
import OAI.Fused.B0137
import OAI.Fused.B0182
import OAI.Fused.B0181
import OAI.Computability.VPVNP.RAMValidatorPost
import Mathlib.Data.Nat.Choose.Bounds

-- SOURCE OAI.Computability.VPVNP.RAMTapePhysicalInput
section
/-!
# Complete uniform finite-stack reader for a live site

The only initially occupied stack contains the physical input. This fixed
control measures its length, prepares the exact widths, and extracts the
literal data fields. It retains the public length, address width, and bucket
capacity in unary for the site's remaining computations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

open BurstRAM ProcessorInput RAMLayout UniversalMachine StackCompiler

/-- Retained unary length and address-width tallies of the physical site reader. -/
inductive Public where
  | length | address
  deriving DecidableEq

instance : Fintype Public := derive_fintype% _

/-- Complete reader bank combining parsing ports, parameter scratch, and the retained public
tallies. -/
abbrev Registers := InputPort ⊕ (InputParameters.Scratch ⊕ Public)

/-- Port holding the measured length of the full physical input in unary. -/
def lengthPort : Registers := .inr (.inr .length)
/-- Port holding the computed site address width in unary. -/
def addressWidthPort : Registers := .inr (.inr .address)
/-- Port holding the computed bucket capacity in unary. -/
def bucketPort : Registers := .inr (.inl .bucket)

private abbrev ones (n : ℕ) := List.replicate n true

private def corePort : InputPort ⊕ InputParameters.Scratch → Registers := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

private theorem core_injective : Function.Injective corePort := by
  intro x y h
  cases x <;> cases y <;> simp_all [corePort]

private def decorate (core : Stacks (InputPort ⊕ InputParameters.Scratch)) (n d : ℕ) : Stacks Registers
  | .inl i => core (.inl i)
  | .inr (.inl i) => core (.inr i)
  | .inr (.inr .length) => ones n
  | .inr (.inr .address) => ones d

private theorem decorate_core (s : Stacks (InputPort ⊕ InputParameters.Scratch)) (n d : ℕ)
    (i : InputPort ⊕ InputParameters.Scratch) : decorate s n d (corePort i) = s i := by cases i <;> rfl

private def savePort (p : Public) : Registers := .inr (.inr p)
private def sourcePort : Public → InputPort
  | .length => .size
  | .address => .addressCount

private def copyPorts (p : Public) : CeilLog.Port → Registers
  | .src => .inl (sourcePort p)
  | .out => savePort p
  | .tmp => .inl .tmp

private def retain (p : Public) : FiniteRoutine Registers :=
  (FiniteRoutine.ofRoutine (Tally.copyAdd CeilLog.Port.src .out .tmp)).onPorts (copyPorts p)

private theorem retain_run (p : Public) (s : Stacks Registers) (k : ℕ)
    (hs : s (.inl (sourcePort p)) = ones k) (ht : s (.inl .tmp) = []) (ho : s (savePort p) = []) :
    (retain p).Runs (5*k+2) s (Function.update s (savePort p) (ones k)) := by
  let vals : Tally.State CeilLog.Port := fun i => if i = .src then k else 0
  have run := Tally.copyAdd_runs CeilLog.Port.src .out .tmp (by decide) (by decide) (by decide) vals rfl
  apply FiniteRoutine.runs_onPorts_framed _ (by intro i j hij; cases p <;> cases i <;> cases j <;> simp_all [copyPorts, sourcePort, savePort]) run
  · intro i; cases i with
    | src => exact hs
    | tmp => exact ht
    | out => exact ho
  · intro i
    cases i with
    | src => simpa [copyPorts, savePort, vals, Tally.encode] using hs
    | tmp => simpa [copyPorts, savePort, vals, Tally.encode] using ht
    | out => simp [copyPorts, vals, Tally.encode, ones]
  · intro i hi
    exact Function.update_of_ne (Ne.symm (hi .out)) ..

private def measure : FiniteRoutine Registers := (FiniteRoutine.ofRoutine lengthRoutine).onPorts Sum.inl
private def fields : FiniteRoutine Registers := (FiniteRoutine.ofRoutine parse).onPorts Sum.inl

/-- Code independent of the length. The rational exponent of the live bucket
is `p/q` (in the paper, `1-δ`). -/
def physicalReader (B p q : ℕ) (hq : 0 < q) : FiniteRoutine Registers :=
  (((measure.followedBy (retain .length)).followedBy
    ((InputParameters.routineKeep B p q hq).onPorts corePort)).followedBy (retain .address)).followedBy fields

/-- All private scratch is empty at return. The length, address width and
bucket capacity are available alongside the actual prefix and data fields. -/
def physicalResult (n d H : ℕ) (pref addr hdr inc : List Bool) : Stacks Registers
  | .inl .prefix => pref
  | .inl .address => addr
  | .inl .header => hdr
  | .inl .incident => inc
  | .inr (.inl .bucket) => ones H
  | .inr (.inr .length) => ones n
  | .inr (.inr .address) => ones d
  | _ => []

/-- From just the original site tape, the fixed processor obtains its local
input with polynomially bounded bit-stack instructions. The public parameters
are computed on its branch path from the length. -/
theorem physicalReader_runs (B p q : ℕ) (hq : 0 < q) (hpq : p ≤ q) (prog : UniversalMachine.Program)
    (n : ℕ) (hn : 1 ≤ n) :
    let d := B * Nat.clog 2 n
    let H := 2^(roundedUp p q n)
    let w := (d+10)^4
    ∀ (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool),
      Fits prog n d H w →
      let raw := ProcessorInput.tape prog n v hdr inc
      ∃ steps ≤ (InputParameters.clockCoefficient B p q + 43)*(n+1)^7,
        (physicalReader B p q hq).Runs steps (labeledInput (.inl InputPort.input) raw)
          (physicalResult n d H (programPrefix prog) (List.ofFn (RAMSerialization.wordBits d v))
            (List.ofFn hdr) (List.ofFn inc)) := by
  intro d H w v hdr inc hf raw
  let D := width d H w
  let src := InputParameters.bank raw n 0 0 0 0
  let dest := InputParameters.bank raw 0 0 d H D
  have hlen : raw.length = n := ProcessorInput.length_tape prog v hdr inc hf
  have hsmall := lengthRoutine_runs (prepared raw 0 0 []) rfl
  change lengthRoutine.Runs (5*raw.length+2) _ (Function.update _ .size (ones raw.length ++ [])) at hsmall
  rw [hlen, List.append_nil] at hsmall
  have h₀ : measure.Runs (5*n+2) (labeledInput (.inl InputPort.input) raw) (decorate src 0 0) := by
    apply FiniteRoutine.runs_onPorts_framed _ Sum.inl_injective hsmall
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i | j) hh
      · exact (hh i rfl).elim
      · cases j with
        | inl k => cases k <;> rfl
        | inr k => cases k <;> rfl
  have h₁ := retain_run .length (decorate src 0 0) n rfl rfl rfl
  have e₁ : Function.update (decorate src 0 0) (savePort .length) (ones n) = decorate src n 0 := by
    funext i; rcases i with i | (i | i) <;> first | rfl | cases i <;> rfl
  rw [e₁] at h₁
  obtain ⟨t, ht, hp⟩ := InputParameters.runs_keep B p q n hq hpq hn raw
  have h₂ : ((InputParameters.routineKeep B p q hq).onPorts corePort).Runs t (decorate src n 0)
      (decorate dest n 0) := by
    apply FiniteRoutine.runs_onPorts_framed _ core_injective hp (decorate_core src n 0) (decorate_core dest n 0)
    rintro (i | (i | i)) hh
    · exact (hh (.inl i) rfl).elim
    · exact (hh (.inr i) rfl).elim
    · cases i <;> rfl
  have h₃ := retain_run .address (decorate dest n 0) d rfl rfl rfl
  have e₃ : Function.update (decorate dest n 0) (savePort .address) (ones d) = decorate dest n d := by
    funext i; rcases i with i | (i | i) <;> first | rfl | cases i <;> rfl
  rw [e₃] at h₃
  obtain ⟨z, hz, hflds⟩ := parse_processorTape prog n v hdr inc [] hf
  let target := physicalResult n d H (programPrefix prog) (List.ofFn (RAMSerialization.wordBits d v))
    (List.ofFn hdr) (List.ofFn inc)
  have h₄ : fields.Runs z (decorate dest n d) target := by
    apply FiniteRoutine.runs_onPorts_framed _ Sum.inl_injective hflds
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i | (i | i)) hh
      · exact (hh i rfl).elim
      · cases i <;> rfl
      · cases i <;> rfl
  refine ⟨_, ?_, (((h₀.followedBy h₁).followedBy h₂).followedBy h₃).followedBy h₄⟩
  have hd : d ≤ n := by change (programPrefix prog).length + (d + 4 + D) ≤ n at hf; omega
  have hb := InputParameters.budget_le B p q n hq hpq hn
  have hrest := Nat.mul_le_mul_left 43 (Nat.le_self_pow (by decide : 7 ≠ 0) (n+1))
  rw [Nat.add_mul]
  omega

end RAMTape.InputReader

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeValidatorSetup
section
/-! # Starting the local validator on its physical tape

The fixed input reader and width routines share the public address and bucket
registers. At their return the fields are in their original bit order. The record
emitter receives a writable slot counter and a zero-word template, while a
second slot count remains available for sorting and boundary checks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteSetup

open BurstRAM ProcessorInput RAMLayout StackCompiler

/-- Working registers for computing the validator dimensions, remaining slot tally, zero
template, and temporary storage. -/
inductive Work
  | shape (p : InputWidth.Port)
  | remaining | zeros | tmp
  deriving DecidableEq

noncomputable instance : Fintype Work := derive_fintype% Work

/-- Combined register bank for the physical input reader and validator setup. -/
abbrev Port := InputReader.Registers ⊕ Work

/-- Port for the input reader's raw bit stream. -/
def rawPort : Port := .inl (.inl .input)
/-- Port for the unary RAM word width computed from the input dimensions. -/
def wordPort : Port := .inr (.shape .word)
/-- Port for the retained unary count of record slots. -/
def slotsPort : Port := .inr (.shape .blocks)
/-- Writable slot counter used by the record emitter. -/
def remainingPort : Port := .inr .remaining
/-- Port for the fixed-width all-zero word template. -/
def zerosPort : Port := .inr .zeros
private def tmpPort : Port := .inr .tmp

private def shapePort : InputWidth.Port → Port
  | .address => .inl InputReader.addressWidthPort
  | .bucket => .inl InputReader.bucketPort
  | p => .inr (.shape p)

private theorem shape_injective : Function.Injective shapePort := by
  intro a b h
  cases a <;> cases b <;> simp_all [shapePort, InputReader.addressWidthPort, InputReader.bucketPort]

private def sizes : FiniteRoutine Port :=
  (FiniteRoutine.ofRoutine InputWidth.siteSizeProgram.code).onPorts shapePort

private def shaped (s : Stacks InputReader.Registers) (d H : ℕ) : Stacks Port
  | .inl i => s i
  | .inr (.shape .word) => List.replicate ((d+10)^4) true
  | .inr (.shape .blocks) => List.replicate (4*H) true
  | .inr _ => []

/-- Extend the shaped bank with four times the bucket capacity in remaining slots and a zero
word of the computed width. -/
def prepared (s : Stacks InputReader.Registers) (d H : ℕ) : Stacks Port :=
  Function.update (Function.update (shaped s d H) remainingPort (List.replicate (4*H) true))
    zerosPort (List.replicate ((d+10)^4) false)

private theorem sizes_run (s : Stacks InputReader.Registers) (d H : ℕ)
    (hd : s InputReader.addressWidthPort = List.replicate d true)
    (hH : s InputReader.bucketPort = List.replicate H true) :
    sizes.Runs (InputWidth.siteSizeProgram.work (InputWidth.initial d H))
      (Sum.elim s (fun _ => [])) (shaped s d H) := by
  apply FiniteRoutine.runs_onPorts_framed _ shape_injective (InputWidth.siteSizes_runs d H)
  · intro p; cases p <;> first | rfl | exact hd | exact hH
  · intro p; cases p <;> first | rfl | exact hd | exact hH
  · rintro (i | w) hm
    · rfl
    · cases w with
      | shape p =>
        cases p <;> first | rfl | exact (hm .word rfl).elim | exact (hm .blocks rfl).elim
      | remaining | zeros | tmp => rfl

private def templates : FiniteRoutine Port :=
  (WordCopy.mapWord tmpPort remainingPort id slotsPort).followedBy
    (WordCopy.mapWord tmpPort zerosPort (fun _ => false) wordPort)

private theorem templates_run (s : Stacks InputReader.Registers) (d H : ℕ) :
    templates.Runs (5*(4*H)+2 + (5*(d+10)^4+2)) (shaped s d H) (prepared s d H) := by
  let u := shaped s d H
  let v := Function.update u remainingPort (List.replicate (4*H) true)
  have h₁ := WordCopy.mapWord_run tmpPort remainingPort id (src := slotsPort)
    (by decide) (by decide) (by decide) u rfl
  change (WordCopy.mapWord tmpPort remainingPort id slotsPort).Runs
    (5*(List.replicate (4*H) true).length+2) u
    (Function.update u remainingPort (((List.replicate (4*H) true).map id).reverse ++ [])) at h₁
  simp only [List.length_replicate, List.map_id_fun, id_eq, List.reverse_replicate, List.append_nil] at h₁
  have h₂ := WordCopy.zero_template tmpPort zerosPort (src := wordPort)
    (by decide) (by decide) (by decide) v rfl rfl
  change (WordCopy.mapWord tmpPort zerosPort (fun _ => false) wordPort).Runs
    (5*(List.replicate ((d+10)^4) true).length+2) v
    (Function.update v zerosPort (List.replicate (List.replicate ((d+10)^4) true).length false)) at h₂
  simp only [List.length_replicate] at h₂
  exact h₁.followedBy h₂

/-- Run the physical input reader, compute the dimensions, and prepare the slot counter and
zero-word template. -/
def routine (B p q : ℕ) (hq : 0 < q) : FiniteRoutine Port :=
  (((InputReader.physicalReader B p q hq).onPorts Sum.inl).followedBy sizes).followedBy templates

/-- The initialized local bank and polynomial clock depend only on the data read from
the original physical input, for every incident bit pattern. -/
theorem runs (B p q : ℕ) (hq : 0 < q) (hpq : p ≤ q) (prog : UniversalMachine.Program)
    (n : ℕ) (hn : 1 ≤ n) :
    let d := B * Nat.clog 2 n
    let H := 2 ^ roundedUp p q n
    let w := (d+10)^4
    ∀ (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool),
      Fits prog n d H w →
      ∃ steps ≤ (InputParameters.clockCoefficient B p q+43+1026*(B+13)^7)*(n+1)^7,
        (routine B p q hq).Runs steps (labeledInput rawPort (ProcessorInput.tape prog n v hdr inc))
          (prepared (InputReader.physicalResult n d H (UniversalMachine.programPrefix prog)
            (List.ofFn (RAMSerialization.wordBits d v)) (List.ofFn hdr) (List.ofFn inc)) d H) := by
  intro d H w v hdr inc hf
  let raw := ProcessorInput.tape prog n v hdr inc
  let out := InputReader.physicalResult n d H (UniversalMachine.programPrefix prog)
    (List.ofFn (RAMSerialization.wordBits d v)) (List.ofFn hdr) (List.ofFn inc)
  obtain ⟨t, ht, hr⟩ := InputReader.physicalReader_runs B p q hq hpq prog n hn v hdr inc hf
  have h₁ : ((InputReader.physicalReader B p q hq).onPorts Sum.inl).Runs t
      (labeledInput rawPort raw) (Sum.elim out (fun _ => [])) := by
    apply FiniteRoutine.runs_onPorts_framed _ Sum.inl_injective hr
    · intro i; simp [labeledInput, rawPort, raw]
    · intro i; rfl
    · rintro (i | j) hi
      · exact (hi i rfl).elim
      · rfl
  have h₂ := sizes_run out d H rfl rfl
  have h₃ := templates_run out d H
  refine ⟨_, ?_, (h₁.followedBy h₂).followedBy h₃⟩
  let M := d+H+11
  have hm : 0 < M := Nat.add_pos_right _ (by decide)
  have hM : M ≤ M^7 := by simpa using Nat.pow_le_pow_right hm (by decide : 1 ≤ 7)
  have hH : H ≤ M := by dsimp [M]; omega
  have hsmall : d+10 ≤ M := Nat.add_le_add (Nat.le_add_right d H) (by decide : 10 ≤ 11)
  have hw : (d+10)^4 ≤ M^7 :=
    (Nat.pow_le_pow_left hsmall 4).trans
      (Nat.pow_le_pow_right hm (by decide))
  have hprep := InputWidth.siteSizes_work_le d H
  change _ ≤ 1000*M^7 at hprep
  have htotal : InputWidth.siteSizeProgram.work (InputWidth.initial d H) +
      (5*(4*H)+2+(5*(d+10)^4+2)) ≤ 1026*M^7 := by omega
  have hd : d ≤ B*n := Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2)).le)
  have hbucket : H ≤ 2*n := InputBucketFromSize.bucket_le hq hpq hn
  have hparam : M ≤ (B+13)*(n+1) := by
    dsimp [M]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have hscaled := (Nat.mul_le_mul_left 1026 (Nat.pow_le_pow_left hparam 7))
  rw [Nat.mul_pow, ← Nat.mul_assoc] at hscaled
  rw [Nat.add_mul]
  omega

end RAMTape.SiteSetup

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortStartup
section
/-! # Preparing the bitonic sorter from the site's public registers

The initialized site already holds its word width and its number of slots,
`4H`, in unary. Copy the latter and halve the copy until only one mark remains.
This writes the row width `h = log₂(4H)`. The phase loop receives `h+d` marks
from the row and site widths. Both original dimensions remain available to the
record reader, and the temporary stacks finish empty.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStartup

/-- Registers for the site address width, slot count, logarithm calculation, row width, and
remaining phase count. -/
inductive Port where | address | slots | copy | tmp | rowWidth | remaining
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

private abbrev marks (n : ℕ) := List.replicate n true

private def counts (d N copy h rem : ℕ) : Tally.State Port
  | .address => d
  | .slots => N
  | .copy => copy
  | .rowWidth => h
  | .remaining => rem
  | .tmp => 0

/-- Encode the supplied dimensions, working copy, row width, and remaining phase count as unary
stacks. -/
def bank (d N copy h rem : ℕ) : Stacks Port := Tally.encode (counts d N copy h rem)

private def copyAdd (src dst : Port) : FiniteRoutine Port :=
  FiniteRoutine.ofRoutine (Tally.copyAdd src dst Port.tmp)

private def logPorts : CeilLog.Port → Port
  | .src => .copy
  | .tmp => .tmp
  | .out => .rowWidth

private def rowWidth : FiniteRoutine Port :=
  FiniteRoutine.ofStackCode (CeilLog.code 1) logPorts .scan (· == .done)

/-- A fixed control, with the slot count and both widths held on actual stacks. -/
def routine : FiniteRoutine Port :=
  (((copyAdd .slots .copy).followedBy rowWidth).followedBy
    (copyAdd .rowWidth .remaining)).followedBy (copyAdd .address .remaining)

/-- Number of startup steps for copying the slot count, computing its ceiling binary logarithm,
and assembling the phase count. -/
def cost (d N : ℕ) : ℕ := (5*N+2)+CeilLog.cost 1 N+(5*Nat.clog 2 N+2)+(5*d+2)

private theorem logarithm_run (d N : ℕ) :
    rowWidth.Runs (CeilLog.cost 1 N) (bank d N N 0 0) (bank d N 0 (Nat.clog 2 N) 0) := by
  apply FiniteRoutine.runs_ofStackCode_framed
    (by intro x y h; cases x <;> cases y <;> simp_all [logPorts]) rfl rfl
    (fun q h => by simp only [beq_iff_eq] at h; subst q; rfl) (CeilLog.runs 1 N [])
  · intro p; cases p <;> rfl
  · intro p; cases p <;> simp [logPorts, bank, Tally.encode, counts, CeilLog.store]
  · intro p hp; cases p <;> first | rfl | exact (hp .out rfl).elim | exact (hp .src rfl).elim

/-- Only the two new output registers change, even for a non-power-of-two slot count. -/
theorem runs (d N : ℕ) :
    routine.Runs (cost d N) (bank d N 0 0 0) (bank d N 0 (Nat.clog 2 N) (Nat.clog 2 N+d)) := by
  let h := Nat.clog 2 N
  have c₁ := Tally.copyAdd_runs Port.slots .copy .tmp (by decide) (by decide) (by decide)
    (counts d N 0 0 0) rfl
  have c₂ := Tally.copyAdd_runs Port.rowWidth .remaining .tmp (by decide) (by decide) (by decide)
    (counts d N 0 h 0) rfl
  have c₃ := Tally.copyAdd_runs Port.address .remaining .tmp (by decide) (by decide) (by decide)
    (counts d N 0 h h) rfl
  have e₁ : Function.update (counts d N 0 0 0) .copy (0+N) = counts d N N 0 0 := by
    funext p; cases p <;> simp [counts, Function.update]
  have e₂ : Function.update (counts d N 0 h 0) .remaining (0+h) = counts d N 0 h h := by
    funext p; cases p <;> simp [counts, Function.update]
  have e₃ : Function.update (counts d N 0 h h) .remaining (h+d) = counts d N 0 h (h+d) := by
    funext p; cases p <;> rfl
  change (copyAdd .slots .copy).Runs (5*N+2) _ (Tally.encode (Function.update (counts d N 0 0 0) .copy (0+N))) at c₁
  change (copyAdd .rowWidth .remaining).Runs (5*h+2) _ (Tally.encode (Function.update (counts d N 0 h 0) .remaining (0+h))) at c₂
  change (copyAdd .address .remaining).Runs (5*d+2) _ (Tally.encode (Function.update (counts d N 0 h h) .remaining (h+d))) at c₃
  rw [e₁] at c₁
  rw [e₂] at c₂
  rw [e₃] at c₃
  exact ((c₁.followedBy (logarithm_run d N)).followedBy c₂).followedBy c₃

theorem cost_le (d N : ℕ) : cost d N ≤ 43*N+5*d+39 := by
  have hc := CeilLog.cost_le 1 N
  have hw : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := N)).le
  unfold cost
  omega

/-- A caller can map the output registers directly to the stage counter and the row
enumerator. Every stack outside these two outputs is restored. -/
theorem runs_framed {K : Type} [DecidableEq K] (ports : Port → K) (hp : Function.Injective ports)
    (d N : ℕ) (s : Stacks K) (hin : ∀ p, s (ports p) = bank d N 0 0 0 p) :
    (routine.onPorts ports).Runs (cost d N) s
      (Function.update (Function.update s (ports .rowWidth) (marks (Nat.clog 2 N)))
        (ports .remaining) (marks (Nat.clog 2 N+d))) := by
  apply FiniteRoutine.runs_onPorts_framed _ hp (runs d N) hin
  · intro p; cases p <;> simp [Function.update, hp.eq_iff, hin, bank, Tally.encode, counts, marks]
  · intro k hk; simp [Function.update, Ne.symm (hk .rowWidth), Ne.symm (hk .remaining)]

/-- Two temporary sorter startup stacks for the slot-count copy and the logarithm calculation. -/
inductive Scratch where | copy | tmp
  deriving DecidableEq

instance : Fintype Scratch := derive_fintype% _

/-- Combined register bank for schedule control, site setup, startup scratch, and sorting
offsets. -/
abbrev Registers := SortSchedule.Port ((SiteSetup.Port ⊕ Scratch) ⊕ SortOffsets.Port)
set_option synthInstance.maxSize 1024

/-- Embed a site setup register into the combined sorter register bank. -/
def caller (p : SiteSetup.Port) : Registers := .inr (.inl (.inl p))

/-- Wire each startup port to its address-width, slot-count, scratch, row-width, or schedule
register. -/
def ports : Port → Registers
  | .address => caller (.inl InputReader.addressWidthPort)
  | .slots => caller SiteSetup.slotsPort
  | .rowWidth => .inr (.inr .width)
  | .remaining => .inl .remaining
  | .copy => .inr (.inl (.inr .copy))
  | .tmp => .inr (.inl (.inr .tmp))

private theorem ports_injective : Function.Injective ports := by
  intro x y he
  cases x <;> cases y <;> simp_all [ports, caller, SiteSetup.slotsPort]

/-- Install the prepared site stacks in the idle sorter with the given row width and remaining
phase count and zero phase and stride. -/
def ready (s : Stacks SiteSetup.Port) (h rem : ℕ) : Stacks Registers :=
  SortSchedule.bank (SortOffsets.idle (Sum.elim s (fun _ => [])) h) rem 0 0

/-- Preserve all bit fields, including the staged records, word width, and slot count.
Only the outer schedule and the inner row traversal receive new marks. -/
theorem startup_runs (d e : ℕ) (s : Stacks SiteSetup.Port)
    (hd : s (.inl InputReader.addressWidthPort) = marks d)
    (hs : s SiteSetup.slotsPort = marks (4*2^e)) :
    (routine.onPorts ports).Runs (cost d (4*2^e)) (ready s 0 0) (ready s (2+e) (2+e+d)) := by
  have hpow : 4*2^e = 2^(2+e) := by rw [pow_add]; rfl
  have hlog : Nat.clog 2 (4*2^e) = 2+e := hpow ▸ Nat.clog_pow 2 _ (by decide)
  apply FiniteRoutine.runs_onPorts_framed _ ports_injective (runs d (4*2^e))
  · intro p; cases p <;> first | rfl | exact hd | exact hs
  · intro p; cases p <;> first | rfl | exact hd | exact hs | simp [ready, ports, SortSchedule.bank,
      SortOffsets.idle, SortOffsets.store, SortOffsets.ones, bank, Tally.encode, counts, hlog]
  · rintro (c | (p | r)) hout
    · cases c <;> first | rfl | exact (hout .remaining rfl).elim
    · rfl
    · cases r <;> first | rfl | exact (hout .rowWidth rfl).elim

/-- On the initialized physical site, the sorter sees the same word and slot dimensions
as the record emitter, together with its own binary width and schedule length. -/
theorem from_prepared (d e : ℕ) (s : Stacks InputReader.Registers)
    (hd : s InputReader.addressWidthPort = marks d) :
    let state := SiteSetup.prepared s d (2^e)
    (routine.onPorts ports).Runs (cost d (4*2^e)) (ready state 0 0) (ready state (2+e) (2+e+d)) ∧
      ready state (2+e) (2+e+d) (caller SiteSetup.wordPort) = marks ((d+10)^4) ∧
      ready state (2+e) (2+e+d) (caller SiteSetup.slotsPort) = marks (4*2^e) :=
  ⟨startup_runs d e _ hd rfl, rfl, rfl⟩

end RAMTape.SortStartup

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortOneStage
section
/-! # Executing one sorting stage of the transcript validator

The finite routine splits the incident field when the stride crosses sites,
visits every row, then reverses the accumulated output into the current block.
The entire operation uses the live unary phase and stride of the schedule.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOneStage

open BurstRAM RAMSort RAMBoundary Boundary

/-- Prepare the stage's incident streams, visit every row under its phase and stride, then
expose the selected next block in forward order. -/
def program : FiniteRoutine Port :=
  (prepare.followedBy (SortLayerRows.program.onPorts Sum.inl)).followedBy advance

/-- A single callback for the schedule's nested phase and stride loops. -/
def layer : FiniteRoutine (SortSchedule.Port Port) := program.onPorts schedulePorts

variable {h d w : ℕ}

/-- The validator returns the selected local block, the unconsumed tail of
the incident stream, and the comparator flags in reverse row order. -/
theorem runs (hw : 2 ≤ w) (s : Stage (h+d)) (v : Word d) (left : ℕ)
    (current send recv : Wires h (RawSlot w)) (tail flags : List Bool) :
    ∃ t ≤ budget h d w, layer.Runs t
      (SortSchedule.bank (data v w h current (stream s send recv tail) flags) left s.phase s.stride)
      (SortSchedule.bank (data v w h (SortLayerRows.selected s v current recv) tail
        ((List.ofFn (SortLayerRows.checks s current send recv)).reverse.flatten ++ flags)) left s.phase s.stride) := by
  obtain ⟨t, ht, first⟩ := prepare_runs s v current send recv tail flags
  obtain ⟨u, hu, scan⟩ := SortLayerRows.runs hw s v current send recv [] [] tail flags
  simp only [List.append_nil] at scan
  have rows := rows_runs v s.phase s.stride w h scan
  let out := SortLayerRows.selected s v current recv
  let checks := (List.ofFn (SortLayerRows.checks s current send recv)).reverse.flatten ++ flags
  have move := advance_runs v s.phase s.stride w h (blockBytes (List.ofFn current))
    (blockBytes (List.ofFn out)) tail checks
  have native := (first.followedBy rows).followedBy move
  simp only [length_blockBytes, List.length_ofFn] at native
  refine ⟨_, ?_, schedule_run v s.phase s.stride w h left current out _ flags tail checks
    (native := program) native⟩
  have hu' := hu.trans (SortLayerRows.budget_le s)
  unfold budget
  omega

theorem runs_local (hw : 2 ≤ w) (s : Stage (h+d)) (hl : s.stride < h) (v : Word d) (left : ℕ)
    (current send recv : Wires h (RawSlot w)) (tail flags : List Bool) :
    ∃ t ≤ budget h d w, layer.Runs t (SortSchedule.bank (data v w h current tail flags) left s.phase s.stride)
      (SortSchedule.bank (data v w h (SortLayerRows.selected s v current recv) tail
        ((List.ofFn (SortLayerRows.checks s current send recv)).reverse.flatten ++ flags)) left s.phase s.stride) := by
  simpa only [stream, hl, ↓reduceIte] using runs hw s v left current send recv tail flags

theorem runs_cross (hw : 2 ≤ w) (s : Stage (h+d)) (hc : h ≤ s.stride) (v : Word d) (left : ℕ)
    (current send recv : Wires h (RawSlot w)) (tail flags : List Bool) :
    ∃ t ≤ budget h d w, layer.Runs t
      (SortSchedule.bank (data v w h current (blockBytes (List.ofFn send) ++ (blockBytes (List.ofFn recv) ++ tail))
        flags) left s.phase s.stride)
      (SortSchedule.bank (data v w h (SortLayerRows.selected s v current recv) tail
        ((List.ofFn (SortLayerRows.checks s current send recv)).reverse.flatten ++ flags)) left s.phase s.stride) := by
  simpa only [stream, Nat.not_lt.mpr hc, ↓reduceIte] using runs hw s v left current send recv tail flags

end RAMTape.SortOneStage

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortStages
section
/-!
# Executable local sorting of the transcript records

The nested stage and offset loops run on the literal site stacks. For every
input bit vector, they consume exactly the suffix after the two successor
fields, materialize the selected block and retain every validity flag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStages

open BurstRAM RAMSort RAMLayout RAMBoundary

/-- Registers for the phase and stride scheduler together with the registers used by each
sorting layer. -/
abbrev Port := SortSchedule.Port SortOneStage.Port

/-- Run the finite bitonic sorting schedule with the physical single-layer routine at every
stage. -/
def program : FiniteRoutine Port := SortSchedule.program SortOneStage.layer

variable {h d H w : ℕ}

/-- State between stages, with the actual remaining incident stream. -/
def data (v : Word d) (x : SortReplay.State h w) (stream : List Bool) : Stacks SortOneStage.Port :=
  SortOneStage.data v w h x.1 stream x.2

/-- Fold the site replay update over all bitonic stages on the combined row and site address
bits. -/
def result (raw : ℕ → Bool) (v : Word d) (x : SortReplay.State h w) : SortReplay.State h w :=
  (phases (h+d) (h+d) le_rfl).foldl (SortReplay.update raw v) x

private theorem flags_step (raw : ℕ → Bool) (v : Word d) (x : SortReplay.State h w) (s : Stage (h+d)) :
    (SortReplay.update raw v x s).2.length ≤ x.2.length + 2*2^h := by
  have bound (ls : List (List Bool)) (each : ∀ l ∈ ls, l.length ≤ 2) :
      ls.flatten.length ≤ 2*ls.length := by
    induction ls with
    | nil => rfl
    | cons y ys ih =>
      have hy := each y (by simp)
      have ht := ih (fun z hz => each z (List.mem_cons_of_mem _ hz))
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ]
      omega
  let flags := SortLayerRows.checks s x.1 (SortReplay.fieldWords w raw s 0) (SortReplay.fieldWords w raw s 1)
  have each (i) : (flags i).length ≤ 2 := by
    simp only [flags, SortLayerRows.checks]; split <;> simp
  have hh := bound (List.ofFn flags).reverse (by
    intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hl)
    exact each i)
  simp only [List.length_reverse, List.length_ofFn] at hh
  change ((List.ofFn flags).reverse.flatten ++ x.2).length ≤ _
  rw [List.length_append]
  omega

theorem result_flags_length (raw : ℕ → Bool) (v : Word d) (x : SortReplay.State h w) :
    (result raw v x).2.length ≤ x.2.length + 2*2^h*((h+d+1).choose 2) := by
  have aux (ss : List (Stage (h+d))) (y : SortReplay.State h w) :
      (ss.foldl (SortReplay.update raw v) y).2.length ≤ y.2.length + 2*2^h*ss.length := by
    induction ss generalizing y with
    | nil => simp
    | cons s ss ih =>
      have hs := flags_step raw v y s
      have ht := ih (SortReplay.update raw v y s)
      simp only [List.foldl_cons, List.length_cons, Nat.mul_succ]
      omega
  simpa only [result, length_phases] using aux (phases (h+d) (h+d) le_rfl) x

/-- Every finite stage callback returns on every raw slot and field value.
Only the public stream lengths enter the clock. -/
theorem run_incident (hw : 2 ≤ w) (hslots : 2^h = 4*H) (incident : Fin (width d H w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ k : Fin (width d H w), raw k.val = incident k)
    (v : Word d) (x : SortReplay.State h w) :
    ∃ t ≤ ticks h d w, program.Runs t
      (SortSchedule.bank (data v x ((List.ofFn incident).drop (16*w))) (h+d) 0 0)
      (SortSchedule.bank (data v (result raw v x) []) 0 (h+d) 0) := by
  have one (y : SortReplay.State h w) (s : Stage (h+d)) (tail : List Bool) :
      ∃ t ≤ SortOneStage.budget h d w, SortOneStage.layer.Runs t
        (SortSchedule.bank (data v y (SortStream.bytes w raw s ++ tail)) (h+d-s.phase) s.phase s.stride)
        (SortSchedule.bank (data v (SortReplay.update raw v y s) tail) (h+d-s.phase) s.phase s.stride) := by
    have eq : SortOneStage.stream s (SortReplay.fieldWords w raw s 0) (SortReplay.fieldWords w raw s 1) tail =
        SortStream.bytes w raw s ++ tail := by
      by_cases hl : s.stride < h <;> simp [SortOneStage.stream, SortStream.bytes, hl, List.append_assoc]
    obtain ⟨t, ht, hr⟩ := SortOneStage.runs hw s v (h+d-s.phase) y.1
      (SortReplay.fieldWords w raw s 0) (SortReplay.fieldWords w raw s 1) tail y.2
    rw [eq] at hr
    exact ⟨t, ht, hr⟩
  have trace := SortSchedule.Visits.of_stream SortOneStage.layer (data v) (SortReplay.update raw v)
    (SortStream.bytes w raw) one (phases (h+d) (h+d) le_rfl) x []
  simp only [List.append_nil] at trace
  rw [SortStream.suffix hslots incident raw hraw]
  exact SortSchedule.runs_of_visits SortOneStage.layer trace

/-- The program returns the same decision as the word-level validator.
On every accepted input it returns the same parsed block, including the
final padded record used by the boundary pass. -/
theorem run_checked (hw : 2 ≤ w) (hslots : 2^h = 4*H) (incident : Fin (width d H w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ k : Fin (width d H w), raw k.val = incident k)
    (v : Word d) (x : SortReplay.State h w) (hcanon : SortReplay.CanonicalBlock hw x.1) :
    let ss := phases (h+d) (h+d) le_rfl
    let scan := scanStages hw raw v ss (SortReplay.decoded hw x.1)
    ∃ t ≤ ticks h d w, ∃ y : SortReplay.State h w, program.Runs t
      (SortSchedule.bank (data v x ((List.ofFn incident).drop (16*w))) (h+d) 0 0)
      (SortSchedule.bank (data v y []) 0 (h+d) 0) ∧
      y.2.all id = (x.2.all id && scan.ok) ∧
      (y.2.all id = true → SortReplay.CanonicalBlock hw y.1 ∧ SortReplay.decoded hw y.1 = scan.block) := by
  obtain ⟨t, ht, hr⟩ := run_incident hw hslots incident raw hraw v x
  exact ⟨t, ht, result raw v x, hr, SortReplay.fold_spec hw raw v _ x hcanon⟩


/-- On the actual live processor input, the final flags check every sorting
send and receive and the successful output is the typed validator's block. -/
theorem run_messages {e : ℕ} (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w)
    (b : SendArrays d (2^e) w) (v : Word d) (x : SortReplay.State (2+e) w)
    (hcanon : SortReplay.CanonicalBlock hw x.1) :
    let incident := fun j => (incidentEquiv d (2^e) w b).val (v, (offset d (2^e) w).symm j)
    let ss := phases ((2+e)+d) ((2+e)+d) le_rfl
    let mem := (unpackMessages (parseMessages hw hc b)).memory
    ∃ t ≤ ticks (2+e) d w, ∃ y : SortReplay.State (2+e) w, program.Runs t
      (SortSchedule.bank (data v x ((List.ofFn incident).drop (16*w))) ((2+e)+d) 0 0)
      (SortSchedule.bank (data v y []) 0 ((2+e)+d) 0) ∧
      y.2.length ≤ x.2.length + 2*2^(2+e)*(((2+e)+d+1).choose 2) ∧
      (y.2.all id = true ↔ x.2.all id = true ∧ SortCanonical hw hc b v ∧
        RAMSort.checks v ss (physicalFieldsEquiv.{0,0} (2+e) d _ mem.sortSends) (SortReplay.decoded hw x.1)) ∧
      (y.2.all id = true → (fun i => (parsedSlot hw (y.1 i)).record) =
        outputAt mem v (SortReplay.decoded hw x.1)) := by
  intro incident ss mem
  have hraw (k : Fin (width d (2^e) w)) : sortIncident b v k.val = incident k := readIncident_at _ k
  obtain ⟨t, ht, hr⟩ := run_incident hw (record_width e) incident (sortIncident b v) hraw v x
  exact ⟨t, ht, result (sortIncident b v) v x, hr, result_flags_length _ _ _, SortReplay.fold_messages hw hc b v x hcanon,
    SortReplay.fold_messages_output hw hc b v x hcanon⟩

end RAMTape.SortStages

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSitePostBank
section
/-! # The shared bank for sorting and checking the predecessor records -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

open BurstRAM RAMBoundary Boundary

/-- Additional post-pass ports for the previous boundary record, sent boundary record, and
unary address width. -/
inductive Extra where | previous | sent | addressWidth deriving DecidableEq
instance : Fintype Extra := derive_fintype% _
/-- Combined bank for the sorting stages and the boundary-record checks. -/
abbrev Port := SortStages.Port ⊕ Extra

/-- Extend a sorting bank with serialized predecessor and sent records and the unary address
width. -/
def bank {w : ℕ} (d : ℕ) (prev sent : RawSlot w) (s : Stacks SortStages.Port) : Stacks Port :=
  Sum.elim s fun
    | .previous => recordBytes prev
    | .sent => recordBytes sent
    | .addressWidth => List.replicate d true

private def row (p : SortRow.Port) : Port := .inl (.inr (.inl (.inl (.inl p))))

/-- Port carrying the serialized block currently being sorted or checked. -/
def blockPort := row .current
/-- Unary word-width port shared by the sorting row and boundary scanner. -/
def widthPort := row .width
/-- Port holding the unary number of slots in the local sorting block. -/
def slotsPort : Port := .inl (.inr (.inr ()))
/-- Port collecting the validity flags produced during sorting. -/
def flagPort := row .flags
/-- Port holding the site address bits for the sorting pass. -/
def addressPort : Port := .inl (.inr (.inl (.inl (.inr .site))))
/-- Port carrying the remaining incident bits to the sorting row’s receive stream. -/
def incidentPort := row .crossReceive
/-- Unary site address width retained for initializing the sorting schedule. -/
def addressWidthPort : Port := .inr .addressWidth
/-- Port containing the serialized incoming predecessor record. -/
def previousPort : Port := .inr .previous
/-- Port containing the serialized record sent at the outgoing boundary. -/
def sentPort : Port := .inr .sent

/-- Connect the final boundary scanner to the sorted block, endpoint records, word width, saved
bits, and slot count. -/
def boundaryPorts : Boundary.Port → Port
  | .block => blockPort
  | .previous => previousPort
  | .sent => sentPort
  | .width => widthPort
  | .widthBack => row .widthBack
  | .saved => row .saved
  | .slots => slotsPort

private def scanTmp := row .lookup

/-- Run the final site-boundary decision and check the flags collected during sorting. -/
def terminal : FiniteRoutine Port := SiteTerminal.routine boundaryPorts addressPort scanTmp flagPort

variable {w h d : ℕ}

/-- Sorting and boundary bank at the initial schedule position, with the full incident tail
available. -/
def initialBank (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) (tail : List Bool) :=
  bank d prev sent (SortSchedule.bank (SortStages.data v x tail) (h+d) 0 0)

/-- Sorting and boundary bank at the final schedule position, with the incident tail exhausted. -/
def finalBank (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) :=
  bank d prev sent (SortSchedule.bank (SortStages.data v x []) 0 (h+d) 0)

private theorem boundaryPorts_inj : Function.Injective boundaryPorts := by decide
private theorem flags_disjoint : ∀ j, boundaryPorts j ≠ flagPort := by decide

theorem terminal_count (v : Word d) (prev sent : RawSlot w) (y : SortReplay.State h w)
    (c : ℕ → Stacks Port → ℕ) (extra : ℕ) :
    terminal.body.count c (extra+SiteTerminal.steps d w (2^h) v y.2) (finalBank v prev sent y) =
      (decision (decide (0<v.val)) (decide (v.val+1<2^d)) prev sent (List.ofFn y.1) && y.2.all id).toNat := by
  have ht := SiteTerminal.count boundaryPorts boundaryPorts_inj addressPort scanTmp flagPort
    (by decide) flags_disjoint prev sent (List.ofFn y.1) v (finalBank v prev sent y) rfl rfl
    (by intro j; cases j <;> first | rfl | simp [boundaryPorts, slotsPort, finalBank, bank,
        SortSchedule.bank, SortStages.data, SortOneStage.data, SortOneStage.bank, Boundary.store,
        SiteTerminal.inputs]) c extra
  simpa only [List.length_ofFn, show finalBank v prev sent y flagPort = y.2 from rfl, terminal] using ht

theorem terminal_total (v : Word d) (prev sent : RawSlot w) (y : SortReplay.State h w)
    (c : ℕ → Stacks Port → Prop) (extra : ℕ) :
    terminal.body.AllStops c (extra+SiteTerminal.steps d w (2^h) v y.2) (finalBank v prev sent y) := by
  have ht := SiteTerminal.total boundaryPorts boundaryPorts_inj addressPort scanTmp flagPort
    (by decide) flags_disjoint prev sent (List.ofFn y.1) v (finalBank v prev sent y) rfl rfl
    (by intro j; cases j <;> first | rfl | simp [boundaryPorts, slotsPort, finalBank, bank,
        SortSchedule.bank, SortStages.data, SortOneStage.data, SortOneStage.bank, Boundary.store,
        SiteTerminal.inputs]) c extra
  simpa only [List.length_ofFn, show finalBank v prev sent y flagPort = y.2 from rfl, terminal] using ht

end RAMTape.SitePost

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSitePostStartup
section
/-!
# Entering the sorting pass on a completed local record buffer

The site carries the public word and address widths, the unary slot count,
the completed block, the remaining incident suffix, and the two boundary
records. Two new unary counters initialize the sorting scheduler and its
row visits. All other data stay at their actual ports.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

open BurstRAM RAMBoundary RAMSerialization RAMLayout Boundary

/-- Unary row-width counter holding the ceiling binary logarithm of the slot count. -/
def rowWidthPort : Port := .inl (.inr (.inl (.inr .width)))
/-- Unary count initialized to the sorting row width plus the site address width for the
schedule. -/
def remainingPort : Port := .inl (.inl .remaining)

/-- Connect sorting startup to the retained address width and slot count, its scratch ports,
and the two new scheduler counters. -/
def preparePorts : SortStartup.Port → Port
  | .address => addressWidthPort
  | .slots => slotsPort
  | .copy => .inl (.inl .phase)
  | .tmp => .inl (.inl .tmp)
  | .rowWidth => rowWidthPort
  | .remaining => remainingPort

/-- Initialize the local sorting scheduler and row-width counter on the physical post-pass
bank. -/
def prepare : FiniteRoutine Port := SortStartup.routine.onPorts preparePorts

variable {d h w : ℕ}

/-- Stack bank before initialization, immediately after the record block
has been closed and the two successor fields have been extracted. -/
def prestate (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) (tail : List Bool) : Stacks Port :=
  Function.update (Function.update (initialBank v prev sent x tail) rowWidthPort []) remainingPort []

theorem prepare_runs (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) (tail : List Bool) :
    prepare.Runs (SortStartup.cost d (2^h)) (prestate v prev sent x tail) (initialBank v prev sent x tail) := by
  have hlog : Nat.clog 2 (2^h) = h := Nat.clog_pow _ _ (by decide)
  apply FiniteRoutine.runs_onPorts_framed _ (by decide : Function.Injective preparePorts) (SortStartup.runs d (2^h))
  · intro p; cases p <;> rfl
  · intro p; cases p <;> first | rfl | (simp only [SortStartup.bank, Tally.encode, hlog]; rfl)
  · intro p hp
    have hr := Ne.symm (hp .remaining)
    have hw' := Ne.symm (hp .rowWidth)
    change p ≠ remainingPort at hr
    change p ≠ rowWidthPort at hw'
    simp only [prestate, Function.update_of_ne hr, Function.update_of_ne hw']

/-- The actual nonempty ports at the handoff. The initial block and two
boundary records may contain arbitrary raw words. -/
theorem prestate_ports (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) (tail : List Bool) :
    let s := prestate v prev sent x tail
    s blockPort = blockBytes (List.ofFn x.1) ∧ s flagPort = x.2 ∧
      s addressPort = BurstRAM.wordBits v ∧ s widthPort = List.replicate w true ∧
      s slotsPort = List.replicate (2^h) true ∧ s incidentPort = tail ∧
      s previousPort = recordBytes prev ∧ s sentPort = recordBytes sent ∧
      s addressWidthPort = List.replicate d true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An untyped view of the call-to-sort handoff, for installing these ports
into the surrounding processor. The other stacks start empty. -/
def rawBank (d w slots : ℕ) (address block tail flags prev sent : List Bool) : Stacks Port
  | .inl (.inr (.inl (.inl (.inl .current)))) => block
  | .inl (.inr (.inl (.inl (.inl .crossReceive)))) => tail
  | .inl (.inr (.inl (.inl (.inl .flags)))) => flags
  | .inl (.inr (.inl (.inl (.inl .width)))) => List.replicate w true
  | .inl (.inr (.inl (.inl (.inr .site)))) => address
  | .inl (.inr (.inr ())) => List.replicate slots true
  | .inr .previous => prev
  | .inr .sent => sent
  | .inr .addressWidth => List.replicate d true
  | _ => []

theorem prestate_eq_raw (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) (tail : List Bool) :
    prestate v prev sent x tail = rawBank d w (2^h) (BurstRAM.wordBits v)
      (blockBytes (List.ofFn x.1)) tail x.2 (recordBytes prev) (recordBytes sent) := by
  funext p
  rcases p with (c | (((r|e)|o)|u)) | extra
  · cases c <;> rfl
  · cases r <;> rfl
  · cases e <;> rfl
  · cases o <;> rfl
  · cases u; rfl
  · cases extra <;> rfl

/-- The sorter shares the predecessor and successor record ports with
the terminal scan through the surrounding bank. -/
def prepareSort : FiniteRoutine Port := prepare.followedBy (SortStages.program.onPorts Sum.inl)

theorem prepareSort_run {H : ℕ} (hw : 2 ≤ w) (hslots : 2^h = 4*H)
    (incident : Fin (width d H w) → Bool) (raw : ℕ → Bool) (hraw : ∀ j : Fin (width d H w), raw j.val = incident j)
    (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) :
    ∃ t ≤ SortStartup.cost d (2^h)+SortStages.ticks h d w,
      prepareSort.Runs t (prestate v prev sent x ((List.ofFn incident).drop (16*w)))
        (finalBank v prev sent (SortStages.result raw v x)) := by
  obtain ⟨t, ht, hr⟩ := SortStages.run_incident hw hslots incident raw hraw v x
  have sort : (SortStages.program.onPorts Sum.inl).Runs t
      (initialBank v prev sent x ((List.ofFn incident).drop (16*w)))
      (finalBank v prev sent (SortStages.result raw v x)) := by
    apply FiniteRoutine.runs_onPorts_framed _ Sum.inl_injective hr
    · intro k; rfl
    · intro k; rfl
    · rintro (i|e) he
      · exact (he i rfl).elim
      · rfl
  exact ⟨_, Nat.add_le_add_left ht _, (prepare_runs v prev sent x _).followedBy sort⟩

/-- Use exactly the five-word encodings left by the record emitter. -/
theorem prepareSort_emitted {e : ℕ} (hw : 2 ≤ w) (incident : Fin (width d (2^e) w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ j : Fin (width d (2^e) w), raw j.val = incident j)
    (v : Word d) (prev sent : RawSlot w) (records : List (WordRecord w)) (flags : List Bool) :
    let x : SortReplay.State (2+e) w := (SortReplay.emittedBlock hw e records, flags)
    ∃ t ≤ SortStartup.cost d (4*2^e)+SortStages.ticks (2+e) d w,
      prepareSort.Runs t (prestate v prev sent x ((List.ofFn incident).drop (16*w)))
        (finalBank v prev sent (SortStages.result raw v x)) := by
  intro x
  simpa only [record_width] using prepareSort_run hw (record_width e) incident raw hraw v prev sent x


open RAMSort

/-- Starting at the call-to-sort handoff, execute the scheduler and retain
the two physical boundary records for the final predecessor check. -/
theorem prepareSort_messages {e : ℕ} (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w)
    (b : SendArrays d (2^e) w) (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State (2+e) w)
    (hcanon : SortReplay.CanonicalBlock hw x.1) :
    let incident := fun j => (incidentEquiv d (2^e) w b).val (v, (offset d (2^e) w).symm j)
    let ss := phases ((2+e)+d) ((2+e)+d) le_rfl
    let mem := (unpackMessages (parseMessages hw hc b)).memory
    ∃ t ≤ SortStartup.cost d (4*2^e) + SortStages.ticks (2+e) d w, ∃ y : SortReplay.State (2+e) w,
      prepareSort.Runs t (prestate v prev sent x ((List.ofFn incident).drop (16*w))) (finalBank v prev sent y) ∧
      y.2.length ≤ x.2.length + 2*2^(2+e)*(((2+e)+d+1).choose 2) ∧
      (y.2.all id = true ↔ x.2.all id = true ∧ SortCanonical hw hc b v ∧
        RAMSort.checks v ss (physicalFieldsEquiv.{0,0} (2+e) d _ mem.sortSends) (SortReplay.decoded hw x.1)) ∧
      (y.2.all id = true → (fun i => (parsedSlot hw (y.1 i)).record) =
        outputAt mem v (SortReplay.decoded hw x.1)) := by
  intro incident ss mem
  have hraw (k : Fin (width d (2^e) w)) : sortIncident b v k.val = incident k := readIncident_at _ k
  obtain ⟨t, ht, hr⟩ := prepareSort_run hw (record_width e) incident (sortIncident b v) hraw v prev sent x
  rw [record_width] at ht
  exact ⟨t, ht, SortStages.result (sortIncident b v) v x, hr, SortStages.result_flags_length _ _ _,
    SortReplay.fold_messages hw hc b v x hcanon, SortReplay.fold_messages_output hw hc b v x hcanon⟩

end RAMTape.SitePost

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSitePostSpec
section
/-!
# Correctness of the physical sort and boundary decisions

For the actual shared sorting fields the checked block determines the
terminal predecessor test. On a passing sorting transcript the physical
last-slot test therefore compares exactly the replayed block with the
edge records. A failed comparator contributes zero regardless of that block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

open BurstRAM RAMLayout RAMSort RAMBoundary Boundary

variable {d e w : ℕ}

theorem boundary_decision (hw : 2 ≤ w) {B S : ℕ} (hB : 0 < B)
    (messages : RAMBoundary.Sends S (Word w)) (v : Fin S) (previous sent : RawSlot w)
    (block : Fin B → RawSlot w)
    (hp : (parsedSlot hw previous).record = RAMBoundary.receive messages v)
    (hs : v.val+1 < S → (parsedSlot hw sent).record = RAMBoundary.outgoing messages v)
    (hzero : v.val = 0 → (recordBytes previous).all (!·) = true)
    (hlast : S ≤ v.val+1 → (recordBytes sent).all (!·) = true) :
    decision (decide (0<v.val)) (decide (v.val+1<S)) previous sent (List.ofFn block) = true ↔
      RAMBoundary.checkAt hB messages v (fun i => (parsedSlot hw (block i)).record) := by
  have iff := Boundary.path_count_checkAt_iff hw hB messages v previous sent block hp hs
  dsimp only at iff
  have cnt := Boundary.path_count (decide (0<v.val)) (decide (v.val+1<S)) previous sent (List.ofFn block)
  simp only [List.length_ofFn] at cnt
  rw [cnt, Bool.toNat_eq_one] at iff
  exact ⟨fun h => (iff.mp h).2.1, fun h => iff.mpr ⟨hzero,h,hlast⟩⟩

theorem decision_iff (hw : 2 ≤ w) (hc : 2^d*2^e<2^w) (b : SendArrays d (2^e) w) (v : Word d)
    (x y : SortReplay.State (2+e) w) (prev sent : RawSlot w) :
    let ss := phases ((2+e)+d) ((2+e)+d) le_rfl
    let m := (unpackMessages (parseMessages hw hc b)).memory
    (y.2.all id = true ↔ x.2.all id = true ∧ SortCanonical hw hc b v ∧ RAMSort.checks v ss
      (physicalFieldsEquiv.{0,0} (2+e) d _ m.sortSends) (SortReplay.decoded hw x.1)) →
    (y.2.all id = true → (fun i => (parsedSlot hw (y.1 i)).record) = outputAt m v (SortReplay.decoded hw x.1)) →
    (parsedSlot hw prev).record = RAMBoundary.receive m.lastRecords v →
    (v.val+1 < 2^d → (parsedSlot hw sent).record = RAMBoundary.outgoing m.lastRecords v) →
    (v.val = 0 → (recordBytes prev).all (!·) = true) →
    (2^d ≤ v.val+1 → (recordBytes sent).all (!·) = true) →
    ((decision (decide (0<v.val)) (decide (v.val+1<2^d)) prev sent (List.ofFn y.1) && y.2.all id) = true ↔
      x.2.all id = true ∧ SortCanonical hw hc b v ∧ MemoryAt m v (SortReplay.decoded hw x.1)) := by
  intro ss m flagSort blockSort hp hs hz hl
  have hb := boundary_decision hw (Nat.two_pow_pos (2+e)) m.lastRecords v prev sent y.1 hp hs hz hl
  rw [Bool.and_eq_true, hb, MemoryAt]
  constructor
  · rintro ⟨hb, hf⟩
    obtain ⟨h₁,h₂,h₃⟩ := flagSort.mp hf
    rw [blockSort hf] at hb
    exact ⟨h₁,h₂,h₃,hb⟩
  · rintro ⟨h₁,h₂,h₃,hb⟩
    have hf := flagSort.mpr ⟨h₁,h₂,h₃⟩
    rw [blockSort hf]
    exact ⟨hb,hf⟩

end RAMTape.SitePost

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSitePost
section
/-!
# Exact path count for the finite site memory pass

The post-pass starts with the raw padded records, the two successor payloads
and the unread sorting suffix. The one fixed table computes the layout and
executes every sort and predecessor check. Both accepting and rejecting
executions halt within the same budget.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

open BurstRAM RAMLayout RAMSort RAMBoundary Boundary

/-- Prepare and run the sorting stages, then check boundary records and all accumulated flags. -/
def complete : FiniteRoutine Port := prepareSort.followedBy terminal

/-- Step budget covering sorting initialization, all sorting stages, flag tests, and the final
boundary scan. -/
def budget (d e w nflags : ℕ) :=
  SortStartup.cost d (4*2^e) + SortStages.ticks (2+e) d w +
  (nflags + 2*2^(2+e)*(((2+e)+d+1).choose 2) + 4*d + 96*(2^(2+e)+1)*(w+1) + 7)

variable {d e w : ℕ}

/-- At every time above the explicit cutoff, every continuation sees the same
closed decision, and every computation path has halted. -/
theorem complete_spec (hw : 2 ≤ w) (hc : 2^d*2^e<2^w) (b : SendArrays d (2^e) w) (v : Word d)
    (x : SortReplay.State (2+e) w) (hcanon : SortReplay.CanonicalBlock hw x.1) (prev sent : RawSlot w) :
    let m := (unpackMessages (parseMessages hw hc b)).memory
    let start := prestate v prev sent x ((List.ofFn (RAMLayout.incidentBits b v)).drop (16*w))
    let accepts := x.2.all id = true ∧ SortCanonical hw hc b v ∧ MemoryAt m v (SortReplay.decoded hw x.1)
    ∀ (_hp : (parsedSlot hw prev).record = RAMBoundary.receive m.lastRecords v)
      (_hs : v.val+1 < 2^d → (parsedSlot hw sent).record = RAMBoundary.outgoing m.lastRecords v)
      (_hz : v.val = 0 → (recordBytes prev).all (!·) = true)
      (_hl : 2^d ≤ v.val+1 → (recordBytes sent).all (!·) = true)
      (t : ℕ), budget d e w x.2.length ≤ t →
      (∀ c, complete.body.count c t start = @ite ℕ accepts (Classical.propDecidable _) 1 0) ∧
        (∀ c, complete.body.AllStops c t start) := by
  classical
  intro m start accepts hp hs hz hl t ht
  obtain ⟨ticks, hTicks, y, run, hflags, hsort, hout⟩ := prepareSort_messages hw hc b v prev sent x hcanon
  change prepareSort.Runs ticks start (finalBank v prev sent y) at run
  let k := SiteTerminal.steps d w (2^(2+e)) v y.2
  have hterm := SiteTerminal.steps_le d w (2^(2+e)) v y.2
  change k ≤ _ at hterm
  have hcost : ticks + k ≤ t := by
    unfold budget at ht
    omega
  let extra := t - (ticks + k)
  have heq : t = (extra+k)+ticks := by dsimp [extra]; omega
  let ok := decision (decide (0<v.val)) (decide (v.val+1<2^d)) prev sent (List.ofFn y.1) && y.2.all id
  have iff : ok = true ↔ accepts := decision_iff hw hc b v x y prev sent hsort hout hp hs hz hl
  constructor
  · intro c
    change (prepareSort.body.followedBy terminal.body).count c t start = _
    rw [Routine.count_followedBy, heq, run.count_eq]
    exact (terminal_count v prev sent y c extra).trans (by
      change ok.toNat = _
      by_cases h : accepts
      · rw [ite_eq_left h, iff.mpr h]; rfl
      · have hfalse : ok = false := Bool.eq_false_iff.mpr (fun hg => h (iff.mp hg))
        rw [ite_eq_right h, hfalse]; rfl)
  · intro c
    change (prepareSort.body.followedBy terminal.body).AllStops c t start
    rw [Routine.allStops_followedBy, heq, run.allStops_iff]
    exact terminal_total v prev sent y c extra

end RAMTape.SitePost

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSitePostClock
section
/-! # Physical clock for the complete local memory verification -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

theorem budget_le {n d e w : ℕ} (hn : 4000010 ≤ n) (hH : 2^e ≤ 2*n)
    (hd : (2+e)+d ≤ n) (hw : w ≤ n) : budget d e w 0 ≤ n^7 := by
  let B := 2^(2+e)
  have hB : B = 4*2^e := by dsimp [B]; rw [pow_add]; rfl
  have hb : B ≤ 8*n := by rw [hB]; omega
  have hd' : d ≤ n := by omega
  have sort := SortStages.ticks_le hn hb hd hw
  have prep := SortStartup.cost_le d (4*2^e)
  have hprep : SortStartup.cost d (4*2^e) ≤ 388*n := by omega
  have hc : (((2+e)+d+1).choose 2) ≤ (2*n)^2 :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have hc' := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) hc
  have hflag : 2*B*(((2+e)+d+1).choose 2) ≤ 64*n^3 := by
    convert hc' using 1; ring
  have hbound := Nat.mul_le_mul (Nat.mul_le_mul_left 96 (show B+1 ≤ 9*n by omega))
    (show w+1 ≤ 2*n by omega)
  have hterm : 96*(B+1)*(w+1) ≤ 1728*n^2 := by convert hbound using 1; ring
  have hsmall (i : ℕ) (hi : i ≤ 6) : n^i ≤ n^6 := Nat.pow_le_pow_right (by omega) hi
  have h₁ : n ≤ n^6 := by simpa using hsmall 1 (by decide)
  have h₂ := hsmall 2 (by decide)
  have h₃ := hsmall 3 (by decide)
  have h₄ : 2189*n^6 ≤ n^7 := by
    rw [show n^7 = n*n^6 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  change SortStartup.cost d (4*2^e) + SortStages.ticks (2+e) d w +
    (0+2*B*(((2+e)+d+1).choose 2)+4*d+96*(B+1)*(w+1)+7) ≤ n^7
  omega

end RAMTape.SitePost

end VPVNP
end Computability
end OAI
end
