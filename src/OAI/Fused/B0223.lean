-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0208
import OAI.Fused.B0026
import OAI.Fused.B0028
import Mathlib.Algebra.BigOperators.Intervals
import OAI.Fused.B0115
import OAI.Fused.B0211
import OAI.Fused.B0076x4
import OAI.Fused.B0212
import OAI.Fused.B0061x1
import OAI.Fused.B0199
import OAI.Fused.B0192x0
import OAI.Computability.BorderVNP.DiagonalResidueRAMAdvice

-- SOURCE OAI.Computability.BorderVNP.TransmissionISA
section
/-!
# Physical transmissions and local wire guesses

For each seven-word range the evaluator skips unrelated teams before scanning its bits.
The origin of a remote delivery compares the physical link to its own data. The receiver
reads its corresponding endpoint. A local shared wire chooses a bit once and writes that
bit to both consumers. Registers 0 through 16 carry the persistent range state, and the
fixed endpoint-address routine occupies the upper register bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

namespace Transmission

/-- Initialization of the local team, constants, range and prefix-directory cursors. -/
def setup : Code := .block [
  readFrame 0 27 28 0, .constant 1 1, .constant 2 0, readFrame 3 27 28 12,
  readFrame 4 27 28 13, .copy 5 2, readFrame 6 27 28 20]

/-- Load a directory word and advance the cursor by one. -/
def popWord (dst cursor : Reg) : Code := .seq (.load dst cursor) (.binary .add cursor cursor 1)

/-- The seven directory fields are kind, both teams, length, source, and two destinations.
The eighth word in the separate directory is this range's ordinal within its team pair. -/
def loadRange : Code := .block [
  popWord 8 3, popWord 9 3, popWord 10 3, popWord 11 3,
  popWord 12 3, popWord 13 3, popWord 14 3, popWord 15 6, .copy 16 2]

/-- Place the current bit at the same offset in one of the cell input arrays. -/
def writeBit (dest : Reg) : Code := .seq (.binary .add 17 dest 16) (.store 17 19)

/-- Fetch the origin's actual literal or prepared substituted pin bit. -/
def sourceBit : Code := .seq (.binary .add 17 12 16) (.load 19 17)

/-- Locally shared variables are unconstrained by physical links. Guess once, then fill both
slots from the same register. -/
def localShared : Code := .block [
  .choose (.copy 19 1) (.copy 19 2), writeBit 13, writeBit 14]

/-- When the delivery's two teams coincide, read the source directly. -/
def localData : Code := .seq sourceBit (writeBit 14)

/-- Call the physical address calculation for this range's current bit. -/
def endpoint (peer : Reg) : Code := .block [
  .copy 30 peer, .binary .add 31 15 16, endpointAddress]

/-- Copy a bit of the actual physical endpoint to a local consumer. -/
def receive (peer dest : Reg) : Code := .block [endpoint peer, .load 19 48, writeBit dest]

/-- A remote origin checks its data against the value supplied on the actual link. -/
def send : Code := .block [endpoint 10, .load 20 48, sourceBit, .ifEq 19 20 .nop .reject]

/-- Scan a range once, terminating after its declared number of bits. -/
def scan (bit : Code) : Code :=
  .whileLt 16 11 (.seq bit (.binary .add 16 16 1))

/-- A shared range uses two local slots, or one slot at each of two remote endpoints. -/
def shared : Code :=
  .ifEq 0 9 (.ifEq 9 10 (scan localShared) (scan (receive 10 13)))
    (.ifEq 0 10 (scan (receive 9 14)) .nop)

/-- A data range uses a source bit on team A and a single destination on team B. -/
def delivery : Code :=
  .ifEq 0 9 (.ifEq 9 10 (scan localData) (scan send))
    (.ifEq 0 10 (scan (receive 9 14)) .nop)

/-- Dispatch one decoded range, rejecting a malformed type tag. -/
def dispatch : Code := .ifEq 8 2 shared (.ifEq 8 1 delivery .reject)

/-- Load, process, and advance one public range descriptor. -/
def step : Code := .block [loadRange, dispatch, .binary .add 5 5 1]

end Transmission

/-- The fixed ISA program which handles every data and shared-wire range on one team. -/
def transmitRanges : Code := .seq Transmission.setup (.whileLt 5 4 Transmission.step)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAPartnerLoop
section
/-! # Checking all incident partners in the native routing program

Each outer iteration skips the local team, runs the supplied check on any other team, and
increments the physical partner register. The forward estimate and the converse below apply to
the same instruction loop, even when a partner's check rejects. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Completeness, time, and soundness of the check at one incident partner. -/
structure PartnerCheck (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (teams team cost : ℕ) (c : Code) (Inv : Bank w → Prop) (ok : ℕ → Prop) : Prop where
  /-- A valid block passes within the declared allowance. -/
  complete : ∀ i < teams, i ≠ team → ∀ s, Inv s → (s 11).val = i → ok i →
    ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ cost ∧ Inv t ∧ t 11 = s 11
  /-- A returning block has passed the test on its actual physical input. -/
  sound : ∀ i < teams, i ≠ team → ∀ s, Inv s → (s 11).val = i → ∀ {es t mt},
    Runs pub macros c s m es t mt → mt = m ∧ Inv t ∧ t 11 = s 11 ∧ ok i

/-- The partner counter is independent of the persistent setup registers. -/
structure PartnerRegs (teams team : ℕ) (Inv : Bank w → Prop) : Prop where
  /-- Increment register, local team and total team count. -/
  values : ∀ s, Inv s → (s 1).val = 1 ∧ (s 2).val = team ∧ (s 3).val = teams
  /-- Overwriting the loop counter preserves the persistent setup. -/
  counter : ∀ s, Inv s → ∀ v, Inv (Function.update s 11 v)

/-- The literal outer loop, including the branch which skips the caller. -/
def partnerLoop (other : Code) : Code :=
  .whileLt 11 3 (.seq (.ifEq 11 2 .nop other) (.binary .add 11 11 1))

/-- Recover the actual branch of a register equality test. -/
theorem Runs.splitEq {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {x y : Reg} {a b : Code} {s m es t mt} (r : Runs pub macros (.ifEq x y a b) s m es t mt) :
    ∃ fs, es = tick w :: fs ∧ Runs pub macros (if s x = s y then a else b) s m fs t mt := by
  cases r with
  | atom ha _ _ => cases ha
  | ifEq h => exact ⟨_,rfl,h⟩

variable {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}
  {R u cost : ℕ} {Inv : Bank w → Prop} {ok : ℕ → Prop} {c : Code}

private theorem increment_partner (ctx : PartnerRegs R u Inv) {s : Bank w} (hs : Inv s)
    (hlt : (s 11).val < R) :
    ∃ t, Runs pub macros (.binary .add 11 11 1) s m [tick w] t m ∧ Inv t ∧
      (t 11).val = (s 11).val + 1 := by
  let t := Function.update s 11 (PrivateRAM.BinaryOp.eval .add (s 11) (s 1))
  have hv := ctx.values s hs
  have hR : R < 2^w := hv.2.2 ▸ (s 3).isLt
  refine ⟨t,Runs.localStep m rfl rfl,ctx.counter s hs _,?_⟩
  simp only [t, Function.update_self, PrivateRAM.BinaryOp.eval, Fin.val_add, hv.1]
  exact Nat.mod_eq_of_lt (by omega)

/-- Every valid incident block gives a returning native loop with a linear per-partner budget. -/
theorem partnerLoop_complete (ctx : PartnerRegs R u Inv)
    (check : PartnerCheck pub macros m R u cost c Inv ok)
    (good : ∀ i < R, i ≠ u → ok i) (s : Bank w) (hs : Inv s) (hle : (s 11).val ≤ R) :
    ∃ es t, Runs pub macros (partnerLoop c) s m es t m ∧
      traceCost es ≤ (R-(s 11).val)*(cost+4)+1 ∧ Inv t ∧ (t 11).val = R := by
  have hv := ctx.values s hs
  by_cases hlt : (s 11).val < R
  · have hlt' : s 11 < s 3 := show (s 11).val < (s 3).val by omega
    have branch : ∃ es t, Runs pub macros (.ifEq 11 2 .nop c) s m es t m ∧
        traceCost es ≤ cost+2 ∧ Inv t ∧ t 11 = s 11 := by
      by_cases he : s 11 = s 2
      · have hn : Runs pub macros .nop s m [tick w] s m := Runs.localStep m rfl rfl
        refine ⟨_,s,Runs.ifEq (by simpa [he] using hn),?_,hs,rfl⟩
        change 2 ≤ cost+2
        omega
      · have hu : (s 11).val ≠ u := fun h => he (Fin.ext (h.trans hv.2.1.symm))
        obtain ⟨es,t,r,hb,ht,hc⟩ := check.complete _ hlt hu s hs rfl (good _ hlt hu)
        refine ⟨_,t,Runs.ifEq (by simpa [he] using r),?_,ht,hc⟩
        change 1 + traceCost es ≤ cost+2
        omega
    obtain ⟨bs,v,b,hb,hv',hc⟩ := branch
    obtain ⟨z,r,hz,he⟩ := increment_partner (pub := pub) (macros := macros) (m := m)
      ctx hv' (hc ▸ hlt)
    rw [hc] at he
    obtain ⟨fs,t,rr,hr,ht,ho⟩ := partnerLoop_complete ctx check good z hz (by omega)
    refine ⟨_,t,Runs.whileStep hlt' (b.seq r) rr,?_,ht,ho⟩
    change 1 + traceCost ((bs ++ [tick w]) ++ fs) ≤ _
    simp only [traceCost, VPVNP.RAMBuckets.cost_append] at *
    have hn : R-(s 11).val = R-(z 11).val+1 := by omega
    rw [hn,Nat.add_mul,one_mul]
    change 1 + (_ + 1 + _) ≤ _
    omega
  · exact ⟨_,s,Runs.whileDone (show ¬ (s 11).val < (s 3).val by omega),
      by change 1 ≤ _; omega,hs,by omega⟩
termination_by R-(s 11).val
decreasing_by have := congrArg Fin.val hc; omega

/-- At normal return every incident partner was checked, including the last one. -/
theorem partnerLoop_sound (ctx : PartnerRegs R u Inv)
    (check : PartnerCheck pub macros m R u cost c Inv ok)
    {s : Bank w} (hs : Inv s) (start : (s 11).val = 0) {es t mt}
    (run : Runs pub macros (partnerLoop c) s m es t mt) :
    mt = m ∧ Inv t ∧ (t 11).val = R ∧ ∀ i < R, i ≠ u → ok i := by
  let Acc (z : Bank w) (mz : Memory w) := mz = m ∧ Inv z ∧ (z 11).val ≤ R ∧
    ∀ i < (z 11).val, i ≠ u → ok i
  have step : ∀ {z mz es z' mz'}, Acc z mz → z 11 < z 3 →
      Runs pub macros (.seq (.ifEq 11 2 .nop c) (.binary .add 11 11 1)) z mz es z' mz' →
      Acc z' mz' := by
    rintro z mz bs z' mz' ⟨hm,hi,hmax,hprev⟩ hlt body
    subst mz
    have hv := ctx.values z hi
    have hj : (z 11).val < R := hv.2.2 ▸ hlt
    obtain ⟨v,mv,a,b,_,r₁,r₂⟩ := Runs.seq_iff.mp body
    obtain ⟨fs,_,branch⟩ := r₁.splitEq
    have done : mv = m ∧ Inv v ∧ v 11 = z 11 ∧ ((z 11).val ≠ u → ok (z 11).val) := by
      by_cases he : z 11 = z 2
      · rw [ite_eq_left he] at branch
        have hn : Runs pub macros .nop z m [tick w] z m := Runs.localStep m rfl rfl
        obtain ⟨_,hv₁,hm₁⟩ := branch.unique_of_deterministic rfl hn
        subst v
        subst mv
        exact ⟨rfl,hi,rfl,fun h => (h ((congrArg Fin.val he).trans hv.2.1)).elim⟩
      · rw [ite_eq_right he] at branch
        have hu : (z 11).val ≠ u := fun h => he (Fin.ext (h.trans hv.2.1.symm))
        obtain ⟨hm,ht,hc,hok⟩ := check.sound _ hj hu z hi rfl branch
        exact ⟨hm,ht,hc,fun _ => hok⟩
    obtain ⟨hmv,ht,hc,hok⟩ := done
    subst mv
    obtain ⟨v',inc,hv',hnext⟩ := increment_partner (pub := pub) (macros := macros) (m := m)
      ctx ht (hc ▸ hj)
    obtain ⟨_,hz',hmz'⟩ := r₂.unique_of_deterministic rfl inc
    subst z'
    subst mz'
    rw [hc] at hnext
    refine ⟨rfl,hv',by omega,?_⟩
    intro i hil hu
    by_cases he : i = (z 11).val
    · subst i; exact hok hu
    · exact hprev i (by omega) hu
  obtain ⟨⟨hm,hv,hmax,all⟩,exit⟩ := run.while_invariant 11 3 _ Acc step rfl
    ⟨rfl,hs,by omega,by simp [start]⟩
  have hr := (ctx.values t hv).2.2
  have hn : (t 11).val = R := by change ¬ (t 11).val < (t 3).val at exit; omega
  exact ⟨hm,hv,hn,hn ▸ all⟩

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryISA
section
/-! # Fixed team instruction table for the Section 7.3 delivery directory

The output pointer comes from frame word 8. The frame's words 64–70 hold the private and
live placement-table bases, bottom bundle/site count, site count, site block width, padded
description width and presence of the additional pin field. The preceding placement stage
writes two words per table entry, the final cell and the start of the slot range within its bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA

/-- Load public layout words and compute the row-major loop dimensions. Register 19
counts candidates, 20 is the next output word, and 21 retains the start of the output. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 2,
  readFrame 3 62 63 1, readFrame 4 62 63 2, readFrame 5 62 63 3, readFrame 6 62 63 4,
  readFrame 7 62 63 67, readFrame 8 62 63 68, readFrame 9 62 63 69,
  readFrame 10 62 63 70, .binary .add 10 10 1,
  readFrame 11 62 63 64, readFrame 12 62 63 65, readFrame 13 62 63 66,
  .binary .mul 13 13 2, .binary .div 14 5 8, .binary .add 14 14 2,
  .binary .div 15 5 2, .binary .sub 17 3 1, .binary .mul 17 17 6,
  .binary .mul 16 10 5, .binary .add 16 16 17, .binary .add 17 5 17,
  .binary .mul 18 3 4, .binary .mul 18 18 10, .binary .mul 18 18 14, .binary .add 18 13 18,
  .copy 19 0, readFrame 21 62 63 8, .copy 20 21]

/-- Compute the overlap of one source field and one uniform block. The inputs 22–25
are the source start, source width, block width and candidate block step. The outputs
26, 27, 28 and 38 hold the absolute block number, block start, overlap start and width. -/
def intersection : Code := .block [
  .binary .div 26 22 24, .binary .add 26 26 25, .binary .mul 27 26 24,
  .ifLt 22 27 (.copy 28 27) (.copy 28 22),
  .binary .add 29 22 23, .binary .add 30 27 24,
  .ifLt 30 29 (.copy 29 30) .nop,
  .ifLt 29 28 (.copy 38 0) (.binary .sub 38 29 28)]

/-- Fetch a two-word placement. Register 31 holds the placement index and the
two results are delivered to the cell and destination-start registers 36 and 37. -/
def getPlacement (base : Reg) : Code := .block [
  .binary .mul 39 31 2, .binary .add 39 base 39, .load 36 39,
  .binary .add 39 39 1, .load 37 39]

/-- One private candidate addresses a suffix of a live literal. The first bit delivered
is the overlap start relative to the physical processor tail. -/
def privateCandidate : Code := .block [
  .binary .div 31 19 2, .binary .mod 25 19 2, .binary .mul 22 31 9,
  .copy 23 9, .copy 24 15, intersection,
  .binary .div 32 26 4, .binary .mod 33 26 4, .copy 34 0,
  .binary .sub 35 5 15, .binary .sub 40 28 27, .binary .add 35 35 40,
  getPlacement 11, .binary .sub 40 28 22, .binary .add 37 37 40]

/-- One live-field candidate transports a consecutive range from the actual literal
or pinned-field source to the correct occurrence of the initial site block. -/
def liveCandidate : Code := .block [
  .binary .sub 41 19 13, .binary .div 42 41 14, .binary .mod 25 41 14,
  .binary .div 43 42 10, .binary .div 32 43 4, .binary .mod 33 43 4,
  .binary .mod 34 42 10, .binary .mul 22 33 16, .binary .mul 41 34 17,
  .binary .add 22 22 41, .copy 23 5, .copy 24 8, intersection,
  .binary .sub 35 28 22, .binary .mul 31 32 7, .binary .add 31 31 26,
  getPlacement 12, .binary .sub 40 28 27, .binary .add 37 37 40]

/-- Seven consecutive output words are calculated in registers 32–38. -/
def candidate : Code := .ifLt 19 13 privateCandidate liveCandidate

/-- Store a list of source registers at consecutive word addresses, advancing the cursor
once after every store. The emitted instruction sequence has fixed length. -/
def pushWords : List Reg → Code
  | [] => .nop
  | r :: rs => .seq (.store 20 r) (.seq (.binary .add 20 20 1) (pushWords rs))

/-- Emit a candidate if and only if it contains at least one bit, then advance to the
next candidate. -/
def rowStep : Code := .block [
  candidate, .ifLt 0 38 (pushWords [32,33,34,35,36,37,38]) .nop,
  .binary .add 19 19 1]

/-- Compute the output row count and the address of frame word nine. -/
def finishCalc : Code := .block [.binary .sub 40 20 21,.constant 41 7,.binary .div 40 40 41,
  .publicWord 62 0,.constant 63 9,.binary .add 62 62 63]

/-- Store the populated row count in frame word 9 using the displacement of the
seven-word-aligned output cursor. -/
def finish : Code := .seq finishCalc (.store 62 40)

/-- The complete length-independent assembly fragment generating private, literal and
extra pinned-field demands from the reconstructed placements. -/
def program : Code := .block [setup, .whileLt 19 18 rowStep, finish]

/-- The delivery directory makes no guesses and calls no private subroutine. -/
theorem deterministic : program.deterministic = true := by decide

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryEval
section
/-! # Register semantics of the placement directory's candidate calculation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA

/-- Immutable loop registers loaded from the common public frame. -/
structure Prepared (d : Layout) (privateBase liveBase : ℕ) (s : Reg → ℕ) : Prop where
  /-- The zero, one and two registers. -/
  constants : s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 2
  /-- Scalar fields in registers 3–10. -/
  sizes : s 3 = d.teams ∧ s 4 = d.processors ∧ s 5 = d.literal ∧ s 6 = d.link ∧
    s 7 = d.sites ∧ s 8 = d.block ∧ s 9 = d.description ∧ s 10 = d.fields
  /-- Public array bases. -/
  bases : s 11 = privateBase ∧ s 12 = liveBase
  /-- Cached candidate counts and input strides. -/
  derived : s 13 = 2*d.entries ∧ s 14 = d.literal/d.block+2 ∧ s 15 = d.literal/2 ∧
    s 16 = d.stride ∧ s 17 = d.literal+(d.teams-1)*d.link ∧ s 18 = d.candidates

/-- Decode the public scalar parameters installed by the layout stage. -/
def frameLayout (pub : Arg → ℕ) (mem : ℕ → ℕ) : Layout :=
  let f := frameField pub mem
  ⟨f 1, f 2, f 3, f 4, f 67, f 68, f 69, f 66, f 70 + 1⟩

/-- The read-only setup computes all the loop sizes and points the writer at the
public output bank. Its starting candidate is zero. -/
theorem setup_eval (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    let t := setup.evalNat pub mem s
    Prepared (frameLayout pub mem) (frameField pub mem 64) (frameField pub mem 65) t ∧
      t 19 = 0 ∧ t 20 = frameField pub mem 8 ∧ t 21 = frameField pub mem 8 := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
    simp (config := { decide := true }) [setup, Code.block, Code.evalNat, readFrameFixed, addressOp,
      frameLayout, Layout.stride, Layout.candidates, Nat.mul_comm]

/-- Read the pair of words at the indexed placement entry. -/
def placement (mem : ℕ → ℕ) (base j : ℕ) : ℕ × ℕ :=
  (mem (base + j*2), mem (base + j*2 + 1))

/-- The seven native result registers in their wire order. -/
def result (s : Reg → ℕ) : Row := ⟨s 32,s 33,s 34,s 35,s 36,s 37,s 38⟩

/-- The overlap fragment returns the actual start, end and saturated width. -/
theorem intersect_eval (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    let i := s 22/s 24+s 25
    let left := i*s 24
    let lo := max (s 22) left
    let hi := min (s 22+s 23) (left+s 24)
    intersection.evalNat pub mem s =
      Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update s 26 i) 27 left) 28 lo) 30 (left+s 24)) 29 hi) 38
          (if hi < lo then s 0 else hi-lo) := by
  dsimp only
  by_cases left : s 22 < (s 22/s 24+s 25)*s 24 <;>
    by_cases right : (s 22/s 24+s 25)*s 24+s 24 < s 22+s 23 <;>
    simp (config := { decide := true }) [intersection, Code.block, Code.evalNat, addressOp,
      left, right, max_def_lt, min_def_lt', Function.update_comm (show (29 : Reg) ≠ 30 by decide),
      Function.update_idem] <;> split <;> simp_all

/-- Every seven-word candidate calculated by the public machine agrees with the
corresponding private-tail or live-site intersection, including zero-width candidates. -/
theorem candidate_eval {d : Layout} {p l : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (h : Prepared d p l s) :
    result (candidate.evalNat pub mem s) = d.row (placement mem p) (placement mem l) (s 19) := by
  rcases h with ⟨⟨h0,h1,h2⟩,⟨h3,h4,h5,h6,h7,h8,h9,h10⟩,⟨h11,h12⟩,⟨h13,h14,h15,h16,h17,h18⟩⟩
  by_cases priv : s 19 < 2*d.entries <;>
    simp (config := { decide := true }) [candidate, Code.block, Code.evalNat, privateCandidate,
      liveCandidate, intersect_eval, getPlacement, addressOp, result, Layout.row, Layout.privateRow,
      Layout.liveRow, placement, slice, priv, h0,h1,h2,h4,h5,h7,h8,h9,h10,h11,h12,h13,
      h14,h15,h16,h17] <;> omega

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryFit
section
/-! # Public word-fit tests for the compact delivery directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA

/-- For one candidate it suffices to fit its half-open field and block endpoints.
The explicit index bound also covers a zero-width block during setup. -/
structure EndpointsFit (w start len block step : ℕ) : Prop where
  /-- Positive width is the Euclidean divisor. -/
  positive : 0 < block
  /-- Absolute block number. -/
  index : start/block+step < 2^w
  /-- End of the source field. -/
  fieldEnd : start+len < 2^w
  /-- End of the addressed uniform block. -/
  blockEnd : (start/block+step)*block+block < 2^w

private theorem intersection_safe_iff {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    intersection.safeReadOnly w pub mem s ↔ EndpointsFit w (s 22) (s 23) (s 24) (s 25) := by
  have iff : ∀ a b c e, EndpointsFit w a b c e ↔ 0 < c ∧ a/c+e < 2^w ∧
      a+b < 2^w ∧ (a/c+e)*c+c < 2^w := fun a b c e =>
    ⟨fun h => ⟨h.positive,h.index,h.fieldEnd,h.blockEnd⟩,fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩⟩
  by_cases left : s 22 < (s 22/s 24+s 25)*s 24 <;>
    by_cases right : (s 22/s 24+s 25)*s 24+s 24 < s 22+s 23 <;>
    simp (config := { decide := true }) [intersection, Code.block, Code.evalNat, Code.safeReadOnly,
      addressOpFits,addressOp,left,right,iff] <;> omega

/-- The private case uses the end of the actual two-word descriptor and both output
offsets. These numerical inequalities only refer to the original public layout. -/
def LayoutFitsPrivate (d : Layout) (w base : ℕ) (dest : ℕ → ℕ × ℕ) (i : ℕ) : Prop :=
  let j := i/2
  let start := j*d.description
  let block := d.literal/2
  let step := i%2
  let beginAt := max start ((start/block+step)*block)
  EndpointsFit w start d.description block step ∧
    base+j*2+1 < 2^w ∧ d.literal + beginAt < 2^w ∧ (dest j).2+beginAt < 2^w

/-- The live case uses its team/site entry in the two-word public placement array.
The stored offset and both intersection endpoints are checked before writing a row. -/
def LayoutFitsLive (d : Layout) (w base : ℕ) (dest : ℕ → ℕ × ℕ) (i : ℕ) : Prop :=
  let j := i - 2*d.entries
  let k := d.literal/d.block+2
  let u := j/k
  let a := u/d.fields
  let team := a/d.processors
  let start := a%d.processors*d.stride + u%d.fields*(d.literal+(d.teams-1)*d.link)
  let site := start/d.block+j%k
  let entry := team*d.sites+site
  let beginAt := max start (site*d.block)
  EndpointsFit w start d.literal d.block (j%k) ∧
    base+entry*2+1 < 2^w ∧ (dest entry).2+(beginAt-site*d.block) < 2^w

private theorem componentFits {x y base cap : ℕ} (h : base+(x+y)*2+1 < cap) : x < cap := by omega

/-- A finite list of ordinary coordinate inequalities certifies each candidate's
actual fixed-word computation, including all subtractions and Euclidean divisors. -/
theorem candidate_safe {w : ℕ} {d : Layout} {p l : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) (h : Prepared d p l s) (hp : 0 < d.processors) (hf : 0 < d.fields)
    (hrow : if s 19 < 2*d.entries then LayoutFitsPrivate d w p (placement mem p) (s 19)
      else LayoutFitsLive d w l (placement mem l) (s 19)) :
    candidate.safeReadOnly w pub mem s := by
  rcases h with ⟨⟨h0,h1,h2⟩,⟨h3,h4,h5,h6,h7,h8,h9,h10⟩,⟨h11,h12⟩,⟨h13,h14,h15,h16,h17,h18⟩⟩
  by_cases priv : s 19 < 2*d.entries
  · simp only [priv,ite_true,LayoutFitsPrivate,placement] at hrow
    obtain ⟨he,ha,ho,hd⟩ := hrow
    have room := he
    rcases he with ⟨hb,hi,hs,hl⟩
    simp (config := { decide := true }) [candidate,privateCandidate,Code.safeReadOnly,Code.evalNat,Code.block,
      addressOpFits,addressOp,priv,h13,h15,h4,h5,h9,h1,h2,h11,hp,intersect_eval,getPlacement,
      intersection_safe_iff,room]
    omega
  · simp only [priv,ite_false,LayoutFitsLive,placement] at hrow
    obtain ⟨he,ha,hd⟩ := hrow
    have hx := componentFits ha
    have room := he
    rcases he with ⟨hb,hi,hs,hl⟩
    simp (config := { decide := true }) [candidate,liveCandidate,Code.safeReadOnly,Code.evalNat,Code.block,
      addressOpFits,addressOp,priv,h13,h14,h8,h10,h4,h16,h17,h5,h7,h1,h2,h12,hp,hf,intersect_eval,
      getPlacement,intersection_safe_iff,room]
    repeat' apply And.intro
    all_goals omega

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISAEdge
section
/-!
# Native per-cable mean update in a label trial

The two outputs are the contributions before and after pinning the current cell,
in units of the common denominator `Z²`. Each cable has two distinct endpoints.
Register 5 is zero when the current cell is its source. Registers 3 and 4 hold
the source and destination bins. The other endpoint has been pinned precisely
when its index in register 6 is below the current index in register 1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Scaled cable mean before choosing the current label. -/
def edgeBefore (z c other otherLabel otherBin width : ℕ) : ℕ :=
  if other < c then if otherLabel = otherBin then width*z else 0 else width

/-- Pinning the current endpoint multiplies a matching contribution by the label count. -/
def edgeAfter (z v ownBin before : ℕ) : ℕ := if v = ownBin then before*z else 0

private def bins : Code :=
  .ifEq 5 11 (.seq (.copy 12 3) (.copy 13 4)) (.seq (.copy 12 4) (.copy 13 3))

private def before : Code :=
  .ifLt 6 1 (.ifEq 7 13 (.binary .mul 9 8 0) (.copy 9 11)) (.seq (.copy 9 8) .nop)

private def after : Code :=
  .ifEq 2 12 (.binary .mul 10 9 0) (.copy 10 11)

/-- Fixed table for one incident descriptor. Registers 9 and 10 receive the two
scaled means, register 11 holds zero, and registers 12 and 13 hold the oriented bins. -/
def edgeContrib : Code := .block [.constant 11 0, bins, before, after]

/-- No choice, sign change, or call occurs in the edge contribution. -/
theorem edgeContrib_deterministic : edgeContrib.deterministic = true := rfl

/-- All registers outside the two outputs and three scratch words are preserved. -/
theorem edgeContrib_keeps (k : Reg) (h : k.val < 9 ∨ 13 < k.val) :
    edgeContrib.keeps k = true := by
  have ne (d : Reg) (lo : 9 ≤ d.val) (hi : d.val ≤ 13) : k ≠ d := by
    rintro rfl
    omega
  simp [edgeContrib, Code.block, bins, before, after, Code.keeps, ne 9 (by decide) (by decide),
    ne 10 (by decide) (by decide), ne 11 (by decide) (by decide), ne 12 (by decide) (by decide),
    ne 13 (by decide) (by decide)]

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}

private theorem bins_run (s : Bank w) :
    ∃ t, Runs pub macros bins s m (List.replicate 3 (tick w)) t m ∧
      t 12 = (if s 5 = s 11 then s 3 else s 4) ∧
      t 13 = (if s 5 = s 11 then s 4 else s 3) ∧
      ∀ k, k ≠ 12 → k ≠ 13 → t k = s k := by
  have branch (i j : Reg) (hj : j ≠ 12) :
      ∃ t, Runs pub macros (.seq (.copy 12 i) (.copy 13 j)) s m [tick w, tick w] t m ∧
        t 12 = s i ∧ t 13 = s j ∧ ∀ k, k ≠ 12 → k ≠ 13 → t k = s k := by
    let s' := Function.update s 12 (s i)
    have a : Runs pub macros (.copy 12 i) s m [tick w] s' m := Runs.localStep m rfl rfl
    have b : Runs pub macros (.copy 13 j) s' m [tick w] (Function.update s' 13 (s' j)) m :=
      Runs.localStep m rfl rfl
    exact ⟨_, a.seq b, by simp (config := {decide := true}) [s'], by simp [s',hj],
      fun k h₁ h₂ => by simp [s',h₁,h₂]⟩
  by_cases h : s 5 = s 11
  · obtain ⟨t,run,h₁,h₂,rest⟩ := branch 3 4 (by decide)
    exact ⟨t, Runs.ifEq (by simpa [h] using run), by simpa [h] using h₁,
      by simpa [h] using h₂, rest⟩
  · obtain ⟨t,run,h₁,h₂,rest⟩ := branch 4 3 (by decide)
    exact ⟨t, Runs.ifEq (by simpa [h] using run), by simpa [h] using h₁,
      by simpa [h] using h₂, rest⟩

private theorem before_run (s : Bank w) :
    let b := if s 6 < s 1 then (if s 7 = s 13 then s 8 * s 0 else s 11) else s 8
    Runs pub macros before s m (List.replicate 3 (tick w)) (Function.update s 9 b) m := by
  dsimp only
  apply Runs.ifLt
  by_cases h : s 6 < s 1
  · simp only [h, ite_true]
    apply Runs.ifEq
    by_cases he : s 7 = s 13 <;> simp only [he, ite_true, ite_false] <;> exact Runs.localStep m rfl rfl
  · simp only [h, ite_false]
    have a : Runs pub macros (.copy 9 8) s m [tick w] (Function.update s 9 (s 8)) m :=
      Runs.localStep m rfl rfl
    have b : Runs pub macros .nop _ m [tick w] (Function.update s 9 (s 8)) m :=
      Runs.localStep m rfl rfl
    exact a.seq b

private theorem after_run (s : Bank w) :
    let b := if s 2 = s 12 then s 9 * s 0 else s 11
    Runs pub macros after s m (List.replicate 2 (tick w)) (Function.update s 10 b) m := by
  dsimp only
  apply Runs.ifEq
  by_cases h : s 2 = s 12 <;> simp only [h, ite_true, ite_false] <;> exact Runs.localStep m rfl rfl

/-- Execute the oriented edge calculation on actual words. The scale bound ensures
that both multiplications agree with natural arithmetic. Every path takes nine
ordinary plus ticks and leaves shared memory untouched. -/
theorem edgeContrib_run (s : Bank w) (hz : 0 < (s 0).val)
    (fit : (s 8).val * (s 0).val^2 < 2^w) :
    let own := if (s 5).val = 0 then (s 3).val else (s 4).val
    let other := if (s 5).val = 0 then (s 4).val else (s 3).val
    let b := edgeBefore (s 0).val (s 1).val (s 6).val (s 7).val other (s 8).val
    ∃ t, Runs pub macros edgeContrib s m (List.replicate 9 (tick w)) t m ∧
      (t 9).val = b ∧ (t 10).val = edgeAfter (s 0).val (s 2).val own b ∧
      ∀ k : Reg, k.val < 9 ∨ 13 < k.val → t k = s k := by
  let s₀ := Function.update s 11 (0 : Word w)
  have r₀ : Runs pub macros (.constant 11 0) s m [tick w] s₀ m := Runs.localStep m rfl rfl
  obtain ⟨s₁,r₁,h₁₂,h₁₃,hrest⟩ := bins_run (pub := pub) (macros := macros) (m := m) s₀
  let b := if s₁ 6 < s₁ 1 then (if s₁ 7 = s₁ 13 then s₁ 8 * s₁ 0 else s₁ 11) else s₁ 8
  let s₂ := Function.update s₁ 9 b
  let a := if s₂ 2 = s₂ 12 then s₂ 9 * s₂ 0 else s₂ 11
  let s₃ := Function.update s₂ 10 a
  have run : Runs pub macros edgeContrib s m (List.replicate 9 (tick w)) s₃ m :=
    r₀.seq (r₁.seq ((before_run s₁).seq (after_run s₂)))
  have hr (k : Reg) (hk : k.val < 11) : s₁ k = s k := by
    have h₁ : k ≠ 11 := by rintro rfl; norm_num at hk
    have h₂ : k ≠ 12 := by rintro rfl; norm_num at hk
    have h₃ : k ≠ 13 := by rintro rfl; norm_num at hk
    simpa [s₀, h₁] using hrest k h₂ h₃
  have hzero : s₁ 11 = 0 := by simpa [s₀] using hrest 11 (by decide) (by decide)
  simp (config := {decide := true}) [s₀] at h₁₂ h₁₃
  have hmul : (s 8).val * (s 0).val < 2^w := by
    rw [pow_two, ← Nat.mul_assoc] at fit
    exact (Nat.le_mul_of_pos_right _ hz).trans_lt fit
  let own := if (s 5).val = 0 then (s 3).val else (s 4).val
  let other := if (s 5).val = 0 then (s 4).val else (s 3).val
  have orient : s 5 = 0 ↔ (s 5).val = 0 := Fin.ext_iff
  have hown : (s₁ 12).val = own := by simp only [h₁₂,apply_ite Fin.val, orient,own]
  have hother : (s₁ 13).val = other := by simp only [h₁₃,apply_ite Fin.val, orient,other]
  have hb : b.val = edgeBefore (s 0).val (s 1).val (s 6).val (s 7).val other (s 8).val := by
    simp only [b,hr 6 (by decide),hr 1 (by decide),hr 7 (by decide),hr 8 (by decide),
      hr 0 (by decide),hzero,apply_ite Fin.val,Fin.lt_def,Fin.ext_iff,Fin.val_mul,
      Nat.mod_eq_of_lt hmul,hother,edgeBefore,Fin.val_zero]
  have hb_le : b.val ≤ (s 8).val * (s 0).val := by
    rw [hb,edgeBefore]; split
    · split <;> omega
    · exact Nat.le_mul_of_pos_right _ hz
  have ha_fit : b.val * (s 0).val < 2^w := by
    rw [pow_two, ← Nat.mul_assoc] at fit
    exact (Nat.mul_le_mul_right _ hb_le).trans_lt fit
  rw [hb] at ha_fit
  refine ⟨s₃,run,?_,?_,fun k hk => run.keepsReg (edgeContrib_keeps k hk)⟩
  · change (s₃ 9).val = edgeBefore _ _ _ _ other _
    simpa (config := {decide := true}) [s₃,s₂] using hb
  · change (s₃ 10).val = edgeAfter _ _ own (edgeBefore _ _ _ _ other _)
    simp (disch := decide) only [s₃,s₂,a,Function.update_self,Function.update_of_ne,
      hr 2 (by decide),hr 0 (by decide),hzero,apply_ite Fin.val,Fin.ext_iff,Fin.val_mul,
      hown,Nat.mod_eq_of_lt ha_fit,hb,edgeAfter,Fin.val_zero]
end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISAEdgeRows
section
/-! # Identifying native cable contributions with the public mean numerators -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube.MeanChoice

/-- The width descriptor viewed from its source (direction zero) or its destination. -/
def orientedCable {C : Type*} (dir : ℕ) (c other : C) (width : ℕ) : Traffic C :=
  if dir = 0 then .cable c other width else .cable other c width

/-- The two integers computed by the native edge fragment are the scaled
conditional bin means before and after the trial. The old prefix fixes the
opposite endpoint exactly when its ordinal precedes the current cell. -/
theorem edgeContrib_rows {n z : ℕ} (s : Finset (Fin n)) (x : Fin n → Fin (z+1))
    (c other : Fin n) (v u j : Fin (z+1)) (dir width : ℕ) (hc : c ∉ s)
    (hne : other ≠ c) (hprefix : other ∈ s ↔ other < c) :
    let own := if dir = 0 then u.val else j.val
    let opp := if dir = 0 then j.val else u.val
    let b := edgeBefore (z+1) c.val other.val (x other).val opp width
    let row := orientedCable dir c other width
    b = rowNat s x (.inl (u,j)) row ∧
      edgeAfter (z+1) v.val own b =
        rowNat (insert c s) (Function.update x c v) (.inl (u,j)) row := by
  dsimp only
  by_cases hd : dir = 0 <;> by_cases ho : other < c
  all_goals
    have hm : other ∈ s ↔ other.val < c.val := hprefix
    simp only [hd,ite_true,ite_false,orientedCable,rowNat,edgeBefore,edgeAfter,factor,
      hc,Finset.mem_insert,Function.update_self,Function.update_of_ne hne,hne,
      hm,Fin.ext_iff,← Fin.lt_def,ho,false_or,or_false]
  all_goals split_ifs <;> simp_all

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISASelect
section
/-! # Native least-minimizer scan of the label trials

The first candidate initializes the incumbent. Subsequent candidates replace it
only on strict score improvement, so ties are resolved by the public label order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private def saveBest : Code := .seq (.copy 17 2) (.copy 18 16)

private def compareBest : Code := .ifLt 16 18 saveBest .nop

private def selectBody (candidate : Code) : Code :=
  .seq candidate (.seq compareBest (.binary .add 2 2 20))

/-- Fixed label scan. Register 0 holds the positive alphabet size, 20 holds one,
and 23 holds zero. A candidate fragment receives its label in 2 and returns its
score in 16. The final least minimizing label and score are left in 17 and 18. -/
def select (candidate : Code) : Code :=
  .block [.copy 2 23, candidate, saveBest, .copy 2 20, .whileLt 2 0 (selectBody candidate)]

/-- The selection instructions introduce writes only to the label cursor and
the two incumbent registers. -/
theorem select_keeps {candidate : Code} {r : Reg} (h : candidate.keeps r = true)
    (h₂ : r ≠ 2) (h₁₇ : r ≠ 17) (h₁₈ : r ≠ 18) : (select candidate).keeps r = true := by
  simp [select,Code.block,selectBody,compareBest,saveBest,Code.keeps,h,h₂,h₁₇,h₁₈]

/-- Selection introduces no nondeterminism. -/
theorem select_deterministic {candidate : Code} (h : candidate.deterministic = true) :
    (select candidate).deterministic = true := by
  simp [select,Code.block,selectBody,compareBest,saveBest,Code.deterministic,h]

variable {w z : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}
  {candidate : Code} {cost : ℕ} {f : Fin (z+1) → ℕ} {Ready : Bank w → Prop}

/-- The candidate fragment's required register and cost interface. Persistent
input registers, the label cursor, and the two incumbents survive each trial. -/
structure SelectionTrial (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (candidate : Code) (cost : ℕ) (f : Fin (z+1) → ℕ)
    (Ready : Bank w → Prop) : Prop where
  /-- The alphabet size and the constants used by the scan are present. -/
  values : ∀ s, Ready s → (s 0).val = z+1 ∧ (s 20).val = 1 ∧ (s 23).val = 0
  /-- Cursor and incumbent assignments preserve the candidate input invariant. -/
  write : ∀ s, Ready s → ∀ r : Reg, r = 2 ∨ r = 17 ∨ r = 18 →
    ∀ v, Ready (Function.update s r v)
  /-- Candidate evaluation preserves the registers owned by the minimizer. -/
  keeps : ∀ r : Reg, r = 2 ∨ r = 17 ∨ r = 18 → candidate.keeps r = true
  /-- A fitted trial returns the actual natural score in register 16. -/
  run : ∀ (i : Fin (z+1)) s, Ready s → (s 2).val = i.val →
    ∃ es t, Runs pub macros candidate s m es t m ∧ traceCost es ≤ cost ∧ Ready t ∧ (t 16).val = f i

private def Best (f : Fin (z+1) → ℕ) (k : ℕ) (b : Fin (z+1)) : Prop :=
  b.val < k ∧ ∀ j : Fin (z+1), j.val < k → f b ≤ f j ∧ (f j ≤ f b → b ≤ j)

private theorem best_next {i b : Fin (z+1)} (h : Best f i.val b) :
    Best f (i.val+1) (if f i < f b then i else b) := by
  obtain ⟨hb,hmin⟩ := h
  by_cases hlt : f i < f b
  · simp only [hlt,ite_true,Best]
    refine ⟨by omega,fun j hj => ?_⟩
    by_cases he : j = i
    · subst j; exact ⟨le_rfl,fun _ => le_rfl⟩
    · have hne : j.val ≠ i.val := fun e => he (Fin.ext e)
      have h' := (hmin j (by omega)).1
      exact ⟨by omega,fun hj' => by omega⟩
  · simp only [hlt,ite_false,Best]
    refine ⟨by omega,fun j hj => ?_⟩
    by_cases he : j = i
    · subst j; exact ⟨by omega,fun _ => Fin.le_def.mpr (by omega)⟩
    · have hne : j.val ≠ i.val := fun e => he (Fin.ext e)
      exact hmin j (by omega)

private def saved (s : Bank w) : Bank w :=
  Function.update (Function.update s 17 (s 2)) 18 (s 16)

private theorem save_run (s : Bank w) :
    Runs pub macros saveBest s m [tick w,tick w] (saved s) m := by
  let u := Function.update s 17 (s 2)
  have a : Runs pub macros (.copy 17 2) s m [tick w] u m := Runs.localStep m rfl rfl
  have b : Runs pub macros (.copy 18 16) u m [tick w] (Function.update u 18 (u 16)) m :=
    Runs.localStep m rfl rfl
  simpa (config := {decide := true}) [u,saved,saveBest] using a.seq b

private theorem saved_ready (ctx : SelectionTrial pub macros m candidate cost f Ready)
    {s : Bank w} (hr : Ready s) : Ready (saved s) :=
  ctx.write _ (ctx.write _ hr 17 (by simp) _) 18 (by simp) _

private theorem compare_run (ctx : SelectionTrial pub macros m candidate cost f Ready)
    (s : Bank w) (hr : Ready s) {b i : Fin (z+1)}
    (hb : (s 17).val = b.val) (hs : (s 18).val = f b)
    (hi : (s 2).val = i.val) (hf : (s 16).val = f i) :
    let b' := if f i < f b then i else b
    ∃ es t, Runs pub macros compareBest s m es t m ∧ traceCost es ≤ 3 ∧ Ready t ∧
      (t 17).val = b'.val ∧ (t 18).val = f b' ∧ t 2 = s 2 := by
  dsimp only
  by_cases h : f i < f b
  · have guard : s 16 < s 18 := Fin.lt_def.mpr (by simpa [hf,hs] using h)
    simp only [h,ite_true]
    refine ⟨_,saved s,Runs.ifLt (by simpa [guard] using save_run s),by rfl, saved_ready ctx hr,?_,?_,?_⟩
    all_goals simp (config := {decide := true}) [saved,hi,hf]
  · have guard : ¬ s 16 < s 18 := fun he => h (by simpa [hf,hs] using Fin.lt_def.mp he)
    have no : Runs pub macros .nop s m [tick w] s m := Runs.localStep m rfl rfl
    simp only [h,ite_false]
    exact ⟨_,s,Runs.ifLt (by simpa [guard] using no), by change 2 ≤ 3; decide, hr,hb,hs,rfl⟩

private theorem select_loop (ctx : SelectionTrial pub macros m candidate cost f Ready)
    (s : Bank w) (hr : Ready s) (hle : (s 2).val ≤ z+1) (b : Fin (z+1))
    (hb : (s 17).val = b.val) (hs : (s 18).val = f b) (best : Best f (s 2).val b) :
    ∃ es t, Runs pub macros (.whileLt 2 0 (selectBody candidate)) s m es t m ∧
      traceCost es ≤ (z+1-(s 2).val)*(cost+5)+1 ∧ Ready t ∧
      (t 17).val = (Cube.firstMinimum f).val ∧ (t 18).val = f (Cube.firstMinimum f) := by
  by_cases hlt : (s 2).val < z+1
  · let i : Fin (z+1) := ⟨_,hlt⟩
    have guard : s 2 < s 0 := Fin.lt_def.mpr ((ctx.values s hr).1.symm ▸ hlt)
    obtain ⟨es,u,ru,eu,hu,fu⟩ := ctx.run i s hr rfl
    have keep (r : Reg) (h : r = 2 ∨ r = 17 ∨ r = 18) : u r = s r :=
      ru.keepsReg (ctx.keeps r h)
    have hu₂ : (u 2).val = i.val := congrArg Fin.val (keep 2 (by simp))
    obtain ⟨fs,v,rv,ev,hv,bv,sv,hv₂⟩ := compare_run ctx u hu
      ((congrArg Fin.val (keep 17 (by simp))).trans hb)
      ((congrArg Fin.val (keep 18 (by simp))).trans hs) hu₂ fu
    let t := Function.update v 2 (v 2 + v 20)
    have rt : Runs pub macros (.binary .add 2 2 20) v m [tick w] t m := Runs.localStep m rfl rfl
    have ht : Ready t := ctx.write _ hv 2 (by simp) _
    have hfit : z+1 < 2^w := (ctx.values v hv).1 ▸ (v 0).isLt
    have hvval := (congrArg Fin.val hv₂).trans hu₂
    have ht₂ : (t 2).val = i.val+1 := by
      simp only [t,Function.update_self,Fin.val_add,(ctx.values v hv).2.1,hvval]
      exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
    let b' := if f i < f b then i else b
    have ht₁₇ : (t 17).val = b'.val := by simpa (config := {decide := true}) [t,b'] using bv
    have ht₁₈ : (t 18).val = f b' := by simpa (config := {decide := true}) [t,b'] using sv
    obtain ⟨rest,out,rr,er,ho,bo,so⟩ := select_loop ctx t ht (by rw [ht₂]; exact i.isLt) b'
      ht₁₇ ht₁₈ (ht₂.symm ▸ best_next (i := i) best)
    refine ⟨_,out,Runs.whileStep guard (ru.seq (rv.seq rt)) rr,?_,ho,bo,so⟩
    change 1 + traceCost ((es ++ (fs ++ [tick w])) ++ rest) ≤ _
    simp only [traceCost,VPVNP.RAMBuckets.cost_append]
    have hdec : z+1-(s 2).val = (z+1-(t 2).val)+1 := by dsimp [i] at ht₂; omega
    rw [hdec,Nat.add_mul,one_mul]
    change 1+(traceCost es + (traceCost fs + 1) + traceCost rest) ≤ _
    omega
  · have he : (s 2).val = z+1 := by omega
    have guard : ¬ s 2 < s 0 := fun h => hlt ((ctx.values s hr).1 ▸ Fin.lt_def.mp h)
    have hfirst : Cube.firstMinimum f = b := (Cube.firstMinimum_eq_iff f b).mpr
      ⟨fun j => (best.2 j (he.symm ▸ j.isLt)).1,fun j => (best.2 j (he.symm ▸ j.isLt)).2⟩
    exact ⟨_,s,Runs.whileDone guard,by change 1 ≤ _; omega, hr,hfirst.symm ▸ hb,hfirst.symm ▸ hs⟩
termination_by z+1-(s 2).val
decreasing_by
  change z+1-(t 2).val < z+1-(s 2).val
  dsimp only [i] at ht₂
  rw [ht₂]
  omega

/-- A genuine native traversal of all candidates returns the mathematical least
minimizer, using one call to the scoring fragment per label. -/
theorem select_run (ctx : SelectionTrial pub macros m candidate cost f Ready)
    (s : Bank w) (hr : Ready s) :
    ∃ es t, Runs pub macros (select candidate) s m es t m ∧
      traceCost es ≤ (z+1)*(cost+5)+4 ∧ Ready t ∧
      (t 17).val = (Cube.firstMinimum f).val ∧ (t 18).val = f (Cube.firstMinimum f) := by
  let u := Function.update s 2 (s 23)
  have ru : Runs pub macros (.copy 2 23) s m [tick w] u m := Runs.localStep m rfl rfl
  have hu := ctx.write s hr 2 (by simp) (s 23)
  have hu₂ : (u 2).val = (0 : Fin (z+1)).val := by simpa [u] using (ctx.values s hr).2.2
  obtain ⟨es,v,rv,ev,hv,hf⟩ := ctx.run 0 u hu hu₂
  have hv₂ : (v 2).val = (0 : Fin (z+1)).val := (congrArg Fin.val (rv.keepsReg (ctx.keeps 2 (by simp)))).trans hu₂
  let a := saved v
  have ra := save_run (pub := pub) (macros := macros) (m := m) v
  have ha : Ready a := saved_ready ctx hv
  let t := Function.update a 2 (a 20)
  have rt : Runs pub macros (.copy 2 20) a m [tick w] t m := Runs.localStep m rfl rfl
  have ht : Ready t := ctx.write a ha 2 (by simp) _
  have ht₂ : (t 2).val = 1 := by simpa [t] using (ctx.values a ha).2.1
  have best : Best f (t 2).val 0 := by
    rw [ht₂]
    refine ⟨by simp,fun j hj => ?_⟩
    have hj₀ : j = 0 := Fin.ext (by simpa using (show j.val = 0 by omega))
    subst j
    exact ⟨le_rfl,fun _ => le_rfl⟩
  obtain ⟨rest,out,ro,er,ho,bo,so⟩ := select_loop ctx t ht (by omega) 0
    (by simpa (config := {decide := true}) [t,a,saved] using hv₂)
    (by simpa (config := {decide := true}) [t,a,saved] using hf) best
  refine ⟨_,out,ru.seq (rv.seq (ra.seq (rt.seq ro))),?_,ho,bo,so⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append]
  change 1 + (traceCost es + (2 + (1 + traceCost rest))) ≤ _
  rw [ht₂, Nat.add_sub_cancel] at er
  rw [Nat.add_mul,one_mul]
  omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISAProgram
section
/-! # Traversal and memory readback of the native cube-label program

Each cell first scans every label. It commits the winning trial's bin numerators,
stores the winning word at the cell's own address, and advances its ordinal.
Per-cell costs are summed over the remaining public ordinals, allowing the work
to depend on the individual incidence-list lengths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private def storeLabel : Code := .block [
  .binary .add 22 21 1, .store 22 17, .binary .add 1 1 20]

/-- Select the first minimum, commit its bin cache, and write the label to memory. -/
def step (candidate commit : Code) : Code :=
  .block [select candidate,.copy 2 17,commit,storeLabel]

/-- Iterate from the current cell ordinal in register 1 to the exclusive bound in 19. -/
def assign (candidate commit : Code) : Code := .whileLt 1 19 (step candidate commit)

/-- The surrounding cell traversal adds writes to the cell counter, address
scratch, cursor, and incumbents of the label selector. -/
theorem assign_keeps {a b : Code} {r : Reg} (ha : a.keeps r = true) (hb : b.keeps r = true)
    (h₁ : r ≠ 1) (h₂ : r ≠ 2) (h₁₇ : r ≠ 17) (h₁₈ : r ≠ 18) (h₂₂ : r ≠ 22) :
    (assign a b).keeps r = true := by
  simp [assign,step,storeLabel,Code.block,Code.keeps,select_keeps ha h₂ h₁₇ h₁₈,hb,h₁,h₂,h₂₂]

/-- Deterministic trial and commit code give a deterministic cell traversal. -/
theorem assign_deterministic {a b : Code} (ha : a.deterministic = true)
    (hb : b.deterministic = true) : (assign a b).deterministic = true := by
  simp [assign,step,storeLabel,Code.block,Code.deterministic,select_deterministic ha,hb]

variable {w z cells base : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
  {a b : Code} {trialCost commitCost : ℕ → ℕ} {f : ℕ → Fin (z+1) → ℕ}
  {Ready : Bank w → Prop} {Image Committed : ℕ → Memory w → Prop}

/-- Interface between the cell loop and the fitted scoring and cache fragments.
The two memory images describe the state before a cell and immediately after
committing its cache. Writing its selected label links the latter to the next cell. -/
structure AssignmentPass (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (a b : Code) (cells base : ℕ) (trialCost commitCost : ℕ → ℕ) (f : ℕ → Fin (z+1) → ℕ)
    (Ready : Bank w → Prop) (Image Committed : ℕ → Memory w → Prop) : Prop where
  /-- Fixed bound, unit increment and base address of the label array. -/
  values : ∀ s, Ready s → (s 19).val = cells ∧ (s 20).val = 1 ∧ (s 21).val = base
  /-- Scratch assignments of the outer loop preserve the static parameters. -/
  write : ∀ s, Ready s → ∀ r : Reg, r = 1 ∨ r = 2 ∨ r = 22 → ∀ v, Ready (Function.update s r v)
  /-- Each label store fits in the word-addressed array. -/
  room : ∀ c < cells, base+c < 2^w
  /-- Every trial at the current physical cache computes the corresponding score. -/
  trial : ∀ c < cells, ∀ m, Image c m →
    SelectionTrial pub macros m a (trialCost c) (f c) (fun s => Ready s ∧ (s 1).val = c)
  /-- The bin commit leaves the current ordinal and winning label in place. -/
  keeps : b.keeps 1 = true ∧ b.keeps 17 = true
  /-- Committing the winner updates the cache and preserves already assigned label words. -/
  commit : ∀ c < cells, ∀ s m, Ready s → (s 1).val = c → Image c m →
    (s 2).val = (Cube.firstMinimum (f c)).val →
    ∃ es t mt, Runs pub macros b s m es t mt ∧ traceCost es ≤ commitCost c ∧
      Ready t ∧ Committed c mt ∧ ∀ j < c, mt (base+j) = m (base+j)
  /-- The single label store produces the next mathematical prefix and cache image. -/
  advance : ∀ c < cells, ∀ m, Committed c m → ∀ v : Word w, v.val = (Cube.firstMinimum (f c)).val →
    Image (c+1) (Function.update m (base+c) v)

/-- Prefix of the public labels already realized at their true word addresses. -/
def Prefix (base : ℕ) (f : ℕ → Fin (z+1) → ℕ) (c : ℕ) (m : Memory w) : Prop :=
  ∀ j < c, (m (base+j)).val = (Cube.firstMinimum (f j)).val

private theorem append_prefix {m m' : Memory w} {c : ℕ} (h : Prefix base f c m)
    (old : ∀ j < c, m' (base+j) = m (base+j)) {v : Word w}
    (hv : v.val = (Cube.firstMinimum (f c)).val) :
    Prefix base f (c+1) (Function.update m' (base+c) v) := by
  intro j hj
  by_cases he : j = c
  · simpa [he] using hv
  · have hl : j < c := by omega
    rw [Function.update_of_ne (show base+j ≠ base+c by omega),old j hl]
    exact h j hl

private theorem store_run (ctx : AssignmentPass pub macros a b cells base trialCost commitCost f Ready Image Committed)
    {c : ℕ} (hc : c < cells) (s : Bank w) (m : Memory w) (hr : Ready s)
    (h₁ : (s 1).val = c) :
    ∃ es t, Runs pub macros storeLabel s m es t (Function.update m (base+c) (s 17)) ∧
      traceCost es = 3 ∧ Ready t ∧ (t 1).val = c+1 := by
  let addr := s 21 + s 1
  let u := Function.update s 22 addr
  have rv : Runs pub macros (.binary .add 22 21 1) s m [tick w] u m := Runs.localStep m rfl rfl
  have hu : Ready u := ctx.write _ hr 22 (by simp) _
  have huaddr : (u 22).val = base+c := by
    simp only [u,Function.update_self,addr,Fin.val_add,(ctx.values s hr).2.2,h₁,
      Nat.mod_eq_of_lt (ctx.room c hc)]
  have huword : u 17 = s 17 := Function.update_of_ne (by decide) ..
  have sw := Runs.store pub macros 22 17 u m
  rw [huaddr,huword] at sw
  let t := Function.update u 1 (u 1 + u 20)
  let m' := Function.update m (base+c) (s 17)
  have inc : Runs pub macros (.binary .add 1 1 20) u m' [tick w] t m' := Runs.localStep m' rfl rfl
  have hu₁ : (u 1).val = c := by simpa (config := {decide := true}) [u] using h₁
  have fit : cells < 2^w := (ctx.values s hr).1 ▸ (s 19).isLt
  refine ⟨_,t,rv.seq (sw.seq inc),rfl,ctx.write _ hu 1 (by simp) _,?_⟩
  simp only [t,Function.update_self,Fin.val_add,hu₁,(ctx.values u hu).2.1,
    Nat.mod_eq_of_lt (show c+1 < 2^w by omega)]

/-- Tick allowance of one cell, including its loop guard. Only the incidence
costs for the current cell enter this expression. -/
def cellTicks (z : ℕ) (trialCost commitCost : ℕ → ℕ) (c : ℕ) : ℕ :=
  (z+1)*(trialCost c+5)+4 + commitCost c + 5

/-- One cell's native trace establishes the next cache image and the extended
prefix of least-minimum labels. The allowance includes its enclosing loop guard. -/
theorem step_run (ctx : AssignmentPass pub macros a b cells base trialCost commitCost f Ready Image Committed)
    {c : ℕ} (hc : c < cells) (s : Bank w) (m : Memory w) (hr : Ready s)
    (h₁ : (s 1).val = c) (image : Image c m) (pre : Prefix base f c m) :
    ∃ es t mt, Runs pub macros (step a b) s m es t mt ∧
      1+traceCost es ≤ cellTicks z trialCost commitCost c ∧ Ready t ∧
      (t 1).val = c+1 ∧ Image (c+1) mt ∧ Prefix base f (c+1) mt := by
  obtain ⟨es,u,sel,et,⟨hu,hu₁⟩,hwin,_⟩ := select_run (ctx.trial c hc m image) s ⟨hr,h₁⟩
  let v := Function.update u 2 (u 17)
  have copy : Runs pub macros (.copy 2 17) u m [tick w] v m := Runs.localStep m rfl rfl
  have hv := ctx.write u hu 2 (by simp) (u 17)
  have hv₁ : (v 1).val = c := by simpa (config := {decide := true}) [v] using hu₁
  have hv₂ : (v 2).val = (Cube.firstMinimum (f c)).val := by simpa [v] using hwin
  obtain ⟨fs,p,mp,com,ft,hp,im',old⟩ := ctx.commit c hc v m hv hv₁ image hv₂
  have hp₁ := (congrArg Fin.val (com.keepsReg ctx.keeps.1)).trans hv₁
  have hp₁₇ : (p 17).val = (Cube.firstMinimum (f c)).val := by
    rw [com.keepsReg ctx.keeps.2]
    simpa (config := {decide := true}) [v] using hwin
  obtain ⟨gs,t,st,gt,ht,ht₁⟩ := store_run ctx hc p mp hp hp₁
  refine ⟨_,t,_,sel.seq (copy.seq (com.seq st)),?_,ht,ht₁,ctx.advance c hc mp im' _ hp₁₇,
    append_prefix pre old hp₁₇⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append]
  change 1+(traceCost es + (1+(traceCost fs + traceCost gs))) ≤ _
  unfold cellTicks
  omega

/-- The outer program returns after the last cell. Readback at each address is
exactly the first minimizing label for that stage's score, with the final cache
image present in the same memory. Its total work is the sum of the actual
per-cell allowances and the terminating guard. -/
theorem assign_run (ctx : AssignmentPass pub macros a b cells base trialCost commitCost f Ready Image Committed)
    {c : ℕ} (hc : c ≤ cells) (s : Bank w) (m : Memory w) (hr : Ready s)
    (h₁ : (s 1).val = c) (image : Image c m) (pre : Prefix base f c m) :
    ∃ es t mt, Runs pub macros (assign a b) s m es t mt ∧
      traceCost es ≤ (∑ j ∈ Finset.Ico c cells, cellTicks z trialCost commitCost j)+1 ∧
      Ready t ∧ (t 1).val = cells ∧ Image cells mt ∧ Prefix base f cells mt := by
  by_cases live : c < cells
  · have guard : s 1 < s 19 := Fin.lt_def.mpr (by simpa only [h₁,(ctx.values s hr).1] using live)
    obtain ⟨es,u,mu,one,et,hu,hu₁,im',pre'⟩ := step_run ctx live s m hr h₁ image pre
    obtain ⟨fs,t,mt,rest,ft,ht,ht₁,im'',pre''⟩ := assign_run ctx live u mu hu hu₁ im' pre'
    refine ⟨_,t,mt,Runs.whileStep guard one rest,?_,ht,ht₁,im'',pre''⟩
    change 1+traceCost (es++fs) ≤ _
    simp only [traceCost,VPVNP.RAMBuckets.cost_append,Finset.sum_eq_sum_Ico_succ_bot live]
    change 1+(traceCost es + traceCost fs) ≤ _
    change traceCost fs ≤ (∑ j ∈ Finset.Ico (c+1) cells, cellTicks z trialCost commitCost j)+1 at ft
    omega
  · obtain rfl : c = cells := by omega
    have guard : ¬ s 1 < s 19 := by simp only [Fin.lt_def,h₁,(ctx.values s hr).1,lt_self_iff_false,not_false_eq_true]
    exact ⟨_,s,m,Runs.whileDone guard,by simp; rfl,hr,h₁,image,pre⟩
termination_by cells-c

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISATicks
section
/-! # Closed sparse tick count for the public label pass

All terms involving the number of cable descriptors add over the incidence
lists. The remaining terms are charged once per cell or once for setup.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Finset

/-- Allowance for scoring one candidate on the cache and its incident lists. -/
def scoreTicks (Z degree : ℕ) := (Z^2+Z)*(24*degree+18)+3

/-- Allowance for committing the least minimizing candidate on the same bins. -/
def commitTicks (Z degree : ℕ) := (Z^2+Z)*(24*degree+18)+2

/-- The fitted scoring and commit allowances in one complete iteration, including
its loop guard. The dependence on the number of incident descriptors is linear. -/
theorem cellTicks_exact (z c : ℕ) (degree : ℕ → ℕ) :
    cellTicks z (fun i => scoreTicks (z+1) (degree i)) (fun i => commitTicks (z+1) (degree i)) c =
      let Z := z+1
      let G := Z^2+Z
      24*(Z+1)*G*degree c + (18*(Z+1)*G+8*Z+11) := by
  dsimp [cellTicks,scoreTicks,commitTicks]
  ring

/-- Complete allowance for the setup, ordinal loop, and terminating guard. -/
def assignmentTicks (setupSlots z cells : ℕ) (degree : ℕ → ℕ) : ℕ :=
  setupSlots + ((∑ c ∈ Ico 0 cells,
    cellTicks z (fun i => scoreTicks (z+1) (degree i)) (fun i => commitTicks (z+1) (degree i)) c)+1)

/-- The loop's allowance is an explicit affine function of the number of cells
and the total number of incidences, with no maximal-degree replacement. -/
theorem assignmentTicks_exact (setupSlots z cells : ℕ) (degree : ℕ → ℕ) :
    assignmentTicks setupSlots z cells degree =
      let Z := z+1
      let G := Z^2+Z
      setupSlots+1 + 24*(Z+1)*G*(∑ c ∈ range cells, degree c) +
        (18*(Z+1)*G+8*Z+11)*cells := by
  simp only [assignmentTicks,cellTicks_exact,Nat.Ico_zero_eq_range,sum_add_distrib,
    ← mul_sum, sum_const,card_range,smul_eq_mul]
  ring

private theorem coefficients (Z : ℕ) :
    24*(Z+1)*(Z^2+Z) ≤ 200*(Z+1)^3 ∧ 18*(Z+1)*(Z^2+Z)+8*Z+11 ≤ 200*(Z+1)^3 := by
  constructor <;> nlinarith only [Nat.zero_le (Z^3), Nat.zero_le (Z^2), Nat.zero_le Z]

/-- A fixed setup of fewer than 200 slots and the sparse public scan together
fit a cubic alphabet factor times one plus the cell and incidence counts. -/
theorem assignmentTicks_le {setupSlots : ℕ} (hs : setupSlots < 200) (z cells : ℕ) (degree : ℕ → ℕ) :
    assignmentTicks setupSlots z cells degree ≤
      200*(1+cells+(∑ c ∈ range cells, degree c))*((z+1)+1)^3 := by
  rw [assignmentTicks_exact]
  let Z := z+1
  let D := ∑ c ∈ range cells, degree c
  have hz : 1 ≤ (Z+1)^3 := Nat.one_le_pow _ _ (by omega)
  have hsetup : setupSlots+1 ≤ 200*(Z+1)^3 := Nat.le_trans hs (Nat.le_mul_of_pos_right _ hz)
  obtain ⟨hd,hc⟩ := coefficients Z
  calc
    _ ≤ 200*(Z+1)^3 + 200*(Z+1)^3*D + 200*(Z+1)^3*cells :=
      Nat.add_le_add (Nat.add_le_add hsetup (Nat.mul_le_mul_right _ hd)) (Nat.mul_le_mul_right _ hc)
    _ = _ := by dsimp [Z,D]; ring

/-- The same complete program fits the manuscript's previously established
asymptotic clock when all degrees are bounded by the indicated sparse cap. -/
theorem assignmentTicks_le_scanEnvelope {setupSlots : ℕ} (hs : setupSlots < 200) (z cells cap : ℕ)
    (degree : ℕ → ℕ) (bounded : ∀ c < cells, degree c ≤ cap) :
    assignmentTicks setupSlots z cells degree ≤ Cube.MeanChoice.scanEnvelope 200 cells cap (z+1) := by
  have total : (∑ c ∈ range cells, degree c) ≤ cells*cap := by
    calc
      _ ≤ ∑ _c ∈ range cells, cap := sum_le_sum fun c hc => bounded c (mem_range.mp hc)
      _ = _ := by simp
  apply (assignmentTicks_le hs z cells degree).trans
  unfold Cube.MeanChoice.scanEnvelope
  have rows : 1+cells+(∑ c ∈ range cells, degree c) ≤ (cells+1)*(cap+1) := by
    rw [Nat.add_mul,Nat.mul_add,one_mul]
    omega
  calc
    _ ≤ 200*((cells+1)*(cap+1))*((z+1)+1)^6 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ rows) (Nat.pow_le_pow_right (by omega) (by decide))
    _ = _ := by ring

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalPaddingPublic
section
/-! # Public label selection for a packed network

The rational balancing scan runs on the actual oriented crossing edges and
incoming data descriptors. Its numeric labels are decoded into base-`d`
coordinates. The two bounds of Lemma 8.2 then hold for these product labels,
so the rounded block capacity embeds every actual crossing bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Finset

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)
variable {A : Type*} [Fintype A] (recv : A → Cell) (dataWidth : A → ℕ)

/-- Volume, incidence, and variance bounds on the live crossing and incoming
bits. The bound `M` is on bit incidence at a cell, while the algorithm itself
operates on cable and data descriptors. -/
structure PackedLabelBudget (W : ℝ) (M Z : ℕ) : Prop where
  /-- Total live crossing width is at most twice the volume budget. -/
  cableVolume : (Fintype.card (LiveBit N cell) : ℝ) ≤ 2*W
  /-- Total incoming bit volume is at most the volume budget. -/
  dataVolume : (Fintype.card (Balancing.Bits dataWidth) : ℝ) ≤ W
  /-- Live bits incident at either end of a given cell. -/
  cableIncidence : ∀ c : Cell, (univ.filter (fun b : LiveBit N cell =>
    c ∈ ({crossSrc N cell b.1, crossDst N cell b.1} : Finset Cell))).card ≤ M
  /-- Incoming bits delivered to a given cell. -/
  dataIncidence : ∀ c : Cell, (univ.filter (fun b : Balancing.Bits dataWidth => c = recv b.1)).card ≤ M
  /-- The sum of variance bounds is within the squared slack in Lemma 8.2. -/
  variance : (Z : ℝ)^2 * (4*W*M) + Z*(W*M) ≤ (W/(Z : ℝ)^2)^2

omit [Fintype Cell] in
open Filter in
/-- At the paper's alphabet and cell scales the variance inequality follows
uniformly from the volume lower bound and incidence cap. The threshold is
chosen before the packed network, its partition, and its incoming descriptors. -/
theorem eventually_packedLabelBudget {α ξ : ℝ} (hα : 0 < α) (a : ℕ)
    (hgap : 24*α*a + 1/4 < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (W : ℝ) (M : ℕ), (k : ℝ)^(1-ξ)/2 ≤ W → (M : ℝ) ≤ (k : ℝ)^(1/4 : ℝ) →
      ∀ (N : Network D P bits) (cell : N.Site → Cell) (recv : A → Cell) (dataWidth : A → ℕ),
        (Fintype.card (LiveBit N cell) : ℝ) ≤ 2*W → (Fintype.card (Balancing.Bits dataWidth) : ℝ) ≤ W →
        (∀ c : Cell, (univ.filter (fun b : LiveBit N cell =>
          c ∈ ({crossSrc N cell b.1, crossDst N cell b.1} : Finset Cell))).card ≤ M) →
        (∀ c : Cell, (univ.filter (fun b : Balancing.Bits dataWidth => c = recv b.1)).card ≤ M) →
        PackedLabelBudget N cell recv dataWidth W M (labelCount α a k) := by
  filter_upwards [eventually_balancing_slack hα a hgap] with k hk
  intro W M hW hM N cell recv dataWidth hvol hdata hc ha
  exact ⟨hvol, hdata, hc, ha, hk W M hW (Nat.cast_nonneg _) hM⟩

/-- Decode a label code into its base-`d` digits. -/
def decodeProduct (n d : ℕ) (hd : 0 < d) : Fin (d^(n+1)-1+1) ≃ Label (n+1) d :=
  (finCongr (by have := pow_pos hd (n+1); omega)).trans finFunctionFinEquiv.symm

variable [DecidableEq A] [DecidableEq N.Edge]

/-- The integer cell codes output by the public rational label scan. -/
def packedCodes (cs : List Cell) (z : ℕ) : Cell → Fin (z+1) :=
  let bins := Balancing.labelBins (z := z) (crossSrc N cell) (crossDst N cell) recv
    (crossWidth N cell) dataWidth
  Balancing.publicLabels bins (fun j => Balancing.index (bins j)) cs ∅ (fun _ => 0)
    (Balancing.initialMoments bins ∅ (fun _ => 0))

/-- The product labels used to allocate packet intervals for this network. -/
def publicPackedLabel (cs : List Cell) (n d : ℕ) (hd : 0 < d) : Cell → Label (n+1) d :=
  decodeProduct n d hd ∘ packedCodes N cell recv dataWidth cs (d^(n+1)-1)

/-- On the real packed network the public product labels simultaneously balance
every ordered cable bin and every incoming data bin. -/
theorem publicPackedLoads (cs : List Cell) (hcs : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d)
    {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    let label := publicPackedLabel N cell recv dataWidth cs n d hd
    (∀ u v, Balancing.load (Balancing.cable (fun b : LiveBit N cell => crossSrc N cell b.1)
      (fun b : LiveBit N cell => crossDst N cell b.1) u v) label ≤ 4*W/(d^(n+1) : ℕ)^2) ∧
    ∀ u, Balancing.load (Balancing.datum (fun b : Balancing.Bits dataWidth => recv b.1) u)
      label ≤ 4*W/(d^(n+1) : ℕ) := by
  let Z := d^(n+1)
  let z := Z-1
  have hZ : 0 < Z := pow_pos hd _
  have hz : z+1 = Z := by dsimp only [z]; omega
  have hzR : (z : ℝ)+1 = Z := by exact_mod_cast hz
  have hnum := h.variance
  change (Z : ℝ)^2 * (4*W*M) + Z*(W*M) ≤ (W/(Z : ℝ)^2)^2 at hnum
  rw [← hzR] at hnum
  obtain ⟨hc,ha⟩ := Balancing.public_labels_balanced (z := z) (crossSrc N cell) (crossDst N cell)
    recv (crossWidth N cell) dataWidth cs hcs W M (fun e => e.property)
    h.cableVolume h.dataVolume h.cableIncidence h.dataIncidence hnum
  rw [hzR] at hc ha
  refine ⟨balanced_decode (decodeProduct n d hd) (crossSrc N cell) (crossDst N cell)
    (crossWidth N cell) (packedCodes N cell recv dataWidth cs z) (fun e => e.property) _ hc, ?_⟩
  intro u
  have hx := ha ((decodeProduct n d hd).symm u)
  simpa only [Balancing.load, Balancing.datum, Balancing.hit, mem_singleton, forall_eq,
    publicPackedLabel, Function.comp_apply, ← Equiv.eq_symm_apply, packedCodes, z, Z] using hx

/-- The actual crossing bits embed into the rounded common block capacity using
the deterministically selected labels. -/
noncomputable def publicPackedEmbedding (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (hcs : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d) {bc : ℕ} (hb : 0 < bc)
    {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    LiveBit N cell ↪ Slot n d (blocksFor W bc (d^(n+1))) bc :=
  balancedPackedEmbedding N cell ord (publicPackedLabel N cell recv dataWidth cs n d hd)
    ((Nat.cast_nonneg _).trans h.dataVolume) hb (pow_pos hd _) (publicPackedLoads N cell recv dataWidth
      cs hcs n d hd h).1

/-- A real crossing bit is placed in the bin of its two public labels, at its
within-edge ordinal after the widths of preceding edges in the same bin. -/
theorem publicPackedEmbedding_address (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (hcs : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d) {bc : ℕ} (hb : 0 < bc)
    {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let label := publicPackedLabel N cell recv dataWidth cs n d hd
    let s := publicPackedEmbedding N cell recv dataWidth ord cs hcs n d hd hb h ⟨e,j⟩
    s.1 = (label (crossSrc N cell e), label (crossDst N cell e)) ∧
      s.2.val = intervalStart (cablePair ord (crossSrc N cell) (crossDst N cell) label)
        (crossWidth N cell ∘ ord.symm) (ord e) + j.val := by
  exact packedSlot_address N cell ord _ _ _ _ e j

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalPublicContraction
section
/-! # Publicly selected layouts and physical path tallies

The layout uses the actual conditional-moment cell-label scan and cable-order
offsets, at the rounded common capacity. A single fixed table is used in every
packet and every profile; the resulting path sum preserves formal parameters.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries MvPolynomial
open scoped Classical

set_option synthInstance.maxSize 768

variable {n d m b h K s D B : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {A : Type} [Fintype A] [DecidableEq A]
variable {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [Fintype Gadget] [Field E]

/-- For a real packed network satisfying Lemma 8.2's numerical hypotheses,
the public wire intervals, cell labels and selected coordinate give the
team-owned path expansion with no free choice of an embedding or a label.
The tag addresses may identify equal table entries, while the counts preserve
every selected position with its prescribed address. -/
theorem public_value_eq_tallied_paths (N : Network D P bits) (cell : N.Site → Cell) [DecidableEq N.Edge]
    (recv : A → Cell) (dataWidth : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (hcs : cs.toFinset = Finset.univ) (hd : 0 < d) (hb : 0 < h*b)
    {W : ℝ} {M : ℕ} (budget : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : TableEntry n b h K s → Gadget) (values : Gadget → E) (valid : ValidTables (values ∘ pos))
    (words : PowerWords Team Param Gadget B N tags) (team : Fin d → Team) :
    let slot := publicPackedEmbedding N cell recv dataWidth ord cs hcs n d hd hb budget
    let label := publicPackedLabel N cell recv dataWidth cs n d hd
    let record := pathTag N cell slot tags x (fun _ => pos)
    let tally := pathTally slot tags x (fun _ => pos) words label team
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ a ∈ Finset.univ.filter (fun a => record a ≠ 0), monomial (tally a).exponents ((tally a).coefficient values) := by
  intro slot label record tally
  exact value_eq_enumerated_tallies slot tags x (fun _ => pos) words label team values (fun _ => valid)
    inferInstance inferInstance

/-- All fields admit fixed physical cube tables at arbitrarily large block
widths, with the actual least-minimizing declaration satisfying (8.1) for
every selector path and every positive product alphabet. -/
theorem exists_physical_tables (E : Type*) [Field E] (n B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ b h K s : ℕ, B ≤ h*b ∧ 0 < h*b ∧ 1 ≤ K ∧
      ∃ table : TableEntry n b h K s → E, ValidTables table ∧
        ∀ d blocks : ℕ, 0 < d → ∀ select : Packet n d blocks → Selector n K h,
          (cutWidth b s select (chosen b s select) : ℝ) +
            ∑ _p : Packet n d blocks,
              (VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
            padded n d blocks (h*b) * (2/Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨b, h, K, s, hB, hb, hK, hid, hbudget⟩ := exists_identity_with_chosen_budget E n B η hη
  obtain ⟨table, htable⟩ := exists_validTables_iff.mpr hid
  exact ⟨b, h, K, s, hB, hb, hK, table, htable, hbudget⟩

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeMeanPacked
section
/-! # Packing the crossing bits with the incident-row label chooser

The algorithm visits every cell once in a prescribed order. Its choices balance the
live cable widths and incoming data simultaneously, and therefore determine an injection
of the live bits into the common packet capacity in Section 8.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Finset

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)
variable {A : Type*} [Fintype A] (recv : A → Cell) (dataWidth : A → ℕ)

/-- Integer labels selected using the two sets of actual bits. -/
noncomputable def meanPackedCodes (cs : List Cell) (z : ℕ) : Cell → Fin (z+1) :=
  MeanChoice.follow (MeanChoice.loads (fun b : LiveBit N cell => crossSrc N cell b.1)
    (fun b : LiveBit N cell => crossDst N cell b.1) (fun b : Balancing.Bits dataWidth => recv b.1))
    cs ∅ (fun _ => 0)

/-- Product labels decoded from the chosen numeric codes. -/
noncomputable def meanPackedLabel (cs : List Cell) (n d : ℕ) (hd : 0 < d) : Cell → Label (n+1) d :=
  decodeProduct n d hd ∘ meanPackedCodes N cell recv dataWidth cs (d^(n+1)-1)

/-- The incident-row chooser satisfies both capacity inequalities on the packed network. -/
theorem meanPackedLoads (cs : List Cell) (nodup : cs.Nodup) (cover : cs.toFinset = univ)
    (n d : ℕ) (hd : 0 < d) {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    let label := meanPackedLabel N cell recv dataWidth cs n d hd
    (∀ u v, Balancing.load (Balancing.cable (fun b : LiveBit N cell => crossSrc N cell b.1)
      (fun b : LiveBit N cell => crossDst N cell b.1) u v) label ≤ 4*W/(d^(n+1) : ℕ)^2) ∧
    ∀ u, Balancing.load (Balancing.datum (fun b : Balancing.Bits dataWidth => recv b.1) u)
      label ≤ 4*W/(d^(n+1) : ℕ) := by
  let Z := d^(n+1)
  let z := Z-1
  have hZ : 0 < Z := pow_pos hd _
  have hz : z+1 = Z := by dsimp only [z]; omega
  have hzR : (z : ℝ)+1 = Z := by exact_mod_cast hz
  have slack := h.variance
  change (Z : ℝ)^2*(4*W*M)+Z*(W*M) ≤ (W/(Z : ℝ)^2)^2 at slack
  rw [← hzR] at slack
  obtain ⟨hc,ha⟩ := MeanChoice.balanced (z := z)
    (fun b : LiveBit N cell => crossSrc N cell b.1) (fun b : LiveBit N cell => crossDst N cell b.1)
    (fun b : Balancing.Bits dataWidth => recv b.1) cs nodup cover W M (fun b => b.1.property)
    h.cableVolume h.dataVolume h.cableIncidence h.dataIncidence slack
  rw [hzR] at hc ha
  refine ⟨balanced_decode (decodeProduct n d hd) (crossSrc N cell) (crossDst N cell)
    (crossWidth N cell) (meanPackedCodes N cell recv dataWidth cs z) (fun e => e.property) _ hc, ?_⟩
  intro u
  have hx := ha ((decodeProduct n d hd).symm u)
  simpa only [Balancing.load, Balancing.datum, Balancing.hit, mem_singleton, forall_eq,
    meanPackedLabel, Function.comp_apply, ← Equiv.eq_symm_apply, meanPackedCodes, z, Z] using hx

/-- The physical crossing-bit embedding obtained by the incident-row chooser. -/
noncomputable def meanPackedEmbedding (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (nodup : cs.Nodup) (cover : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d)
    {bc : ℕ} (hb : 0 < bc) {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    LiveBit N cell ↪ Slot n d (blocksFor W bc (d^(n+1))) bc :=
  balancedPackedEmbedding N cell ord (meanPackedLabel N cell recv dataWidth cs n d hd)
    ((Nat.cast_nonneg _).trans h.dataVolume) hb (pow_pos hd _) (meanPackedLoads N cell recv dataWidth
      cs nodup cover n d hd h).1

/-- Exact bin and offset after labeling. This applies also to an edge whose endpoint labels agree. -/
theorem meanPackedEmbedding_address (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (nodup : cs.Nodup) (cover : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d)
    {bc : ℕ} (hb : 0 < bc) {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let label := meanPackedLabel N cell recv dataWidth cs n d hd
    let s := meanPackedEmbedding N cell recv dataWidth ord cs nodup cover n d hd hb h ⟨e,j⟩
    s.1 = (label (crossSrc N cell e), label (crossDst N cell e)) ∧
      s.2.val = intervalStart (cablePair ord (crossSrc N cell) (crossDst N cell) label)
        (crossWidth N cell ∘ ord.symm) (ord e) + j.val := by
  exact packedSlot_address N cell ord _ _ _ _ e j

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeCommonVolume
section
/-! # One physical packet reservation for every terminal history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Finset Filter TeamScales

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [DecidableEq Cell]
    {A : Type*} [Fintype A] {N : Network D P bits} {cell : N.Site → Cell}
    {recv : A → Cell} {dataWidth : A → ℕ} {M Z : ℕ}

/-- Once the balancing inequality holds at a positive volume, it also holds
at a larger volume. Incidence at each actual cell stays bounded by the same M. -/
theorem PackedLabelBudget.enlarge {W X : ℝ} (budget : PackedLabelBudget N cell recv dataWidth W M Z)
    (positive : 0 < W) (room : W ≤ X) : PackedLabelBudget N cell recv dataWidth X M Z := by
  let t := X/W
  have ht : 1 ≤ t := (one_le_div positive).mpr room
  have nonneg : 0 ≤ t := zero_le_one.trans ht
  have eq : t*W = X := div_mul_cancel₀ X positive.ne'
  refine ⟨budget.cableVolume.trans (by gcongr),budget.dataVolume.trans room,
    budget.cableIncidence,budget.dataIncidence,?_⟩
  calc
    _ = t*((Z:ℝ)^2*(4*W*M) + Z*(W*M)) := by rw [← eq]; ring
    _ ≤ t*(W/(Z:ℝ)^2)^2 := mul_le_mul_of_nonneg_left budget.variance nonneg
    _ ≤ t^2*(W/(Z:ℝ)^2)^2 := mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg nonneg (sub_nonneg.mpr ht)]) (sq_nonneg _)
    _ = _ := by rw [← eq,mul_div_assoc,mul_pow]

/-- A common threshold gives the same reservation to every network and every
history at a fixed processor length. The genuine volume and incidence bounds
can come from a smaller initial budget, including an empty network. -/
theorem eventually_common_label_budget {α ξ : ℝ} (hα : 0 < α) (a : ℕ)
    (gap : 24*α*a + 1/4 < 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R : ℕ), 1 ≤ r → 1 ≤ R →
      let X := (R*exterior ξ r n : ℕ)
      ∀ {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [DecidableEq Cell]
        {A : Type*} [Fintype A] {N : Network D P bits} {cell : N.Site → Cell}
        {recv : A → Cell} {width : A → ℕ} {M : ℕ} {W : ℝ},
        PackedLabelBudget N cell recv width W M (labelCount α a n) →
        W ≤ X → (M:ℝ) ≤ (n:ℝ)^(1/4:ℝ) →
        PackedLabelBudget N cell recv width X M (labelCount α a n) := by
  have pos : 0 < 1-ξ := (by positivity : 0 < 24*α*a+1/4).trans gap
  filter_upwards [eventually_balancing_slack hα a gap,eventually_exterior_volume_lower pos] with n slack volume
  intro r R hr hR X D P bits Cell eqCell A finiteA N cell recv width M W budget small incidence
  have lower : (n:ℝ)^(1-ξ)/2 ≤ X := by simpa only [X,Nat.mul_comm R] using volume r R hr hR
  exact ⟨budget.cableVolume.trans (by gcongr),budget.dataVolume.trans small,budget.cableIncidence,
    budget.dataIncidence,slack X M lower (Nat.cast_nonneg _) incidence⟩

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFixedCube
section
/-! # A prime-field cube selected before any possible small border circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Cube Cube.Physical VPVNP MvPolynomial

/-- The one fixed cube used in every length of the stretch argument. Its table
positions, packet widths, selection cost and budget for every product alphabet
are all chosen over the original prime field. -/
structure FixedCube (K : Type*) [Field K] where
  /-- Logarithm of the fixed cube dimension. -/
  power : ℕ
  /-- Predecessor of the cube dimension, used to index its antipodal pairs. -/
  pred : ℕ
  dimension : pred+1 = 2^power
  /-- Selector fraction allowed in the physical cut budget. -/
  tolerance : ℝ
  positive : 0 < tolerance
  scale : 100*(2*((2 : ℝ)^power)^(-1/2 : ℝ)+tolerance) < 1/10^6
  /-- Number of target bits per wire in one copy. -/
  b : ℕ
  /-- Number of selected profiles per block. -/
  h : ℕ
  /-- Multiplicity of the ordinary tensor sum. -/
  copies : ℕ
  /-- Width assigned to one selected oriented edge. -/
  width : ℕ
  block_pos : 0 < h*b
  copies_pos : 1 ≤ copies
  /-- Scalar at each local matrix position of the fixed cube. -/
  table : TableEntry pred b h copies width → K
  valid : ValidTables table
  cost : ∀ d blocks : ℕ, 0 < d → ∀ select : Packet pred d blocks → Selector pred copies h,
    (cutWidth b width select (chosen b width select) : ℝ) +
      ∑ _p : Packet pred d blocks, (MotifWidths.selectorBits copies (Fintype.card (Edge (pred+1))) h : ℝ) ≤
      padded pred d blocks (h*b) * (2/Real.sqrt (pred+1) + (pred+1)/d + tolerance)

/-- The cube can be selected at any prescribed minimum width. -/
theorem exists_fixedCube (K : Type*) [Field K] (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b := by
  obtain ⟨power,η,hη,hscale⟩ := TeamScales.exists_cube_dimension
  let pred := 2^power-1
  have hd : pred+1 = 2^power := Nat.sub_add_cancel Nat.one_le_two_pow
  obtain ⟨b,h,copies,width,hmin,hpos,hcopies,table,valid,cost⟩ :=
    exists_physical_tables K pred minimum η hη
  exact ⟨⟨power,pred,hd,η,hη,hscale,b,h,copies,width,hpos,hcopies,table,valid,cost⟩,hmin⟩

/-- Scalar extension to the field containing the fixed shortening preserves the
same tuple of actual cube matrices. -/
theorem FixedCube.extend_valid {K F : Type*} [Field K] [Field F] (cube : FixedCube K) (f : K →+* F) :
    ValidTables (f ∘ cube.table) := by
  apply cube.valid.specialize
  intro z hz
  have h := congrArg f hz
  rw [map_zero] at h
  have hf : f.comp (Int.castRingHom K) = Int.castRingHom F := Subsingleton.elim _ _
  simpa only [map_eval₂Hom, hf, Function.comp_def] using h

/-- In the finite branch field both the fixed shortening and every actual cube
entry have the jointly specialized values, independently of the later layout. -/
theorem FixedCube.chart_valid {K F : Type*} [Field K] [Field F] (cube : FixedCube K) (f : K →+* F)
    {D m q k s : ℕ} {G : Crossing.PaidIdentity F D m}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G (f ∘ cube.table) q k s ord} (chart : AdvisedBranch R) :
    ValidTables (fun i => algebraMap R.E₀ chart.E (R.entry (Sum.inr i))) :=
  chart.cube_tables (cube.extend_valid f)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMSteps
section
/-!
# Executing one row of the residue interpreter

Symbolic execution of straight-line assembly computes the exact register bank,
memory, and chronological probe trace. It uses the native `Runs` relation,
including the identity of a binary guess and the old word observed by a store.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

/-- Result of one straight-line assembly fragment on a specified branch. -/
structure Effect (w : ℕ) where
  /-- Register bank at the next program counter. -/
  bank : Bank w
  /-- Shared memory at the next program counter. -/
  mem : Memory w
  /-- Ordinary and choice instructions in chronological order. -/
  trace : List (TeamRAM.Event w)

/-- Instructions used inside the three finite straight-line fragments. -/
def straight : Code → Bool
  | .constant .. | .copy .. | .load .. | .store .. | .nop => true
  | .binary op .. => !(op == .div || op == .mod)
  | .seq a b | .choose a b => straight a && straight b
  | _ => false

/-- Symbolic native execution of straight-line code, at a specified Boolean
branch. For a compound containing multiple guesses it chooses this bit at
each of them. The interpreter uses this only for fragments with at most one. -/
def effect {w : ℕ} (b : Bool) (s : Bank w) (m : Memory w) : Code → Effect w
  | .nop => ⟨s, m, [tick w]⟩
  | .constant d v => ⟨Function.update s d (Fin.ofNat _ v.val), m, [tick w]⟩
  | .copy d x => ⟨Function.update s d (s x), m, [tick w]⟩
  | .binary op d x y => ⟨Function.update s d (op.eval (s x) (s y)), m, [tick w]⟩
  | .load d a => ⟨Function.update s d (m (s a).val), m,
    [⟨.ordinary (some ((s a).val, none)), [m (s a).val], [], .plus⟩]⟩
  | .store a x => ⟨s, Function.update m (s a).val (s x),
    [⟨.ordinary (some ((s a).val, some (s x))), [m (s a).val], [], .plus⟩]⟩
  | .seq a c =>
    let e := effect b s m a
    let f := effect b e.bank e.mem c
    { f with trace := e.trace ++ f.trace }
  | .choose a c =>
    let e := if b then effect b s m a else effect b s m c
    { e with trace := choiceTick w b :: e.trace }
  | _ => ⟨s,m,[]⟩

/-- Every supported symbolic execution is an execution of the actual
structured ISA, with exactly the same events and final registers. -/
theorem effect_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (b : Bool) (s : Bank w) (m : Memory w) (c : Code) (hc : straight c = true) :
    let e := effect b s m c
    Runs pub macros c s m e.trace e.bank e.mem := by
  induction c generalizing s m with
  | nop | constant | copy => exact Runs.localStep _ rfl rfl
  | binary op d x y =>
    exact Runs.localStep _ rfl (by
      cases op <;> simp [straight] at hc <;> rfl)
  | load d a => exact Runs.load _ _ d a _ _
  | store a x => exact Runs.store _ _ a x _ _
  | seq a c iha ihc =>
    have hh : straight a = true ∧ straight c = true := by simpa [straight] using hc
    exact .seq (iha _ _ hh.1) (ihc _ _ hh.2)
  | choose a c iha ihc =>
    have hh : straight a = true ∧ straight c = true := by simpa [straight] using hc
    cases b with
    | false => exact .choose false (ihc _ _ hh.2)
    | true => exact .choose true (iha _ _ hh.1)
  | _ => contradiction

/-- Correctness of straight-line setup for the residue reader. -/
theorem setup_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let e := effect false s m setup
    Runs pub macros setup s m e.trace e.bank e.mem :=
  effect_runs pub macros false s m setup (by decide)

/-- Correctness of the nondeterministic single-bit store. -/
theorem guessBody_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (b : Bool) (s : Bank w) (m : Memory w) :
    let e := effect b s m guessBody
    Runs pub macros guessBody s m e.trace e.bank e.mem :=
  effect_runs pub macros b s m guessBody (by decide)

/-- Correctness of the two indirect loads, two word operations and gate store. -/
theorem gateBody_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let e := effect false s m gateBody
    Runs pub macros gateBody s m e.trace e.bank e.mem :=
  effect_runs pub macros false s m gateBody (by decide)

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end
