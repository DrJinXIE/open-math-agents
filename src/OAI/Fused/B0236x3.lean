-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0222
import OAI.Fused.B0208
import OAI.Fused.B0221
import Mathlib.Algebra.BigOperators.Intervals
import OAI.Fused.B0028

-- SOURCE OAI.Computability.BorderVNP.RoutingISACheckLoop
section
/-! # Exact tests with nonuniform per-iteration costs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM Finset

/-- A checked fragment returns precisely when its stated test succeeds. Every
returned path satisfies the postcondition, and successful tests have a path
within the specified tick allowance. -/
structure TestRun {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (c : Code) (s : Bank w) (m : Memory w) (cost : ℕ) (ok : Prop)
    (post : NatState → Prop) : Prop where
  /-- Completeness with the actual traced cost. -/
  complete : ok → BoundedRun pub macros c s m cost post
  /-- Converse on arbitrary returning runs. -/
  sound {es t mt} : Runs pub macros c s m es t mt → ok ∧ post (.ofWords t mt)

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {c a b : Code}
  {s : Bank w} {m : Memory w} {cost ca cb : ℕ} {ok oa ob : Prop} {P Q : NatState → Prop}

/-- A bounded deterministic return can be used as an unconditional stage. -/
theorem BoundedRun.asTest (run : BoundedRun pub macros c s m cost P) (hd : c.deterministic = true) :
    TestRun pub macros c s m cost True P := by
  refine ⟨fun _ => run, ?_⟩
  obtain ⟨gs,u,mu,actual,_,hp⟩ := run
  intro es t mt other
  obtain ⟨_,rfl,rfl⟩ := other.unique_of_deterministic hd actual
  exact ⟨trivial,hp⟩

/-- Join two consecutive tests and add their physical costs. -/
theorem TestRun.seq (first : TestRun pub macros a s m ca oa P)
    (second : ∀ t mt, P (.ofWords t mt) → TestRun pub macros b t mt cb ob Q) :
    TestRun pub macros (.seq a b) s m (ca+cb) (oa ∧ ob) Q := by
  refine ⟨fun ho => (first.complete ho.1).seq (fun t mt h => (second t mt h).complete ho.2),?_⟩
  intro es t mt run
  cases run with
  | atom ha _ _ => cases ha
  | seq r r' =>
    obtain ⟨left,h⟩ := first.sound r
    obtain ⟨right,h'⟩ := (second _ _ h).sound r'
    exact ⟨⟨left,right⟩,h'⟩

/-- Relax the budget, identify the success predicate, and weaken the final state. -/
theorem TestRun.mono {cost' : ℕ} {ok' : Prop} (h : TestRun pub macros c s m cost ok P)
    (fit : cost ≤ cost') (test : ok ↔ ok') (weaken : ∀ z, P z → Q z) :
    TestRun pub macros c s m cost' ok' Q :=
  ⟨fun good => (h.complete (test.mpr good)).mono fit weaken, fun r =>
    ⟨test.mp (h.sound r).1, weaken _ (h.sound r).2⟩⟩

/-- A counted loop with rejecting body tests validates every index in its
half-open interval. Its allowance sums the individual index costs. -/
theorem test_counted_loop (x y : Reg) (body : Code) (N : ℕ) (cost : ℕ → ℕ)
    (good : ℕ → Prop) (I : ℕ → NatState → Prop)
    (regs : ∀ i z, I i z → z.reg x = i ∧ z.reg y = N)
    (step : ∀ i < N, ∀ t mt, I i (.ofWords t mt) →
      TestRun pub macros body t mt (cost i) (good i) (I (i+1)))
    (i : ℕ) (hi : i ≤ N) (s : Bank w) (m : Memory w) (hs : I i (.ofWords s m)) :
    TestRun pub macros (.whileLt x y body) s m ((∑ j ∈ Ico i N, (cost j + 1)) + 1)
      (∀ j, i ≤ j → j < N → good j) (I N) := by
  obtain ⟨hx,hy⟩ := regs _ _ hs
  change (s x).val = i at hx
  change (s y).val = N at hy
  by_cases h : i = N
  · rw [h] at hs hx ⊢
    have hg : ¬ s x < s y := show ¬ (s x).val < (s y).val by omega
    refine ⟨fun _ => ⟨_,s,m,Runs.whileDone hg,by simp [traceCost,tick,VPVNP.RAMBuckets.cost,
      TeamTranscript.Action.extra],hs⟩,?_⟩
    intro es t mt run
    obtain ⟨_,rfl,rfl⟩ := CellDispatch.while_last run hg
    exact ⟨fun j lo high => (not_lt.mpr lo high).elim,hs⟩
  · have lt : i < N := by omega
    have hg : s x < s y := show (s x).val < (s y).val by omega
    have first := step i lt s m hs
    have next t mt (hn : I (i+1) (.ofWords t mt)) := test_counted_loop x y body N cost good I
      regs step (i+1) lt t mt hn
    constructor
    · intro checks
      obtain ⟨es,t,mt,run,cap,hn⟩ := first.complete (checks i le_rfl lt)
      obtain ⟨fs,z,mz,tail,cap',post⟩ := (next t mt hn).complete (fun j lo hi => checks j (by omega) hi)
      refine ⟨_,z,mz,Runs.whileStep hg run tail,?_,post⟩
      change 1 + traceCost (es ++ fs) ≤ _
      rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..,
        Finset.sum_eq_sum_Ico_succ_bot lt]
      omega
    · intro es t mt run
      obtain ⟨gs,z,mz,fs,_,r,r'⟩ := CellDispatch.while_next run hg
      obtain ⟨pass,hn⟩ := first.sound r
      obtain ⟨rest,post⟩ := (next z mz hn).sound r'
      exact ⟨fun j lo hi => (Nat.eq_or_lt_of_le lo).elim (fun he => he ▸ pass) (fun h' => rest j h' hi),post⟩
termination_by N-i

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISARelayProof
section
/-! # Native comparison of the two legs at a relay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- One iteration of the actual compiled relay comparison. -/
def relayBody : Code := .block [
  .copy 32 21, .copy 33 22, .copy 34 23, .copy 35 16, legAddress, .load 17 48,
  .copy 32 23, .copy 33 22, .copy 34 21, .copy 35 16, legAddress, .load 14 48,
  requireEq 17 14, requireLt 17 2, .binary .add 16 16 1]

/-- At this physical quotient, both addressed copies of the transmission are
Boolean and agree. -/
def RelayWordAgrees (pub : Arg → ℕ) (mem : ℕ → ℕ) (u v y q : ℕ) : Prop :=
  let x := mem (routedAddress pub mem u v y q)
  x = mem (routedAddress pub mem y v u q) ∧ x < 2

private theorem legLow (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) (i : Reg) (hi : i.val < 30) :
    legAddress.evalNat pub mem s i = s i := legAddress.evalNat_protected _ _ _ (by decide) i hi

private theorem eval_requireEq (x y : Reg) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).evalNat pub mem s = s := by simp [requireEq, Code.evalNat]
private theorem eval_requireLt (x y : Reg) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (requireLt x y).evalNat pub mem s = s := by simp [requireLt, Code.evalNat]

/-- An iteration increments the quotient and preserves every other low register
except for the two actual loaded words. -/
theorem relayBody_evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    relayBody.evalNat pub mem s 16 = s 16 + s 1 ∧
    ∀ i : Reg, i.val < 30 → i ≠ 14 → i ≠ 16 → i ≠ 17 → relayBody.evalNat pub mem s i = s i := by
  constructor
  · simp (config := {decide := true}) [relayBody, Code.block, eval_requireEq, eval_requireLt,
      Code.evalNat, legLow, addressOp]
  · intro i hi h14 h16 h17
    have hn (j : Reg) (hj : 30 ≤ j.val) : i ≠ j := fun he => by subst i; omega
    simp (config := {decide := true}) [relayBody, Code.block, eval_requireEq, eval_requireLt,
      Code.evalNat, hi, legLow, h14, h16, h17, hn 32 (by decide), hn 33 (by decide),
      hn 34 (by decide), hn 35 (by decide)]

private theorem relaxLeg : legAddress.relaxReject = legAddress := rfl

private theorem safe_requireEq {w : ℕ} (x y : Reg) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).safeReadOnly w pub mem s ↔ s x = s y := by simp [requireEq, Code.safeReadOnly]
private theorem safe_requireLt {w : ℕ} (x y : Reg) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (requireLt x y).safeReadOnly w pub mem s ↔ s x < s y := by simp [requireLt, Code.safeReadOnly]

private def relayReg (s : Reg → ℕ) (u v y q : ℕ) : Reg → ℕ :=
  Function.update (Function.update (Function.update (Function.update s 32 u) 33 v) 34 y) 35 q

private theorem legFit {w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ} (s : Reg → ℕ)
    {u v y q : ℕ} (room : LegRoom w pub mem u v y q) :
    legAddress.safeReadOnly w pub mem (relayReg s u v y q) := by
  apply legAddress_safe
  simpa (config := {decide := true}) [relayReg] using room

private theorem relayBody_safeIff {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (a : LegRoom w pub mem (s 21) (s 22) (s 23) (s 16))
    (b : LegRoom w pub mem (s 23) (s 22) (s 21) (s 16))
    (two : s 2 = 2) (inc : s 16 + s 1 < 2^w) :
    relayBody.safeReadOnly w pub mem s ↔ RelayWordAgrees pub mem (s 21) (s 22) (s 23) (s 16) := by
  simp (config := {decide := true}) [relayBody, Code.block, eval_requireEq, eval_requireLt, safe_requireEq,
    safe_requireLt, Code.evalNat, Code.safeReadOnly, addressOpFits, legLow, legAddress_evalNat, inc, two,
    RelayWordAgrees]
  exact ⟨fun h => h.2.2, fun h => ⟨legFit _ a,legFit _ b,h⟩⟩

private theorem relayBody_room {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (a : LegRoom w pub mem (s 21) (s 22) (s 23) (s 16))
    (b : LegRoom w pub mem (s 23) (s 22) (s 21) (s 16))
    (inc : s 16 + s 1 < 2^w) :
    relayBody.relaxReject.safeReadOnly w pub mem s := by
  have reqEq (t : Reg → ℕ) : (requireEq 17 14).relaxReject.safeReadOnly w pub mem t := by
    simp [requireEq, Code.relaxReject, Code.safeReadOnly]
  have reqLt (t : Reg → ℕ) : (requireLt 17 2).relaxReject.safeReadOnly w pub mem t := by
    simp [requireLt, Code.relaxReject, Code.safeReadOnly]
  simp (config := {decide := true}) [relayBody, Code.block, Code.relaxReject, relaxLeg,
    Code.evalNat_relaxReject, eval_requireEq, eval_requireLt, reqEq, reqLt,
    Code.evalNat, Code.safeReadOnly, addressOpFits, legLow, inc]
  exact ⟨legFit _ a,legFit _ b⟩

/-- The copy-check loop leaves its source table, low registers other than the
quotient and two loaded words, and the entire physical memory intact. -/
structure RelayScanState (bank : Reg → ℕ) (mem : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop where
  /-- The two sides have been compared through every quotient smaller than the cursor. -/
  cursor : z.reg 16 = q
  /-- The shared memory has not been modified. -/
  memory : z.mem = mem
  /-- Registers used by the enclosing pair-table enumeration are preserved. -/
  keep (i : Reg) : i.val < 30 → i ≠ 14 → i ≠ 16 → i ≠ 17 → z.reg i = bank i

/-- Exact comparison and Booleanity test of every occupied position for this
endpoint pair and relay. The cost is constant per quotient, including both
nontrivial physical address calculations and the two loads. -/
theorem compareRelayPositions_test {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (zero : (s 0).val = 0) (one : (s 1).val = 1)
    (two : (s 2).val = 2)
    (room : ∀ q < (s 28).val,
      LegRoom w (readings pub) (readings m) (s 21).val (s 22).val (s 23).val q ∧
      LegRoom w (readings pub) (readings m) (s 23).val (s 22).val (s 21).val q) :
    TestRun pub macros compareRelayPositions s m ((s 28).val * (relayBody.slots + 1) + 2)
      (∀ q < (s 28).val, RelayWordAgrees (readings pub) (readings m) (s 21).val (s 22).val (s 23).val q)
      (RelayScanState (readings s) (readings m) (s 28).val) := by
  let I := RelayScanState (readings s) (readings m)
  let good q := RelayWordAgrees (readings pub) (readings m) (s 21).val (s 22).val (s 23).val q
  have keep {i : ℕ} {z : NatState} (hz : I i z) (r : Reg) (h : r.val < 30) (h' : r ≠ 14)
      (h'' : r ≠ 16) (h''' : r ≠ 17) : z.reg r = (s r).val := hz.keep r h h' h'' h'''
  have regs : ∀ i z, I i z → z.reg 16 = i ∧ z.reg 28 = (s 28).val :=
    fun i z hz => ⟨hz.cursor,keep hz 28 (by decide) (by decide) (by decide) (by decide)⟩
  have step : ∀ i < (s 28).val, ∀ t mt, I i (.ofWords t mt) →
      TestRun pub macros relayBody t mt relayBody.slots (good i) (I (i+1)) := by
    intro i hi t mt h
    have mem : readings mt = readings m := h.memory
    have r16 : readings t 16 = i := h.cursor
    have r21 := keep h 21 (by decide) (by decide) (by decide) (by decide)
    have r22 := keep h 22 (by decide) (by decide) (by decide) (by decide)
    have r23 := keep h 23 (by decide) (by decide) (by decide) (by decide)
    change readings t 21 = (s 21).val at r21
    change readings t 22 = (s 22).val at r22
    change readings t 23 = (s 23).val at r23
    have r1 : readings t 1 = 1 := (keep h 1 (by decide) (by decide) (by decide) (by decide)).trans one
    have r2 : readings t 2 = 2 := (keep h 2 (by decide) (by decide) (by decide) (by decide)).trans two
    have inc : readings t 16 + readings t 1 < 2^w := by rw [r16,r1]; have := (s 28).isLt; omega
    have both := room i hi
    rw [← mem, ← r21, ← r22, ← r23, ← r16] at both
    have test : relayBody.safeReadOnly w (readings pub) (readings mt) (readings t) ↔ good i := by
      simpa only [good,mem,r16,r21,r22,r23] using relayBody_safeIff _ _ _ both.1 both.2 r2 inc
    have exec (hgood : good i) : BoundedRun pub macros relayBody t mt relayBody.slots (I (i+1)) := by
      obtain ⟨es,z,r,cap,vals⟩ := relayBody.runReadOnly pub macros mt t (test.mpr hgood)
      have ⟨cur,kept⟩ := relayBody_evalNat (readings pub) (readings mt) (readings t)
      refine ⟨_,z,mt,r,cap,⟨(congrFun vals 16).trans (cur.trans (by rw [r16,r1])),mem,?_⟩⟩
      intro k hlo h₁ h₂ h₃
      exact (congrFun vals k).trans ((kept k hlo h₁ h₂ h₃).trans (h.keep k hlo h₁ h₂ h₃))
    refine ⟨exec,?_⟩
    intro es z mz r
    have ok := test.mp (r.checked (by decide) (relayBody_room _ _ _ both.1 both.2 inc))
    exact ⟨ok,((exec ok).asTest (by decide)).sound r |>.2⟩
  let t := Function.update s (16 : Reg) (s 0)
  have copy : Runs pub macros (.copy 16 0) s m [tick w] t m := .localStep m rfl rfl
  have init : I 0 (.ofWords t m) := by
    refine ⟨by simpa [t, NatState.ofWords, readings] using zero,rfl,?_⟩
    intro i _ _ h _
    simp [t, NatState.ofWords, readings, h]
  have first : BoundedRun pub macros (.copy 16 0) s m 1 (I 0) := ⟨_,_,_,copy,le_rfl,init⟩
  have next t' mt (h : I 0 (.ofWords t' mt)) :=
    test_counted_loop 16 28 relayBody (s 28).val (fun _ => relayBody.slots) good I regs step
      0 (Nat.zero_le _) t' mt h
  apply ((first.asTest rfl).seq next).mono
  · simp [Finset.sum_const, Nat.add_comm]
    omega
  · simp [good]
  · exact fun _ h => h

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALengthCode
section
/-! # Native row and coordinate checks for cube length declarations

Frame word 63 points to six secondary words, in order: the computed and declared
row-array bases, the number of entries, the column-total base, the number of
coordinates, and the declared coordinate. The two read-only scans use registers
56 through 63. All arithmetic is unsigned word arithmetic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM

/-- Layout read from the six words of the secondary header. -/
structure Layout where
  /-- Base of the row entries recomputed from the selectors. -/
  actual : ℕ
  /-- Base of the claimed row entries. -/
  claimed : ℕ
  /-- Number of row entries compared by this team. -/
  entries : ℕ
  /-- Base of the directional width totals. -/
  totals : ℕ
  /-- Number of coordinate directions. -/
  coordinates : ℕ
  /-- Raw decoded coordinate claim, prior to checking its range. -/
  chosen : ℕ

/-- Read the secondary header through the addressed primary frame. -/
def layout (pub : Arg → ℕ) (mem : ℕ → ℕ) : Layout :=
  let h := frameField pub mem 63
  ⟨mem (h+0), mem (h+1), mem (h+2), mem (h+3), mem (h+4), mem (h+5)⟩

/-- All physical header and array addresses used by the two scans fit the word width. -/
structure Fits (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Address of the primary pointer. -/
  primary : pub 0 + 63 < 2^w
  /-- Address of the last secondary word. -/
  header : frameField pub mem 63 + 5 < 2^w
  /-- Exclusive end of the computed row array. -/
  actual : (layout pub mem).actual + (layout pub mem).entries ≤ 2^w
  /-- Exclusive end of the declaration array. -/
  claimed : (layout pub mem).claimed + (layout pub mem).entries ≤ 2^w
  /-- Exclusive end of the column array. -/
  totals : (layout pub mem).totals + (layout pub mem).coordinates ≤ 2^w

/-- Read a secondary header field. The two scratch registers carry real addresses. -/
def field (dst : Reg) (offset : Word 8) : Code := .block [
  readFrame 62 62 63 63, .constant 63 offset, .binary .add 62 62 63, .load dst 62]

/-- Registers loaded at the start of the row-equality scan. -/
def rowSetup : Code := .block [field 58 0, field 59 1, field 57 2,
  .constant 56 0, .constant 60 1, .constant 61 0]

/-- Compare the two addressed entries and advance one position. -/
def rowBody : Code := .block [
  .binary .add 62 58 56, .load 62 62, .binary .add 63 59 56, .load 63 63,
  requireEq 62 63, .binary .add 56 56 60]

/-- Reject any difference in the computed and declared contiguous row entries. -/
def rows : Code := .seq rowSetup (.whileLt 56 57 rowBody)

/-- Read the base of the totals, the number of coordinates and the raw coordinate claim. -/
def minSetup : Code := .block [field 58 3, field 57 4, field 59 5,
  .constant 56 0, .constant 60 1, .constant 61 0]

/-- Load the candidate's width once after the range check. -/
def pivot : Code := .block [.binary .add 62 58 59, .load 61 62]

/-- The comparison at one coordinate, using a strict test only before the claimed index. -/
def minGuard : Code := .ifLt 56 59 (requireLt 61 62) (.ifLt 62 61 .reject .nop)

/-- Test strict minimality against all earlier indices and weak minimality against
the declared coordinate and later indices. -/
def minBody : Code := .block [
  .binary .add 62 58 56, .load 62 62,
  minGuard, .binary .add 56 56 60]

/-- Native coordinate verifier. An out-of-range claim rejects before the pivot load. -/
def minimum : Code := .seq minSetup
  (.ifLt 59 57 (.seq pivot (.whileLt 56 57 minBody)) .reject)

/-- Full row and coordinate test. Neither scan writes to memory. -/
def check : Code := .seq rows minimum

/-- The computed and declared row entries agree at every addressed position. -/
def RowsAgree (l : Layout) (mem : ℕ → ℕ) : Prop :=
  ∀ i < l.entries, mem (l.actual+i) = mem (l.claimed+i)

/-- The claim is in range and the width at every earlier position is strictly larger. -/
def Least (l : Layout) (mem : ℕ → ℕ) : Prop :=
  l.chosen < l.coordinates ∧ ∀ j < l.coordinates,
    if j < l.chosen then mem (l.totals+l.chosen) < mem (l.totals+j)
    else mem (l.totals+l.chosen) ≤ mem (l.totals+j)

/-- The native comparison rule picks precisely the manuscript's first minimizer. -/
theorem least_iff_first {n : ℕ} (l : Layout) (mem : ℕ → ℕ)
    (size : l.coordinates = n+1) :
    Least l mem ↔ l.chosen = (Cube.firstMinimum (fun i : Fin (n+1) => mem (l.totals+i.val))).val := by
  let widths (i : Fin (n+1)) := mem (l.totals+i.val)
  constructor
  · rintro ⟨valid,checkWidth⟩
    let i : Fin (n+1) := ⟨l.chosen, size ▸ valid⟩
    have he : Cube.firstMinimum widths = i := (Cube.firstMinimum_eq_iff_scan widths i).mpr
      ⟨fun j hj => by simpa [widths,i,show j.val < l.chosen from hj] using checkWidth j (by rw [size]; exact j.isLt),
       fun j hj => by simpa [widths,i,show ¬ j.val < l.chosen from hj.not_gt] using checkWidth j (by rw [size]; exact j.isLt)⟩
    exact (congrArg Fin.val he).symm
  · intro he
    let i := Cube.firstMinimum widths
    have hi : l.chosen = i.val := he
    refine ⟨by rw [size,hi]; exact i.isLt, ?_⟩
    intro j hj
    let k : Fin (n+1) := ⟨j,size ▸ hj⟩
    obtain ⟨le,first⟩ := (Cube.firstMinimum_eq_iff widths i).mp rfl
    rw [hi]
    split
    · exact lt_of_not_ge fun bad => (show k < i from ‹j < i.val›).not_ge (first k bad)
    · exact le k

/-- Caller-visible data preserved by both scans. -/
def Kept (regs : Reg → ℕ) (mem : ℕ → ℕ) (z : NatState) : Prop :=
  z.mem = mem ∧ ∀ i : Reg, i.val < 56 → z.reg i = regs i

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedScan
section
/-! # Native sparse iteration on one owned symbol row

Each counter position first prepares its physical address and computes a one-bit
flag. Only a set flag enters the supplied packet or singleton fragment. The
trace allowance charges the fragment only for the selected counter positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Finset

/-- Natural image of one unsigned cursor increment. -/
def increment (r : Reg) (z : NatState) : NatState :=
  ⟨Function.update z.reg r (z.reg r + 1), z.mem⟩

/-- The callback must preserve the cursor and its unit increment register
and establish the next invariant after the scanner advances. -/
def nextAt (I : ℕ → NatState → Prop) (r : Reg) (i : ℕ) (z : NatState) : Prop :=
  z.reg 1 = 1 ∧ z.reg r = i ∧ I (i+1) (increment r z)

/-- The scalar offset loop used inside one accepted singleton pair. -/
def bitLoop (body : Code) : Code :=
  .seq (.copy 20 0) (.whileLt 20 21 (.seq body (.binary .add 20 20 1)))

/-- Fixed-control scan of the candidate interval in registers 18 and 19.
The address calculation returns its `0`/`1` flag in register 40. -/
def rowLoop (candidate body : Code) : Code :=
  .whileLt 18 19 (.seq candidate (.seq (.ifEq 40 1 body .nop) (.binary .add 18 18 1)))

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem incrementTest {r : Reg} {i : ℕ} {I : ℕ → NatState → Prop}
    {s : Bank w} {m : Memory w} (h : nextAt I r i (.ofWords s m)) (fit : i+1 < 2^w) :
    TestRun pub macros (.binary .add r r 1) s m 1 True (I (i+1)) := by
  obtain ⟨unit, cursor, hn⟩ := h
  have safe : (Code.binary .add r r 1).fixedSafe w (readings pub) (.ofWords s m) := by
    change (NatState.ofWords s m).reg r + (NatState.ofWords s m).reg 1 < _
    rwa [unit,cursor]
  apply ((Code.runFixed _ pub macros s m safe).mono le_rfl ?_).asTest rfl
  intro z hz
  rw [hz]
  change I (i+1) ⟨Function.update _ r ((NatState.ofWords s m).reg r + (NatState.ofWords s m).reg 1),_⟩
  rw [unit]
  exact hn

private theorem branchTest {s : Bank w} {m : Memory w} {a b : Code} {v : ℕ} {ok : Prop}
    {P : NatState → Prop}
    (chosen : TestRun pub macros (if s 40 = s 1 then a else b) s m v ok P) :
    TestRun pub macros (.ifEq 40 1 a b) s m (1+v) ok P := by
  constructor
  · intro good
    obtain ⟨es,t,mt,run,cap,post⟩ := chosen.complete good
    exact ⟨_,t,mt,Runs.ifEq run,show 1+traceCost es ≤ _ from Nat.add_le_add_left cap _,post⟩
  · intro es t mt run
    obtain ⟨_,_,ht⟩ := CellDispatch.eq_split run
    exact chosen.sound ht

/-- Iterate over scalar bits only when a caller actually enters this fragment.
The callback receives each offset once and its test must pass at every offset. -/
theorem bitLoop_run (body : Code) (bits : ℕ) (cost : ℕ → ℕ) (good : ℕ → Prop)
    (I : ℕ → NatState → Prop) (fit : bits < 2^w)
    (regs : ∀ j z, I j z → z.reg 20 = j ∧ z.reg 21 = bits)
    (visit : ∀ j < bits, ∀ s m, I j (.ofWords s m) →
      TestRun pub macros body s m (cost j) (good j) (nextAt I 20 j))
    (s : Bank w) (m : Memory w) (hz : readings s 0 = 0)
    (start : I 0 ⟨Function.update (readings s) 20 0, readings m⟩) :
    TestRun pub macros (bitLoop body) s m (2 + ∑ j ∈ range bits, (cost j + 2))
      (∀ j < bits, good j) (I bits) := by
  have init := ((Code.copy 20 0).runFixed pub macros s m trivial).asTest rfl
  let visitCost j := cost j + 1
  have step j (hj : j < bits) s m (hi : I j (.ofWords s m)) :=
    ((visit j hj s m hi).seq (fun _ _ hh => incrementTest hh (Nat.lt_of_le_of_lt hj fit))).mono
      le_rfl (show good j ∧ True ↔ good j by simp) (fun _ hh => hh)
  have scan := init.seq (fun t mt ht => test_counted_loop 20 21 (.seq body (.binary .add 20 20 1))
    bits visitCost good I regs step 0 (Nat.zero_le _) t mt (by
      rw [ht]
      change I 0 ⟨Function.update (readings s) 20 (readings s 0), readings m⟩
      rwa [hz]))
  apply scan.mono ?_ ?_ (fun _ h => h)
  · simp only [Code.slots, visitCost, Nat.add_assoc, Nat.reduceAdd, Nat.Ico_zero_eq_range]
    omega
  · simp

/-- Checked execution of the native row iterator. Its exact loop allowance
includes address/filter work per candidate and callback work only at the
owned packet or singleton addresses which pass the physical digit test. -/
theorem rowLoop_run (candidate body : Code) (N prep : ℕ) (cost : ℕ → ℕ) (emit : ℕ → Bool)
    (good : ℕ → Prop) (I P : ℕ → NatState → Prop) (fit : N < 2^w)
    (regs : ∀ i z, I i z → z.reg 18 = i ∧ z.reg 19 = N)
    (prepare : ∀ i < N, ∀ s m, I i (.ofWords s m) →
      TestRun pub macros candidate s m prep True (P i))
    (flag : ∀ i z, P i z → z.reg 1 = 1 ∧ z.reg 40 = (emit i).toNat)
    (visit : ∀ i < N, emit i = true → ∀ s m, P i (.ofWords s m) →
      TestRun pub macros body s m (cost i) (good i) (nextAt I 18 i))
    (skip : ∀ i < N, emit i = false → ∀ z, P i z → nextAt I 18 i z)
    (s : Bank w) (m : Memory w) (start : I 0 (.ofWords s m)) :
    TestRun pub macros (rowLoop candidate body) s m
      ((∑ i ∈ range N, (prep+3 + if emit i then cost i else 1))+1)
      (∀ i < N, emit i = true → good i) (I N) := by
  let v i := if emit i then cost i else 1
  have step i (hi : i < N) s m (hh : I i (.ofWords s m)) := by
    let g := emit i = true → good i
    have choose s m (p : P i (.ofWords s m)) :
        TestRun pub macros (.ifEq 40 1 body .nop) s m (1+v i) g (nextAt I 18 i) := by
      apply branchTest
      obtain ⟨h1,h40⟩ := flag i _ p
      cases he : emit i with
      | true =>
        have eqn : s 40 = s 1 := Fin.ext (h40.trans (he ▸ h1.symm))
        simpa [eqn, v, he, g] using visit i hi he s m p
      | false =>
        have ne : s 40 ≠ s 1 := by
          intro e
          have e' : (NatState.ofWords s m).reg 40 = (NatState.ofWords s m).reg 1 := congrArg Fin.val e
          simp [h1,h40,he] at e'
        have hn : TestRun pub macros .nop s m 1 True (nextAt I 18 i) := ((Code.nop.runFixed pub macros s m trivial).mono le_rfl
          (fun z eqn => by rw [eqn]; exact skip i hi he _ p)).asTest rfl
        simpa [ne,v,he,g] using hn
    have run := (prepare i hi s m hh).seq (fun t mt h =>
      (choose t mt h).seq (fun _ _ hnext => incrementTest hnext (Nat.lt_of_le_of_lt hi fit)))
    exact run.mono (Nat.le_refl _) (show True ∧ g ∧ True ↔ g by simp) (fun _ h => h)
  have run := test_counted_loop 18 19 _ N _ (fun i => emit i = true → good i) I
    regs step 0 (Nat.zero_le _) s m start
  apply run.mono ?_ ?_ (fun _ h => h)
  · rw [Nat.Ico_zero_eq_range]
    apply Nat.add_le_add_right
    apply sum_le_sum
    intro i _
    dsimp only [v]
    omega
  · simp

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingLoop
section
/-! # Native ordered-pair scan of both cable padding intervals

The endpoint code may have a different cost on every row and side. The bound sums
those costs, so a long interval contributes only at a site that actually visits it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM Finset

/-- Check the source end, then the destination end, and advance the directory cursor. -/
def pairStep (endpoint : Bool → Code) : Code :=
  .seq (endpoint false) (.seq (endpoint true) (.binary .add 13 13 1))

/-- A runtime loop over the ordered-pair directory in register 5. -/
def forPairs (endpoint : Bool → Code) : Code :=
  .seq (.copy 13 0) (.whileLt 13 5 (pairStep endpoint))

/-- One copy, a final loop test, and per row one guard, one increment, and both endpoints. -/
def pairBudget (count : ℕ) (cost : ℕ → Bool → ℕ) : ℕ :=
  2 + ∑ i ∈ range count, (cost i false + cost i true + 2)

/-- The native ordered-pair loop returns precisely when both ends pass at every
row. In particular, the output of the first endpoint is the input to the second,
and the arithmetic increment is checked at the physical word width. -/
theorem test_forPairs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (endpoint : Bool → Code) (count : ℕ) (cost : ℕ → Bool → ℕ) (good : ℕ → Bool → Prop)
    (stable : NatState → Prop)
    (regs : ∀ z, stable z → z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 5 = count)
    (write : ∀ z v, stable z → stable ⟨Function.update z.reg 13 v,z.mem⟩)
    (check : ∀ i < count, ∀ side s m, stable (.ofWords s m) → (s 13).val = i →
      TestRun pub mac (endpoint side) s m (cost i side) (good i side)
        (fun z => stable z ∧ z.reg 13 = i))
    (s : Bank w) (m : Memory w) (hs : stable (.ofWords s m)) :
    TestRun pub mac (forPairs endpoint) s m (pairBudget count cost)
      (∀ i < count, ∀ side, good i side) (fun z => stable z ∧ z.reg 13 = count) := by
  let Inv (i : ℕ) (z : NatState) := stable z ∧ z.reg 13 = i
  let budget (i : ℕ) := cost i false + (cost i true + 1)
  have bound : count < 2^w := (regs _ hs).2.2 ▸ (s 5).isLt
  have increment (i : ℕ) (hi : i < count) (t : Bank w) (mt : Memory w) (h : Inv i (.ofWords t mt)) :
      TestRun pub mac (.binary .add 13 13 1) t mt 1 True (Inv (i+1)) := by
    let z := NatState.ofWords t mt
    have one : z.reg 1 = 1 := (regs z h.1).2.1
    have cursor : z.reg 13 = i := h.2
    have safe : (Code.binary .add 13 13 1).fixedSafe w (readings pub) z := by
      change z.reg 13 + z.reg 1 < 2^w
      omega
    apply (((Code.binary .add 13 13 1).runFixed pub mac t mt safe).asTest rfl).mono le_rfl Iff.rfl
    rintro _ rfl
    change Inv (i+1) ⟨Function.update z.reg 13 (z.reg 13 + z.reg 1), z.mem⟩
    rw [cursor,one]
    exact ⟨write z (i+1) h.1,by simp⟩
  have step (i : ℕ) (hi : i < count) (t : Bank w) (mt : Memory w) (h : Inv i (.ofWords t mt)) :
      TestRun pub mac (pairStep endpoint) t mt (budget i) (∀ side, good i side) (Inv (i+1)) := by
    have a := (check i hi false t mt h.1 h.2).seq (fun u mu hu =>
      (check i hi true u mu hu.1 hu.2).seq (fun v mv hv => increment i hi v mv hv))
    apply a.mono le_rfl _ fun _ => id
    exact ⟨fun ⟨hf,ht,_⟩ side => by cases side <;> assumption,fun hg => ⟨hg false,hg true,trivial⟩⟩
  have initial : TestRun pub mac (.copy 13 0) s m 1 True (Inv 0) := by
    apply (((Code.copy 13 0).runFixed pub mac s m trivial).asTest rfl).mono le_rfl Iff.rfl
    rintro _ rfl
    let z := NatState.ofWords s m
    change Inv 0 ⟨Function.update z.reg 13 (z.reg 0),z.mem⟩
    rw [(regs z hs).1]
    exact ⟨write z 0 hs,by simp⟩
  have walk := initial.seq (fun t mt ht =>
    test_counted_loop 13 5 (pairStep endpoint) count budget (fun i => ∀ side, good i side)
      Inv (fun _ z h => ⟨h.2,(regs z h.1).2.2⟩) step 0 (Nat.zero_le _) t mt ht)
  apply walk.mono _ _ fun _ => id
  · simp only [Nat.Ico_zero_eq_range,budget,pairBudget,Nat.add_assoc,Nat.reduceAdd]
    omega
  · exact ⟨fun h i hi => h.2 i (Nat.zero_le _) hi,fun h => ⟨trivial,fun i _ hi => h i hi⟩⟩

/-- Summing endpoint allowances charges the per-bit cost only to the number of
owned slots and the metadata cost only to the number of ordered pairs. -/
theorem pairBudget_le (count overhead perBit : ℕ) (cost owned : ℕ → Bool → ℕ)
    (cap : ∀ i < count, ∀ side, cost i side ≤ overhead + perBit * owned i side) :
    pairBudget count cost ≤ 2 + count * (2*overhead+2) +
      perBit * ∑ i ∈ range count, (owned i false + owned i true) := by
  unfold pairBudget
  calc
    _ ≤ 2 + ∑ i ∈ range count, ((2*overhead+2) + perBit * (owned i false + owned i true)) := by
      apply Nat.add_le_add_left
      apply Finset.sum_le_sum
      intro i hi
      have a := cap i (mem_range.mp hi) false
      have b := cap i (mem_range.mp hi) true
      rw [Nat.mul_add]
      omega
    _ = _ := by simp [Finset.sum_add_distrib,← Finset.mul_sum,Nat.add_assoc,Nat.mul_add]

/-- A loop of deterministic endpoint checks has a unique event trace and return state. -/
theorem forPairs_deterministic (endpoint : Bool → Code)
    (hd : ∀ side, (endpoint side).deterministic = true) : (forPairs endpoint).deterministic = true := by
  simp [forPairs,pairStep,Code.deterministic,hd]

/-- Every event of a successful unsigned padding scan has sign plus and empty choices. -/
theorem forPairs_unsigned (endpoint : Bool → Code)
    (hu : ∀ side, (endpoint side).unsigned = true) : (forPairs endpoint).unsigned = true := by
  simp [forPairs,pairStep,Code.unsigned,hu]

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedFiniteScan
section
/-! # Checking precisely the selected finite row indices

This form of the native row iterator takes predicates and address readouts
on the actual finite candidate set. Only the callback supplied for a selected
index may write memory; classification preserves the low loop registers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Finset

/-- Natural row invariants that survive candidate calculation in high scratch registers. -/
def stableLow (I : ℕ → NatState → Prop) : Prop :=
  ∀ k z y, I k z → (∀ j : Reg, j.val < 24 → y.reg j = z.reg j) → y.mem = z.mem → I k y

/-- The fixed local scan runs each selected callback and returns exactly when
all of its tests pass. The callback receives the concrete readout at its
finite index, with the loop state retained. -/
theorem finiteRow_run {w N : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (candidate body : Code) (prep : ℕ) (cost : Fin N → ℕ) (selected good : Fin N → Prop)
    [DecidablePred selected] (read : Fin N → NatState → Prop) (I : ℕ → NatState → Prop)
    (fit : N < 2^w) (stable : stableLow I)
    (regs : ∀ k z, I k z → z.reg 1 = 1 ∧ z.reg 18 = k ∧ z.reg 19 = N)
    (prepare : ∀ (t : Fin N) s m, I t.val (.ofWords s m) →
      BoundedRun pub macros candidate s m prep (fun z =>
        read t z ∧ z.reg 40 = (if selected t then 1 else 0) ∧
        (∀ j : Reg, j.val < 24 → z.reg j = readings s j) ∧ z.mem = readings m))
    (det : candidate.deterministic = true)
    (visit : ∀ t, selected t → ∀ s m, I t.val (.ofWords s m) → read t (.ofWords s m) →
      TestRun pub macros body s m (cost t) (good t) (nextAt I 18 t.val))
    (skip : ∀ t, ¬ selected t → ∀ z, I t.val z → I (t.val+1) (increment 18 z))
    (s : Bank w) (m : Memory w) (start : I 0 (.ofWords s m)) :
    TestRun pub macros (rowLoop candidate body) s m
      ((∑ t : Fin N, (prep+3 + if selected t then cost t else 1))+1)
      (∀ t, selected t → good t) (I N) := by
  let pick (k : ℕ) := if h : k < N then decide (selected ⟨k,h⟩) else false
  let v (k : ℕ) := if h : k < N then cost ⟨k,h⟩ else 0
  let pass (k : ℕ) := ∀ h : k < N, good ⟨k,h⟩
  let P (k : ℕ) (z : NatState) := I k z ∧ z.reg 40 = (pick k).toNat ∧ ∀ h : k < N, read ⟨k,h⟩ z
  have front k (hk : k < N) u mu (hi : I k (.ofWords u mu)) :
      TestRun pub macros candidate u mu prep True (P k) := by
    apply ((prepare ⟨k,hk⟩ u mu hi).mono le_rfl ?_).asTest det
    rintro z ⟨hr,hflag,hl,hm⟩
    refine ⟨stable k _ z hi hl hm, ?_, fun _ => hr⟩
    by_cases h : selected ⟨k,hk⟩ <;> simpa [pick, hk,h] using hflag
  have callback k (hk : k < N) (he : pick k = true) u mu (hp : P k (.ofWords u mu)) :
      TestRun pub macros body u mu (v k) (pass k) (nextAt I 18 k) := by
    have sel : selected ⟨k,hk⟩ := by simpa [pick,hk] using he
    simpa [v,hk,pass] using visit ⟨k,hk⟩ sel u mu hp.1 (hp.2.2 hk)
  have bypass k (hk : k < N) (he : pick k = false) z (hp : P k z) : nextAt I 18 k z := by
    have ns : ¬selected ⟨k,hk⟩ := by simpa [pick,hk] using he
    obtain ⟨unit,cursor,_⟩ := regs k z hp.1
    exact ⟨unit,cursor,skip ⟨k,hk⟩ ns z hp.1⟩
  have run := rowLoop_run candidate body N prep v pick pass I P fit (fun k z h => (regs k z h).2)
    front (fun k z h => ⟨(regs k z h.1).1,h.2.1⟩) callback bypass s m start
  apply run.mono ?_ ?_ (fun _ h => h)
  · rw [← Fin.sum_univ_eq_sum_range]
    apply Nat.add_le_add_right
    apply sum_le_sum
    intro t _
    simp [pick,v,t.isLt]
  · constructor
    · intro h t hs
      exact h t.val t.isLt (by simp [pick,t.isLt,hs]) t.isLt
    · intro h k hk hp _
      exact h ⟨k,hk⟩ (by simpa [pick,hk] using hp)

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISABroadcastRead
section
/-!
# Reading a named physical input bit

The endpoint and flat index are actual register values. The address kernel
computes a processor and in-processor offset and the final load fetches the
word at that address. The input and all other low registers are unchanged
by this fragment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Every physical read is the actual word in the selected processor input.
The destination is the only low register that changes. -/
theorem readPhysical_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (partner position dst : Reg) (hj : position.val < 30)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (realTeam : (s partner).val < f.teams) (other : (s partner).val ≠ f.team)
    (inBlock : (s position).val < f.capacity) :
    ∃ es t, Runs pub macros (readPhysical partner position dst) s m es t m ∧
      traceCost es ≤ (readPhysical partner position dst).slots ∧
      ∀ k : Reg, k.val < 30 → t k = if k = dst then m (f.addr (s partner).val (s position).val) else s k := by
  let a : Bank w := Function.update s 30 (s partner)
  let b : Bank w := Function.update a 31 (a position)
  have hpos : a position = s position := Function.update_of_ne (by
    intro he
    rw [he] at hj
    contradiction) ..
  have bx : (b 30).val = (s partner).val := by simp [b,a,Function.update]
  have bj : (b 31).val = (s position).val := by simp [b,hpos]
  obtain ⟨hteam,hcount,_,hlit,hlink,_,_⟩ := image
  have input := f.addr_lt_input fit realTeam other inBlock
  have hs : physicalAddress.safeReadOnly w (readings pub) (readings m) (readings b) := by
    apply physicalAddress_safe
    · change (pub 0).val+4 < _
      have := fit.frame; have := fit.out; omega
    · rw [hcount]; exact zero_lt_two.trans fit.three
    · rw [hlink]; exact fit.width
    · change (b 30).val ≠ _
      rwa [bx,hteam]
    · rw [hcount,hlink,hlit]
      change f.stride < 2^w
      exact lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ fit.procs).trans fit.input) (pub 0).isLt
    · rw [hteam,hcount,hlit,hlink]
      change f.addr (b 30).val (b 31).val < 2^w
      rw [bx,bj]
      exact input.trans_le (fit.input.trans (pub 0).isLt.le)
  obtain ⟨es,t,run,cost,addr,bank,_⟩ := physicalAddress_run pub macros m b hs
  change (t 48).val = physicalBitAddress _ _ _ _ _ _ at addr
  rw [hteam,hcount,hlit,hlink,bx,bj] at addr
  change (t 48).val = f.addr (s partner).val (s position).val at addr
  have x : Runs pub macros (.copy 30 partner) s m [tick w] a m := Runs.localStep m rfl rfl
  have y : Runs pub macros (.copy 31 position) a m [tick w] b m := Runs.localStep m rfl rfl
  let z := Function.update t dst (m (t 48).val)
  refine ⟨_,z,x.seq (y.seq (run.seq (Runs.load pub macros dst 48 t m))),?_,?_⟩
  · change 1 + (1 + traceCost (es ++ [_])) ≤ 1 + (1 + (physicalAddress.slots+1))
    rw [show traceCost (es++[_]) = traceCost es+1 from VPVNP.RAMBuckets.cost_append ..]
    omega
  · intro k hk
    have h30 : k ≠ 30 := by intro he; rw [he] at hk; contradiction
    have h31 : k ≠ 31 := by intro he; rw [he] at hk; contradiction
    by_cases hd : k = dst
    · simp [z,hd,addr]
    · rw [ite_eq_right hd, show z k = t k from Function.update_of_ne hd .., bank k hk]
      simp [b,a,h30,h31]

end RoutingISA

end BorderVNP
end Computability
end OAI
end
