-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0208
import OAI.Fused.B0195
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

-- SOURCE OAI.Computability.BorderVNP.RoutingISAHeader
section
/-!
# Reading the common branch and checking physical relay bits

Each team checks its incident prefix words, each occupied relay position,
and every padding bit directly in its own input segment. The reference
partner is team zero except at team zero, which uses team one. The canonical
unit branch is encoded by zero and the evaluation branch by one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Load the common physical sizes and verify the positive divisor, available
reference partner, and nonempty prefix. -/
def headerSetup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 14 2,
  readFrame 2 62 63 0, readFrame 3 62 63 1, readFrame 4 62 63 4,
  readFrame 5 62 63 2, readFrame 6 62 63 5, readFrame 9 62 63 25,
  requireLt 14 3, requireLt 2 3, requireLt 0 4, requireLt 0 5, requireLt 0 6,
  .binary .mul 7 4 5, .ifLt 7 6 .reject .nop,
  .ifEq 2 0 (.copy 8 1) (.copy 8 0)]

/-- Read one physical block word using the partner and flat position registers. -/
def readPhysical (partner position dst : Reg) : Code :=
  .block [.copy 30 partner, .copy 31 position, physicalAddress, .load dst 48]

/-- Range-check and save a reference bit, then increment the bit cursor. -/
def saveHeaderBit : Code := .block [
  requireLt 12 14, .binary .add 13 9 10, .store 13 12, .binary .add 10 10 1]

/-- One iteration copying the common header, including its bit-range check. -/
def copyHeaderBit : Code := .seq (readPhysical 8 10 12) saveHeaderBit
/-- Copy the reference block's common header bit by bit into contiguous memory.
The live word is checked to encode a bit at every position. -/
def copyHeader : Code := .block [
  .copy 10 0, .whileLt 10 6 copyHeaderBit]

/-- Load the reference copy, compare the two bits, and advance the cursor. -/
def compareSavedBit : Code := .block [
  .binary .add 13 9 10, .load 15 13, requireEq 12 15, .binary .add 10 10 1]

/-- One equality test against a previously stored reference bit. -/
def compareHeaderBit : Code := .seq (readPhysical 11 10 12) compareSavedBit
/-- Process a complete incident prefix, skipping the absent self block. -/
def compareHeaderPartner : Code := .block [
  .ifEq 11 2 .nop (.block [.copy 10 0, .whileLt 10 6 compareHeaderBit]),
  .binary .add 11 11 1]

/-- Compare every other incident prefix against the reference copy. A
disagreement rejects before any evaluation instruction runs. -/
def compareHeaders : Code := .block [
  .copy 11 0, .whileLt 11 3 compareHeaderPartner]

/-- Obtain one common header before branching. -/
def readBroadcast : Code := .block [headerSetup, copyHeader, compareHeaders]

/-- Check all positions of the team's physical input blocks against zero on
the unit branch. There are no branch guesses or private macro calls. -/
def unitLinks : Code := .block [
  headerSetup, .copy 11 0, .whileLt 11 3 (.block [
    .ifEq 11 2 .nop (.block [.copy 10 0, .whileLt 10 7 (.block [
      .copy 30 11, .copy 31 10, physicalAddress, .load 12 48, requireEq 12 0, .binary .add 10 10 1])]),
    .binary .add 11 11 1])]

/-- At a relay, compare the endpoint legs using their two actual addresses,
one check per occupied local quotient. Registers 21 and 23 are the endpoints,
22 is the current team (relay), and 28 is the count for this ordered list. -/
def compareRelayPositions : Code := .block [
  .copy 16 0, .whileLt 16 28 (.block [
    .copy 32 21, .copy 33 22, .copy 34 23, .copy 35 16, legAddress, .load 17 48,
    .copy 32 23, .copy 33 22, .copy 34 21, .copy 35 16, legAddress, .load 14 48,
    requireEq 17 14, requireLt 17 2, .binary .add 16 16 1])]

/-- Scan the sparse endpoint-pair table and expand only local relay positions.
A pair in which this team is an endpoint has scheduled length zero. -/
def checkRelays : Code := .block [
  tableSetup, readFrame 22 62 63 0, .copy 21 0,
  .whileLt 21 3 (.block [
    .binary .add 23 21 1, .whileLt 23 3 (.block [
      scheduledLengthWord, compareRelayPositions, .binary .add 23 23 1]),
    .binary .add 21 21 1])]

/-- Validate the sum of the header and both direction widths, then check all
unused physical positions to the end of each incident block. -/
def checkPadding : Code := .block [
  headerSetup, readFrame 19 62 63 18, .copy 11 0, .whileLt 11 3 (.block [
    .ifEq 11 2 .nop (.block [
      pairAddress 13 2 11 3 19, .load 16 13, pairAddress 13 11 2 3 19, .load 17 13,
      .binary .add 10 6 16, .ifLt 10 6 .reject .nop,
      .binary .add 18 10 17, .ifLt 18 10 .reject .nop, .copy 10 18, .ifLt 7 10 .reject .nop,
      .whileLt 10 7 (.block [
        .copy 30 11, .copy 31 10, physicalAddress, .load 12 48, requireEq 12 0,
        .binary .add 10 10 1])]),
    .binary .add 11 11 1])]

namespace CellDispatch

/-- Load the team number and the base and length of the cell directory. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 3, readFrame 3 62 63 0,
  readFrame 4 62 63 14, readFrame 5 62 63 15, .copy 6 0]

/-- Compute the next row address and read its owner. -/
def readOwner : Code := .block [.binary .mul 7 6 2, .binary .add 7 7 4, .load 8 7]

/-- Read the base and the length of the argument interval. -/
def readArgs : Code := .block [.binary .add 7 7 1, .load 9 7, .binary .add 7 7 1, .load 10 7]

/-- Advance one directory row. -/
def increment : Code := .binary .add 6 6 1

/-- Conditional private call for the row followed by the common cursor advance. -/
def body : Code := .seq readOwner (.seq
  (.ifEq 3 8 (.seq readArgs (.call 0 9 10)) .nop) increment)

end CellDispatch

/-- Visit the word-level public cell-call directory. Each row is (owner,
argument address, argument length), and only its assigned owner calls
private routine zero on that contiguous word interval. -/
def callOwnedCells : Code := .seq CellDispatch.setup (.whileLt 6 5 CellDispatch.body)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACallModel
section
/-!
# Cell-call directory and signed call records

Three words describe each cell. Only its owner reads the argument address and length
and supplies the contiguous argument to private routine zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

/-- The team number and bounds of the directory scan. -/
structure Frame where
  /-- Number identifying the current team. -/
  team : ℕ
  /-- First word of the three-word directory. -/
  base : ℕ
  /-- Number of directory rows. -/
  count : ℕ

/-- The three fields come from the live shared memory named by public operand zero. -/
def Frame.ofMemory {w : ℕ} (pub : Arg → Word w) (m : Memory w) : Frame :=
  ⟨(m (pub 0).val).val, (m ((pub 0).val + 14)).val, (m ((pub 0).val + 15)).val⟩

/-- The register invariant at row boundaries. -/
def Frame.Ready {w : ℕ} (f : Frame) (i : ℕ) (s : Bank w) : Prop :=
  (s 0).val = 0 ∧ (s 1).val = 1 ∧ (s 2).val = 3 ∧ (s 3).val = f.team ∧
    (s 4).val = f.base ∧ (s 5).val = f.count ∧ (s 6).val = i

/-- Address of the owner column of the indexed row. -/
def Frame.address (f : Frame) (i : ℕ) := i * 3 + f.base

/-- Chronological record of a genuine read from a directory word. -/
def loadEvent {w : ℕ} (m : Memory w) (a : ℕ) : TeamRAM.Event w :=
  ⟨.ordinary (some (a, none)), [m a], [], .plus⟩

/-- The fixed sixteen-instruction setup visits the three frame words in order. -/
def setupTrace {w : ℕ} (pub : Arg → Word w) (m : Memory w) : List (TeamRAM.Event w) :=
  [tick w, tick w, tick w, tick w, tick w, tick w, loadEvent m (pub 0).val,
   tick w, tick w, tick w, loadEvent m ((pub 0).val + 14),
   tick w, tick w, tick w, loadEvent m ((pub 0).val + 15), tick w]

/-- The two argument columns of row `i` determine the precise burst that is charged. -/
def Frame.burst {w : ℕ} (f : Frame) (m : Memory w) (i : ℕ) : TeamTranscript.Action (Word w) :=
  .burst (m (f.address i + 1)).val (m (f.address i + 2)).val

/-- A private path carries its complete choice string and its integer sign. -/
abbrev Outcome := List Bool × TeamRAM.Sign

/-- The native event carries the actual arguments as well as the choice string and sign. -/
def Frame.callEvent {w : ℕ} (f : Frame) (m : Memory w) (i : ℕ) (o : Outcome) : TeamRAM.Event w :=
  ⟨f.burst m i, TeamRAM.previous m (f.burst m i), o.1, o.2⟩

/-- The row has either its owner's exact private path or the unique skipped outcome. -/
def Frame.Valid {w : ℕ} (f : Frame) (m : Memory w) (macros : TeamOpcode.Macros w 8)
    (i : ℕ) (result : Option Outcome) : Prop :=
  if (m (f.address i)).val = f.team then
    ∃ o, result = some o ∧ (m (f.address i + 1)).val + (m (f.address i + 2)).val ≤ 2^w ∧
      macros 0 (TeamRAM.previous m (f.burst m i)) o.1 = some o.2
  else result = none

/-- The exact directory history of one loop iteration, including its true guard. -/
def Frame.rowTrace {w : ℕ} (f : Frame) (m : Memory w) (i : ℕ)
    (result : Option Outcome) : List (TeamRAM.Event w) :=
  [tick w, tick w, tick w, loadEvent m (f.address i), tick w] ++
    (match result with
    | none => [tick w]
    | some o => [tick w, loadEvent m (f.address i + 1), tick w, loadEvent m (f.address i + 2),
        f.callEvent m i o]) ++ [tick w]

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISABroadcastModel
section
/-!
# Fitted data for the common-prefix reader

All fields below are read from the actual initialized scratch frame. The
processor input comes before that frame; the header copy comes after it.
Consequently copying even the last prefix bit preserves both the frame and
the original physical slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Seven natural parameters consumed by the finite common-prefix reader. -/
structure BroadcastFrame where
  /-- Number of the team running the evaluator. -/
  team : ℕ
  /-- Total number of teams. -/
  teams : ℕ
  /-- Processor count per team. -/
  processors : ℕ
  /-- Length of each literal and each extra pin field. -/
  literal : ℕ
  /-- Exterior field width per processor and other team. -/
  link : ℕ
  /-- Number of common prefix bits per unordered physical block. -/
  header : ℕ
  /-- Address of the private copy of the common header. -/
  dst : ℕ

/-- Number of input words belonging to one processor. -/
def BroadcastFrame.stride (f : BroadcastFrame) : ℕ := 2*f.literal + (f.teams-1)*f.link

/-- Capacity of one whole physical link block. -/
def BroadcastFrame.capacity (f : BroadcastFrame) : ℕ := f.link*f.processors

/-- Public reference partner for this team. -/
def BroadcastFrame.partner (f : BroadcastFrame) : ℕ := if f.team = 0 then 1 else 0

/-- The seven fields have the declared values in the addressed memory image. -/
def BroadcastFrame.At (f : BroadcastFrame) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop :=
  frameField pub mem 0 = f.team ∧ frameField pub mem 1 = f.teams ∧
  frameField pub mem 2 = f.processors ∧ frameField pub mem 3 = f.literal ∧
  frameField pub mem 4 = f.link ∧ frameField pub mem 5 = f.header ∧ frameField pub mem 25 = f.dst

/-- Numeric word, input, and allocation bounds used at startup. -/
structure BroadcastFrame.Fits (f : BroadcastFrame) (w frameBase : ℕ) : Prop where
  /-- The relay pool is nonempty. -/
  three : 2 < f.teams
  /-- The caller is a live team. -/
  own : f.team < f.teams
  /-- At least one physical processor. -/
  procs : 0 < f.processors
  /-- Positive exterior link width. -/
  width : 0 < f.link
  /-- A branch bit occurs in the common prefix. -/
  branch : 0 < f.header
  /-- The entire common prefix occurs in every block. -/
  cap : f.header ≤ f.capacity
  /-- The packed frame follows all processor input words. -/
  input : f.processors*f.stride ≤ frameBase
  /-- The broadcast copy does not overlap the frame. -/
  frame : frameBase+31 ≤ f.dst
  /-- All addresses, including the end sentinel, fit at the physical word width. -/
  out : f.dst+f.header < 2^w

/-- Registers initialized by `headerSetup` and retained throughout the scan. -/
def BroadcastFrame.Stable (f : BroadcastFrame) (s : Reg → ℕ) : Prop :=
  s 0 = 0 ∧ s 1 = 1 ∧ s 2 = f.team ∧ s 3 = f.teams ∧ s 4 = f.link ∧
  s 5 = f.processors ∧ s 6 = f.header ∧ s 7 = f.capacity ∧ s 8 = f.partner ∧
  s 9 = f.dst ∧ s 14 = 2

/-- Flat physical input address in this team's processor segment. -/
def BroadcastFrame.addr (f : BroadcastFrame) (partner bit : ℕ) : ℕ :=
  physicalBitAddress f.team f.teams f.literal f.link partner bit

/-- The reference partner differs from the caller and is a real team. -/
theorem BroadcastFrame.partner_spec (f : BroadcastFrame) (h : 2 < f.teams) :
    f.partner ≠ f.team ∧ f.partner < f.teams := by
  unfold partner
  split <;> omega

/-- Every allocated physical block bit precedes the scratch frame. -/
theorem BroadcastFrame.addr_lt_input (f : BroadcastFrame) {w b : ℕ} (fit : f.Fits w b)
    {v j : ℕ} (hv : v < f.teams) (hd : v ≠ f.team) (hj : j < f.capacity) :
    f.addr v j < f.processors*f.stride := by
  have hj' : j < f.processors * f.link := by simpa only [capacity, Nat.mul_comm] using hj
  obtain ⟨hdiv,_,hu⟩ := physicalBitAddress_bounds fit.own hv hd fit.width hj'
  have hh := Nat.mul_le_mul_right f.stride (Nat.succ_le_of_lt hdiv)
  rw [Nat.succ_mul] at hh
  change physicalBitAddress f.team f.teams f.literal f.link v j < _
  change _ < j/f.link*f.stride + f.literal + (f.teams-1)*f.link at hu
  have hls : f.literal + (f.teams-1)*f.link ≤ f.stride := by dsimp [stride]; omega
  omega

private theorem readFrameSafeFixed {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0+f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,
    addressOpFits]
  omega

/-- The fixed header setup computes the capacity and the reference partner on
the true shared memory and satisfies all guards. -/
theorem headerSetup_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) :
    ∃ es t, Runs pub macros headerSetup s m es t m ∧ traceCost es ≤ headerSetup.slots ∧
      f.Stable (readings t) := by
  obtain ⟨h0,h1,h2,_,h4,h5,h25⟩ := image
  have hframe : (pub 0).val+25 < 2^w := by have := fit.frame; have := fit.out; omega
  have hframe' : readings pub 0+25 < 2^w := hframe
  have hpair : f.link ≤ f.stride := by
    have h := Nat.le_mul_of_pos_left f.link (by have := fit.three; omega : 0 < f.teams-1)
    exact h.trans (Nat.le_add_left ..)
  have hcap : f.link*f.processors < 2^w := by
    calc
      _ = f.processors*f.link := Nat.mul_comm ..
      _ ≤ f.processors*f.stride := Nat.mul_le_mul_left _ hpair
      _ ≤ (pub 0).val := fit.input
      _ < 2^w := by omega
  have hraw := fit.cap
  change f.header ≤ f.link*f.processors at hraw
  have hteamPos : 0 < f.teams := by have := fit.three; omega
  have hw : w ≠ 0 := by rintro rfl; simp at hframe
  have hs : headerSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    by_cases ht : f.team = 0 <;>
      simp (config := {decide := true}) [headerSetup, Code.block, Code.safeReadOnly, Code.evalNat,
        readFrameSafeFixed, readFrameFixed, requireLt, addressOpFits, addressOp, h0,h1,h2,h4,h5,h25,
        ht, fit.three, fit.own, hteamPos, fit.procs, fit.width, fit.branch, not_lt.mpr hraw, hcap, hw] <;> omega
  obtain ⟨es,t,run,cost,hr⟩ := headerSetup.runReadOnly pub macros m s hs
  refine ⟨es,t,run,cost,?_⟩
  rw [hr]
  by_cases ht : f.team = 0 <;>
    simp (config := {decide := true}) [headerSetup, Code.block, Code.evalNat, readFrameFixed, requireLt,
      addressOp, BroadcastFrame.Stable, BroadcastFrame.capacity, BroadcastFrame.partner, h0,h1,h2,h4,h5,
      h25, ht, fit.three, fit.own, fit.procs, fit.width, fit.branch, not_lt.mpr hraw]

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAPaddingOffsets
section
/-! # The first unused position of an incident routing block

The padding scan begins after the broadcast header and the two directed legs.
Its initialization reads the occupied lengths from two row-major table entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- The ten statements preceding the inner padding scan in the non-self branch. -/
def paddingStartSteps : List Code := [
  pairAddress 13 2 11 3 19, .load 16 13, pairAddress 13 11 2 3 19, .load 17 13,
  .binary .add 10 6 16, .ifLt 10 6 .reject .nop,
  .binary .add 18 10 17, .ifLt 18 10 .reject .nop, .copy 10 18, .ifLt 7 10 .reject .nop]

/-- Execute the two table reads and all three capacity checks. -/
def paddingStartBlock : Code := .block paddingStartSteps

/-- Header length followed by the forward and reverse leg lengths at this partner. -/
def paddingOffset (mem : ℕ → ℕ) (s : Reg → ℕ) : ℕ :=
  s 6 + mem (pairIndex (s 19) (s 3) (s 2) (s 11)) +
    mem (pairIndex (s 19) (s 3) (s 11) (s 2))

/-- The table lookups and arithmetic all fit in the word, and every rejection
test falls through, when the two legs fit in the incident block. -/
theorem paddingStart_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (forwardRoom : pairIndex (s 19) (s 3) (s 2) (s 11) < 2^w)
    (reverseRoom : pairIndex (s 19) (s 3) (s 11) (s 2) < 2^w)
    (fits : paddingOffset mem s ≤ s 7) (blockRoom : s 7 < 2^w) :
    paddingStartBlock.safeReadOnly w pub mem s := by
  simp only [paddingOffset, pairIndex] at forwardRoom reverseRoom fits
  simp (config := { decide := true }) [paddingStartBlock, paddingStartSteps, Code.block, pairAddress,
    Code.safeReadOnly, Code.evalNat, addressOp, addressOpFits]
  omega

private theorem guard_eval (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) (a b : Reg) :
    (Code.ifLt a b .reject .nop).evalNat pub mem s = s := by
  by_cases h : s a < s b <;> simp [Code.evalNat, h]

/-- The resulting cursor points to the first position outside the header and both legs. -/
theorem paddingStart_cursor (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    paddingStartBlock.evalNat pub mem s 10 = paddingOffset mem s := by
  simp only [paddingStartBlock, paddingStartSteps, Code.block, pairAddress, Code.evalNat.eq_7, guard_eval]
  simp (config := { decide := true }) [Code.evalNat, addressOp, paddingOffset, pairIndex]

/-- Every register other than the address, two loaded widths, cursor, and temporary
sum retains its incoming value. -/
theorem paddingStart_preserves (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) (i : Reg)
    (h10 : i ≠ 10) (h13 : i ≠ 13) (h16 : i ≠ 16) (h17 : i ≠ 17) (h18 : i ≠ 18) :
    paddingStartBlock.evalNat pub mem s i = s i := by
  simp only [paddingStartBlock, paddingStartSteps, Code.block, pairAddress, Code.evalNat.eq_7, guard_eval]
  simp (config := { decide := true }) [Code.evalNat, h10, h13, h16, h17, h18]

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPins
section
/-!
# Preparing the live and substituted indices in §11

Frame fields 21 and 22 locate the substituted bit array and the live-column copy.
Field 23 gives the index width and field 24 locates the selected nonzero residue
coordinate. The second literal-sized field of each processor follows all its exterior
bits. The program never writes to these physical inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Address of bit `x` in the actual secondary pin fields, flattened in processor order. -/
def livePinAddress (teams literal link x : ℕ) : ℕ :=
  (x/literal)*(2*literal+(teams-1)*link) + (literal+(teams-1)*link) + x%literal

/-- Register initialization shared by the two branches. Registers 3, 4 and 5 contain
the literal width, the processor stride and the extra-field offset. Registers 6, 7
and 8 hold the flat cursor, its full limit, and the real index width. -/
def pinSetup : Code := .block [
  readFrame 0 62 63 0, .constant 1 1, .constant 2 0,
  readFrame 3 62 63 3, readFrame 17 62 63 1, readFrame 18 62 63 4,
  .binary .sub 17 17 1, .binary .mul 17 17 18,
  .binary .add 5 3 17, .binary .add 4 5 3,
  .copy 6 2, readFrame 7 62 63 2, .binary .mul 7 7 3,
  readFrame 8 62 63 23, readFrame 9 62 63 21, readFrame 10 62 63 22, readFrame 11 62 63 24]

/-- Read the live bit from the second field of its processor. -/
def fetchLivePin : Code := .block [
  .binary .div 12 6 3, .binary .mul 12 12 4, .binary .add 12 12 5,
  .binary .mod 13 6 3, .binary .add 12 12 13, .load 14 12]

/-- Copy a real live bit to H, then choose the independently substituted bit for I. -/
def chooseRealPin : Code := .block [
  fetchLivePin, .binary .add 16 10 6, .store 16 14,
  .choose (.copy 15 1) (.copy 15 2)]

/-- The loop writes each substituted position once. Only team zero may choose a bit,
and it does so only before the index width. -/
def preparePinStep : Code := .block [
  .ifEq 0 2 (.ifLt 6 8 chooseRealPin (.copy 15 2)) (.copy 15 2),
  .binary .add 16 9 6, .store 16 15, .binary .add 6 6 1]

/-- The evaluation branch's preparation of the entire substituted pin array. -/
def preparePins : Code := .seq pinSetup (.whileLt 6 7 preparePinStep)

/-- Compare one physical input bit with the corresponding bit of the advised H*. -/
def identityPinStep : Code := .block [
  fetchLivePin, .binary .add 16 11 6, .load 15 16, requireEq 14 15, .binary .add 6 6 1]

/-- Unit-branch check after `unitLinks`. The other teams skip the index comparison.
The team holding the index checks H=H* directly against the true input, without guesses. -/
def checkIdentityPins : Code := .seq pinSetup
  (.ifEq 0 2 (.whileLt 6 8 identityPinStep) .nop)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPinsLayout
section
/-! # The public layout and register invariant for §11's secondary pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

/-- Physical dimensions and addresses used in the pin loops. -/
structure Layout where
  /-- Calling team number. -/
  team : ℕ
  /-- Number of teams in the layout. -/
  teams : ℕ
  /-- Number of processors per team. -/
  processors : ℕ
  /-- Bit width of a literal field. -/
  literal : ℕ
  /-- Bit width of a link field. -/
  link : ℕ
  /-- Number of genuine index bits. -/
  width : ℕ
  /-- Base of the substituted array. -/
  ibase : ℕ
  /-- Base of the copied live index. -/
  hbase : ℕ
  /-- Base of the public reference index. -/
  starbase : ℕ

/-- Distance to the second literal field within a processor. -/
def Layout.offset (L : Layout) : ℕ := L.literal + (L.teams - 1) * L.link

/-- Physical distance between successive processors. -/
def Layout.stride (L : Layout) : ℕ := L.offset + L.literal

/-- Total number of flat secondary pin positions. -/
def Layout.count (L : Layout) : ℕ := L.processors * L.literal

/-- Positions at which an independent substitution bit is chosen. -/
def Layout.active (L : Layout) (x : ℕ) : Prop := L.team = 0 ∧ x < L.width

/-- The ordinary public frame fields read by the initialization code. -/
structure Frame (L : Layout) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Field zero holds the caller's team number. -/
  team : frameField pub mem 0 = L.team
  /-- Field one holds the number of teams. -/
  teams : frameField pub mem 1 = L.teams
  /-- Field two holds the processor count. -/
  processors : frameField pub mem 2 = L.processors
  /-- Field three holds the literal width. -/
  literal : frameField pub mem 3 = L.literal
  /-- Field four holds the link width. -/
  link : frameField pub mem 4 = L.link
  /-- Field 21 holds the substitution array base. -/
  ibase : frameField pub mem 21 = L.ibase
  /-- Field 22 holds the live-copy base. -/
  hbase : frameField pub mem 22 = L.hbase
  /-- Field 23 holds the true index width. -/
  width : frameField pub mem 23 = L.width
  /-- Field 24 holds the reference index base. -/
  starbase : frameField pub mem 24 = L.starbase

/-- Numeric values of the persistent registers at flat position `x`. -/
structure Ready {w : ℕ} (L : Layout) (x : ℕ) (s : Bank w) : Prop where
  /-- Caller team in register zero. -/
  team : readings s 0 = L.team
  /-- Literal one in register one. -/
  one : readings s 1 = 1
  /-- Literal zero in register two. -/
  zero : readings s 2 = 0
  /-- Literal width in register three. -/
  literal : readings s 3 = L.literal
  /-- Processor stride in register four. -/
  stride : readings s 4 = L.stride
  /-- Second-field offset in register five. -/
  offset : readings s 5 = L.offset
  /-- Current flat cursor in register six. -/
  cursor : readings s 6 = x
  /-- Total flat position count in register seven. -/
  count : readings s 7 = L.count
  /-- Genuine index width in register eight. -/
  width : readings s 8 = L.width
  /-- Substituted-array base in register nine. -/
  ibase : readings s 9 = L.ibase
  /-- Live-copy base in register ten. -/
  hbase : readings s 10 = L.hbase
  /-- Public reference base in register eleven. -/
  starbase : readings s 11 = L.starbase

/-- Preservation of the twelve persistent registers preserves the invariant. -/
theorem Ready.congr {w : ℕ} {L : Layout} {x : ℕ} {s t : Bank w} (h : Ready L x s)
    (agree : ∀ i : Reg, i.val < 12 → readings t i = readings s i) : Ready L x t :=
  ⟨(agree 0 (by decide)).trans h.team, (agree 1 (by decide)).trans h.one,
   (agree 2 (by decide)).trans h.zero, (agree 3 (by decide)).trans h.literal,
   (agree 4 (by decide)).trans h.stride, (agree 5 (by decide)).trans h.offset,
   (agree 6 (by decide)).trans h.cursor, (agree 7 (by decide)).trans h.count,
   (agree 8 (by decide)).trans h.width, (agree 9 (by decide)).trans h.ibase,
   (agree 10 (by decide)).trans h.hbase, (agree 11 (by decide)).trans h.starbase⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPinsPositive
section
/-! # Signs of the physical pin-handling branches -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Assembly whose returning instructions always contribute sign plus, even along private bit choices. -/
def Code.positive : Code → Bool
  | .call .. | .sign true => false
  | .seq a b | .choose a b | .ifEq _ _ a b | .ifLt _ _ a b => a.positive && b.positive
  | .whileLt _ _ a => a.positive
  | _ => true

private theorem positive_atom {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t : Bank w} {c : Code} {sgn : TeamRAM.Sign} {bs : List Bool} {old : List (Word w)}
    (hn : c.positive = true) (hc : c.isAtom = true)
    (ha : (c.atom pub macros s).advance bs old = some (t,sgn)) : sgn = .plus := by
  cases c <;> simp only [Code.positive, Code.isAtom, Bool.false_eq_true] at hc hn <;> try contradiction
  all_goals simp only [Code.atom] at ha
  case' binary => split at ha
  case' sign b => cases b <;> simp only [Code.positive, Bool.false_eq_true] at hn
  all_goals
    cases bs <;> cases old with
    | nil => simp_all [TeamRAM.Instr.advance]
    | cons a as => cases as <;> simp_all [TeamRAM.Instr.advance]

/-- Every recorded event of positive assembly contributes the multiplicative unit to its path weight. -/
theorem Runs.positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt c} (r : Runs pub macros c s m es t mt) (hn : c.positive = true) :
    ∀ e ∈ es, e.sign = .plus := by
  induction r with
  | atom hc _ ha => simpa using positive_atom hn hc ha
  | seq _ _ a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hn
    exact fun e he => (List.mem_append.mp he).elim (a ha e) (b hb e)
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hn
    have h := ih (by split <;> assumption)
    simp_all [tick, choiceTick]
  | whileDone => simp [tick]
  | whileStep _ _ _ a b =>
    have h := a hn
    have j := b hn
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact (List.mem_append.mp he).elim (h e) (j e)

namespace Pins

/-- All chronological events in the preparation branch have positive sign. The fresh
guess for each index bit contributes unit weight. -/
theorem preparePins_positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} (r : Runs pub macros preparePins s m es t mt) : ∀ e ∈ es, e.sign = .plus :=
  r.positive (by decide)

/-- All chronological events in the live-index equality test contribute unit weight. -/
theorem identityPins_positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} (r : Runs pub macros checkIdentityPins s m es t mt) : ∀ e ∈ es, e.sign = .plus :=
  r.positive (by decide)

end Pins

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACallSetup
section
/-! # Exact ordinary executions for the cell-call directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
  {s : Bank w} {m : Memory w} {f : Frame} {i : ℕ}

private theorem ready_update {d : Reg} (hd : 6 < d.val) (v : Word w) (h : f.Ready i s) :
    f.Ready i (Function.update s d v) := by
  have ne (j : Reg) (hj : j.val ≤ 6) : j ≠ d := by rintro rfl; omega
  simpa only [Frame.Ready, Function.update_of_ne (ne 0 (by decide)),
    Function.update_of_ne (ne 1 (by decide)), Function.update_of_ne (ne 2 (by decide)),
    Function.update_of_ne (ne 3 (by decide)), Function.update_of_ne (ne 4 (by decide)),
    Function.update_of_ne (ne 5 (by decide)), Function.update_of_ne (ne 6 (by decide))] using h

private def frameBank (s : Bank w) (m : Memory w) (pub : Arg → Word w) (d : Reg)
    (field : Word 8) : Bank w :=
  let u := Function.update (Function.update s 62 (pub 0)) 63 (Fin.ofNat _ field.val)
  Function.update (Function.update u 62 (BinaryOp.add.eval (u 62) (u 63))) d
    (m ((pub 0).val + field.val))

private theorem frame_run (d : Reg) (field : Word 8) (fit : (pub 0).val + field.val < 2^w) :
    Runs pub macros (readFrame d 62 63 field) s m
      [tick w, tick w, tick w, loadEvent m ((pub 0).val + field.val)] (frameBank s m pub d field) m := by
  let u := Function.update s 62 (pub 0)
  let v := Function.update u 63 (Fin.ofNat _ field.val : Word w)
  let z := Function.update v 62 (BinaryOp.add.eval (v 62) (v 63))
  have a : Runs pub macros (.publicWord 62 0) s m [tick w] u m := Runs.localStep m rfl rfl
  have b : Runs pub macros (.constant 63 field) u m [tick w] v m := Runs.localStep m rfl rfl
  have c : Runs pub macros (.binary .add 62 62 63) v m [tick w] z m := Runs.localStep m rfl rfl
  have addr : (z 62).val = (pub 0).val + field.val := by
    simp only [z, v, u, Function.update_self, Function.update_of_ne (by decide : (62 : Reg) ≠ 63),
      BinaryOp.eval, Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : field.val < 2^w),
      Nat.mod_eq_of_lt fit]
  have h := Runs.load pub macros d 62 z m
  rw [addr] at h
  exact a.seq (b.seq (c.seq h))

/-- Reading the three physical frame words initializes the entire live register invariant. -/
theorem setup_run (fit : (pub 0).val + 15 < 2^w) :
    ∃ t, Runs pub macros setup s m (setupTrace pub m) t m ∧ (Frame.ofMemory pub m).Ready 0 t := by
  let u₀ := Function.update s 0 (0 : Word w)
  let u₁ := Function.update u₀ 1 (1 : Word w)
  let u₂ := Function.update u₁ 2 (3 : Word w)
  let u₃ := frameBank u₂ m pub 3 0
  let u₄ := frameBank u₃ m pub 4 14
  let u₅ := frameBank u₄ m pub 5 15
  let u₆ := Function.update u₅ 6 (u₅ 0)
  have a : Runs pub macros (.constant 0 0) s m [tick w] u₀ m := Runs.localStep m rfl rfl
  have b : Runs pub macros (.constant 1 1) u₀ m [tick w] u₁ m := Runs.localStep m rfl rfl
  have c : Runs pub macros (.constant 2 3) u₁ m [tick w] u₂ m := Runs.localStep m rfl rfl
  have d := frame_run (s := u₂) (m := m) (macros := macros) 3 0
    (show (pub 0).val + (0 : Word 8).val < 2^w from by change (pub 0).val + 0 < 2^w; omega)
  have e := frame_run (s := u₃) (m := m) (macros := macros) 4 14
    (show (pub 0).val + (14 : Word 8).val < 2^w from by change (pub 0).val + 14 < 2^w; omega)
  have f := frame_run (s := u₄) (m := m) (macros := macros) 5 15 fit
  have g : Runs pub macros (.copy 6 0) u₅ m [tick w] u₆ m := Runs.localStep m rfl rfl
  refine ⟨u₆, a.seq (b.seq (c.seq (d.seq (e.seq (f.seq g))))), ?_⟩
  simp (config := { decide := true }) [Frame.Ready, Frame.ofMemory, u₆, u₅, u₄, u₃, u₂, u₁,
    u₀, frameBank, Nat.mod_eq_of_lt (by omega : 3 < 2^w),
    Nat.mod_eq_of_lt (by omega : 1 < 2^w)]

/-- Multiplication and addition compute the true owner address before the physical load. -/
theorem owner_run (ready : f.Ready i s) (fit : f.address i + 2 < 2 ^ w) :
    ∃ t, Runs pub macros readOwner s m [tick w, tick w, loadEvent m (f.address i)] t m ∧
      f.Ready i t ∧ (t 7).val = f.address i ∧ t 8 = m (f.address i) := by
  let r₁ := Function.update s 7 (BinaryOp.mul.eval (s 6) (s 2))
  let r₂ := Function.update r₁ 7 (BinaryOp.add.eval (r₁ 7) (r₁ 4))
  have a : Runs pub macros (.binary .mul 7 6 2) s m [tick w] r₁ m := Runs.localStep m rfl rfl
  have b : Runs pub macros (.binary .add 7 7 4) r₁ m [tick w] r₂ m := Runs.localStep m rfl rfl
  have hx := ready.2.2.2.2.2.2
  have hy := ready.2.2.1
  have hb := ready.2.2.2.2.1
  have hmul : i * 3 < 2 ^ w := by unfold Frame.address at fit; omega
  have haddr : (r₂ 7).val = f.address i := by
    simp (config := { decide := true }) only [r₂, r₁, BinaryOp.eval, Function.update_self,
      Function.update_of_ne (by decide : (4 : Reg) ≠ 7), Fin.val_add, Fin.val_mul,
      hx, hy, hb, Nat.mod_eq_of_lt hmul]
    exact Nat.mod_eq_of_lt (show f.address i < 2^w by omega)
  have c := Runs.load pub macros 8 7 r₂ m
  rw [haddr] at c
  refine ⟨_, a.seq (b.seq c), ready_update (by decide) _ (ready_update (by decide) _
    (ready_update (by decide) _ ready)), ?_, Function.update_self ..⟩
  simpa (config := { decide := true }) using haddr

/-- The two loads fetch the actual pointer and length in the adjacent columns. -/
theorem args_run (ready : f.Ready i s) (addr : (s 7).val = f.address i)
    (fit : f.address i + 2 < 2 ^ w) :
    ∃ t, Runs pub macros readArgs s m
        [tick w, loadEvent m (f.address i + 1), tick w, loadEvent m (f.address i + 2)] t m ∧
      f.Ready i t ∧ t 9 = m (f.address i + 1) ∧ t 10 = m (f.address i + 2) := by
  let r₁ := Function.update s 7 (BinaryOp.add.eval (s 7) (s 1))
  have h₁ : (r₁ 7).val = f.address i + 1 := by
    simp only [r₁, Function.update_self, BinaryOp.eval, Fin.val_add, addr, ready.2.1,
      Nat.mod_eq_of_lt (by omega : f.address i + 1 < 2^w)]
  let r₂ := Function.update r₁ 9 (m (f.address i + 1))
  let r₃ := Function.update r₂ 7 (BinaryOp.add.eval (r₂ 7) (r₂ 1))
  have hone : (r₁ 1).val = 1 := by simpa (config := { decide := true }) [r₁] using ready.2.1
  have h₃ : (r₃ 7).val = f.address i + 2 := by
    simp (config := { decide := true }) only [r₃, r₂, Function.update_self, BinaryOp.eval, Fin.val_add,
      Function.update_of_ne (by decide : (7 : Reg) ≠ 9), Function.update_of_ne (by decide : (1 : Reg) ≠ 9),
      h₁, hone]
    exact Nat.mod_eq_of_lt fit
  have a : Runs pub macros (.binary .add 7 7 1) s m [tick w] r₁ m := Runs.localStep m rfl rfl
  have b := Runs.load pub macros 9 7 r₁ m
  rw [h₁] at b
  have c : Runs pub macros (.binary .add 7 7 1) r₂ m [tick w] r₃ m := Runs.localStep m rfl rfl
  have d := Runs.load pub macros 10 7 r₃ m
  rw [h₃] at d
  refine ⟨_, a.seq (b.seq (c.seq d)), ready_update (by decide) _
    (ready_update (by decide) _ (ready_update (by decide) _ (ready_update (by decide) _ ready))),
    ?_, Function.update_self ..⟩
  simp (config := { decide := true }) [r₃, r₂]

/-- Incrementing the directory index on a live row does not wrap the machine word. -/
theorem increment_run (ready : f.Ready i s) (lt : i < f.count) :
    ∃ t, Runs pub macros increment s m [tick w] t m ∧ f.Ready (i + 1) t := by
  let t := Function.update s 6 (BinaryOp.add.eval (s 6) (s 1))
  refine ⟨t, Runs.localStep m rfl rfl, ?_⟩
  have fit : i + 1 < 2 ^ w := by
    have h := (s 5).isLt
    rw [ready.2.2.2.2.2.1] at h
    omega
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := ready
  simp (config := { decide := true }) [Frame.Ready, t, BinaryOp.eval, h₀, h₁, h₂, h₃, h₄,
    h₅, Fin.val_add, h₆, Nat.mod_eq_of_lt fit]

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACallInversion
section
/-! # Inverting private call instructions and directory tests -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- A successful structured sequence has a split into its exact component histories. -/
theorem seq_split {a b : Code} {s m es t mt}
    (h : Runs pub macros (.seq a b) s m es t mt) :
    ∃ gs u mu hs, es = gs ++ hs ∧ Runs pub macros a s m gs u mu ∧ Runs pub macros b u mu hs t mt := by
  cases h with
  | atom ha _ _ => cases ha
  | seq first second => exact ⟨_,_,_,_,rfl,first,second⟩

/-- The equality test consumes exactly one tick and runs its actual branch. -/
theorem eq_split {x y : Reg} {a b : Code} {s m es t mt}
    (h : Runs pub macros (.ifEq x y a b) s m es t mt) :
    ∃ gs, es = tick w :: gs ∧ Runs pub macros (if s x = s y then a else b) s m gs t mt := by
  cases h with
  | atom ha _ _ => cases ha
  | ifEq hr => exact ⟨_,rfl,hr⟩

/-- Running the private-call opcode neither writes memory nor alters its bank.
It records exactly one accepting path of the addressed private computation. -/
theorem private_iff {j : Macro} {a l : Reg} {s m es t mt} :
    Runs pub macros (.call j a l) s m es t mt ↔
      let act : TeamTranscript.Action (Word w) := .burst (s a).val (s l).val
      (s a).val + (s l).val ≤ 2^w ∧ t = s ∧ mt = m ∧ ∃ o : Outcome,
        macros j (TeamRAM.previous m act) o.1 = some o.2 ∧
        es = [⟨act, TeamRAM.previous m act, o.1, o.2⟩] := by
  dsimp only
  constructor
  · intro run
    cases run with
    | @atom _ _ _ act t sign bits _ ha hs =>
      simp only [Code.atom, TeamRAM.Instr.action] at ha
      split at ha
      next fits =>
        cases Option.some.inj ha
        simp only [TeamRAM.Instr.advance, Code.atom, TeamRAM.previous, List.length_ofFn,
          ite_true, Option.map_eq_some_iff] at hs
        obtain ⟨o,ho,h⟩ := hs
        cases h
        exact ⟨fits,rfl,rfl,⟨bits,_⟩,ho,rfl⟩
      next => contradiction
  · rintro ⟨fits,rfl,rfl,⟨bits,sign⟩,ho,rfl⟩
    apply Runs.atom rfl
    · simp [Code.atom, TeamRAM.Instr.action, fits]
    · simp [Code.atom, TeamRAM.Instr.advance, TeamRAM.previous] at ho ⊢
      exact ho

/-- For a true guard a returned loop trace splits into one body and its tail. -/
theorem while_next {x y : Reg} {body : Code} {s m es t mt}
    (run : Runs pub macros (.whileLt x y body) s m es t mt) (guard : s x < s y) :
    ∃ gs u mu hs, es = tick w :: (gs ++ hs) ∧ Runs pub macros body s m gs u mu ∧
      Runs pub macros (.whileLt x y body) u mu hs t mt := by
  cases run with
  | atom ha _ _ => cases ha
  | whileDone => contradiction
  | whileStep _ first tail => exact ⟨_,_,_,_,rfl,first,tail⟩

/-- A false guard ends the loop immediately with a single unsigned tick. -/
theorem while_last {x y : Reg} {body : Code} {s m es t mt}
    (run : Runs pub macros (.whileLt x y body) s m es t mt) (guard : ¬ s x < s y) :
    es = [tick w] ∧ t = s ∧ mt = m := by
  cases run with
  | atom ha _ _ => cases ha
  | whileDone => exact ⟨rfl,rfl,rfl⟩
  | whileStep => contradiction

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACallTrace
section
/-!
# Directory traces, multiplicity and cost

One optional path outcome is stored per row. The rows without an owner match
have the unique skipped outcome. The ordinary prefix and the final loop guard
have fixed cost, and only an owned row adds a burst charge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ}

/-- A complete choice of outcomes accepted by the indicated consecutive directory rows. -/
def Frame.Admitted (f : Frame) (m : Memory w) (macros : TeamOpcode.Macros w 8) :
    ℕ → List (Option Outcome) → Prop
  | _, [] => True
  | i, x :: xs => f.Valid m macros i x ∧ f.Admitted m macros (i+1) xs

/-- The complete loop history consists of row traces followed by a final false guard. -/
def Frame.scanTrace (f : Frame) (m : Memory w) :
    ℕ → List (Option Outcome) → List (TeamRAM.Event w)
  | _, [] => [tick w]
  | i, x :: xs => f.rowTrace m i x ++ f.scanTrace m (i+1) xs

/-- Exact cost of one iteration. The owner pays for two address additions, two
directory reads and the native burst call in place of the other teams' no-op. -/
def Frame.rowCost (f : Frame) (m : Memory w) (i : ℕ) : Option Outcome → ℕ
  | none => 7
  | some _ => 11 + (m (f.address i + 2)).val

/-- Sum of the row charges, including the final failed loop test. -/
def Frame.scanCost (f : Frame) (m : Memory w) : ℕ → List (Option Outcome) → ℕ
  | _, [] => 1
  | i, x :: xs => f.rowCost m i x + f.scanCost m (i+1) xs

private theorem trace_append (xs ys : List (TeamRAM.Event w)) :
    traceCost (xs++ys) = traceCost xs + traceCost ys := VPVNP.RAMBuckets.cost_append ..

/-- The native chronological trace incurs the sum of the actual burst and ordinary costs. -/
theorem Frame.traceCost_scan (f : Frame) (m : Memory w) (i : ℕ) (xs : List (Option Outcome)) :
    traceCost (f.scanTrace m i xs) = f.scanCost m i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [scanTrace, scanCost, trace_append, ih]
    congr 1
    cases x <;> simp [rowTrace,rowCost,callEvent,burst,traceCost,VPVNP.RAMBuckets.cost,
      TeamTranscript.Action.extra,tick,loadEvent]
    omega

/-- Exactly sixteen ordinary instructions initialize the scan. -/
theorem traceCost_setup (pub : Arg → Word w) (m : Memory w) : traceCost (setupTrace pub m) = 16 := by
  simp [traceCost, setupTrace, VPVNP.RAMBuckets.cost, TeamTranscript.Action.extra,tick,loadEvent]

/-- Setup followed by the full directory costs sixteen fixed ticks plus the charged scan. -/
theorem Frame.traceCost_directory (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (xs : List (Option Outcome)) :
    traceCost (setupTrace pub m ++ f.scanTrace m 0 xs) = 16 + f.scanCost m 0 xs := by
  rw [trace_append, traceCost_setup, f.traceCost_scan]

/-- Every admitted array of private choices gives a distinct chronological trace.
The ownership comparison fixes the skip/call status at every row. -/
theorem Frame.scanTrace_inj (f : Frame) (m : Memory w) (macros : TeamOpcode.Macros w 8)
    {i : ℕ} {xs ys : List (Option Outcome)}
    (hx : f.Admitted m macros i xs) (hy : f.Admitted m macros i ys)
    (len : xs.length = ys.length) (eq : f.scanTrace m i xs = f.scanTrace m i ys) : xs = ys := by
  induction xs generalizing i ys with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨hx,tx⟩ := hx
      obtain ⟨hy,ty⟩ := hy
      have tailLen : xs.length = ys.length := by simpa using len
      by_cases own : (m (f.address i)).val = f.team
      · rw [Valid, ite_eq_left own] at hx hy
        obtain ⟨u,rfl,_⟩ := hx
        obtain ⟨v,rfl,_⟩ := hy
        simp only [scanTrace, rowTrace, List.cons_append, List.nil_append, List.cons.injEq,
          true_and] at eq
        have h₁ := congrArg TeamRAM.Event.choices eq.1
        have h₂ := congrArg TeamRAM.Event.sign eq.1
        have uv : u = v := Prod.ext h₁ h₂
        exact congrArg₂ List.cons (congrArg some uv) (ih tx ty tailLen eq.2)
      · rw [Valid, ite_eq_right own] at hx hy
        subst x y
        apply congrArg (List.cons none)
        apply ih tx ty tailLen
        exact List.append_cancel_left eq

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACallRow
section
/-!
# Exact private paths at one assigned cell

The owner comparison is made on the actual directory word. Only the selected team
loads the two argument fields. The returned event has exactly the words, choice bits
and sign accepted by private routine zero, and all paths preserve shared memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem owner_guard {f : Frame} {i : ℕ} {s : Bank w} {m : Memory w}
    (ready : f.Ready i s) (owner : s 8 = m (f.address i)) :
    s 3 = s 8 ↔ (m (f.address i)).val = f.team := by
  rw [owner]
  exact ⟨fun e => (congrArg Fin.val e.symm).trans ready.2.2.2.1,
    fun e => Fin.ext (ready.2.2.2.1.trans e.symm)⟩

/-- Each admitted private path at this directory row realizes exactly the indicated
signed burst. A skipped row has a unique ordinary bookkeeping history. -/
theorem row_run {f : Frame} {i : ℕ} {s : Bank w} {m : Memory w}
    (ready : f.Ready i s) (fit : f.address i + 2 < 2^w) (more : i < f.count)
    {result : Option Outcome} (valid : f.Valid m macros i result) :
    ∃ es t, Runs pub macros body s m es t m ∧ f.Ready (i+1) t ∧
      tick w :: es = f.rowTrace m i result := by
  obtain ⟨u,ru,hu,ptr,owner⟩ := owner_run (pub := pub) (macros := macros) (m := m) ready fit
  by_cases own : (m (f.address i)).val = f.team
  · rw [Frame.Valid, ite_eq_left own] at valid
    obtain ⟨o,rfl,span,path⟩ := valid
    obtain ⟨v,rv,hv,base,len⟩ := args_run (pub := pub) (macros := macros) (m := m) hu ptr fit
    have call : Runs pub macros (.call 0 9 10) v m [f.callEvent m i o] v m := by
      apply private_iff.mpr
      rw [base, len]
      exact ⟨span,rfl,rfl,o,path,rfl⟩
    have br := Runs.ifEq (s := u) (m := m) (pub := pub) (macros := macros) (x := 3) (y := 8) (a := .seq readArgs (.call 0 9 10)) (b := .nop)
      (by simpa only [(owner_guard hu owner).2 own, ite_true] using rv.seq call)
    obtain ⟨z,rz,hz⟩ := increment_run (pub := pub) (macros := macros) (m := m) hv more
    exact ⟨_,z,ru.seq (br.seq rz),hz,rfl⟩
  · have hn : u 3 ≠ u 8 := mt (owner_guard hu owner).1 own
    have : result = none := by simpa only [Frame.Valid, own, ite_false] using valid
    subst result
    have nop : Runs pub macros .nop u m [tick w] u m := Runs.localStep m rfl rfl
    have br := Runs.ifEq (s := u) (m := m) (pub := pub) (macros := macros) (x := 3) (y := 8) (a := .seq readArgs (.call 0 9 10)) (b := .nop)
      (by simpa only [hn, ite_false] using nop)
    obtain ⟨z,rz,hz⟩ := increment_run (pub := pub) (macros := macros) (m := m) hu more
    exact ⟨_,z,ru.seq (br.seq rz),hz,rfl⟩

/-- Conversely, every normal return at this row is the history of an admitted private
outcome on the owner's actual interval, or the skip history of a different team. -/
theorem row_decode {f : Frame} {i : ℕ} {s : Bank w} {m : Memory w}
    (ready : f.Ready i s) (fit : f.address i + 2 < 2^w) (more : i < f.count)
    {es t mt} (run : Runs pub macros body s m es t mt) :
    ∃ result, f.Valid m macros i result ∧ f.Ready (i+1) t ∧ mt = m ∧
      tick w :: es = f.rowTrace m i result := by
  obtain ⟨_,_,_,_,rfl,ownerActual,rest⟩ := seq_split run
  obtain ⟨u,ownerRun,hu,ptr,owner⟩ := owner_run (pub := pub) (macros := macros) (m := m) ready fit
  obtain ⟨rfl,rfl,rfl⟩ := ownerRun.unique_of_deterministic (by decide) ownerActual
  obtain ⟨_,after,afterMem,_,rfl,test,inc⟩ := seq_split rest
  obtain ⟨_,rfl,branch⟩ := eq_split test
  by_cases own : (m (f.address i)).val = f.team
  · simp only [(owner_guard hu owner).2 own, ite_true] at branch
    obtain ⟨_,_,_,_,rfl,argsActual,called⟩ := seq_split branch
    obtain ⟨v,argsRun,hv,base,len⟩ := args_run (pub := pub) (macros := macros) (m := m) hu ptr fit
    obtain ⟨rfl,rfl,rfl⟩ := argsRun.unique_of_deterministic (by decide) argsActual
    obtain ⟨span, hAfter, hMem, o,path,rfl⟩ := private_iff.mp called
    subst after afterMem
    obtain ⟨z,incRun,hz⟩ := increment_run (pub := pub) (macros := macros) (m := m) hv more
    obtain ⟨rfl,rfl,rfl⟩ := incRun.unique_of_deterministic (by decide) inc
    refine ⟨some o,?_,hz,rfl,?_⟩
    · rw [Frame.Valid, ite_eq_left own]
      exact ⟨o,rfl,by simpa only [base,len] using span,by simpa only [Frame.burst,base,len] using path⟩
    · simp only [base,len]; rfl
  · have hn : u 3 ≠ u 8 := fun h => own ((owner_guard hu owner).1 h)
    simp only [hn, ite_false] at branch
    have nop : Runs pub macros .nop u m [tick w] u m := Runs.localStep m rfl rfl
    obtain ⟨rfl,rfl,rfl⟩ := nop.unique_of_deterministic (by decide) branch
    obtain ⟨z,incRun,hz⟩ := increment_run (pub := pub) (macros := macros) (m := m) hu more
    obtain ⟨rfl,rfl,rfl⟩ := incRun.unique_of_deterministic (by decide) inc
    exact ⟨none,by simp [Frame.Valid,own],hz,rfl,rfl⟩

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACallProof
section
/-!
# Complete native execution of the owned-cell directory

The fixed assembly loop realizes each accepted private path at each owned cell once.
Its directory and argument words are fetched from live shared memory. Conversely,
a returned loop determines one array of admitted private outcomes and leaves memory
unchanged. Burst interval overflow and private routine rejection are both enforced
by the physical call instruction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem fitRow {f : Frame} (space : f.base + 3*f.count ≤ 2^w) {i : ℕ} (hi : i < f.count) :
    f.address i + 2 < 2^w := by unfold Frame.address; omega

private theorem guard_iff {f : Frame} {i : ℕ} {s : Bank w} (ready : f.Ready i s) :
    s 6 < s 5 ↔ i < f.count := by
  change (s 6).val < (s 5).val ↔ _
  rw [ready.2.2.2.2.2.2, ready.2.2.2.2.2.1]

private theorem loop_run {f : Frame} {i : ℕ} {s : Bank w} {m : Memory w}
    (space : f.base + 3*f.count ≤ 2^w) (ready : f.Ready i s) {xs : List (Option Outcome)}
    (len : i + xs.length = f.count) (valid : f.Admitted m macros i xs) :
    ∃ t, Runs pub macros (.whileLt 6 5 body) s m (f.scanTrace m i xs) t m ∧
      f.Ready f.count t := by
  induction xs generalizing i s with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at len
    exact ⟨s,.whileDone (fun h => (guard_iff ready).1 h |>.ne len),len ▸ ready⟩
  | cons x xs ih =>
    simp only [List.length_cons] at len
    have more : i < f.count := by omega
    obtain ⟨rowValid,tailValid⟩ := valid
    obtain ⟨gs,u,r,hu,he⟩ := row_run (pub := pub) ready (fitRow space more) more rowValid
    obtain ⟨t,tail,ht⟩ := ih hu (by omega) tailValid
    refine ⟨t,?_,ht⟩
    rw [Frame.scanTrace, ← he, List.cons_append]
    exact .whileStep ((guard_iff ready).2 more) r tail

private theorem loop_decode {f : Frame} {i n : ℕ} {s : Bank w} {m : Memory w}
    (space : f.base + 3*f.count ≤ 2^w) (ready : f.Ready i s) (len : i+n=f.count)
    {es t mt} (run : Runs pub macros (.whileLt 6 5 body) s m es t mt) :
    ∃ xs : List (Option Outcome), xs.length = n ∧ f.Admitted m macros i xs ∧
      es = f.scanTrace m i xs ∧ f.Ready f.count t ∧ mt = m := by
  induction n generalizing i s es with
  | zero =>
    simp only [Nat.add_zero] at len
    obtain ⟨he,ht,hm⟩ := while_last run (fun h => (guard_iff ready).1 h |>.ne len)
    exact ⟨[],rfl,trivial,he,ht ▸ len ▸ ready,hm⟩
  | succ n ih =>
    have more : i < f.count := by omega
    obtain ⟨gs,u,mu,hs,rfl,r,tail⟩ := while_next run ((guard_iff ready).2 more)
    obtain ⟨x,hx,hu,hmu,he⟩ := row_decode ready (fitRow space more) more r
    subst mu
    obtain ⟨xs,hlen,hvalid,htail,ht,hm⟩ := ih hu (by omega) tail
    refine ⟨x::xs,by simp [hlen],⟨hx,hvalid⟩,?_,ht,hm⟩
    rw [Frame.scanTrace, ← he, ← htail, List.cons_append]

/-- The physical loop executes any admissible choice of cell macro paths, preserving
memory, and stops with its cursor at the true row count. -/
theorem directory_run {s : Bank w} {m : Memory w}
    (frameFit : (pub 0).val + 15 < 2^w)
    (space : (Frame.ofMemory pub m).base + 3*(Frame.ofMemory pub m).count ≤ 2^w)
    {xs : List (Option Outcome)} (len : xs.length = (Frame.ofMemory pub m).count)
    (valid : (Frame.ofMemory pub m).Admitted m macros 0 xs) :
    ∃ t, Runs pub macros callOwnedCells s m
        (setupTrace pub m ++ (Frame.ofMemory pub m).scanTrace m 0 xs) t m ∧
      (Frame.ofMemory pub m).Ready (Frame.ofMemory pub m).count t := by
  obtain ⟨u,start,hu⟩ := setup_run (s := s) (macros := macros) (m := m) frameFit
  obtain ⟨t,tail,ht⟩ := loop_run (pub := pub) space hu (by simpa only [Nat.zero_add] using len) valid
  exact ⟨t,start.seq tail,ht⟩

/-- Every successful native directory history decodes into one outcome per row.
A different team cannot call an unowned cell or supply guesses on its behalf. -/
theorem directory_decode {s : Bank w} {m : Memory w}
    (frameFit : (pub 0).val + 15 < 2^w)
    (space : (Frame.ofMemory pub m).base + 3*(Frame.ofMemory pub m).count ≤ 2^w)
    {es t mt} (run : Runs pub macros callOwnedCells s m es t mt) :
    ∃ xs : List (Option Outcome), xs.length = (Frame.ofMemory pub m).count ∧
      (Frame.ofMemory pub m).Admitted m macros 0 xs ∧
      es = setupTrace pub m ++ (Frame.ofMemory pub m).scanTrace m 0 xs ∧
      (Frame.ofMemory pub m).Ready (Frame.ofMemory pub m).count t ∧ mt = m := by
  obtain ⟨_,_,_,_,rfl,first,next⟩ := seq_split run
  obtain ⟨u,start,hu⟩ := setup_run (s := s) (macros := macros) (m := m) frameFit
  obtain ⟨rfl,rfl,rfl⟩ := start.unique_of_deterministic (by decide) first
  obtain ⟨xs,len,valid,rfl,ht,hm⟩ := loop_decode space hu (Nat.zero_add _) next
  exact ⟨xs,len,valid,rfl,ht,hm⟩

/-- Native accepting traces of the compiled table correspond one-to-one to the exact
private path outcomes at its owned cells. The input choice tape, fetched addresses,
old words, signs, and chronological order are all retained by the correspondence. -/
theorem execute_directory_iff {s : Bank w} {m : Memory w}
    (frameFit : (pub 0).val + 15 < 2^w)
    (space : (Frame.ofMemory pub m).base + 3*(Frame.ofMemory pub m).count ≤ 2^w)
    {bits es} :
    TeamRAM.execute (callOwnedCells.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      es.map TeamRAM.Event.choices = bits ∧ ∃! xs : List (Option Outcome),
        xs.length = (Frame.ofMemory pub m).count ∧
        (Frame.ofMemory pub m).Admitted m macros 0 xs ∧
        es = setupTrace pub m ++ (Frame.ofMemory pub m).scanTrace m 0 xs := by
  rw [Code.execute_iff_runs (by decide : callOwnedCells.withoutAccept = true)]
  constructor
  · rintro ⟨⟨t,mt,run⟩,hb⟩
    obtain ⟨xs,len,valid,he,_,_⟩ := directory_decode frameFit space run
    refine ⟨hb,xs,⟨len,valid,he⟩,?_⟩
    rintro ys ⟨ly,vy,hy⟩
    exact Frame.scanTrace_inj _ _ _ vy valid (ly.trans len.symm)
      (List.append_cancel_left (hy.symm.trans he))
  · rintro ⟨hb,xs,⟨len,valid,rfl⟩,_⟩
    obtain ⟨t,run,_⟩ := directory_run (s := s) frameFit space len valid
    exact ⟨⟨t,m,run⟩,hb⟩

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACallAccounting
section
/-! # Private path identities, weights and aggregate charges in a cell directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Consecutive directory indices whose recorded owner is the team running the scan. -/
def Frame.ownedRows (f : Frame) (m : Memory w) (i n : ℕ) : List ℕ :=
  (List.range' i n).filter fun j => (m (f.address j)).val = f.team

private theorem scan_charge (f : Frame) (m : Memory w) (macros : TeamOpcode.Macros w 8)
    (i : ℕ) (xs : List (Option Outcome)) (ad : f.Admitted m macros i xs) :
    f.scanCost m i xs = 1 + 7 * xs.length + 4 * (f.ownedRows m i xs.length).length +
      ((f.ownedRows m i xs.length).map (fun j => (m (f.address j + 2)).val)).sum := by
  induction xs generalizing i with
  | nil => simp [Frame.scanCost, Frame.ownedRows]
  | cons x xs ih =>
    obtain ⟨valid, rest⟩ := ad
    rw [Frame.scanCost, ih (i+1) rest]
    by_cases own : (m (f.address i)).val = f.team
    · rw [Frame.Valid, ite_eq_left own] at valid
      obtain ⟨o, rfl, _⟩ := valid
      simp [Frame.rowCost, Frame.ownedRows, List.range'_succ, own]
      omega
    · rw [Frame.Valid, ite_eq_right own] at valid
      subst x
      simp [Frame.rowCost, Frame.ownedRows, List.range'_succ, own]
      omega

/-- All rows cost seven ordinary ticks, with four extra ticks and the argument length
charged at each actual owned row. The setup and the final false guard cost seventeen. -/
theorem Frame.directory_charge (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (macros : TeamOpcode.Macros w 8) (xs : List (Option Outcome)) (ad : f.Admitted m macros 0 xs) :
    traceCost (setupTrace pub m ++ f.scanTrace m 0 xs) =
      17 + 7 * xs.length + 4 * (f.ownedRows m 0 xs.length).length +
        ((f.ownedRows m 0 xs.length).map (fun j => (m (f.address j + 2)).val)).sum := by
  rw [f.traceCost_directory, scan_charge f m macros 0 xs ad]
  omega

/-- The burst instructions recover the complete signed private choice strings,
including zero-bit private paths. -/
def burstOutcome (e : TeamRAM.Event w) : Option Outcome :=
  match e.action with
  | .burst .. => some (e.choices, e.sign)
  | .ordinary .. => none

private theorem scan_bursts (f : Frame) (m : Memory w) (i : ℕ) (xs : List (Option Outcome)) :
    (f.scanTrace m i xs).filterMap burstOutcome = xs.filterMap id := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [Frame.scanTrace, List.filterMap_append, ih]
    cases x <;> rfl

/-- Extracting the native burst records gives exactly the ordered private path outcomes. -/
theorem Frame.directory_bursts (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (xs : List (Option Outcome)) :
    (setupTrace pub m ++ f.scanTrace m 0 xs).filterMap burstOutcome = xs.filterMap id := by
  rw [List.filterMap_append, scan_bursts]
  rfl

private theorem scan_weight (f : Frame) (m : Memory w) (i : ℕ) (xs : List (Option Outcome)) :
    ((f.scanTrace m i xs).map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((xs.filterMap id).map (TeamRAM.Sign.value ∘ Prod.snd)).prod := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [Frame.scanTrace, List.map_append, List.prod_append, ih]
    cases x <;> simp [Frame.rowTrace, tick, loadEvent, Frame.callEvent, TeamRAM.Sign.value]

/-- The entire native history has the product of the private path signs, with multiplicities. -/
theorem Frame.directory_weight (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (xs : List (Option Outcome)) :
    ((setupTrace pub m ++ f.scanTrace m 0 xs).map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((xs.filterMap id).map (TeamRAM.Sign.value ∘ Prod.snd)).prod := by
  rw [List.map_append, List.prod_append, scan_weight]
  change 1 * _ = _
  exact one_mul _

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACallPrivate
section
/-!
# Private cell bytecode at directory call sites

Slot zero runs the three-stack bytecode interpreter on the little-endian bits of
the words fetched at the owned row. Its finite multitape table uses two native
transitions per continuing stack instruction. A directory return retains a
bounded path of this table for every owned row, including zero-weight halts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM TeamPrivateTape TeamPrivateFragment

namespace PrivateCell

/-- One symbol tape per stack of the cell bytecode interpreter. -/
abbrev tapeCount := Fintype.card CellMacro.Port

/-- One bit plane for each of blank, zero and one in the one-hot encoding. -/
abbrev symbolWidth := Fintype.card (Option Bool)

/-- The physical tape numbers of the three stack ports. -/
noncomputable def ports := Fintype.equivFin CellMacro.Port

/-- Blank is distinct from both input digits. -/
noncomputable def alphabet : Alphabet (Option Bool) symbolWidth := Alphabet.ofFintype none

/-- The fixed native table decoding the signed bytecode. -/
noncomputable def table := CellMacro.StackTape.table ports CellMacro.code CellMacro.negative

/-- The interpreter starts at fetch with all guards passing and positive sign. -/
def start : CellMacro.StackTape.Control CellMacro.State tapeCount :=
  .ready (⟨true, false⟩, .fetch)

/-- The native clock pays twice the stack budget bound on the serialized word interval. -/
def fuel (w len : ℕ) := 2 * (5 * (len * w) + 2)

/-- A path accepted by the private compiler with these fixed tape dimensions. -/
abbrev CompilerPath (w : ℕ) :=
  TeamPrivateClock.Path (CellMacro.StackTape.Control CellMacro.State tapeCount)
    (Option Bool) tapeCount symbolWidth w

/-- The bit planes installed at native entry for a given RAM burst. -/
noncomputable def initial {w : ℕ} (words : List (Word w)) :=
  tracks alphabet (input alphabet.blank some (ports .stream) (TeamPrivateCall.inputBits words))

/-- Signed replay of the private routine on the words delivered by the call opcode. -/
noncomputable def interpret {w : ℕ} (words : List (Word w)) (bits : List Bool) : Option TeamRAM.Sign :=
  (TeamPrivateCall.evaluate (trackTable alphabet table) (fuel w words.length) start
    (initial words) bits).map fun result => TeamPrivateCall.sign result.1

/-- Install the cell validator in slot zero of the RAM's private routines. -/
noncomputable def install {w : ℕ} (routines : TeamOpcode.Macros w 8) : TeamOpcode.Macros w 8 :=
  Function.update routines 0 interpret

/-- On a burst of its declared length, the installed opcode is precisely the
finite-alphabet call with the clock computed from the actual width and length. -/
theorem advance {w : ℕ} {S : Type*} (a : Word w) (len : ℕ) (next : S)
    (words : List (Word w)) (bits : List Bool) :
    (TeamRAM.Instr.call a len interpret next).advance bits words =
      (TeamPrivateCall.call alphabet some (ports .stream) table start (fuel w len)
        a len next).advance bits words := by
  by_cases h : words.length = len <;>
    simp [TeamRAM.Instr.advance, TeamPrivateCall.call, interpret, initial, h]

/-- Slot zero returns exactly the sign of a native path on the supplied words. -/
theorem interpret_iff {w : ℕ} (words : List (Word w)) (bits : List Bool) (s : TeamRAM.Sign) :
    interpret words bits = some s ↔ ∃ t < fuel w words.length, ∃ o u,
      TeamPrivateFragment.Run (trackTable alphabet table) t start (initial words) bits o u ∧
        TeamPrivateCall.sign o = s := by
  have spec := TeamPrivateCall.call_advance_iff alphabet some (ports .stream) table start
    (fuel w words.length) (0 : Word w) words.length () words bits s
  rw [← advance] at spec
  simpa [TeamRAM.Instr.advance, initial] using spec

/-- On a burst containing a complete bytecode stream the native clock suffices
for all branches and the native signed multiplicity is the bytecode value. -/
theorem bytecode_value {w : ℕ} (words : List (Word w)) (ops : List CellMacro.Op)
    (encoding : TeamPrivateCall.inputBits words = CellMacro.stream ops) :
    TeamPrivateValue.Stops (trackTable alphabet table) (fuel w words.length) start (initial words) ∧
      paths (trackTable alphabet table) (fuel w words.length) start (initial words) =
        CellMacro.value ops ⟨true, false⟩ [] := by
  let clock := 5 * (words.length * w) + 2
  have budget : CellMacro.budget ops ≤ clock := by
    simpa only [← encoding, TeamPrivateCall.inputBits_length] using CellMacro.budget_le ops
  have vm := CellMacro.execute ops ⟨true, false⟩ [] clock budget
  let ts := input (none : Option Bool) some (ports .stream) (TeamPrivateCall.inputBits words)
  have stack : CellMacro.StackTape.values ports ts = CellMacro.bank (CellMacro.stream ops) [] [] := by
    rw [CellMacro.StackTape.values_input, encoding]
    funext k
    cases k <;> simp [CellMacro.bank]
  have sim := CellMacro.StackTape.simulation ports CellMacro.code CellMacro.negative clock
    (⟨true, false⟩, .fetch) ts
  rw [stack] at sim
  exact ⟨(TeamPrivateValue.track_stops_iff ..).2 (sim.1.2 vm.1),
    (track_paths alphabet table _ start ts).trans (sim.2.trans vm.2)⟩

end PrivateCell

variable {w : ℕ}

/-- A path starts on the increasing-address burst of its own directory row. -/
structure Frame.PrivatePath (f : Frame) (m : Memory w) (i : ℕ) where
  /-- Native transitions before the final halt check. -/
  time : ℕ
  /-- Time must leave one clock tick for that check. -/
  within : time < PrivateCell.fuel w (m (f.address i + 2)).val
  /-- Exact choices of this path, including guesses with equal successor states. -/
  choices : List Bool
  /-- Rejection or a signed accepting halt. -/
  sign : Option Bool
  /-- The binary tracks at the halt. -/
  finalTapes : Fin (PrivateCell.tapeCount * PrivateCell.symbolWidth) → Track
  /-- Execution of the fixed cell table on this row's live argument words. -/
  run : TeamPrivateFragment.Run (trackTable PrivateCell.alphabet PrivateCell.table) time
    PrivateCell.start (PrivateCell.initial (TeamRAM.previous m (f.burst m i))) choices sign finalTapes

/-- A native choice string fixes the running time, return sign and final tape state. -/
theorem unique_run {Q : Type*} {d : ℕ} {P : Table Q d} {t n q bs o u}
    (a : Run P n q t bs o u) {n' o' u'} (b : Run P n' q t bs o' u') :
    n = n' ∧ o = o' ∧ u = u' := by
  induction a generalizing n' o' u' with
  | stop h =>
    cases b <;> rename_i h' <;> simp_all
  | one h _ ih =>
    cases b with
    | stop h' => simp_all
    | one h' b =>
      rw [h] at h'
      cases h'
      exact (ih b).imp_left (congrArg Nat.succ)
    | two _ h' _ => simp_all
  | two bit h _ ih =>
    cases b with
    | one h' _ => simp_all
    | two _ h' b =>
      rw [h] at h'
      cases h'
      exact (ih b).imp_left (congrArg Nat.succ)

/-- Fixing the private choice string fixes the native time, signed halt and final tapes. -/
theorem Frame.PrivatePath.eq_of_choices {w : ℕ} {f : Frame} {m : Memory w} {i : ℕ}
    (a b : f.PrivatePath m i) (h : a.choices = b.choices) : a = b := by
  obtain ⟨n, hn, bs, o, u, ha⟩ := a
  obtain ⟨n', hn', bs', o', u', hb⟩ := b
  change bs = bs' at h
  subst bs'
  obtain ⟨rfl, rfl, rfl⟩ := unique_run ha hb
  rfl

/-- The exact private event payload recorded by the outer RAM. -/
def Frame.PrivatePath.outcome {f : Frame} {m : Memory w} {i : ℕ} (p : f.PrivatePath m i) : Outcome :=
  (p.choices, TeamPrivateCall.sign p.sign)

/-- The native path, with its read words, is also a replayable path of the
private two-tape compiler and carries its elementary replay cost. -/
noncomputable def Frame.PrivatePath.toPath {f : Frame} {m : Memory w} {i : ℕ}
    (p : f.PrivatePath m i) : PrivateCell.CompilerPath w :=
  ⟨PrivateCell.alphabet, some, PrivateCell.ports .stream, PrivateCell.table, PrivateCell.start,
    TeamRAM.previous m (f.burst m i), p.time, p.choices, p.sign, p.finalTapes, p.run⟩

/-- An owned row needs a fitting interval and a typed private execution on precisely
that interval. A nonowner skips the row. -/
theorem Frame.valid_private_iff (f : Frame) (m : Memory w) (routines : TeamOpcode.Macros w 8)
    (i : ℕ) (x : Option Outcome) :
    f.Valid m (PrivateCell.install routines) i x ↔
      if (m (f.address i)).val = f.team then
        (m (f.address i + 1)).val + (m (f.address i + 2)).val ≤ 2^w ∧
          ∃ p : f.PrivatePath m i, x = some p.outcome
      else x = none := by
  unfold Valid
  split
  · have len : (TeamRAM.previous m (f.burst m i)).length = (m (f.address i + 2)).val := by
      simp [burst, TeamRAM.previous]
    simp only [PrivateCell.install, Function.update_self, PrivateCell.interpret_iff, len]
    constructor
    · rintro ⟨⟨bits, s⟩, rfl, fits, t, ht, o, u, hr, hs⟩
      exact ⟨fits, ⟨t, ht, bits, o, u, hr⟩, congrArg (fun z => some (bits, z)) hs.symm⟩
    · rintro ⟨fits, p, rfl⟩
      exact ⟨p.outcome, rfl, fits, p.time, p.within, p.sign, p.finalTapes, p.run, rfl⟩
  · rfl

/-- Consecutive rows carry their own path types. Only the owning team can
construct a call, and a skipped row carries no private choices. -/
inductive Frame.PrivatePaths (f : Frame) (m : Memory w) : ℕ → List (Option Outcome) → Type
  | nil (i : ℕ) : f.PrivatePaths m i []
  | skip {i xs} (other : (m (f.address i)).val ≠ f.team) (tail : f.PrivatePaths m (i+1) xs) :
      f.PrivatePaths m i (none :: xs)
  | call {i xs} (owner : (m (f.address i)).val = f.team)
      (fits : (m (f.address i + 1)).val + (m (f.address i + 2)).val ≤ 2^w)
      (path : f.PrivatePath m i) (tail : f.PrivatePaths m (i+1) xs) :
      f.PrivatePaths m i (some path.outcome :: xs)

private theorem privatePaths_heq {w : ℕ} {f : Frame} {m : Memory w} {i : ℕ} {xs ys}
    (p : f.PrivatePaths m i xs) (q : f.PrivatePaths m i ys) (h : xs = ys) : HEq p q := by
  induction p generalizing ys with
  | nil =>
    cases q with
    | nil => rfl
    | skip | call => cases h
  | skip other tail ih =>
    cases q with
    | nil | call => cases h
    | skip _ tail' =>
      obtain ⟨_, he⟩ := List.cons.inj h
      cases he
      cases eq_of_heq (ih tail' rfl)
      rfl
  | call owner fits p tail ih =>
    cases q with
    | nil | skip => cases h
    | call _ _ p' tail' =>
      obtain ⟨he, htail⟩ := List.cons.inj h
      have hp := p.eq_of_choices p' (congrArg Prod.fst (Option.some.inj he))
      subst p'
      cases htail
      cases eq_of_heq (ih tail' rfl)
      rfl

/-- An outcome list fixes every private path, so typed replay introduces no multiplicity. -/
instance {w : ℕ} {f : Frame} {m : Memory w} {i : ℕ} {xs} : Subsingleton (f.PrivatePaths m i xs) :=
  ⟨fun p q => eq_of_heq (privatePaths_heq p q rfl)⟩

/-- The owned rows yield the list of private compiler paths in call order. -/
noncomputable def Frame.PrivatePaths.calls {f : Frame} {m : Memory w} {i : ℕ} {xs} :
    f.PrivatePaths m i xs → List (PrivateCell.CompilerPath w)
  | .nil _ => []
  | .skip _ tail => tail.calls
  | .call _ _ p tail => p.toPath :: tail.calls

/-- The replayable paths have exactly the payloads of the owned rows. -/
theorem Frame.PrivatePaths.calls_outcomes {f : Frame} {m : Memory w} {i : ℕ} {xs}
    (ps : f.PrivatePaths m i xs) :
    ps.calls.map (fun p => (p.choices, TeamPrivateCall.sign p.sign)) = xs.filterMap id := by
  induction ps with
  | nil => rfl
  | skip _ _ ih => exact ih
  | call _ _ p _ ih => exact congrArg (List.cons p.outcome) ih

/-- Directory admission at any starting index is equivalent to a row-indexed
list of paths of the actual native table. -/
theorem Frame.admitted_private_iff (f : Frame) (m : Memory w) (routines : TeamOpcode.Macros w 8)
    (i : ℕ) (xs : List (Option Outcome)) :
    f.Admitted m (PrivateCell.install routines) i xs ↔ Nonempty (f.PrivatePaths m i xs) := by
  induction xs generalizing i with
  | nil => exact ⟨fun _ => ⟨.nil i⟩, fun _ => trivial⟩
  | cons x xs ih =>
    rw [Admitted, f.valid_private_iff, ih]
    constructor
    · rintro ⟨valid, ⟨tail⟩⟩
      split at valid
      · rename_i owner
        obtain ⟨fits, p, rfl⟩ := valid
        exact ⟨.call owner fits p tail⟩
      · rename_i other
        subst x
        exact ⟨.skip other tail⟩
    · rintro ⟨ps⟩
      cases ps with
      | skip other tail => exact ⟨by simp [other], ⟨tail⟩⟩
      | call owner fits p tail => exact ⟨by simpa only [owner, ite_true] using And.intro fits ⟨p, rfl⟩, ⟨tail⟩⟩

/-- The native directory executable returns exactly the event histories of these
row-indexed paths on the live argument words. -/
theorem execute_private_directory_iff {pub : Arg → Word w} (routines : TeamOpcode.Macros w 8)
    {s : Bank w} {m : Memory w} (frameFit : (pub 0).val + 15 < 2^w)
    (space : (Frame.ofMemory pub m).base + 3*(Frame.ofMemory pub m).count ≤ 2^w) {bits es} :
    TeamRAM.execute (callOwnedCells.program.fetch pub (PrivateCell.install routines)) ⟨0,s⟩ m bits = some es ↔
      es.map TeamRAM.Event.choices = bits ∧ ∃! xs : List (Option Outcome),
        xs.length = (Frame.ofMemory pub m).count ∧ Nonempty ((Frame.ofMemory pub m).PrivatePaths m 0 xs) ∧
        es = setupTrace pub m ++ (Frame.ofMemory pub m).scanTrace m 0 xs := by
  simpa only [Frame.admitted_private_iff] using
    (execute_directory_iff (s := s) (macros := PrivateCell.install routines) (bits := bits) (es := es) frameFit space)

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACallProduct
section
/-! # Summing the actual signed paths at owned cells

The finite choice set of a private routine supplies one factor per owned row.
The full instruction trace is injective in those choices. Thus the sum of the
products of the signs over distinct complete RAM histories is the product of
the individual private path sums.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ}

/-- An optional row outcome contributes one for a skipped cell, and its returned sign otherwise. -/
def outcomeValue : Option Outcome → ℤ
  | none => 1
  | some o => o.2.value

/-- Give a list a head element while keeping both factors recoverable. -/
private def prependEmb {α : Type*} : α × List α ↪ List α :=
  ⟨fun (x,xs) => x :: xs, fun ⟨_,_⟩ ⟨_,_⟩ e => Prod.ext (List.cons.inj e).1 (List.cons.inj e).2⟩

private theorem prepend_apply {α : Type*} (x : α) (xs : List α) : prependEmb (x,xs) = x::xs := rfl

/-- Cartesian products of the independent, row-indexed choices. -/
def rowProducts (rows : ℕ → Finset (Option Outcome)) : ℕ → ℕ → Finset (List (Option Outcome))
  | _, 0 => {[]}
  | i, n+1 => (rows i ×ˢ rowProducts rows (i+1) n).map prependEmb

/-- Choices for this row come from the installed macro on its actual arguments. -/
def Frame.rowOptions (f : Frame) (m : Memory w) (choices : List (Word w) → Finset Outcome)
    (i : ℕ) : Finset (Option Outcome) :=
  if (m (f.address i)).val = f.team then
    if (m (f.address i+1)).val + (m (f.address i+2)).val ≤ 2^w then
      (choices (TeamRAM.previous m (f.burst m i))).map ⟨some, Option.some_injective _⟩
    else ∅
  else {none}

private theorem row_mem {f : Frame} {m : Memory w} {choices : List (Word w) → Finset Outcome}
    {macros : TeamOpcode.Macros w 8} (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (i : ℕ) (x : Option Outcome) : x ∈ f.rowOptions m choices i ↔ f.Valid m macros i x := by
  unfold Frame.rowOptions Frame.Valid
  split
  · split
    · rename_i fits
      cases x <;> simp [spec,fits,eq_comm]
    · simp_all
  · simp

/-- The product enumeration gives all and only the native row outcomes for the chosen interval. -/
theorem Frame.mem_rowProducts {f : Frame} {m : Memory w} {choices : List (Word w) → Finset Outcome}
    {macros : TeamOpcode.Macros w 8} (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (i n : ℕ) (xs : List (Option Outcome)) :
    xs ∈ rowProducts (f.rowOptions m choices) i n ↔ xs.length = n ∧ f.Admitted m macros i xs := by
  induction n generalizing i xs with
  | zero =>
    cases xs <;> simp [rowProducts,Admitted]
  | succ n ih =>
    cases xs <;> simp [rowProducts, prepend_apply, Finset.mem_product, row_mem spec, ih,
      Admitted, and_left_comm, and_assoc, and_comm]

/-- The sum of the products factors as the product of the row sums. -/
theorem sum_rowProducts (rows : ℕ → Finset (Option Outcome)) (i n : ℕ) :
    ∑ xs ∈ rowProducts rows i n, (xs.map outcomeValue).prod =
      ((List.range' i n).map fun j => ∑ x ∈ rows j, outcomeValue x).prod := by
  induction n generalizing i with
  | zero => simp [rowProducts]
  | succ n ih =>
    simp only [rowProducts, Finset.sum_map, prepend_apply,
      Finset.sum_product, List.map_cons, List.prod_cons, ← Finset.mul_sum, ih,
      ← Finset.sum_mul, List.range'_succ]

/-- Enumerate the actual chronological directory traces as a finite set. -/
noncomputable def Frame.histories (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (choices : List (Word w) → Finset Outcome) : Finset (List (TeamRAM.Event w)) := by
  classical
  exact (rowProducts (f.rowOptions m choices) 0 f.count).image
    (fun xs => setupTrace pub m ++ f.scanTrace m 0 xs)

/-- These finite histories are precisely the accepting executions of the actual directory,
including the exact input choice tape. -/
theorem Frame.mem_histories {pub : Arg → Word w} {m : Memory w} {s : Bank w}
    {choices : List (Word w) → Finset Outcome} {macros : TeamOpcode.Macros w 8}
    (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w)
    (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (es : List (TeamRAM.Event w)) :
    es ∈ (Frame.ofMemory pub m).histories pub m choices ↔
      TeamRAM.execute (callOwnedCells.program.fetch pub macros) ⟨0,s⟩ m
        (es.map TeamRAM.Event.choices) = some es := by
  classical
  rw [histories, Finset.mem_image, execute_directory_iff frameFit room, and_iff_right rfl]
  constructor
  · rintro ⟨xs,hx,rfl⟩
    obtain ⟨len,ad⟩ := (mem_rowProducts spec ..).1 hx
    refine ⟨xs,⟨len,ad,rfl⟩,?_⟩
    rintro ys ⟨ly,ay,eq⟩
    exact scanTrace_inj _ _ _ ay ad (ly.trans len.symm) (List.append_cancel_left eq.symm)
  · rintro ⟨xs,⟨len,ad,he⟩,_⟩
    exact ⟨xs,(mem_rowProducts spec ..).2 ⟨len,ad⟩,he.symm⟩

private theorem opt_prod (xs : List (Option Outcome)) :
    ((xs.filterMap id).map (TeamRAM.Sign.value ∘ Prod.snd)).prod = (xs.map outcomeValue).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [outcomeValue] at ih ⊢ <;> first | exact ih | exact Or.inl ih

/-- The sum of actual native history weights is exactly the product of the per-row
path sums, with the canonical unit value on skipped cells. -/
theorem Frame.sum_histories {pub : Arg → Word w} {f : Frame} {m : Memory w}
    {choices : List (Word w) → Finset Outcome} {macros : TeamOpcode.Macros w 8}
    (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2) :
    ∑ es ∈ f.histories pub m choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((List.range' 0 f.count).map fun i => ∑ x ∈ f.rowOptions m choices i, outcomeValue x).prod := by
  classical
  rw [histories, Finset.sum_image]
  · simp_rw [directory_weight, opt_prod]
    exact sum_rowProducts ..
  · intro x hx y hy e
    have a := (mem_rowProducts spec ..).1 hx
    have b := (mem_rowProducts spec ..).1 hy
    exact scanTrace_inj _ _ _ a.2 b.2 (a.1.trans b.1.symm) (List.append_cancel_left e)

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end
