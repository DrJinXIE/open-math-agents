-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0250
import OAI.Fused.B0239
import OAI.Fused.B0222
import Mathlib.Data.Nat.Choose.Basic
import OAI.Fused.B0251x1
import OAI.Fused.B0208

-- SOURCE OAI.Computability.BorderVNP.RoutingISATableProof
section
/-! # Execution and total cost of the fixed public routing schedule

The word program constructs its entire schedule from descriptor lengths. Every
intermediate addition, multiplication, and division is justified from the input
layout. No step iterates over the represented wire bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The physical straight-line and loop code computes the exact four table images.
Its tick cost is linear in the number of descriptors plus cubic in the number of teams. -/
theorem scheduleTable_image {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : TableLayout) (row : ℕ → TableRow)
    (al : l.Allocated w) (fit : l.RowsFit w row) (frame : (pub 0).val = l.frame)
    (loaded : l.frameFields (readings m)) (records : l.recordsMatch row (readings m)) :
    BoundedRun pub macros scheduleTable s m (256*((l.teams+1)^3+l.count+1))
      (fun z => l.ready z ∧ l.Image row (readings m) z.mem) := by
  let N := l.teams
  let M := readings m
  let P (z : NatState) := l.ready z ∧ l.Image row M z.mem
  let ic := l.count*(tabulateInterval.slots+1)+2
  let oc := 128*(N+1)^3
  have post (u : Bank w) (mu : Memory w) (h : l.ready (.ofWords u mu) ∧ l.IntervalImage row M l.count (readings mu)) :
      BoundedRun pub macros offsetPass u mu oc P := by
    have rr := offsetPass_image pub macros l row u mu al fit h.1 h.2.widths
    apply rr.mono le_rfl
    rintro z ⟨ready,off,used,out⟩
    refine ⟨ready, ⟨?_, ?_, off, used, ?_⟩⟩
    · intro k hk
      have inside := l.contains_offset (a := .widths) hk
      exact (out _ (al.separate .widths .offsets _ (by decide) inside)
        (al.separate .widths .used _ (by decide) inside)).trans (h.2.widths k hk)
    · intro j hj
      have inside := l.contains_offset (a := .ordinals) hj
      exact (out _ (al.separate .ordinals .offsets _ (by decide) inside)
        (al.separate .ordinals .used _ (by decide) inside)).trans (h.2.ordinals j hj)
    · intro x hw ho hf hu
      exact (out x hf hu).trans (h.2.outside x hw ho)
  have middle (u : Bank w) (mu : Memory w)
      (h : l.ready (.ofWords u mu) ∧ readings mu = zeroPrefix l.widths (N^2) M) :
      BoundedRun pub macros (.seq intervalPass offsetPass) u mu (ic+oc) P :=
    (run_intervalPass pub macros l row al fit M records u mu h.1
      (h.2 ▸ intervalImage_cleared l row M)).seq post
  have init := (run_tableSetup pub macros s m l al frame loaded).seq
    (b := .seq clearPairWidths (.seq intervalPass offsetPass)) (Q := P)
    (t := (4*N^2+2)+(ic+oc)) (fun u mu h =>
      (run_clearPairWidths pub macros l al u mu h.1).seq (fun t mt h' =>
        middle t mt ⟨h'.1,h'.2.trans (congrArg (zeroPrefix l.widths (N^2)) h.2)⟩))
  apply init.mono _ (fun _ h => h)
  have hsetup : tableSetup.slots ≤ 128 := by decide
  have hinterval : tabulateInterval.slots+1 ≤ 128 := by decide
  dsimp only [ic,oc,N]
  nlinarith only [hsetup, Nat.mul_le_mul_left l.count hinterval, Nat.zero_le (l.teams^3),
    Nat.zero_le (l.teams^2), Nat.zero_le l.teams, Nat.zero_le l.count]

/-- Running the emitted finite team opcode table from PC zero accepts on its genuine
chronological memory trace. Each step consumes no guess and contributes sign plus.
Every read and overwritten old word is consistent with the original memory. -/
theorem scheduleTable_execute {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : TableLayout) (row : ℕ → TableRow)
    (al : l.Allocated w) (fit : l.RowsFit w row) (frame : (pub 0).val = l.frame)
    (loaded : l.frameFields (readings m)) (records : l.recordsMatch row (readings m)) :
    ∃ es t mt, Runs pub macros scheduleTable s m es t mt ∧
      TeamRAM.execute (scheduleTable.program.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es ∧
      TeamRAM.Correct m es ∧ (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus) ∧
      traceCost es ≤ 256*((l.teams+1)^3+l.count+1) ∧ l.Image row (readings m) (readings mt) ∧
      AddressTables al.teamCount (l.widthMatrix row) (readings pub) (readings mt) := by
  obtain ⟨es,t,mt,run,cost,_,image⟩ := scheduleTable_image pub macros s m l row al fit frame loaded records
  have exec := run.execute
  exact ⟨es,t,mt,run,exec,(TeamRAM.execute_spec exec).2.1,run.unsigned_events scheduleTable_unsigned,
    cost,image,image.addressTables al _ frame loaded⟩

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeSharedRows
section
/-! # Shared routing intervals for distinct symbol groups

Each unordered distinct pair of symbols gets one descriptor, with a separate
ordered address at each endpoint. The two addresses remain distinct when
both groups belong to the same team. Previously emitted data rows stay at
the beginning of the same seven-word buffer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Layout supplied by the public declaration, group-assignment and data passes. -/
structure Layout where
  /-- Common frame address. -/
  frame : ℕ
  /-- Alphabet size at the chosen coordinate. -/
  groups : ℕ
  /-- Number of cube coordinates. -/
  axes : ℕ
  /-- The chosen coordinate. -/
  axis : ℕ
  /-- Header of the declaration block. -/
  header : ℕ
  /-- Address of the declared crossing widths. -/
  lengths : ℕ
  /-- Fixed selector width of each distinct group pair. -/
  selectors : ℕ
  /-- Address of the symbol-to-team array. -/
  owners : ℕ
  /-- Base of the ordered endpoint buffers. -/
  banks : ℕ
  /-- Fixed spacing between successive endpoint buffers. -/
  stride : ℕ
  /-- The seven-word transmission array. -/
  records : ℕ
  /-- Count of data records at the beginning of the array. -/
  dataCount : ℕ

/-- Public, ordered endpoint view of the shared list. -/
def Layout.view (l : Layout) (s t : ℕ) := l.banks + l.stride*(s*l.groups+t)

/-- The crossing width read from the declared row at the chosen coordinate. -/
def Layout.crossWidth (l : Layout) (m : ℕ → ℕ) (s t : ℕ) :=
  m (l.lengths+(s*l.groups+t)*l.axes+l.axis)

/-- All seven words in the actual shared record. Its kind and source-base fields are zero. -/
def Layout.row (l : Layout) (m : ℕ → ℕ) (s t : ℕ) : Fin 7 → ℕ :=
  ![0,m (l.owners+s),m (l.owners+t),l.selectors+l.crossWidth m s t,0,l.view s t,l.view t s]

/-- Count of completed rows before visiting ordered inner index `s` in outer group `t`. -/
def Layout.rowIndex (l : Layout) (s t : ℕ) := l.dataCount + t.choose 2 + s

/-- Base word address of an output record. -/
def Layout.address (l : Layout) (i : ℕ) := l.records+7*i

/-- Seven actual scalar word stores for a descriptor. -/
def writeRow (m : ℕ → ℕ) (a : ℕ) (f : Fin 7 → ℕ) : ℕ → ℕ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update m a (f 0)) (a+1) (f 1)) (a+2) (f 2)) (a+3) (f 3))
    (a+4) (f 4)) (a+5) (f 5)) (a+6) (f 6)

/-- Read back any of the seven words after the native store sequence. -/
theorem writeRow_inside (m : ℕ → ℕ) (a : ℕ) (f : Fin 7 → ℕ) (j : Fin 7) :
    writeRow m a f (a+j.val) = f j := by
  fin_cases j <;> simp [writeRow]

/-- The store sequence changes no memory outside its single output record. -/
theorem writeRow_outside (m : ℕ → ℕ) (a : ℕ) (f : Fin 7 → ℕ) (x : ℕ) (h : x < a ∨ a+7 ≤ x) :
    writeRow m a f x = m x := by
  unfold writeRow
  repeat rw [Function.update_of_ne (by omega)]

/-- Persistent frame registers throughout emission. -/
def Layout.regValue (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 7 | 3 => l.groups | 4 => l.axes | 5 => l.axis | 6 => l.owners
  | 7 => l.lengths | 8 => l.selectors | 9 => l.banks | 10 => l.stride | 11 => l.records
  | 12 => l.dataCount | _ => 0

/-- Public setup fields are resident in registers zero through twelve. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  ∀ j : Reg, j.val ≤ 12 → z.reg j = l.regValue j.val

/-- Scratch-only row operations preserve the loaded frame. -/
theorem Layout.Ready.fixed {l : Layout} {z : NatState} (h : l.Ready z)
    {c : Code} (hc : c.protects 13 = true) (pub : Arg → ℕ) : l.Ready (c.fixedEval pub z) :=
  fun j hj => (c.fixedEval_protected pub z hc j (by omega)).trans (h j hj)

/-- Square addresses and the extent of the compact descriptor array fit the word size.
Input words are outside the output region. The view stride covers every declared list. -/
structure Layout.Fits (l : Layout) (w : ℕ) (before : ℕ → ℕ) : Prop where
  /-- Frame and the secondary declaration header are addressable. -/
  headers : l.frame+86 < 2^w ∧ l.header+6 < 2^w
  /-- Group count fits the outer loop counter. -/
  groupFit : l.groups < 2^w
  /-- The chosen axis is a legal coordinate. -/
  axisFit : l.axis < l.axes
  /-- Numeric pair indices fit. -/
  square : l.groups^2 < 2^w
  /-- The entire declared width matrix is addressable. -/
  lengthsFit : l.lengths+l.groups^2*l.axes ≤ 2^w
  /-- The group-owner map is addressable. -/
  ownersFit : l.owners+l.groups ≤ 2^w
  /-- The width of one shared list fits and does not exceed its reserved stride. -/
  widthFit : ∀ t < l.groups, ∀ s < t, l.selectors + l.crossWidth before s t ≤ l.stride
  /-- Each possible ordered endpoint buffer is addressable. -/
  viewsFit : l.banks+l.stride*l.groups^2 ≤ 2^w
  /-- Output record count and byte extent. -/
  countFit : l.dataCount+l.groups.choose 2 < 2^w
  /-- Seven consecutive words are reserved for every data and shared row. -/
  recordsFit : l.address (l.dataCount+l.groups.choose 2) ≤ 2^w
  /-- All width, owner and frame words needed during emission are outside the output records. -/
  separate : ∀ t < l.groups, ∀ s < t, ∀ x ∈ [l.owners+s,l.owners+t,l.lengths+(s*l.groups+t)*l.axes+l.axis,l.frame+13],
    x < l.address l.dataCount ∨ l.address (l.dataCount+l.groups.choose 2) ≤ x

/-- Every completed output row is correct and addresses outside the completed prefix
retain their original values, including the input data records. -/
structure Layout.Image (l : Layout) (before : ℕ → ℕ) (next : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The seven actual fields of each completed pair. -/
  rows : ∀ t < l.groups, ∀ s < t, l.rowIndex s t < next → ∀ j : Fin 7,
    mem (l.address (l.rowIndex s t)+j.val) = l.row before s t j
  /-- All words outside the completed interval. -/
  outside : ∀ x, x < l.address l.dataCount ∨ l.address next ≤ x → mem x = before x

/-- Triangular numbering reserves precisely the distinct symbol pairs before each outer group. -/
theorem choose_succ_two (t : ℕ) : (t+1).choose 2 = t.choose 2 + t := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

/-- Distinct oriented pairs occupy distinct compact descriptor indices. -/
theorem Layout.rowIndex_inj {l : Layout} {s t s' t' : ℕ} (hs : s < t) (hs' : s' < t')
    (he : l.rowIndex s t = l.rowIndex s' t') : s = s' ∧ t = t' := by
  dsimp [rowIndex] at he
  have ht : t = t' := by
    rcases lt_trichotomy t t' with h | h | h
    · have hh := Nat.choose_le_choose 2 h
      rw [choose_succ_two] at hh
      omega
    · exact h
    · have hh := Nat.choose_le_choose 2 h
      rw [choose_succ_two] at hh
      omega
  subst t'
  exact ⟨by omega,rfl⟩

/-- Completed rows and outside words remain exact after emitting the next pair. -/
theorem Layout.Image.step {l : Layout} {before mem : ℕ → ℕ} {s t : ℕ} (ht : t < l.groups) (hs : s < t)
    (h : l.Image before (l.rowIndex s t) mem) :
    l.Image before (l.rowIndex s t+1) (writeRow mem (l.address (l.rowIndex s t)) (l.row before s t)) := by
  constructor
  · intro t' _ s' hs' hnext j
    by_cases he : l.rowIndex s' t' = l.rowIndex s t
    · obtain ⟨rfl,rfl⟩ := l.rowIndex_inj hs' hs he
      exact writeRow_inside ..
    · rw [writeRow_outside]
      · exact h.rows t' (by assumption) s' hs' (by omega) j
      · left
        dsimp [Layout.address]
        have := j.isLt
        omega
  · intro x hx
    have hge : l.dataCount ≤ l.rowIndex s t := by dsimp [Layout.rowIndex]; omega
    rw [writeRow_outside]
    · apply h.outside
      dsimp [Layout.address] at *
      omega
    · dsimp [Layout.address] at *
      omega

end Cube.SharedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeSharedRowsLoad
section
/-! # Native field calculation for the shared record of two distinct groups -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The rank of a real pair fits in the reserved triangular suffix. -/
theorem Layout.index_lt {l : Layout} {s t : ℕ} (hs : s < t) (ht : t < l.groups) :
    l.rowIndex s t < l.dataCount+l.groups.choose 2 := by
  have h := Nat.choose_le_choose 2 ht
  rw [choose_succ_two] at h
  dsimp [rowIndex]
  omega

private theorem square_key {s t d : ℕ} (hs : s < d) (ht : t < d) : s*d+t < d^2 := calc
  _ < (s+1)*d := by rw [Nat.add_mul,one_mul]; omega
  _ ≤ _ := (Nat.mul_le_mul_right _ hs).trans_eq (pow_two _).symm

/-- The fixed instruction block for reading the two owners and the declared width,
and forming the addresses of their two views. The inner symbol is in register 14. -/
def loadFields : Code := .block [
  .binary .mul 16 2 15,.binary .add 16 11 16,
  .binary .add 17 6 14,.load 17 17,.binary .add 18 6 13,.load 18 18,
  .binary .mul 22 14 3,.binary .add 22 22 13,.binary .mul 23 13 3,.binary .add 23 23 14,
  .binary .mul 24 22 4,.binary .add 24 7 24,.binary .add 24 24 5,.load 19 24,.binary .add 19 8 19,
  .binary .mul 20 10 22,.binary .add 20 9 20,.binary .mul 21 10 23,.binary .add 21 9 21]

/-- The buffered row fields, with the original loop indices intact. -/
structure Buffered (l : Layout) (before : ℕ → ℕ) (s t : ℕ) (z : NatState) : Prop where
  /-- Immutable configuration registers. -/
  ready : l.Ready z
  /-- Outer and inner loop counters and output cursor. -/
  counters : z.reg 13 = t ∧ z.reg 14 = s ∧ z.reg 15 = l.rowIndex s t
  /-- Absolute start of this seven-word output. -/
  record : z.reg 16 = l.address (l.rowIndex s t)
  /-- Actual first and second owner, list width and both destination addresses. -/
  fields : z.reg 17 = before (l.owners+s) ∧ z.reg 18 = before (l.owners+t) ∧
    z.reg 19 = l.selectors+l.crossWidth before s t ∧ z.reg 20 = l.view s t ∧ z.reg 21 = l.view t s

set_option maxHeartbeats 2000000 in
/-- Correct natural contents and address safety of the physical group-row read.
The fresh descriptor is computed from the real declaration and owner arrays. -/
theorem run_loadFields {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {s t : ℕ} (hs : s < t) (ht : t < l.groups)
    (bank : Bank w) (m : Memory w) (ready : l.Ready (.ofWords bank m))
    (ct : (bank 13).val = t) (cs : (bank 14).val = s) (ci : (bank 15).val = l.rowIndex s t)
    (image : l.Image before (l.rowIndex s t) (readings m)) :
    BoundedRun pub macros loadFields bank m loadFields.slots (fun z =>
      Buffered l before s t z ∧ z.mem = readings m) := by
  let z := NatState.ofWords bank m
  have r2 : z.reg 2 = 7 := ready 2 (by decide)
  have r3 : z.reg 3 = l.groups := ready 3 (by decide)
  have r4 : z.reg 4 = l.axes := ready 4 (by decide)
  have r5 : z.reg 5 = l.axis := ready 5 (by decide)
  have r6 : z.reg 6 = l.owners := ready 6 (by decide)
  have r7 : z.reg 7 = l.lengths := ready 7 (by decide)
  have r8 : z.reg 8 = l.selectors := ready 8 (by decide)
  have r9 : z.reg 9 = l.banks := ready 9 (by decide)
  have r10 : z.reg 10 = l.stride := ready 10 (by decide)
  have r11 : z.reg 11 = l.records := ready 11 (by decide)
  have r13 : z.reg 13 = t := ct
  have r14 : z.reg 14 = s := cs
  have r15 : z.reg 15 = l.rowIndex s t := ci
  have hrow := l.index_lt hs ht
  have hout := fit.recordsFit
  change l.records+7*(l.dataCount+l.groups.choose 2) ≤ 2^w at hout
  have ext (a : ℕ) (ha : a ∈ [l.owners+s,l.owners+t,l.lengths+(s*l.groups+t)*l.axes+l.axis,l.frame+13]) :
      z.mem a = before a := by
    apply image.outside
    have ho := fit.separate t ht s hs a ha
    dsimp [Layout.address] at *
    omega
  have ro := ext (l.owners+s) (by simp)
  have rt := ext (l.owners+t) (by simp)
  have rd : z.mem (l.lengths+(s*l.groups+t)*l.axes+l.axis) = l.crossWidth before s t := ext _ (by simp)
  have ks := square_key (hs.trans ht) ht
  have kt := square_key ht (hs.trans ht)
  have kl (k : ℕ) (hk : k < l.groups^2) : l.lengths+k*l.axes+l.axis < 2^w := by
    have h := Nat.mul_le_mul_right l.axes hk
    rw [Nat.succ_mul] at h
    have := fit.lengthsFit
    have := fit.axisFit
    omega
  have kb (k : ℕ) (hk : k < l.groups^2) : l.banks+l.stride*k < 2^w := by
    have h := Nat.mul_le_mul_left l.stride hk
    rw [Nat.mul_succ] at h
    by_cases hz : l.stride = 0
    · have hb : l.banks < 2^w := r9 ▸ (bank 9).isLt
      simpa [hz] using hb
    · have := fit.viewsFit; omega
  have kvs := kb _ ks
  have kvt := kb _ kt
  have kvl := kl _ ks
  have hstride : l.stride < 2^w := r10 ▸ (bank 10).isLt
  have hlen := (fit.widthFit t ht s hs).trans_lt hstride
  have hsafe : loadFields.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [loadFields,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r13,r14,r15,
      rd,hlen]
    have := fit.square
    have := fit.ownersFit
    omega
  apply (loadFields.runFixed pub macros bank m hsafe).mono le_rfl
  rintro result rfl
  change Buffered l before s t (loadFields.fixedEval (readings pub) z) ∧ (loadFields.fixedEval (readings pub) z).mem = z.mem
  refine ⟨⟨ready.fixed (c := loadFields) (by decide) _,?_,?_,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [loadFields,Code.block,Code.fixedEval,Code.evalNat,
    addressOp,Layout.address,Layout.view,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r13,r14,r15,rd,ro,rt]

end Cube.SharedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeSharedRowsStore
section
/-! # Appending the actual seven-word shared transmission record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Write the complete kind-zero shared interval in the transmission ABI.
The inner symbol and output cursor are then advanced. -/
def storeFields : Code := .block [
  .store 16 0, .binary .add 16 16 1, .store 16 17,
  .binary .add 16 16 1, .store 16 18, .binary .add 16 16 1, .store 16 19,
  .binary .add 16 16 1, .store 16 0, .binary .add 16 16 1, .store 16 20,
  .binary .add 16 16 1, .store 16 21,
  .binary .add 14 14 1, .binary .add 15 15 1]

/-- The full row-emission instruction sequence. -/
def emitPair : Code := .seq loadFields storeFields

/-- Configuration of the nested symbol loops and the contiguous output prefix. -/
structure LoopState (l : Layout) (before : ℕ → ℕ) (s t : ℕ) (z : NatState) : Prop where
  /-- Stable public layout. -/
  ready : l.Ready z
  /-- Outer symbol. -/
  outer : z.reg 13 = t
  /-- Inner symbol. -/
  inner : z.reg 14 = s
  /-- First free output record. -/
  cursor : z.reg 15 = l.rowIndex s t
  /-- The actual seven fields of all completed records. -/
  image : l.Image before (l.rowIndex s t) z.mem

set_option maxHeartbeats 2000000 in
private theorem run_store {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {s t : ℕ} (hs : s < t) (ht : t < l.groups)
    (bank : Bank w) (m : Memory w) (buffer : Buffered l before s t (.ofWords bank m))
    (image : l.Image before (l.rowIndex s t) (readings m)) :
    BoundedRun pub macros storeFields bank m storeFields.slots (LoopState l before (s+1) t) := by
  let z := NatState.ofWords bank m
  have r0 : z.reg 0 = 0 := buffer.ready 0 (by decide)
  have r1 : z.reg 1 = 1 := buffer.ready 1 (by decide)
  obtain ⟨r13,r14,r15⟩ := buffer.counters
  change z.reg 13 = t at r13
  change z.reg 14 = s at r14
  change z.reg 15 = l.rowIndex s t at r15
  have r16 : z.reg 16 = l.address (l.rowIndex s t) := buffer.record
  obtain ⟨r17,r18,r19,r20,r21⟩ := buffer.fields
  change z.reg 17 = _ at r17
  change z.reg 18 = _ at r18
  change z.reg 19 = _ at r19
  change z.reg 20 = _ at r20
  change z.reg 21 = _ at r21
  have hrow := l.index_lt hs ht
  have ha : l.address (l.rowIndex s t)+6 < 2^w := by
    have ha := fit.recordsFit
    dsimp [Layout.address] at *
    omega
  have hi : s+1 < 2^w := by have := fit.groupFit; omega
  have hc : l.rowIndex s t+1 < 2^w := by have := fit.countFit; omega
  have hsafe : storeFields.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [storeFields,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r1,r14,r15,r16,hi,hc]
    omega
  apply (storeFields.runFixed pub macros bank m hsafe).mono le_rfl
  rintro out rfl
  change LoopState l before (s+1) t (storeFields.fixedEval (readings pub) z)
  have wrote : (storeFields.fixedEval (readings pub) z).mem =
      writeRow z.mem (l.address (l.rowIndex s t)) (l.row before s t) := by
    simp (config := {decide := true}) [storeFields,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      r0,r1,r16,r17,r18,r19,r20,r21,writeRow,Layout.row]
  refine ⟨buffer.ready.fixed (c := storeFields) (by decide) _,?_,?_,?_,?_⟩
  · simpa (config := {decide := true}) [storeFields,Code.block,Code.fixedEval,Code.evalNat,addressOp] using r13
  · simp (config := {decide := true}) [storeFields,Code.block,Code.fixedEval,Code.evalNat,addressOp,r14,r1]
  · simp (config := {decide := true}) [storeFields,Code.block,Code.fixedEval,Code.evalNat,addressOp,r15,r1,Layout.rowIndex,Nat.add_assoc]
  · rw [wrote]
    exact image.step ht hs

/-- Each genuinely executed symbol-pair step emits its declared interval, keeps the outer symbol
fixed, and advances both the inner symbol and contiguous record cursor by one. -/
theorem run_emitPair {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {s t : ℕ} (hs : s < t) (ht : t < l.groups)
    (bank : Bank w) (m : Memory w) (state : LoopState l before s t (.ofWords bank m)) :
    BoundedRun pub macros emitPair bank m (loadFields.slots+storeFields.slots) (LoopState l before (s+1) t) := by
  apply (run_loadFields pub macros l before fit hs ht bank m state.ready state.outer state.inner state.cursor state.image).seq
  intro u mu hu
  apply run_store pub macros l before fit hs ht u mu hu.1
  rw [show readings mu = _ from hu.2]
  exact state.image

end Cube.SharedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeSharedRowsPass
section
/-! # Sparse native enumeration of all and only distinct symbol-pair lists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Emit one triangular row of the public symbol-pair matrix. -/
def outerStep : Code := .seq (.copy 14 0) (.seq (.whileLt 14 13 emitPair) (.binary .add 13 13 1))

/-- The group-pair array is built without a scan of the packet population. -/
def pass : Code := .seq (.block [.copy 13 0,.copy 15 12]) (.whileLt 13 3 outerStep)

/-- The prefix before beginning outer symbol `t`. -/
structure OuterState (l : Layout) (before : ℕ → ℕ) (t : ℕ) (z : NatState) : Prop where
  /-- Public configuration registers. -/
  ready : l.Ready z
  /-- Outer symbol counter. -/
  outer : z.reg 13 = t
  /-- Free descriptor cursor at the beginning of the new triangular row. -/
  cursor : z.reg 15 = l.rowIndex 0 t
  /-- Actual fields of the emitted symbol pairs. -/
  image : l.Image before (l.rowIndex 0 t) z.mem

private theorem outer_next (l : Layout) (t : ℕ) : l.rowIndex t t = l.rowIndex 0 (t+1) := by
  simp [Layout.rowIndex,choose_succ_two,Nat.add_assoc]

private theorem run_outer {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {t : ℕ} (ht : t < l.groups)
    (bank : Bank w) (m : Memory w) (st : OuterState l before t (.ofWords bank m)) :
    BoundedRun pub macros outerStep bank m (3 + l.groups*(loadFields.slots+storeFields.slots+1))
      (OuterState l before (t+1)) := by
  have regs (i : ℕ) (z : NatState) (hi : LoopState l before i t z) :
      z.reg 14 = i ∧ z.reg 13 = t := ⟨hi.inner,hi.outer⟩
  have step (i : ℕ) (hi : i < t) (s : Bank w) (mu : Memory w) (hz : LoopState l before i t (.ofWords s mu)) :=
    run_emitPair pub macros l before fit hi ht s mu hz
  have start := (Code.copy 14 0).runFixed pub macros bank m trivial
  have after (u : Bank w) (mu : Memory w) (hu : LoopState l before t t (.ofWords u mu)) :
      BoundedRun pub macros (.binary .add 13 13 1) u mu 1 (OuterState l before (t+1)) := by
    have one : (u 1).val = 1 := hu.ready 1 (by decide)
    have pos : t+1 < 2^w := by have := fit.groupFit; omega
    have ct : (u 13).val = t := hu.outer
    have code := (Code.binary .add 13 13 1).runFixed pub macros u mu
      (by simpa [Code.fixedSafe,Code.safeReadOnly,addressOpFits,NatState.ofWords,readings,ct,one] using pos)
    apply code.mono le_rfl
    rintro z rfl
    refine ⟨hu.ready.fixed (c := .binary .add 13 13 1) (by decide) _,?_,?_,?_⟩
    · simp (config := {decide := true}) [Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,readings,ct,one]
    · simpa (config := {decide := true}) [← outer_next,Code.fixedEval,Code.evalNat] using hu.cursor
    · simpa only [← outer_next,Code.fixedEval] using hu.image
  have result := start.seq (b := .seq (.whileLt 14 13 emitPair) (.binary .add 13 13 1))
    (t := (t-0)*(loadFields.slots+storeFields.slots+1)+1+1) (Q := OuterState l before (t+1))
    (fun u mu hu => (run_counted_loop pub macros 14 13 emitPair t _ (fun i z => LoopState l before i t z)
      regs step 0 (Nat.zero_le _) u mu (by
        rw [hu]
        exact ⟨st.ready.fixed (c := .copy 14 0) (by decide) _, st.outer,st.ready 0 (by decide),st.cursor,st.image⟩)).seq after)
  apply result.mono _ fun _ => id
  change 1+((t-0)*(loadFields.slots+storeFields.slots+1)+1+1) ≤ _
  rw [Nat.sub_zero]
  have := Nat.mul_le_mul_right (loadFields.slots+storeFields.slots+1) ht.le
  omega

/-- Native execution appends one seven-word record per unordered distinct symbol pair.
The cost depends quadratically on the alphabet size, independently of the shared width. -/
theorem run_pass {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (bank : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (ready : l.Ready (.ofWords bank m)) :
    BoundedRun pub macros pass bank m (3 + l.groups*(3+l.groups*(loadFields.slots+storeFields.slots+1)+1))
      (OuterState l (readings m) l.groups) := by
  let setup := Code.block [.copy 13 0,.copy 15 12]
  have init := setup.runFixed pub macros bank m (by trivial)
  have regs (i : ℕ) (z : NatState) (hz : OuterState l (readings m) i z) : z.reg 13 = i ∧ z.reg 3 = l.groups :=
    ⟨hz.outer,hz.ready 3 (by decide)⟩
  have hi : l.Image (readings m) (l.rowIndex 0 0) (readings m) := by
    constructor
    · intro t ht s hs hlt
      simp [Layout.rowIndex] at hlt
      omega
    · exact fun _ _ => rfl
  have run := init.seq (b := .whileLt 13 3 outerStep)
    (t := (l.groups-0)*(3+l.groups*(loadFields.slots+storeFields.slots+1)+1)+1)
    (Q := OuterState l (readings m) l.groups) (fun u mu hu =>
      run_counted_loop pub macros 13 3 outerStep l.groups _ (OuterState l (readings m)) regs
        (fun _ ht s m hz => run_outer pub macros l _ fit ht s m hz) 0 (Nat.zero_le _) u mu (by
          rw [hu]
          refine ⟨ready.fixed (c := setup) (by decide) _,?_,?_,hi⟩
          · exact ready 0 (by decide)
          · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,Layout.rowIndex,Layout.regValue] using ready 12 (by decide)))
  apply run.mono _ fun _ => id
  change 2+((l.groups-0)*_+1) ≤ _
  rw [Nat.sub_zero]
  omega

end Cube.SharedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeSharedRowsSetup
section
/-! # Reading the real group, declaration and bank frames before shared-row emission -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The actual public layout produced by the data, declaration and group-assignment passes. -/
structure Layout.Fields (l : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Record buffer and the number of already written data rows. -/
  records : mem (l.frame+12) = l.records ∧ mem (l.frame+13) = l.dataCount
  /-- Alphabet size and cube dimension. -/
  shape : mem (l.frame+59) = l.groups ∧ mem (l.frame+60) = l.axes
  /-- Declaration header pointer. -/
  declaration : mem (l.frame+63) = l.header
  /-- The public base of the owner map. -/
  owners : mem (l.frame+77) = l.owners
  /-- Ordered pair-bank base and address stride. -/
  views : mem (l.frame+85) = l.banks ∧ mem (l.frame+86) = l.stride
  /-- Crossing-width matrix, chosen coordinate and fixed selector length. -/
  header : mem (l.header+1) = l.lengths ∧ mem (l.header+5) = l.axis ∧ mem (l.header+6) = l.selectors

/-- Indirect lookup inside the declaration header, whose base is in register 27. -/
def indirect (dst : Reg) (field : Word 8) : Code :=
  .block [.constant 63 field,.binary .add 62 27 63,.load dst 62]

private theorem indirect_eval (dst : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (indirect dst f).fixedEval pub z =
      ⟨Function.update (Function.update (Function.update z.reg 63 f.val) 62 (z.reg 27+f.val))
        dst (z.mem (z.reg 27+f.val)),z.mem⟩ := by
  simp (config := {decide := true}) [indirect,Code.block,Code.fixedEval,Code.evalNat,addressOp]

/-- Load all twelve physical input registers, reading the variable declaration fields indirectly. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 7,
  readFrame 3 62 63 59,readFrame 4 62 63 60,readFrame 27 62 63 63,
  readFrame 6 62 63 77,readFrame 9 62 63 85,readFrame 10 62 63 86,
  readFrame 11 62 63 12,readFrame 12 62 63 13,indirect 5 5,indirect 7 1,indirect 8 6]

set_option maxHeartbeats 2000000 in
/-- The native setup obtains its actual declarations from RAM. Its cost is fixed and it leaves all memory intact. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (h : l.Fields (readings m)) :
    BoundedRun pub macros setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  have hp : readings pub 0 = l.frame := hf
  have fs (d : Reg) (f : Word 8) (z : NatState) (hh : f.val ≤ 86) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by rw [hp]; have := fit.headers.1; omega)
  have room : 7 < 2^w := by have := fit.headers.1; omega
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,readFrame_fixedEval,NatState.ofWords,hp,h.declaration,room,
      fs _ _ _ (by decide : (59 : Word 8).val ≤ 86),fs _ _ _ (by decide : (60 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (63 : Word 8).val ≤ 86),fs _ _ _ (by decide : (77 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (85 : Word 8).val ≤ 86),fs _ _ _ (by decide : (86 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (12 : Word 8).val ≤ 86),fs _ _ _ (by decide : (13 : Word 8).val ≤ 86),
      indirect, addressOpFits,addressOp]
    have := fit.headers.2
    have hn : w ≠ 0 := by rintro rfl; norm_num at room
    omega
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro z rfl
  constructor
  · intro j hj
    rcases j with ⟨j,hj'⟩
    change j ≤ 12 at hj
    interval_cases j <;> simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
      readFrame_fixedEval,indirect_eval,NatState.ofWords,hp,h.declaration,h.records.1,h.records.2,
      h.owners,h.views.1,h.views.2,h.shape.1,h.shape.2,h.header.1,h.header.2.1,h.header.2.2,Layout.regValue]
  · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,indirect_eval,NatState.ofWords]

end Cube.SharedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRoutedStart
section
/-! # Opening the routed selector and crossing streams of a physical symbol row

The team chooses its ordered endpoint view using the local grouping symbol,
then uses the strict row's fixed selector-prefix length to locate the start
of its crossing bits. Both pointers are computed from the installed frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube.SharedRows

/-- Fetch the two pair-bank parameters and secondary selector width, select
the opposite endpoint, and form the two chronological source cursors. -/
def routedStart : Code := .block [
  readFrame 31 62 63 85, readFrame 32 62 63 86, readFrame 27 62 63 63, indirect 34 6,
  .ifEq 3 14 (.copy 33 15) (.copy 33 14),
  .binary .mul 36 3 10, .binary .add 36 36 33, .binary .mul 36 32 36,
  .binary .add 36 31 36, .binary .add 37 36 34]

private theorem headerRead (dst : Reg) (p : Arg → ℕ) (z : NatState) :
    (indirect dst 6).fixedEval p z =
      ⟨Function.update (Function.update (Function.update z.reg 63 6) 62 (z.reg 27+6))
        dst (z.mem (z.reg 27+6)),z.mem⟩ := by
  simp (config := {decide := true}) [indirect,Code.block,Code.fixedEval,Code.evalNat,addressOp]

/-- A team holding one side of a strict row obtains precisely the view address
in the native shared descriptor and its crossing suffix. The low packet-loop
registers and all shared words survive this preparation. -/
theorem routedStart_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (lo hi : Fin l.groups) (ordered : lo < hi)
    (upper : Bool) (fit : l.Fits w (readings m)) (fields : l.Fields (readings m))
    (frame : readings pub 0 = l.frame) (d : readings s 10 = l.groups)
    (small : readings s 14 = lo.val) (large : readings s 15 = hi.val)
    (own : readings s 3 = (if upper then hi else lo).val)
    (endFit : l.view (if upper then hi else lo).val (if upper then lo else hi).val + l.selectors < 2^w) :
    TraceRun pub mac routedStart s m [] routedStart.slots (fun t mt =>
      let view := l.view (if upper then hi else lo).val (if upper then lo else hi).val
      readings t 36 = view ∧ readings t 37 = view+l.selectors ∧ mt = m ∧
        ∀ j : Reg, j.val < 24 → t j = s j) := by
  let ownIndex := (if upper then hi else lo).val
  let peerIndex := (if upper then lo else hi).val
  have top : ownIndex*l.groups + peerIndex < l.groups*l.groups := by
    have ho : ownIndex < l.groups := Fin.isLt _
    have hp : peerIndex < l.groups := Fin.isLt _
    exact (Nat.add_lt_add_left hp _).trans_le (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right l.groups ho)
  have cmp : ((if upper then hi else lo).val = lo.val) ↔ upper = false := by
    cases upper <;> simp [Fin.ext_iff.symm,ordered.ne']
  have scan (f : Word 8) (dst : Reg) (z : NatState) (hf : f.val ≤ 86) :
      (readFrame dst 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe dst f _ z w (by rw [frame]; have := fit.headers.1; omega)
  have numeric : ownIndex*l.groups < 2^w ∧ ownIndex*l.groups+peerIndex < 2^w ∧
      l.stride*(ownIndex*l.groups+peerIndex) < 2^w ∧ l.view ownIndex peerIndex < 2^w := by
    have sq := fit.square
    change l.view ownIndex peerIndex + l.selectors < 2^w at endFit
    unfold Layout.view at endFit ⊢
    rw [pow_two] at sq
    omega
  have indirectSafe (z : NatState) (hz : z.reg 27 = l.header) :
      (indirect 34 6).fixedSafe w (readings pub) z := by
    have h6 := fit.headers.2
    simp (config := {decide := true}) [indirect,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,hz,h6]
    omega
  let st := NatState.ofWords s m
  have safe : routedStart.fixedSafe w (readings pub) st := by
    cases upper <;>
      simp (config := {decide := true}) [routedStart,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
        Code.evalNat,readFrame_fixedEval,headerRead,addressOpFits,addressOp,st,NatState.ofWords,frame,
        scan _ _ _ (by decide : (85 : Word 8).val ≤ 86),scan _ _ _ (by decide : (86 : Word 8).val ≤ 86),
        scan _ _ _ (by decide : (63 : Word 8).val ≤ 86),indirectSafe,fields.declaration,fields.views.1,
        fields.views.2,fields.header.2.2,d,small,large,own,Fin.ext_iff.symm,ordered.ne'] at * <;>
      simp_all [ownIndex,peerIndex,Layout.view]
  obtain ⟨es,t,mt,r,cap,eqn⟩ := routedStart.runFixed pub mac s m safe
  have ret : mt = m := by
    apply funext; intro addr; apply Fin.ext
    exact congrFun (congrArg NatState.mem eqn) addr |>.trans (by
      by_cases e : (NatState.ofWords s m).reg 3 = (NatState.ofWords s m).reg 14 <;>
        simp [routedStart,Code.block,Code.fixedEval,readFrame_fixedEval,headerRead,e] <;> rfl)
  have stable j (hj : j.val < 24) : t j = s j := by
    apply r.keepsReg
    exact (by decide : ∀ j : Reg, j.val < 24 → routedStart.keeps j = true) j hj
  have post : readings t 36 = l.view ownIndex peerIndex ∧
      readings t 37 = l.view ownIndex peerIndex+l.selectors := by
    change (NatState.ofWords t mt).reg 36 = _ ∧ (NatState.ofWords t mt).reg 37 = _
    rw [eqn]
    cases upper <;> simp (config := {decide := true}) [routedStart,Code.block,Code.fixedEval,Code.evalNat,
      readFrame_fixedEval,headerRead,addressOp,NatState.ofWords,ownIndex,peerIndex,Layout.view,frame,
      fields.declaration,fields.views.1,fields.views.2,fields.header.2.2,d,small,large,own,Fin.ext_iff.symm,ordered.ne']
  have signs := r.unsigned_events (by decide)
  exact ⟨es,t,mt,r,⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (signs e he).1,
    fun e he => (signs e he).2⟩,cap,post.1,post.2,ret,stable⟩

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeSharedRowsEmission
section
/-! # Complete native shared-row emission, including the public record count -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Commit the output cursor to the transmission-count field of the common frame. -/
def commit : Code := .block [.publicWord 62 0,.constant 63 13,.binary .add 62 62 63,.store 62 15]

/-- All native instructions needed after the data records have been written. -/
def program : Code := .seq setup (.seq pass commit)

/-- Clock for setup, quadratic symbol-pair traversal, and the count commit. -/
def budget (groups : ℕ) :=
  setup.slots + (3+groups*(3+groups*(loadFields.slots+storeFields.slots+1)+1) + commit.slots)

/-- The final count, all genuine shared records, and the retained prefix and outside contents. -/
structure Layout.Emitted (l : Layout) (before after : ℕ → ℕ) : Prop where
  /-- Count of data records and of all distinct symbol pairs together. -/
  count : after (l.frame+13) = l.dataCount+l.groups.choose 2
  /-- All seven words as actually consumed by the transmission scheduler. -/
  rows : ∀ t < l.groups, ∀ s < t, ∀ j : Fin 7,
    after (l.address (l.rowIndex s t)+j.val) = l.row before s t j
  /-- Addresses outside the shared suffix retain their values, except the count field itself. -/
  outside : ∀ x, x ≠ l.frame+13 →
    (x < l.address l.dataCount ∨ l.address (l.dataCount+l.groups.choose 2) ≤ x) → after x = before x

private theorem run_commit {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) (hf : (pub 0).val = l.frame)
    (bank : Bank w) (m : Memory w) (out : OuterState l before l.groups (.ofWords bank m)) :
    BoundedRun pub macros commit bank m commit.slots (fun z => l.Emitted before z.mem) := by
  have hp : readings pub 0 = l.frame := hf
  have hc : (bank 15).val = l.dataCount+l.groups.choose 2 := by
    change (NatState.ofWords bank m).reg 15 = _
    simpa only [Layout.rowIndex,Nat.add_zero] using out.cursor
  have addr : l.frame+13 < 2^w := by have := fit.headers.1; omega
  have safe : commit.fixedSafe w (readings pub) (.ofWords bank m) := by
    simp (config := {decide := true}) [commit,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
      Code.evalNat,addressOpFits,hp,addr]
    omega
  apply (commit.runFixed pub macros bank m safe).mono le_rfl
  rintro z rfl
  have written : (commit.fixedEval (readings pub) (.ofWords bank m)).mem =
      Function.update (readings m) (l.frame+13) (l.dataCount+l.groups.choose 2) := by
    simp (config := {decide := true}) [commit,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,readings,hf,hc]
  rw [written]
  refine ⟨Function.update_self ..,?_,?_⟩
  · intro t ht s hs j
    have lo : l.dataCount ≤ l.rowIndex s t := by dsimp [Layout.rowIndex]; omega
    have hi := l.index_lt hs ht
    have hsep := fit.separate t ht s hs (l.frame+13) (by simp)
    have distinct : l.address (l.rowIndex s t)+j.val ≠ l.frame+13 := by
      dsimp [Layout.address] at *
      have := j.isLt
      omega
    rw [Function.update_of_ne distinct]
    exact out.image.rows t ht s hs (by simpa only [Layout.rowIndex,Nat.add_zero] using hi) j
  · intro x hx ho
    rw [Function.update_of_ne hx]
    apply out.image.outside
    simpa only [Layout.rowIndex,Nat.add_zero] using ho

/-- The complete fixed program appends every distinct-symbol pair once and records the new count.
The measured native clock is independent of the number of packets and the number of bits. -/
theorem run_program {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (bank : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub macros program bank m (budget l.groups) (fun z => l.Emitted (readings m) z.mem) := by
  apply (run_setup pub macros l bank m fit hf fields).seq
  intro u mu hu
  have hm : readings mu = readings m := hu.2
  apply (run_pass pub macros l u mu (hm.symm ▸ fit) hu.1).seq
  intro v mv hv
  apply run_commit pub macros l (readings m) fit hf v mv
  rw [← hm]
  exact hv

/-- An absolute square-alphabet budget for this public preparation, including empty and singleton alphabets. -/
theorem budget_le (groups : ℕ) :
    budget groups ≤ (setup.slots+loadFields.slots+storeFields.slots+commit.slots+9)*(groups+1)^2 := by
  dsimp [budget]
  nlinarith [Nat.zero_le (setup.slots*groups),Nat.zero_le (setup.slots*groups^2),
    Nat.zero_le (commit.slots*groups),Nat.zero_le (commit.slots*groups^2),
    Nat.zero_le (loadFields.slots*groups),Nat.zero_le (storeFields.slots*groups)]

end Cube.SharedRows

end BorderVNP
end Computability
end OAI
end
