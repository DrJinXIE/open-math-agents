-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0284x2
import OAI.Computability.BorderVNP.CellEmitWordCost
import OAI.Fused.B0281x0
import OAI.Fused.B0279x8
import OAI.Fused.B0248x0

-- SOURCE OAI.Computability.BorderVNP.CellEmitAddressCost
section
/-! # Sharp clocks for construction of private arithmetic-address templates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (exprBits)
open RationalHitting.StackLanguage (codeWord)
open private binAddr litHead from OAI.Fused.B0284x2

variable {α : Type} {ea : α → List Bool} {a b : α → NatExpr} {n : α → ℕ}

/-- Largest actual charge among the nine address layouts used by the fixed
depth-eight generator. -/
noncomputable def addrMeter (p : Address ea a) (x : α) : ℕ :=
  (Finset.range 9).sup (fun d => (p d).meter x)

/-- Every layout read by the native generator lies in this common maximum. -/
theorem meter_le_addrMeter (p : Address ea a) (x : α) {d : ℕ} (hd : d ≤ 8) :
    (p d).meter x ≤ addrMeter p x := by
  unfold addrMeter
  exact Finset.le_sup (f := fun k => (p k).meter x) (Finset.mem_range.mpr (by omega))

/-- Size of a fixed address template at every possible arithmetic depth. -/
def layoutSize (e : NatExpr) : ℕ := (Finset.range 9).sup (fun d => (exprBits d e).length)

private theorem layout_le (e : NatExpr) {d : ℕ} (h : d ≤ 8) : (exprBits d e).length ≤ layoutSize e :=
  Finset.le_sup (f := fun k => (exprBits k e).length) (Finset.mem_range.mpr (by omega))

/-- A fixed address layout charges its stored bits and the source argument once. -/
theorem meter_constAddr (ea : α → List Bool) (e : NatExpr) (x : α) :
    addrMeter (constAddr ea e) x ≤ 3*((ea x).length+layoutSize e+1) := by
  apply Finset.sup_le
  intro d hd
  exact (meter_constWord ea (exprBits d e) x).trans (by
    have := layout_le e (show d ≤ 8 by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hd)
    omega)

private theorem meter_litHead (p : Procedure ea Nat.bits n) (x : α) :
    (litAddr p 0).meter x ≤ 5000*p.meter x := by
  let raw : Word ea (fun z => (n z).bits) := p.result (fun _ => rfl)
  let tag := codeWord [false] ++ codeWord [false] ++ codeWord [false]
  have h := meter_wordPrepend tag (framed raw) x
  have hf := meter_framed raw x
  have hw := p.words_le_meter x
  have hraw : raw.meter x = p.meter x := Procedure.meter_result ..
  have ht : tag.length = 9 := rfl
  rw [ht] at h
  simp only [litAddr,litHead,Procedure.meter_congrFun]
  change (wordPrepend tag (framed raw)).meter x ≤ _
  omega

/-- Even a padded dynamic literal is printed with only linear overhead in the
input-specific numeric procedure and the fixed padding word. -/
theorem meter_litAddr (p : Procedure ea Nat.bits n) (x : α) :
    addrMeter (litAddr p) x ≤ 10^19*(p.meter x+layoutSize (.lit 0)+1) := by
  apply Finset.sup_le
  intro d hd
  have h₀ := meter_litHead p x
  cases d with
  | zero => omega
  | succ d =>
    let pad := codeWord (exprBits d (.lit 0)) ++ exprBits d (.lit 0)
    have ha := meter_wordAppend (framed (litAddr p 0)) (constWord (ea:=ea) pad) x
    have hf := meter_framed (litAddr p 0) x
    have hc := meter_constWord ea pad x
    have hw := p.words_le_meter x
    have hl := layout_le (.lit 0) (d:=d) (by simp only [Finset.mem_range] at hd; omega)
    have hpad : pad.length = 3*(exprBits d (.lit 0)).length+1 := by
      simp only [pad,List.length_append,RationalHitting.StackLanguage.codeWord_length]; omega
    rw [hpad] at hc
    simp only [litAddr]
    change (wordAppend (framed (litAddr p 0)) (constWord (ea:=ea) pad)).meter x ≤ _
    omega

private theorem meter_binAddr (op : NatExpr → NatExpr → NatExpr) (h0 hs) (p : Address ea a)
    (q : Address ea b) (x : α) :
    addrMeter (binAddr op h0 hs p q) x ≤
      10^17*(addrMeter p x+addrMeter q x+(exprBits 0 (op (.lit 0) (.lit 0))).length+1) := by
  apply Finset.sup_le
  intro d hd
  let head := exprBits 0 (op (.lit 0) (.lit 0))
  cases d with
  | zero =>
    have hw := (p 0).words_le_meter x
    have hp := meter_le_addrMeter p x (d:=0) (by decide)
    have hc := meter_constWord ea head x
    simp only [binAddr,Procedure.meter_congrFun]
    change (constWord (ea:=ea) head).meter x ≤ 10^17*(addrMeter p x+addrMeter q x+head.length+1)
    omega
  | succ d =>
    have hle : d ≤ 8 := by simp only [Finset.mem_range] at hd; omega
    have hp := meter_le_addrMeter p x hle
    have hq := meter_le_addrMeter q x hle
    have hf := meter_framed (p d) x
    have ha := meter_wordAppend (framed (p d)) (q d) x
    have hh := meter_wordPrepend (codeWord head) (wordAppend (framed (p d)) (q d)) x
    rw [RationalHitting.StackLanguage.codeWord_length] at hh
    simp only [binAddr,Procedure.meter_congrFun]
    change (wordPrepend (codeWord head) (wordAppend (framed (p d)) (q d))).meter x ≤ 10^17*(addrMeter p x+addrMeter q x+head.length+1)
    omega

/-- Printing an addition layout has linear input-specific charge in the child printers. -/
theorem meter_addAddr (p : Address ea a) (q : Address ea b) (x : α) :
    addrMeter (addAddr p q) x ≤ 10^19*(addrMeter p x+addrMeter q x+1) := by
  have h := meter_binAddr NatExpr.add (fun _ _ => rfl) (fun _ _ _ => rfl) p q x
  have hl : (exprBits 0 (.add (.lit 0) (.lit 0))).length ≤ 32 := by decide
  exact h.trans (by omega)

/-- Multiplication layouts have the same charge. -/
theorem meter_mulAddr (p : Address ea a) (q : Address ea b) (x : α) :
    addrMeter (mulAddr p q) x ≤ 10^19*(addrMeter p x+addrMeter q x+1) := by
  have h := meter_binAddr NatExpr.mul (fun _ _ => rfl) (fun _ _ _ => rfl) p q x
  have hl : (exprBits 0 (.mul (.lit 0) (.lit 0))).length ≤ 32 := by decide
  exact h.trans (by omega)

/-- Truncated subtraction layouts have the same charge. -/
theorem meter_subAddr (p : Address ea a) (q : Address ea b) (x : α) :
    addrMeter (subAddr p q) x ≤ 10^19*(addrMeter p x+addrMeter q x+1) := by
  have h := meter_binAddr NatExpr.sub (fun _ _ => rfl) (fun _ _ _ => rfl) p q x
  have hl : (exprBits 0 (.sub (.lit 0) (.lit 0))).length ≤ 32 := by decide
  exact h.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellEmitStatementCost
section
/-! # Sharp native printing clocks for compact control statements -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (serialized)

variable {α : Type} {ea : α → List Bool} {a b : α → NatExpr} {s t : α → Stmt}

/-- Printing a constant statement charges its actual sparse serialization. -/
theorem meter_constStmt (ea : α → List Bool) (s : Stmt) (x : α) :
    (constStmt ea s).meter x ≤ 3*((ea x).length+(serialized 8 s).length+1) :=
  meter_constWord ea _ x

/-- Sequential composition concatenates the actual two outputs. -/
theorem meter_seqStmt (p : Statement ea s) (q : Statement ea t) (x : α) :
    (seqStmt p q).meter x ≤ 10^12*(p.meter x+q.meter x) := by
  have he (z : α) : serialized 8 (s z) ++ serialized 8 (t z) = serialized 8 (.seq (s z) (t z)) := by
    simp [serialized,CellMacro.Generator.wire,records_append]
  change ((wordAppend p q).congrFun he).meter x ≤ _
  rw [Procedure.meter_congrFun (wordAppend p q) he x]
  exact meter_wordAppend p q x

/-- Read records have only constant framing overhead in addition to their address. -/
theorem meter_readStmt (p : Address ea a) (x : α) :
    (readStmt p).meter x ≤ 10^7*(addrMeter p x+1) := by
  have h := meter_singleRecord (wordPrepend [false,false,true] (p 8)) x
  have h₁ := meter_wordPrepend [false,false,true] (p 8) x
  have h₂ := meter_le_addrMeter p x (d:=8) (by decide)
  simp only [List.length_cons,List.length_nil] at h₁
  exact h.trans (by omega)

/-- Binary extraction prints its two address operands with linear overhead. -/
theorem meter_bitStmt (p : Address ea a) (q : Address ea b) (x : α) :
    (bitStmt p q).meter x ≤ 10^20*(addrMeter p x+addrMeter q x+1) := by
  let payload := wordAppend (framed (p 8)) (q 8)
  have h := meter_singleRecord (wordPrepend [false,true] payload) x
  have h₁ := meter_wordPrepend [false,true] payload x
  have h₂ := meter_wordAppend (framed (p 8)) (q 8) x
  have h₃ := meter_framed (p 8) x
  have h₄ := meter_le_addrMeter p x (d:=8) (by decide)
  have h₅ := meter_le_addrMeter q x (d:=8) (by decide)
  change payload.meter x ≤ _ at h₂
  simp only [List.length_cons,List.length_nil] at h₁
  exact h.trans (by omega)

/-- A dynamic loop prints its compact body just once. -/
theorem meter_loopStmt (p : Address ea a) (q : Statement ea s) (x : α) :
    (loopStmt p q).meter x ≤ 10^20*(addrMeter p x+q.meter x+1) := by
  let payload := wordAppend (framed (p 8)) q
  have h := meter_singleRecord (wordPrepend [true,false] payload) x
  have h₁ := meter_wordPrepend [true,false] payload x
  have h₂ := meter_wordAppend (framed (p 8)) q x
  have h₃ := meter_framed (p 8) x
  have h₄ := meter_le_addrMeter p x (d:=8) (by decide)
  change payload.meter x ≤ _ at h₂
  simp only [List.length_cons,List.length_nil] at h₁
  exact h.trans (by omega)

/-- Printing both alternatives, the difference address and their framing adds
only a fixed linear factor to the input-specific charges. -/
theorem meter_ifEqStmt (p : Address ea a) (q : Address ea b) (yes : Statement ea s)
    (no : Statement ea t) (x : α) :
    (ifEqStmt p q yes no).meter x ≤
      10^90*(addrMeter p x+addrMeter q x+yes.meter x+no.meter x+1) := by
  let delta := addAddr (subAddr p q) (subAddr q p)
  let arms := wordAppend (framed yes) no
  let payload := wordAppend (framed (delta 8)) arms
  have hd₀ := meter_addAddr (subAddr p q) (subAddr q p) x
  have hd₁ := meter_subAddr p q x
  have hd₂ := meter_subAddr q p x
  have h₀ := meter_le_addrMeter delta x (d:=8) (by decide)
  have h₁ := meter_framed (delta 8) x
  have h₂ := meter_framed yes x
  have h₃ := meter_wordAppend (framed yes) no x
  have h₄ := meter_wordAppend (framed (delta 8)) arms x
  have h₅ := meter_wordPrepend [true,true] payload x
  have h := meter_singleRecord (wordPrepend [true,true] payload) x
  change addrMeter delta x ≤ _ at hd₀
  simp only [List.length_cons,List.length_nil] at h₅
  change arms.meter x ≤ _ at h₃
  change payload.meter x ≤ _ at h₄
  exact h.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRows
section
/-! # Native emission of the sparse external argument directory

Two passes emit the crossing cable ends, in source order and then destination
order. A third pass emits the populated seven-word data deliveries whose
destinations are in the supplied bank. Each output names the logical offset
and the physical source. Word 29 of the indirect control frame receives the
number of emitted quadruples.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Cube.HostScatter Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The physical lengths and pointers used by the sparse fragment scan. -/
structure Layout where
  /-- Host-scatter layout used to read both ends of each cable. -/
  host : Cube.HostScatter.Layout
  /-- Base address of the seven-word data-delivery rows. -/
  deliveries : ℕ
  /-- Number of data-delivery rows to examine. -/
  count : ℕ
  /-- Number of cells with supplied-width and cell-bank entries. -/
  cells : ℕ
  /-- Base address of the indirect frame holding the output pointer and emitted row count. -/
  control : ℕ
  /-- Base address for the four-word records emitted by the cable and data passes. -/
  quads : ℕ

/-- Decode the addresses used by the native program. -/
def Layout.fromFrame (head : ℕ) (m : ℕ → ℕ) : Layout :=
  ⟨Cube.HostScatter.Layout.fromFrame head m,m (head+8),m (head+9),m (head+11),m (head+92),m (m (head+92)+28)⟩

/-- First supplied-width word after the paired cable offsets. -/
def Layout.supplied (l : Layout) := l.host.relative+2*l.host.count

/-- Decode one seven-word data row in the public directory. -/
def Layout.row (l : Layout) (m : ℕ → ℕ) (i : ℕ) : Packing.Directory.Row :=
  let p := l.deliveries+7*i
  ⟨m p,m (p+1),m (p+2),m (p+3),m (p+4),m (p+5),m (p+6)⟩

/-- Supply intervals and cell-bank base addresses come from the actual geometry. -/
def Layout.liveRow (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  live (fun c => m (l.supplied+c)) (fun c => m (l.host.cells+2*c+1)) (l.row m i)

/-- Source arrays that must survive while the compact result is appended. -/
def Layout.Input (l : Layout) (a : ℕ) : Prop :=
  (l.host.cables ≤ a ∧ a < l.host.cables+3*l.host.count) ∨
  (l.deliveries ≤ a ∧ a < l.deliveries+7*l.count) ∨
  (l.host.relative ≤ a ∧ a < l.supplied+l.cells) ∨
  (l.host.cells ≤ a ∧ a < l.host.cells+2*l.cells)

/-- Exact finite allocation and source-row constraints. -/
structure Layout.Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  head : l.host.frame+92 < 2^w
  control : l.control+29 < 2^w
  cableEnd : l.host.cables+3*l.host.count ≤ 2^w
  dataEnd : l.deliveries+7*l.count ≤ 2^w
  relativeEnd : l.supplied+l.cells < 2^w
  cellEnd : l.host.cells+2*l.cells ≤ 2^w
  quadEnd : l.quads+4*(2*l.host.count+l.count) ≤ 2^w
  cableCell : ∀ i < l.host.count, ∀ side, l.host.width m i ≠ 0 → l.host.cell m i false ≠ l.host.cell m i true →
    l.host.cell m i side < l.cells
  dataCell : ∀ i < l.count, (l.row m i).cell < l.cells
  cableSource : ∀ i < l.host.count, ∀ side, l.host.width m i ≠ 0 → l.host.cell m i false ≠ l.host.cell m i true →
    l.host.dest m i side < 2^w
  dataSource : ∀ i < l.count, ∀ q, l.liveRow m i = some q → q.source < 2^w
  outside : ∀ a, l.Input a → a < l.quads ∨ l.quads+4*(2*l.host.count+l.count) ≤ a
  controlOutside : l.control+29 < l.quads ∨ l.quads+4*(2*l.host.count+l.count) ≤ l.control+29

/-- Bind the actual frame and indirect control words once. Register 14 counts
occupied output records, 15 is the local pass index. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,.constant 4 4,.constant 5 7,
  readFrame 6 62 63 6,readFrame 7 62 63 7,readFrame 8 62 63 8,readFrame 9 62 63 9,
  readFrame 10 62 63 87,readFrame 11 62 63 72,readFrame 12 62 63 92,
  .constant 25 28,.binary .add 25 12 25,.load 13 25,.copy 14 0,
  .binary .mul 16 2 7,.binary .add 16 10 16]

/-- Store one accepted interval and advance the occupied count. -/
def appendQuad : Code := .block [
  .binary .mul 24 2 20,.binary .add 24 11 24,.binary .add 24 24 1,.load 24 24,.binary .add 24 24 21,
  .binary .mul 25 4 14,.binary .add 25 13 25,
  .store 25 20,.binary .add 25 25 1,.store 25 21,.binary .add 25 25 1,.store 25 24,
  .binary .add 25 25 1,.store 25 22,.binary .add 14 14 1]

/-- Read the width, both cells, and the public within-cell offset for the
selected endpoint. Internal cables and width-zero padding produce no output. -/
def cableStep (side : Bool) : Code := .block [
  .binary .mul 26 3 15,.binary .add 26 6 26,.load 20 26,.binary .add 26 26 1,.load 27 26,
  .binary .add 26 26 1,.load 22 26,
  .ifEq 20 27 .nop (.ifEq 22 0 .nop (.block [
    (if side then .copy 20 27 else .nop),.binary .mul 26 2 15,.binary .add 26 10 26,
    (if side then .binary .add 26 26 1 else .nop),.load 21 26,appendQuad])),
  .binary .add 15 15 1]

/-- Check whether a populated row begins in the actual cell's supplied bank.
Private site tapes lie beyond it. -/
def dataStep : Code := .block [
  .binary .mul 26 5 15,.binary .add 26 8 26,.binary .add 26 26 4,.load 20 26,
  .binary .add 26 26 1,.load 21 26,.binary .add 26 26 1,.load 22 26,
  .binary .add 26 16 20,.load 27 26,
  .ifLt 21 27 (.ifEq 22 0 .nop appendQuad) .nop,.binary .add 15 15 1]

/-- Publish the actual length after all three ordered passes. -/
def finish : Code := .block [.constant 25 29,.binary .add 25 12 25,.store 25 14]

/-- The fixed sparse external argument source program. -/
def program : Code := setup.seq ((FragmentBucket.forEach 15 7 (cableStep false)).seq
  ((FragmentBucket.forEach 15 7 (cableStep true)).seq ((FragmentBucket.forEach 15 9 dataStep).seq finish)))

/-- Exact list specified by the three public scan passes. -/
def Layout.stream (l : Layout) (m : ℕ → ℕ) :=
  Diagonal.ExternalSew.Fragments.stream l.host m (fun c => m (l.supplied+c))
    ((List.range l.count).map (l.row m))

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end
