-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0345
import OAI.Computability.BorderVNP.CellTeamExteriorCharge
import OAI.Fused.B0301x2
import OAI.Fused.B0153x2
import OAI.Fused.B0327x1
import OAI.Fused.B0222
import OAI.Computability.BorderVNP.FiniteDiagonalCellTraceUnsigned
import OAI.Fused.B0322x0
import OAI.Fused.B0349x0
import OAI.Fused.B0194x2
import Mathlib.Data.List.FinRange
import OAI.Fused.B0330x1b
import OAI.Fused.B0225x0
import OAI.Fused.B0350a
import OAI.Fused.B0315x3
import OAI.Fused.B0349x1
import OAI.Fused.B0287x2
import OAI.Fused.B0338
import OAI.Fused.B0348a

-- SOURCE OAI.Computability.BorderVNP.CellTeamReportCharge
section
/-! # The sizes of the true supplemental cell reports in Section 11

There is one equality record per listed position in a delivered bottom-bundle
description and one padding row. Repetition enters the use-bit bank through
actual original power occurrences. Each count bit already has its own public
address word in the geometry packet.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Cube.TeamRowClock RoutingISA CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open Packing.BottomReports
open scoped Classical

/-- The exact ordered list of supplemental records produced by the original-bundle
loop. Each successive bundle reads the updated private-use cursor. -/
def bindingRows : List ReportBundle → LocalReportCursor → List Record
  | [],_ => []
  | b::bs,q => b.rows q ++ bindingRows bs (q.advance b)

/-- The native row writer emits nine public words per actual listed position and
six for the one bundle padding row, with no repetition of that row stream. -/
theorem binding_words (bs : List ReportBundle) (q : LocalReportCursor) :
    ((bindingRows bs q).flatMap record).length = (bs.map fun b => 9*b.positions.length+6).sum := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih =>
    rw [bindingRows,List.flatMap_append,List.length_append,ih,List.map_cons,List.sum_cons]
    congr 1
    rw [ReportBundle.rows,List.flatMap_append,List.length_append,Writer.Frame.rows_words_length]
    rfl

/-- Reading a genuine sidecar controls its marked position count even if a bundle
has zero expanded copies. -/
theorem ReportBundle.Input.marked_le {w desc p : ℕ} {l : ReportLayout} {b : ReportBundle}
    {q : LocalReportCursor} {m : ℕ → ℕ} (data : b.Input (w:=w) l q p desc m) :
    b.positions.length ≤ desc := by
  have room := data.descriptionRoom
  rw [TallySidecar.bits_length] at room
  by_cases h : l.fieldWidth = 0
  · have f := data.values b.positions.length (by simp [TallySidecar.fields])
    rw [h] at f
    omega
  · have hc := Nat.le_mul_of_pos_left (1+3*b.positions.length) (show 0 < l.fieldWidth by omega)
    omega

/-- The supplemental word count can be charged to the original delivered string
once per bottom bundle. The bound also covers an empty marked-position list. -/
theorem binding_words_le {w desc : ℕ} (l : ReportLayout) (bs : List ReportBundle)
    (q : LocalReportCursor) (p : ℕ) (m : ℕ → ℕ) (input : bundleInputs w l desc bs q p m) :
    ((bindingRows bs q).flatMap record).length ≤ 9*(desc+1)*bs.length := by
  rw [binding_words]
  induction bs generalizing q p m with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨h,rest⟩ := input
    have bound := h.marked_le
    have tail := ih _ _ _ rest
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.mul_succ (9*(desc+1))]
    exact Nat.add_le_add (by omega : 9*b.positions.length+6 ≤ 9*(desc+1)) tail |>.trans_eq (Nat.add_comm ..)

/-- The genuine one-copy count vectors' digit addresses are already public
words in the cell packet, independently of its other records and hidden boxes. -/
theorem count_digits_le_public {Site : Type} (p : Placed Site) :
    (p.reports.map List.length).sum ≤ (p.parts.flatMap Part.publicBuffer).length := by
  have bound (rs : List (List ℕ)) : (rs.map List.length).sum ≤ (fieldList vector rs).length := by
    induction rs with
    | nil => simp [fieldList]
    | cons r rs ih =>
      simp only [fieldList,List.flatMap_cons,List.length_cons,List.length_append,vector,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have h := bound p.reports
  simp only [Placed.parts,plan,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,Part.publicBuffer,
    List.length_append,List.length_cons,List.length_nil,List.append_nil]
  omega

/-- True report-use bits of a group of bundles, indexed by their physical bundle
ordinal and the position/copy ordinal consumed by its native writer. -/
abbrev UsePositions (bs : List ReportBundle) := (j : Fin bs.length) × Fin bs[j.val].useCount

/-- Counting these actual occurrence indices gives exactly the allocated use-bit width. -/
theorem use_card (bs : List ReportBundle) :
    Fintype.card (UsePositions bs) = (bs.map ReportBundle.useCount).sum := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,←List.sum_ofFn]
  rw [List.ofFn_getElem_eq_map bs ReportBundle.useCount]

/-- A distinct original power slot pays each checked per-copy use bit. This
bound includes all batches, parameters and binary places in their original order. -/
theorem owned_use_le {C T H B : ℕ} (owner : Fin C → ℕ) (team : ℕ) (bs : Fin C → List ReportBundle)
    (original : ((c : {c : Fin C // owner c=team}) × UsePositions (bs c.val)) ↪
      Diagonal.CellEntries.PowerSlot (Fin T) (Fin H) B) :
    assignedSum owner team (fun c => ((bs c).map ReportBundle.useCount).sum) ≤ T*(H*B) := by
  have card := Fintype.card_le_of_injective original original.injective
  rw [Fintype.card_sigma] at card
  simp only [use_card,Diagonal.CellEntries.PowerSlot,Fintype.card_prod,Fintype.card_fin] at card
  change ∑ c : Fin C, (if owner c=team then ((bs c).map ReportBundle.useCount).sum else 0) ≤ _
  rw [←Finset.sum_filter,Finset.sum_subtype (p:=fun c => owner c=team) _ (fun _ => by simp) _]
  exact card

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReports
section
/-! # Preparing scalar report tails at the owned cells of a finite field team

The geometry packet carries the bit-major subtotal address vectors. This
stage fills their chronological bit values in the supplied cell bank, publishes
the real tail lengths and clears the two supplemental-record counters. The
subsequent typed task builder and packet splice use these physical words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open RoutingISA DiagonalResidueRAM DiagonalTallyCellReports

namespace Reports

/-- The six-word owned-cell header table and its physical count come from
the control-row producer. Control words 27 and 22 hold the scalar alphabet
size and common count width. Words 14 and 7 point to the counters and tails. -/
def setup : Code := .block [
  readFrame 2 60 61 92, readControl 0 17, readFrame 1 60 61 90,
  .constant 60 6, .binary .mul 1 1 60, .binary .add 1 0 1,
  readControl 10 27, readControl 11 22, readControl 13 14, readControl 14 7]

/-- Read the owned global cell ordinal, physical supplied base and canonical
length. Advance the row cursor past the remaining three fields. -/
def beginCell : Code := .block [
  .constant 63 1, consume 0 7, consume 0 22, consume 0 4,
  .constant 60 3, .binary .add 0 0 60, .binary .add 22 22 4,
  .binary .mul 18 10 11]

/-- Publish the exact number of supplied scalar bits and both zero counters
for the supplement splice. There are no weighted-unary operands in this stage. -/
def publish : Code := .block [
  .binary .add 60 14 7, .store 60 18,
  .constant 61 2, .binary .mul 60 7 61, .binary .add 60 13 60,
  .constant 61 0, .store 60 61, .binary .add 60 60 63, .store 60 61]

/-- A fresh binary guess at every bit-major scalar position. -/
def cell : Code := .block [beginCell,publish,guessReports]

/-- The corresponding concrete address vectors in the geometry's report
metadata. Each list is the little-endian word for one scalar. -/
def fields (base scalars digits : ℕ) : List (List ℕ) :=
  List.ofFn fun v : Fin scalars => List.ofFn fun i : Fin digits => base + (finProdFinEquiv (i,v)).val

/-- The actual scalar address in a single geometry report word. -/
theorem fields_at (base scalars digits : ℕ) (v : Fin scalars) (i : Fin digits) :
    ((fields base scalars digits)[v.val]'(by simp [fields]))[i.val]'(by simp [fields]) =
      base + i.val*scalars + v.val := by
  simp [fields,Nat.mul_comm]
  omega

end Reports

/-- Parameter-free report preparation over the actual owned six-word rows.
The scalar count and digit width come from the public frame. -/
def prepareReports : Code := .seq Reports.setup (.whileLt 0 1 Reports.cell)

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsRun
section
/-! # Native register and memory transitions of finite scalar report preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyCellReports
open TeamRAM

/-- Public pointers and uniform field alphabet/word width for this team. -/
structure Layout where
  /-- Address of the team frame. -/
  frame : ℕ
  /-- Pointer stored in frame word 92. -/
  control : ℕ
  /-- Beginning of the compact six-word owned-cell directory. -/
  headers : ℕ
  /-- Beginning of the two-word supplemental counters per global cell. -/
  counters : ℕ
  /-- Table of appended bit lengths by global cell ordinal. -/
  tails : ℕ
  /-- Number of scalar labels in the fixed finite field alphabet. -/
  scalars : ℕ
  /-- Number of little-endian bits reported per scalar. -/
  digits : ℕ

/-- The setup reads these actual frame words, including the true owned count
published before report preparation. -/
def Layout.Seed (l : Layout) (owned : ℕ) (m : ℕ → ℕ) : Prop :=
  m (l.frame+92)=l.control ∧ m (l.frame+90)=owned ∧ m (l.control+17)=l.headers ∧
  m (l.control+27)=l.scalars ∧ m (l.control+22)=l.digits ∧ m (l.control+14)=l.counters ∧
  m (l.control+7)=l.tails

/-- Registers retained across all subsequent cells and report guesses. -/
def Layout.Loaded (l : Layout) (r : Reg → ℕ) : Prop :=
  r 10=l.scalars ∧ r 11=l.digits ∧ r 13=l.counters ∧ r 14=l.tails

/-- Physical setup of the row loop. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (owned : ℕ) (ptr : (pub 0).val=l.frame) (seed : l.Seed owned (readings m))
    (frame : l.frame+92 < 2^w) (control : l.control+27 < 2^w) (room : l.headers+6*owned < 2^w) :
    ∃ es t, Runs pub mac setup s m es t m ∧ TraceOK es [] es.length ∧ traceCost es ≤ setup.slots ∧
      l.Loaded (readings t) ∧ (t 0).val=l.headers ∧ (t 1).val=l.headers+6*owned := by
  obtain ⟨hc,ho,hh,hs,hd,hct,ht⟩ := seed
  simp only [readings] at hc ho hh hs hd hct ht
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [setup,readControl,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,readings,ptr,hc,ho,hh]
    omega
  obtain ⟨es,t,run,cost,st⟩ := setup.runReadOnly pub mac m s safe
  have quiet := run.unsigned_events (by decide : setup.unsigned=true)
  have trace : TraceOK es [] es.length :=
    ⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (quiet e he).1,fun e he => (quiet e he).2⟩
  refine ⟨es,t,run,trace,cost,?_⟩
  change l.Loaded (readings t) ∧ readings t 0=_ ∧ readings t 1=_
  rw [st]
  simp (config := {decide := true}) [setup,readControl,readFrame,Code.block,Code.evalNat,Function.update,
    addressOp,readings,ptr,hc,ho,hh,hs,hd,hct,ht,Layout.Loaded,Nat.mul_comm 6]

/-- The three header fields read by this stage and the bits chosen at this row. -/
structure Row where
  /-- Global cell ordinal in the current compact header. -/
  number : ℕ
  /-- Physical beginning of this cell’s supplied bit array. -/
  base : ℕ
  /-- Length of the already delivered boundary before the reports. -/
  canonical : ℕ
  /-- Actual fresh report bits in chronological order. -/
  bits : List Bool

/-- Start of the actual reported-bit interval in the supplied bank. -/
def Row.start (r : Row) := r.base+r.canonical

/-- Only the first three words of the six-word public header are read. -/
def Row.Stored (r : Row) (p : ℕ) (m : ℕ → ℕ) : Prop := m p=r.number ∧ m (p+1)=r.base ∧ m (p+2)=r.canonical

/-- All scratch arithmetic and addressed words of a single row are in the machine range. -/
def Row.Fits (r : Row) (l : Layout) (w p : ℕ) : Prop :=
  p+6 < 2^w ∧ r.start+r.bits.length < 2^w ∧ l.counters+2*r.number+1 < 2^w ∧
  l.tails+r.number < 2^w ∧ r.bits.length=l.scalars*l.digits

/-- Exact values stored before the fresh scalar bits. -/
def Row.counters (r : Row) (l : Layout) (m : ℕ → ℕ) :=
  Function.update (Function.update (Function.update m (l.tails+r.number) r.bits.length)
    (l.counters+2*r.number) 0) (l.counters+2*r.number+1) 0

/-- Full output image for one owned cell. -/
def Row.image (r : Row) (l : Layout) (m : ℕ → ℕ) :=
  Packing.BottomReports.Writer.write (r.counters l m) r.start (r.bits.map Bool.toNat)

/-- Native evaluation of the whole deterministic header and counter fragment. -/
private theorem prefix_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (r : Row) (p : ℕ) (ptr : (s 0).val=p) (loaded : l.Loaded (readings s))
    (stored : r.Stored p (readings m)) (fit : r.Fits l w p) :
    let headCode := Code.seq beginCell publish
    ∃ es t mt, Runs pub mac headCode s m es t mt ∧ TraceOK es [] headCode.slots ∧ traceCost es=headCode.slots ∧
      readings mt=r.counters l (readings m) ∧ (t 0).val=p+6 ∧ (t 18).val=r.bits.length ∧ (t 22).val=r.start := by
  intro headCode
  let z := NatState.ofWords s m
  obtain ⟨hf,hd,hc,ht⟩ := loaded
  obtain ⟨hn,hb,hs⟩ := stored
  obtain ⟨ph,space,counter,tail,length⟩ := fit
  change z.reg 0=p at ptr
  change z.reg 10=l.scalars at hf
  change z.reg 11=l.digits at hd
  change z.reg 13=l.counters at hc
  change z.reg 14=l.tails at ht
  change z.mem p=r.number at hn
  change z.mem (p+1)=r.base at hb
  change z.mem (p+2)=r.canonical at hs
  dsimp only [Row.start] at space
  have wpos : w ≠ 0 := by rintro rfl; simp at ph
  have safe : headCode.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [headCode,beginCell,publish,consume,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Function.update,ptr,hf,hd,hc,ht,hn,hb,hs,
      Nat.add_assoc,Nat.mul_comm r.number 2]
    omega
  obtain ⟨es,t,mt,run,_,state⟩ := headCode.runFixed pub mac s m safe
  change NatState.ofWords t mt=headCode.fixedEval (readings pub) z at state
  have trace : TraceOK es [] headCode.slots := by
    obtain ⟨rfl,_,_⟩ := run.unique_of_deterministic (by decide) (effect_runs pub mac false s m headCode (by decide))
    simp [headCode,beginCell,publish,consume,Code.block,effect,TraceOK,tick,Code.slots]
  refine ⟨es,t,mt,run,trace,(plain_return headCode (by decide) run).1.trans trace.1,?_⟩
  change (NatState.ofWords t mt).mem=_ ∧ (NatState.ofWords t mt).reg 0=_ ∧ (NatState.ofWords t mt).reg 18=_ ∧
    (NatState.ofWords t mt).reg 22=_
  rw [state]
  simp (config := {decide := true}) [headCode,beginCell,publish,consume,Code.block,Code.fixedEval,Code.evalNat,addressOp,
    Function.update,ptr,hf,hd,hc,ht,hn,hb,hs,Nat.add_assoc,Nat.mul_comm r.number 2,Row.start,Row.counters,length]
  rfl

/-- Every prescribed chronological report stream is an actual native run at
its physical tail address; the only nondeterministic events are those bits. -/
theorem cell_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (r : Row) (p : ℕ) (ptr : (s 0).val=p) (loaded : l.Loaded (readings s))
    (stored : r.Stored p (readings m)) (fit : r.Fits l w p) :
    ∃ es t mt, Runs pub mac cell s m es t mt ∧ TraceOK es r.bits (beginCell.slots+publish.slots+6*r.bits.length+6) ∧
      traceCost es=beginCell.slots+publish.slots+6*r.bits.length+6 ∧ readings mt=r.image l (readings m) ∧
      (t 0).val=p+6 ∧ (t 1).val=(s 1).val ∧ l.Loaded (readings t) := by
  obtain ⟨es,u,mu,rp,tp,cp,mem,pos,num,start⟩ := prefix_run pub mac s m l r p ptr loaded stored fit
  obtain ⟨ts,t,rg,tg,kept⟩ := guessReports_runs pub mac u mu r.start r.bits start num fit.2.1
  have rc : Runs pub mac cell s m (es++ts) t (putBits mu r.start r.bits) := by
    change Runs pub mac (.seq beginCell (.seq publish guessReports)) _ _ _ _ _
    cases rp with
    | seq first second => simpa only [List.append_assoc] using Runs.seq first (Runs.seq second rg)
    | atom h => cases h
  have trace := tp.append tg
  have hk (j : Reg) (h : cell.keeps j=true) : readings t j=readings s j := congrArg Fin.val (rc.keepsReg h)
  refine ⟨_,_,_,rc,?_,?_,?_,(congrArg Fin.val (kept 0 (by decide))).trans pos,hk 1 (by decide),?_⟩
  · simpa only [Code.slots,Nat.add_assoc,List.nil_append] using trace
  · have plain := (plain_return cell (by decide) rc).1
    rw [plain,trace.1]
    simp [Code.slots,Nat.add_assoc]
  · rw [guessed_readings mu r.start r.bits (by have := fit.1; omega)]
    rw [mem]
    rfl
  · exact ⟨(hk 10 (by decide)).trans loaded.1,(hk 11 (by decide)).trans loaded.2.1,
      (hk 13 (by decide)).trans loaded.2.2.1,(hk 14 (by decide)).trans loaded.2.2.2⟩

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCellTraceSite
section
/-! # Actual typed scalar reports on local packed site banks

Append the bit-major scalar report after the site's guessed and supplied
words. Locality preserves its complete guard/observation result, including
the physical padded slabs and grouped ties in a born bottom box. Summing the
real typed checker tails against the native scalar product recovers the
original packed field value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.PackedSite

open Crossing CellSparse FieldDirectory Packing.Inherited VPVNP RAMSerialization
open scoped Classical BigOperators
open private bits_left bits_right from OAI.Fused.B0349x0
open private lookupPrefix lookupSuffix reportBits_eq from OAI.Fused.B0307x3
open private bitDigits from OAI.Fused.B0258x11
open private prod_counted from OAI.Fused.B0194x2

variable (s : Site) {F : Type*} [Fintype F]

/-- Exact bit-major report metadata on top of the original physical inherited site. -/
def directory (scalars digits : ℕ) : Directory :=
  {s.directory with reportedCounts := FiniteEvaluator.Reports.fields s.size scalars digits}

/-- Supplied old lanes followed by the actual scalar report bits. -/
def external {digits : ℕ} (x : Fin s.incoming → Bool) (c : Fin (Fintype.card F) → Fin digits → Bool) :=
  List.ofFn x ++ Copied.reportBits c

/-- The original packed site sees the same actual bank on all of its allocated addresses. -/
theorem observation {digits : ℕ} (locality : s.Local) (g : Fin s.work → Bool) (x : Fin s.incoming → Bool)
    (c : Fin (Fintype.card F) → Fin digits → Bool) :
    s.observe (lookup (List.ofFn g ++ external s x c)) = s.observe (bits g x) := by
  apply locality
  intro i hi
  by_cases left : i < s.work
  · exact (lookupPrefix g _ ⟨i,left⟩).trans (bits_left g x ⟨i,left⟩).symm
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt left)
    have hj : j < s.incoming := by change s.work+j < s.work+s.incoming at hi; omega
    rw [lookupSuffix]
    exact (lookupPrefix x _ ⟨j,hj⟩).trans (bits_right g x ⟨j,hj⟩).symm

/-- Each genuine report row reads its advertised scalar digit after the original entire bank. -/
theorem report_read {digits : ℕ} (g : Fin s.work → Bool) (x : Fin s.incoming → Bool)
    (c : Fin (Fintype.card F) → Fin digits → Bool) (v : Fin (Fintype.card F)) (i : Fin digits) :
    lookup (List.ofFn g ++ external s x c) (s.size+(finProdFinEquiv (i,v)).val) = c v i := by
  rw [Site.size,Nat.add_assoc,lookupSuffix,external,lookupSuffix,reportBits_eq]
  simp only [lookup,List.head?_drop,List.getElem?_ofFn,dite_eq_left (finProdFinEquiv (i,v)).isLt,
    Fin.eta,Option.getD_some]
  exact congrArg (fun p : Fin digits × Fin (Fintype.card F) => c p.2 p.1) (finProdFinEquiv.symm_apply_apply (i,v))

private theorem word_digits (b : ℕ → Bool) (xs : List ℕ) : word b xs = FieldPowers.digits (xs.map b) := by
  induction xs with
  | nil => rfl
  | cons i is ih => cases e : b i <;> simp [word,FieldPowers.digits,e,ih]

/-- The fixed field alphabet contains every selected ID, and each little-endian
report word gives its true number of occurrences in this local observation. -/
def ValidReport {digits : ℕ} (obs : List (Bool × Option ℕ)) (c : Fin (Fintype.card F) → Fin digits → Bool) : Prop :=
  (∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F) ∧
    ∀ j : Fin (Fintype.card F), (obs.filterMap Prod.snd).count j.val = FieldPowers.digits (List.ofFn (c j))

private theorem counts {digits : ℕ} (obs : List (Bool × Option ℕ)) (g : Fin s.work → Bool)
    (x : Fin s.incoming → Bool) (c : Fin (Fintype.card F) → Fin digits → Bool) :
    countsValid (lookup (List.ofFn g ++ external s x c)) (directory s (Fintype.card F) digits).reportedCounts obs ↔
      ValidReport obs c := by
  let rows := FiniteEvaluator.Reports.fields s.size (Fintype.card F) digits
  have hlen : rows.length=Fintype.card F := by simp [rows,FiniteEvaluator.Reports.fields]
  have hd (j : Fin rows.length) :
      word (lookup (List.ofFn g ++ external s x c)) rows[j] = FieldPowers.digits (List.ofFn (c (Fin.cast hlen j))) := by
    have row : rows[j] = List.ofFn fun i : Fin digits => s.size+(finProdFinEquiv (i,Fin.cast hlen j)).val := by
      change (List.ofFn fun v : Fin (Fintype.card F) => List.ofFn fun i : Fin digits =>
        s.size+(finProdFinEquiv (i,v)).val)[j.val] = _
      rw [List.getElem_ofFn]
      rfl
    rw [row,word_digits,List.map_ofFn]
    congr 2
    funext i
    exact report_read s g x c (Fin.cast hlen j) i
  change countsValid _ rows obs ↔ _
  unfold countsValid ValidReport
  constructor
  · rintro ⟨range,mul⟩
    refine ⟨by simpa only [hlen] using range,fun j => ?_⟩
    exact (mul (Fin.cast hlen.symm j)).trans (hd (Fin.cast hlen.symm j))
  · rintro ⟨range,mul⟩
    refine ⟨by simpa only [hlen] using range,fun j => ?_⟩
    exact (mul (Fin.cast hlen j)).trans (hd j).symm

private theorem raw (scalars digits : ℕ) (b : ℕ → Bool) :
    (directory s scalars digits).weight b = (s.observe b).elim 0 (fun obs =>
      if countsValid b (directory s scalars digits).reportedCounts obs then
        if (obs.map Prod.fst).foldl Bool.xor false then -1 else 1 else 0) := by
  have eq : (directory s scalars digits).observations b=s.directory.observations b := rfl
  unfold Directory.weight Site.observe
  rw [eq]
  by_cases pass : ∀ r ∈ s.rows, r.Valid s.boxes b
  · have hp : ∀ r ∈ (directory s scalars digits).records, r.Valid (directory s scalars digits).boxes b := pass
    cases o : s.directory.observations b <;> simp only [ite_eq_left pass,and_iff_right hp,Option.elim_none,Option.elim_some]
  · have hp : ¬(∀ r ∈ (directory s scalars digits).records, r.Valid (directory s scalars digits).boxes b) := pass
    cases o : s.directory.observations b <;> simp [pass,hp]

/-- The physical sparse directory returns its original site's sign precisely
on the correct scalar count report. A rejected packed site returns zero. -/
theorem entry {digits : ℕ} (locality : s.Local) (g : Fin s.work → Bool) (x : Fin s.incoming → Bool)
    (c : Fin (Fintype.card F) → Fin digits → Bool) :
    (directory s (Fintype.card F) digits).weight (lookup (List.ofFn g ++ external s x c)) =
      (s.observe (bits g x)).elim 0 (fun obs => if ValidReport obs c then
        if (obs.map Prod.fst).foldl Bool.xor false then -1 else 1 else 0) := by
  rw [raw,observation s locality]
  cases h : s.observe (bits g x) <;> simp only [Option.elim_none,Option.elim_some,counts]

/-- There is one binary field report even when some original factors have
no scalar ID, or an ID representing the zero element. -/
theorem uniqueReport {digits : ℕ} (obs : List (Bool × Option ℕ))
    (range : ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : (obs.filterMap Prod.snd).length < 2^digits) :
    ∃! c : Fin (Fintype.card F) → Fin digits → Bool, ValidReport obs c := by
  let n (j : Fin (Fintype.card F)) : Fin (2^digits) :=
    ⟨(obs.filterMap Prod.snd).count j.val,(List.count_le_length ..).trans_lt fit⟩
  refine ⟨fun j => wordBits digits (n j),⟨range,fun j => by simp [bitDigits,n]⟩,?_⟩
  intro c hc
  funext j
  apply (wordBits digits).symm.injective
  apply Fin.ext
  simpa only [bitDigits,n,Equiv.symm_apply_apply] using (hc.2 j).symm

/-- On a fixed packed bank, summing the true residual checker paths and the
bit-major scalar scanner over report choices recovers the packed field output. -/
theorem residual_field {digits : ℕ} [Field F] (locality : s.Local) (g : Fin s.work → Bool) (x : Fin s.incoming → Bool)
    (range : ∀ obs, s.observe (bits g x)=some obs → ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : ∀ obs, s.observe (bits g x)=some obs → (obs.filterMap Prod.snd).length < 2^digits) :
    (∑ c : Fin (Fintype.card F) → Fin digits → Bool,
      ((∑ p ∈ Compact.assignmentTails (directory s (Fintype.card F) digits) [] (List.ofFn g) (external s x c),
        TeamTape.haltWeight true p.2 : ℤ) : F) *
        ∏ v, (Fintype.equivFin F).symm v ^ FieldPowers.digits (List.ofFn (c v))) =
      (s.observe (bits g x)).elim 0 (fieldWeight (FieldPowers.entry (Fintype.equivFin F).symm)) := by
  simp only [Compact.assignmentTails_sum,entry s locality]
  cases ho : s.observe (bits g x) with
  | none => simp
  | some obs =>
    simp only [Option.elim_some]
    obtain ⟨c,hc,uc⟩ := uniqueReport (F := F) obs (range obs ho) (fit obs ho)
    rw [Finset.sum_eq_single c]
    · rw [ite_eq_left hc,fieldWeight,prod_counted (Fintype.equivFin F).symm _ (range obs ho)]
      simp only [← hc.2]
      split <;> simp
    · intro b _ hb
      simp [ite_eq_right (fun h => hb (uc b h))]
    · simp

/-- The sum over all original private assignments equals the true inherited
site table on this supplied word. -/
theorem site_field {digits : ℕ} [Field F] (locality : s.Local) (x : Fin s.incoming → Bool)
    (range : ∀ (g : Fin s.work → Bool) obs, s.observe (bits g x)=some obs → ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : ∀ (g : Fin s.work → Bool) obs, s.observe (bits g x)=some obs → (obs.filterMap Prod.snd).length < 2^digits) :
    (∑ g : Fin s.work → Bool, ∑ c : Fin (Fintype.card F) → Fin digits → Bool,
      ((∑ p ∈ Compact.assignmentTails (directory s (Fintype.card F) digits) [] (List.ofFn g) (external s x c),
        TeamTape.haltWeight true p.2 : ℤ) : F) *
        ∏ v, (Fintype.equivFin F).symm v ^ FieldPowers.digits (List.ofFn (c v))) =
      s.value (fieldWeight (FieldPowers.entry (Fintype.equivFin F).symm)) x :=
  Finset.sum_congr rfl fun g _ => residual_field s locality g x (range g) (fit g)

end FiniteDiagonal.CellTrace.PackedSite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedCovers
section
/-! # Exact coverage by the inherited sparse layer

The real interval starts stay inside both generations of incidence words,
every emitted lane reads its specified physical successor, and every old
input bit belongs to a row. This discharges the coverage premise of the
unique-staging calculation for the concrete combining operation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.SeedIntervals Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (binName : S → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (v : p.layout.Site)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable {old next np : ℕ} (oldID : p.layout.Edge ↪ Fin old) (nextID : (G e p bin perm positive first q).Edge ↪ Fin next) (portID : P ↪ Fin np)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "rows₀" => layerSlice e p bin perm binName positive first q v oldID nextID portID
local notation3 "cuts₀" => layerCuts e p bin perm binName positive first q v oldID nextID portID
local notation3 "read₀" => layerRead e p bin perm positive first q v oldID nextID portID
local notation3 "old₀" => sourceOrder p.layout oldID portID v
local notation3 "new₀" => sourceOrder G₀ nextID portID (.inl v)
local notation3 "d₀" => priorDescriptor (m := m) p bin perm binName

private theorem row_limits (r : LayerRow p v) :
    (rows₀ r).oldStart + (rows₀ r).width ≤ incoming p.layout v ∧
      (rows₀ r).newStart + (rows₀ r).width ≤ incoming G₀ (.inl v) := by
  rcases r with ⟨z,b⟩ | u
  · let z' := oldBandWire e p bin perm positive first q v z b
    have h := priorEnd (m := m) p bin perm binName v z b
    have ho := wireEnd_le p.layout oldID portID v z
    have hn := wireEnd_le G₀ nextID portID (.inl v) z'
    have hw : (G₀).width z'.val = (d₀ z.val b).span :=
      (oldBandWire_width e p bin perm positive first q v z b).trans (priorSpan (m := m) p bin perm binName v z b)
    change wireStart p.layout oldID portID v z + (d₀ z.val b).localStart + (d₀ z.val b).span ≤ _ ∧
      wireStart G₀ nextID portID (.inl v) z' + (d₀ z.val b).span ≤ _
    refine ⟨?_, hw ▸ hn⟩
    exact (Nat.add_assoc _ _ _).le.trans ((Nat.add_le_add_left h _).trans ho)
  · exact ⟨portEnd_le p.layout oldID portID v u,portEnd_le G₀ nextID portID (.inl v)
      (portOfOld e p bin perm positive first q v u)⟩

private theorem band_ordinal (z : Incident p.layout v) (b : Band D)
    (k : Fin ((layout p.layout bin perm m).width (z.val,b))) :
    let kOld := old₀ (.inl ⟨z,(p.layout.bandOrder (label p.layout bin perm m) z.val b k).val⟩)
    kOld.val = (rows₀ (.inl (z,b))).oldStart+k.val ∧
      (read₀ kOld).val = (rows₀ (.inl (z,b))).newStart+k.val := by
  intro kOld
  constructor
  · rw [show kOld.val = _ from wireOrdinal p.layout oldID portID v z _,priorOrdinal (m := m) p bin perm binName]
    exact (Nat.add_assoc _ _ _).symm
  · change (new₀ (laneOfOld e p bin perm positive first q v ((old₀).symm (old₀ _)))).val = _
    rw [Equiv.symm_apply_apply,lane_band]
    exact wireOrdinal G₀ nextID portID (.inl v) (oldBandWire e p bin perm positive first q v z b)
      (Fin.cast (oldBandWire_width e p bin perm positive first q v z b).symm k)

private theorem row_lane (r : LayerRow p v) (i : Fin ((rows₀ r).width)) :
    ∃ k : Fin (incoming p.layout v), k.val = (rows₀ r).oldStart+i.val ∧
      (read₀ k).val = (rows₀ r).newStart+i.val := by
  rcases r with ⟨z,b⟩ | u
  · let j := Fin.cast (priorSpan (m := m) p bin perm binName v z b).symm i
    exact ⟨_,band_ordinal e p bin perm binName positive first q v oldID nextID portID z b j⟩
  · let k := old₀ (.inr ⟨u,i⟩)
    refine ⟨k,portOrdinal p.layout oldID portID v u i,?_⟩
    change (new₀ (laneOfOld e p bin perm positive first q v ((old₀).symm (old₀ (.inr ⟨u,i⟩))))).val = _
    rw [Equiv.symm_apply_apply]
    exact portOrdinal G₀ nextID portID (.inl v) (portOfOld e p bin perm positive first q v u) i

/-- The genuine sparse intervals of this retained site cover exactly its named old
incidence lanes in the two virtual address arrays, for every histogram branch. -/
theorem layer_covers : Covers (incoming p.layout v) (incoming G₀ (.inl v)) cuts₀ read₀ := by
  have hm {x : Slice} : x ∈ cuts₀ ↔ ∃ r, x = rows₀ r :=
    mem_layerCuts e p bin perm binName positive first q v oldID nextID portID
  have lim := row_limits e p bin perm binName positive first q v oldID nextID portID
  have hold : ∀ s ∈ cuts₀, s.oldStart+s.width ≤ incoming p.layout v := by
    intro s hs
    obtain ⟨r,rfl⟩ := hm.mp hs
    exact (lim r).1
  have hnew : ∀ s ∈ cuts₀, s.newStart+s.width ≤ incoming G₀ (.inl v) := by
    intro s hs
    obtain ⟨r,rfl⟩ := hm.mp hs
    exact (lim r).2
  refine ⟨hold,hnew,?_,?_⟩
  · intro s hs i
    obtain ⟨r,rfl⟩ := (hm.mp hs)
    obtain ⟨k,hk,hn⟩ := row_lane e p bin perm binName positive first q v oldID nextID portID r i
    exact (congrArg (fun x => (read₀ x).val) (Fin.ext hk).symm).trans hn
  · intro k
    obtain ⟨(⟨z,i⟩ | ⟨u,i⟩),rfl⟩ := (old₀).surjective k
    · obtain ⟨⟨b,j⟩,rfl⟩ := (p.layout.bandIndex (label p.layout bin perm m) z.val).surjective i
      let r : LayerRow p v := .inl (z,b)
      refine ⟨rows₀ r,hm.mpr ⟨r,rfl⟩,Fin.cast (priorSpan (m := m) p bin perm binName v z b) j,?_⟩
      exact (band_ordinal e p bin perm binName positive first q v oldID nextID portID z b j).1.symm
    · let r : LayerRow p v := .inr u
      exact ⟨rows₀ r,hm.mpr ⟨r,rfl⟩,i,(portOrdinal p.layout oldID portID v u i).symm⟩

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedRowNames
section
/-! # Stable public names of inherited incidence rows

Each old cable reserves two endpoint rows per band. A loop uses only its source
row. Ports use their unique attached site. A site's ordered history block is
obtained by restricting this single rectangular public order to that site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.CombiningStep
open scoped Classical

/-- Sparse slots reserved for the clipped endpoint rows and the attached port rows. -/
abbrev Row (old D np : ℕ) := ((Fin old × Band D) × Bool) ⊕ Fin np

variable {D m old np : ℕ} {K : Type*} {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (edgeID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (v : p.layout.Site)

/-- Name one site's intervals in the public rectangle; loops select the source column. -/
noncomputable def name : LayerRow p v ↪ Row old D np where
  toFun
    | .inl (z,b) => .inl ((edgeID z.val,b),decide (p.layout.src z.val = v))
    | .inr u => .inr (portID u.val)
  inj' := by
    rintro (⟨z,b⟩|u) (⟨z',b'⟩|u') h
    · simp only [Sum.inl.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨h₁,rfl⟩,_⟩ := h
      obtain rfl := Subtype.ext (edgeID.injective h₁)
      rfl
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (Subtype.ext (portID.injective (Sum.inr.inj h)))

/-- Integer indexing of the entire fixed rectangle, independent of all labels and widths. -/
noncomputable def order : Row old D np ≃ Fin (Fintype.card (Row old D np)) := Fintype.equivFin _

variable [Fintype P]

/-- Increasing order of this site's actual sparse source names. -/
noncomputable def index : Fin (Fintype.card (LayerRow p v)) ≃ LayerRow p v :=
  let r := (name p edgeID portID v).trans order.toEmbedding
  letI := LinearOrder.lift' r r.injective
  (Fintype.orderIsoFinOfCardEq _ rfl).toEquiv

/-- Comparing local indices is precisely comparing their public rectangle names. -/
theorem index_lt (i j : Fin (Fintype.card (LayerRow p v))) :
    order (name p edgeID portID v (index p edgeID portID v i)) <
      order (name p edgeID portID v (index p edgeID portID v j)) ↔ i < j := by
  let r := (name p edgeID portID v).trans order.toEmbedding
  let _ := LinearOrder.lift' r r.injective
  exact (Fintype.orderIsoFinOfCardEq (LayerRow p v) rfl).lt_iff_lt

variable [NeZero D] [Field K] (e : PaidIdentity K D m) {S : Type} [Fintype S]
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (binName : S → ℕ)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {next : ℕ} (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next)

local notation3 "sl" => layerSlice e p bin perm binName positive first q v edgeID nextID portID

/-- Actual emitted list of clipped rows for a retained site's history block. -/
noncomputable def orderedCuts : List Slice := List.ofFn (sl ∘ index p edgeID portID v)

/-- Sorting the rows of a site by public names preserves their exact multiplicities. -/
theorem ordered_perm : (orderedCuts p edgeID portID v e bin perm binName positive first q nextID).Perm
    (layerCuts e p bin perm binName positive first q v edgeID nextID portID) := by
  let a := Fintype.equivFin (LayerRow p v)
  let σ := (index p edgeID portID v).trans a
  have h := Equiv.Perm.ofFn_comp_perm σ (sl ∘ a.symm)
  simpa [orderedCuts,layerCuts,σ,a,Function.comp_def] using h

/-- Coverage of the old incidence words is independent of the order of the sparse ties. -/
theorem covers_perm {n m : ℕ} {read : Fin n → Fin m} {a b : List Slice}
    (p : a.Perm b) (h : Covers n m b read) : Covers n m a read where
  oldFit r hr := h.oldFit r (p.mem_iff.mp hr)
  newFit r hr := h.newFit r (p.mem_iff.mp hr)
  agrees r hr i := h.agrees r (p.mem_iff.mp hr) i
  covers k := by
    obtain ⟨r,hr,i,hi⟩ := h.covers k
    exact ⟨r,p.mem_iff.mpr hr,i,hi⟩

/-- Stable public execution realizes the same physical lane reconstruction as the geometric cut. -/
theorem ordered_covers : Covers (incoming p.layout v) (incoming (output e p bin perm positive first q).layout (.inl v))
    (orderedCuts p edgeID portID v e bin perm binName positive first q nextID)
    (layerRead e p bin perm positive first q v edgeID nextID portID) :=
  covers_perm (ordered_perm p edgeID portID v e bin perm binName positive first q nextID)
    (layer_covers e p bin perm binName positive first q v edgeID nextID portID)

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedLayerFilter
section
/-! # Stable filtering of the inherited-layer rectangle at a real site

The static source rectangle enumerates all candidate edge-side and port slots.
Selecting exactly the names incident at a site yields the precise chronological
order used in its installed program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m old np : ℕ} {K : Type*} {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable (edgeID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (v : p.layout.Site)

/-- Reading all live names in ascending rectangular ordinal produces exactly the
ordered local row list, including all zero-width real bands. -/
theorem filtered_names (keep : Row old D np → Bool)
    (real : ∀ r, keep r = true ↔ ∃ a, name p edgeID portID v a = r) :
    ((List.finRange (Fintype.card (Row old D np))).filter (fun i => keep (order.symm i))).map order.symm =
      List.ofFn (fun i => name p edgeID portID v (index p edgeID portID v i)) := by
  let M := Fintype.card (Row old D np)
  let n := Fintype.card (LayerRow p v)
  let ids := fun i : Fin n => order (name p edgeID portID v (index p edgeID portID v i))
  let left := (List.finRange M).filter fun i => keep (order.symm i)
  have mono : StrictMono ids := fun i j h => (index_lt p edgeID portID v i j).2 h
  have mem (i : Fin M) : i ∈ left ↔ i ∈ List.ofFn ids := by
    simp only [left,List.mem_filter,List.mem_finRange,true_and,real,List.mem_ofFn]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨(index p edgeID portID v).symm a,by
        simp only [ids,Equiv.apply_symm_apply,ha]⟩
    · rintro ⟨a,ha⟩
      exact ⟨index p edgeID portID v a,by rw [←ha]; simp [ids]⟩
  have dup : (List.ofFn ids).Nodup := List.nodup_ofFn.mpr mono.injective
  have perm := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) dup).mpr mem
  have sortedFin : (List.finRange M).Pairwise (· ≤ ·) :=
    List.ofFn_id M ▸ (monotone_id : Monotone (id : Fin M → Fin M)).sortedLE_ofFn.pairwise
  have eqn : left = List.ofFn ids := perm.eq_of_pairwise' (sortedFin.filter _) mono.monotone.sortedLE_ofFn.pairwise
  change left.map order.symm = _
  rw [eqn,List.map_ofFn]
  simp only [ids,Function.comp_def,Equiv.symm_apply_apply]
  rfl

variable [NeZero D] [Field K] (e : PaidIdentity K D m) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {next : ℕ} (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next)

/-- If each surviving physical row decodes its own slice, the dense section reads
exactly the entire layer of the site's private retained program. -/
theorem filtered_cuts (keep : Row old D np → Bool)
    (real : ∀ r, keep r = true ↔ ∃ a, name p edgeID portID v a = r) (read : Row old D np → Slice)
    (correct : ∀ a, read (name p edgeID portID v a) = layerSlice e p bin perm binName positive first q v edgeID nextID portID a) :
    (((List.finRange (Fintype.card (Row old D np))).filter (fun i => keep (order.symm i))).map order.symm).map read =
      orderedCuts p edgeID portID v e bin perm binName positive first q nextID := by
  rw [filtered_names p edgeID portID v keep real,List.map_ofFn]
  simp only [Function.comp_def,correct,orderedCuts]

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedLayerCircuit
section
/-! # Public source fields of every inherited equality row

Two static successor hook candidates and the retained candidate are available
at known slots. The live hook flag chooses which address to read. The old
source and destination pointer comparison suppresses the second row of a loop.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows CellAddressCircuit
open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private eqWord eqWord_eval eqWord_size from OAI.Fused.B0289
open scoped Classical

/-- Six numeric operands needed by an inherited equality command. -/
inductive Arg where | work | extent | oldBase | clip | newBase | width
  deriving DecidableEq

instance : Fintype Arg := ⟨{.work,.extent,.oldBase,.clip,.newBase,.width},by intro x; cases x <;> simp⟩

/-- A public row carries its enable bit, the owning site pointer, and six scalar operands. -/
abbrev Column (d w : ℕ) := Unit ⊕ (Fin d ⊕ (Arg × Fin w))

variable {D m old np seeds d w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Pointers to the actual preceding and successor sparse circuit fields. -/
structure Fields (σ : Type*) where
  /-- Presence of an old cable row, including live cables of width zero. -/
  occupied : Fin old → σ
  /-- Static occupancy of the exterior argument directory. -/
  portUsed : Fin np → Bool
  /-- Presence of each sewn successor row. -/
  successor : Fin (edgeCapacity e old seeds) → σ
  /-- Old source, destination and attachment names. -/
  pointer : End old np → Fin d → σ
  /-- Old canonical incidence starts, from the singleton-cell view pass. -/
  oldView : End old np → Fin w → σ
  /-- New canonical incidence starts, from the successor view pass. -/
  newView : End (edgeCapacity e old seeds) np → Fin w → σ
  /-- Actual clipped old starts and spans from the band cutting circuit. -/
  cut : Fin old × Band D → CutCircuit.Result → Fin w → σ
  /-- Current exterior word widths, unchanged by the cut pass. -/
  portWidth : Fin np → Fin w → σ
  /-- Lookup of the owning site's old private work prefix. -/
  work : End old np → Fin w → σ
  /-- Lookup of the owning site's full old extent (work plus old incoming). -/
  extent : End old np → Fin w → σ

/-- Select source or destination of an old endpoint row. -/
def edgeEnd {M n : ℕ} (r : Fin M) (side : Bool) : End M n :=
  .inl (if side then .inl r else .inr r)

/-- The endpoint supplying a public row's pointer and old local address. -/
def endpoint : Row old D np → End old np
  | .inl ((r,_),side) => edgeEnd r side
  | .inr p => .inr p

variable {σ : Type*} [Fintype σ] (F : Fields (old := old) (np := np) (seeds := seeds) (d := d) (w := w) e σ)

private def chosen (r : Fin old) (b : Band D) : Expr σ :=
  .input (F.successor (bandCandidate e seeds 0 r b))

private def distinctEnds (r : Fin old) : Expr σ :=
  .not (eqWord (fun j => .input (F.pointer (.inl (.inl r)) j)) (fun j => .input (F.pointer (.inl (.inr r)) j)))

private def enabled : Row old D np → Expr σ
  | .inr p => .const (F.portUsed p)
  | .inl ((r,_),true) => .input (F.occupied r)
  | .inl ((r,_),false) => .and (.input (F.occupied r)) (distinctEnds e F r)

private def next (r : Fin old) (b : Band D) (side : Bool) (j : Fin w) : Expr σ :=
  mux (chosen e F r b) (.input (F.newView (edgeEnd (bandCandidate e seeds (if side then 0 else 1) r b) true) j))
    (.input (F.newView (edgeEnd (bandCandidate e seeds 2 r b) side) j))

private def operand (row : Row old D np) (j : Fin w) : Arg → Expr σ
  | .work => .input (F.work (endpoint row) j)
  | .extent => .input (F.extent (endpoint row) j)
  | .oldBase => .input (F.oldView (endpoint row) j)
  | .clip => row.elim (fun u => .input (F.cut u.1 .start j)) (fun _ => .const false)
  | .newBase => row.elim (fun u => next e F u.1.1 u.1.2 u.2 j) (fun p => .input (F.newView (.inr p) j))
  | .width => row.elim (fun u => .input (F.cut u.1 .span j)) (fun p => .input (F.portWidth p j))

private def expression : Row old D np × Column d w → Expr σ
  | (r,.inl ()) => enabled e F r
  | (r,.inr (.inl j)) => .input (F.pointer (endpoint r) j)
  | (r,.inr (.inr (a,j))) => operand e F r j a

/-- A single fixed sparse pass supplying the fields of every possible old endpoint/port tie. -/
noncomputable def source : Frame σ (Row old D np × Column d w) := (Frame.initial id).step (expression e F)

/-- Gate bound of the source/retained mux pass, allowing arbitrary endpoint and width word sizes. -/
theorem source_size : (source e F).size ≤ Fintype.card (Row old D np) * (1+d+6*w)*(30*d+16) := by
  have he (r : Fin old) : (distinctEnds e F r).size ≤ 30*d+4 := by
    have h := eqWord_size (fun j => (StatementCircuit.Expr.input (F.pointer (.inl (.inl r)) j)))
      (fun j => (StatementCircuit.Expr.input (F.pointer (.inl (.inr r)) j))) (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [distinctEnds,StatementCircuit.Expr.size]
    omega
  have bound (i : Row old D np × Column d w) : (expression e F i).size ≤ 30*d+16 := by
    rcases i with ⟨row,col⟩
    rcases row with ⟨⟨r,b⟩,side⟩ | p
    all_goals rcases col with u | j | ⟨a,j⟩
    all_goals try cases u
    all_goals first | cases side <;> cases a | cases side | cases a | skip
    all_goals simp only [expression,enabled,operand,Sum.elim_inl,Sum.elim_inr,next,
      mux,chosen,StatementCircuit.Expr.size]
    all_goals first | omega | exact (by have := he r; omega)
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (expression e F) (30*d+16) bound
  have hA : Fintype.card Arg = 6 := by decide
  simpa [source,Fintype.card_prod,Fintype.card_sum,hA,Nat.add_assoc] using h

/-- The source flag reads old row presence and suppresses precisely the duplicated destination of a loop. -/
theorem source_live (x : σ → Bool) (r : Fin old) (b : Band D) (side : Bool) :
    (source e F).eval x (.inl ((r,b),side),.inl ()) = true ↔ x (F.occupied r) = true ∧
    (side = true ∨ value (x ∘ F.pointer (.inl (.inl r))) ≠ value (x ∘ F.pointer (.inl (.inr r)))) := by
  cases side
  · simp only [source,Frame.step_eval,expression,enabled,distinctEnds,StatementCircuit.Expr.eval,
      Bool.and_eq_true,Bool.not_eq_true',Bool.false_eq_true,false_or]
    have h := eqWord_eval (fun j => StatementCircuit.Expr.input (F.pointer (.inl (.inl r)) j))
      (fun j => StatementCircuit.Expr.input (F.pointer (.inl (.inr r)) j)) ((Frame.initial id).eval x)
    simp only [wordValue,StatementCircuit.Expr.eval,Frame.initial_eval,id_eq] at *
    rw [Bool.eq_false_iff]
    exact and_congr_right' (not_congr h)
  · simp [source,expression,enabled,StatementCircuit.Expr.eval]

/-- Exterior row presence comes directly from the fixed argument layout. -/
theorem source_port_live (x : σ → Bool) (p : Fin np) :
    (source e F).eval x (.inr p,.inl ()) = F.portUsed p := by
  simp [source,expression,enabled,StatementCircuit.Expr.eval]

/-- The stored owner is the actual pointer of this endpoint or argument. -/
theorem source_owner (x : σ → Bool) (r : Row old D np) (j : Fin d) :
    (source e F).eval x (r,.inr (.inl j)) = x (F.pointer (endpoint r) j) := by
  simp [source,expression,StatementCircuit.Expr.eval]

/-- Values selected from the previously computed old and new physical directory columns. -/
def argValue (x : σ → Bool) (row : Row old D np) : Arg → ℕ
  | .work => value (x ∘ F.work (endpoint row))
  | .extent => value (x ∘ F.extent (endpoint row))
  | .oldBase => value (x ∘ F.oldView (endpoint row))
  | .clip => row.elim (fun u => value (x ∘ F.cut u.1 .start)) (fun _ => 0)
  | .newBase => row.elim (fun u =>
      if x (F.successor (bandCandidate e seeds 0 u.1.1 u.1.2)) then
        value (x ∘ F.newView (edgeEnd (bandCandidate e seeds (if u.2 then 0 else 1) u.1.1 u.1.2) true))
      else value (x ∘ F.newView (edgeEnd (bandCandidate e seeds 2 u.1.1 u.1.2) u.2)))
    (fun p => value (x ∘ F.newView (.inr p)))
  | .width => row.elim (fun u => value (x ∘ F.cut u.1 .span)) (fun p => value (x ∘ F.portWidth p))

open private zero_value from OAI.Fused.B0330x0

/-- Each returned field has its prescribed scalar value on every actual assignment. -/
theorem source_value (x : σ → Bool) (row : Row old D np) (a : Arg) :
    value (fun j => (source e F).eval x (row,.inr (.inr (a,j)))) = argValue e F x row a := by
  cases row with
  | inl u =>
    cases hx : x (F.successor (bandCandidate e seeds 0 u.1.1 u.1.2)) <;> cases a <;>
      simp [source,expression,operand,argValue,chosen,next,mux_eval,StatementCircuit.Expr.eval,hx,Function.comp_def]
  | inr p => cases a <;>
      simp [source,expression,operand,argValue,StatementCircuit.Expr.eval,Function.comp_def,zero_value]

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedLayerInputs
section
/-! # Reading old and successor incidence data for a shortening epoch

Two address scans and two batched site lookups are shared by every inherited
endpoint row. The band table is the public clipped-interval circuit. No query
inspects any one-copy private factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows CellAddressCircuit
open ParseBatchSort VPVNP.VerifierNetwork PackedHistogram
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]

/-- All previously computed incidence and extent columns shared in this sparse pass. -/
abbrev Table (σ : Type*) (s old np seeds w : ℕ) :=
  σ ⊕ ((CellAddressViews.View s old np s × Fin w) ⊕
    ((CellAddressViews.View (siteCapacity e s seeds) (edgeCapacity e old seeds) np (siteCapacity e s seeds) × Fin w) ⊕
     (((Fin old × Band D) × CutCircuit.Result × Fin w) ⊕ ((End old np × Fin w) ⊕ (End old np × Fin w)))))

variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)

/-- One batched lookup for all cable ends and ports, using the stable old site-name table. -/
noncomputable def prefixFrame (field : Fin s → Fin w → σ) : Frame σ (End old np × Fin w) :=
  PackedLookup.lookup (layout (Fin s) (End old np)) oldF.sites (fun v j => .input (field v j))
    (fun u j => .input (oldF.ptr u j))

/-- Exact extent or private width of the site named by a real endpoint. -/
theorem prefix_value (field : Fin s → Fin w → σ) (x : σ → Bool) (v : Fin s) (u : End old np)
    (h : value (x ∘ oldF.ptr u) = (oldF.sites v).val) :
    value (fun j => (prefixFrame oldF field).eval x (u,j)) = value (x ∘ field v) :=
  PackedLookup.lookup_value _ _ _ _ x u v h

/-- Preserve the upstream raw pins, and compute the singleton-cell starts and both site prefixes. -/
noncomputable def table : Frame σ (Table e σ s old np seeds w) :=
  (parallelFrame (Views.frame oldF) (parallelFrame (Views.frame newF)
    (parallelFrame cut (parallelFrame (prefixFrame oldF work) (prefixFrame oldF extent))))).withInput

/-- Size is additive in the actual two scans, two lookups and the one clip pass. -/
theorem table_size : (table e oldF newF cut work extent).size =
    (Views.frame oldF).size + ((Views.frame newF).size + (cut.size + ((prefixFrame oldF work).size +
      (prefixFrame oldF extent).size))) := by simp [table]

variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)

/-- Concrete wire names in the joined old/new address and clipped-interval table. -/
def tableFields : Fields (old := old) (np := np) (seeds := seeds) (d := d) (w := w) e (Table e σ s old np seeds w) where
  occupied i := .inl (occupied i)
  portUsed := portUsed
  successor i := .inl (successor i)
  pointer u j := .inl (oldF.ptr u j)
  oldView u j := .inr (.inl (.inl u,j))
  newView u j := .inr (.inr (.inl (.inl u,j)))
  cut r a j := .inr (.inr (.inr (.inl (r,a,j))))
  portWidth p j := .inl (oldF.portWidth p j)
  work u j := .inr (.inr (.inr (.inr (.inl (u,j)))))
  extent u j := .inr (.inr (.inr (.inr (.inr (u,j)))))

/-- Executable inherited operand frame assembled on the same branch's old and sewn directories. -/
noncomputable def inputs : Frame σ (Row old D np × Column d w) :=
  (source e (tableFields e oldF occupied portUsed successor)).subst (table e oldF newF cut work extent)

/-- The public two-epoch reader charges every shared lookup and scan once. -/
theorem inputs_size : (inputs e oldF newF cut work extent occupied portUsed successor).size ≤
    (table e oldF newF cut work extent).size + Fintype.card (Row old D np)*(1+d+6*w)*(30*d+16) := by
  simpa only [inputs,Frame.subst_size] using Nat.add_le_add_left
    (source_size e (tableFields e oldF occupied portUsed successor)) (table e oldF newF cut work extent).size

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedLayerEmit
section
/-! # Freezing the nine scalar words of an inherited sparse tie

The row is emitted with site-local addresses. Its two address positions are
tagged for the eventual cell prefix. Other positions carry their final values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open CellSparse ParseBatchSort VPVNP.VerifierNetwork Word
open scoped Classical

/-- Static relocation tags of an inherited record in the physical packet ABI. -/
def kind : Fin 9 → Kind := ![.plain,.plain,.plain,.bitAddress,.plain,.plain,.bitAddress,.plain,.plain]

private def add (a b : WidthExpr Arg) := WidthExpr.binary .add a b

/-- Scalar expression of each field of the compact one-copy interval command. -/
def field : Fin 9 → WidthExpr Arg :=
  ![.const 1,.const 1,.field .width,add (.field .work) (add (.field .oldBase) (.field .clip)),
    .const 0,.const 1,add (.field .extent) (.field .newBase),.const 0,.const 1]

/-- A local absolute-address tie read from the actual public operands. -/
def command (x : Arg → ℕ) : Record :=
  .equal 1 (x .width) ⟨x .work+(x .oldBase+x .clip),0,1⟩ ⟨x .extent+x .newBase,0,1⟩

/-- The nine emitted fields and their tags are exactly the annotated canonical record. -/
theorem fields_command (x : Arg → ℕ) :
    List.ofFn (fun i => (kind i,(field i).eval x)) = marked (command x) := rfl

private theorem field_nodes (i : Fin 9) : (field i).nodes ≤ 5 := by fin_cases i <;> decide

/-- A single local arithmetic pass adds the old and successor starts to their actual
staging prefixes. It preserves the computed owner and enable bit. -/
theorem emit {R σ : Type*} [Fintype R] [Fintype σ] (d w : ℕ)
    (src : Frame σ (R × Column d w)) :
    ∃ f : Frame σ (R × (Unit ⊕ (Fin d ⊕ Fin 9 × Fin w))),
      f.size ≤ src.size + 1 + Fintype.card R * (4500*(w+1)^2) ∧
      (∀ x r, f.eval x (r,.inl ()) = src.eval x (r,.inl ())) ∧
      (∀ x r j, f.eval x (r,.inr (.inl j)) = src.eval x (r,.inr (.inl j))) ∧
      ∀ (x : σ → Bool) (r : R),
        let vals := fun a => value (fun j => src.eval x (r,.inr (.inr (a,j))))
        1 < 2^w → vals .work + (vals .oldBase + vals .clip) < 2^w →
        vals .extent + vals .newBase < 2^w →
        List.ofFn (fun i => (kind i,value (fun j => f.eval x (r,.inr (.inr (i,j)))))) = marked (command vals) := by
  let leaf (q : R × Fin 9) : Frame (R × Column d w) (Fin w) :=
    ((field q.2).frame w).subst (Frame.initial fun i : Arg × Fin w => (q.1,.inr (.inr i)))
  obtain ⟨joint,hsize,eval⟩ := Crossing.exists_parallelFrames leaf
  let names (q : R × (Unit ⊕ (Fin d ⊕ Fin 9 × Fin w))) :
      (R × Column d w) ⊕ (Σ _ : R × Fin 9, Fin w) :=
    match q.2 with
    | .inl () => .inl (q.1,.inl ())
    | .inr (.inl j) => .inl (q.1,.inr (.inl j))
    | .inr (.inr (i,j)) => .inr ⟨(q.1,i),j⟩
  let result := (joint.withInput.select names).subst src
  refine ⟨result,?_,?_,?_,?_⟩
  · have bound (q : R × Fin 9) : (leaf q).size ≤ 500*(w+1)^2 := by
      have h := ((field q.2).frame_size w).trans (Nat.mul_le_mul_right _ (field_nodes q.2))
      simpa [leaf,← Nat.mul_assoc] using h
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun q _ => bound q)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at hs
    simp only [result,Frame.subst_size,Frame.select_size,Frame.withInput_size]
    calc
      _ ≤ src.size + (1 + Fintype.card R*9*(500*(w+1)^2)) := Nat.add_le_add_left
        (hsize.trans (Nat.add_le_add_left hs 1)) _
      _ = _ := by ring
  · intro x r; simp [result,names]
  · intro x r j; simp [result,names]
  · intro x r vals one oldRoom newRoom
    have wordRoom (a : Arg) : vals a < 2^w := value_lt _
    have mid : vals .oldBase + vals .clip < 2^w := by omega
    have fit (i : Fin 9) : (field i).Fits w vals := by
      fin_cases i <;> first
        | exact one
        | exact Nat.two_pow_pos _
        | exact wordRoom _
        | exact ⟨wordRoom .work,⟨wordRoom .oldBase,wordRoom .clip,mid⟩,oldRoom⟩
        | exact ⟨wordRoom _,wordRoom _,newRoom⟩
    have hword (i : Fin 9) : value (fun j => result.eval x (r,.inr (.inr (i,j)))) = (field i).eval vals := by
      let z := fun u : Arg × Fin w => src.eval x (r,.inr (.inr u))
      have hfun : (fun j => result.eval x (r,.inr (.inr (i,j)))) = ((field i).frame w).eval z := by
        funext j
        simp only [result,Frame.subst_eval,Frame.select_eval,names,Frame.withInput_eval_inr,eval,leaf]
        congr 1
        funext u
        simp [z]
      rw [hfun]
      exact (field i).frame_value w z (fit i)
    simpa only [hword] using fields_command vals

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedEndpointViews
section
/-! # Site-incidence scans before persistent work widths are known

Singleton-cell scans use only endpoint names and live widths. Their output
therefore computes the new incoming sizes from which the actual stage widths
are subsequently formed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical CellAddressViews
open ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open private literals eval_literals capacity from OAI.Fused.B0330x1b
open private zero_value from OAI.Fused.B0330x0
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- The physical endpoint pins, including zero-width holes. All site staging and
placement columns are ignored by this virtual scan. -/
structure EndpointData (x : σ → Bool) : Prop where
  /-- The named source of a present cable. -/
  src : ∀ z, value (x ∘ F.ptr (.inl (.inl (edgeID z)))) = (F.sites (siteID (N.src z))).val
  /-- The named destination of a present cable. -/
  dst : ∀ z, value (x ∘ F.ptr (.inl (.inr (edgeID z)))) = (F.sites (siteID (N.dst z))).val
  /-- The site to which an exterior port is attached. -/
  attach : ∀ p, value (x ∘ F.ptr (.inr (portID p))) = (F.sites (siteID (N.attach p))).val
  /-- Cable word width. -/
  edge : ∀ z, value (x ∘ F.edgeWidth (edgeID z)) = N.width z
  /-- Exterior argument width. -/
  port : ∀ p, value (x ∘ F.portWidth (portID p)) = bits p
  /-- Unoccupied old cable slots contribute no lanes. -/
  edgeHole : ∀ i, i ∉ Set.range edgeID → value (x ∘ F.edgeWidth i) = 0
  /-- Unoccupied exterior port slots contribute no lanes. -/
  portHole : ∀ i, i ∉ Set.range portID → value (x ∘ F.portWidth i) = 0

omit [Fintype σ] in
/-- A complete physical directory supplies every field consumed by the virtual scan. -/
theorem EndpointData.of_rep {cell : N.Site → Fin C} {aux : N.Site → ℕ} {x : σ → Bool}
    (h : Represents N cell aux siteID edgeID portID F x) : EndpointData N F siteID edgeID portID x :=
  ⟨h.src,h.dst,h.attach,h.edge,h.port,h.edgeHole,h.portHole⟩

variable {x : σ → Bool} (h : EndpointData N F siteID edgeID portID x)

include h in
private theorem virtual_rep : Represents N siteID (fun _ => 0) siteID edgeID portID (fields F) (literals.eval x) := by
  constructor
  · intro v
    simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using value_encode (F.sites (siteID v))
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.src e
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.dst e
  · intro p; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.attach p
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.edge e
  · intro _; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using zero_value w
  · intro p; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.port p
  · intro i hi; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.edgeHole i hi
  · intro i _; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using zero_value w
  · intro i hi; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.portHole i hi

variable [Fintype P] (fit : ∀ v, incoming N v < 2^w)
include h fit

/-- Read the exact beginning of any incident word, selecting the source for a loop. -/
theorem incident_value (v : N.Site) (z : Incident N v) :
    value (fun j => (Views.frame F).eval x (.inl (Layer.edgeEnd (edgeID z.val) (decide (N.src z.val = v))),j)) =
    wireStart N edgeID portID v z := by
  obtain ⟨z,hz⟩ := z
  have hv := virtual_rep N F siteID edgeID portID h
  by_cases hs : N.src z = v
  · subst v
    simp only [decide_true,Layer.edgeEnd,ite_true,Views.frame,Frame.subst_eval]
    exact (CellAddressViews.source_value N siteID (fun _ => 0) siteID edgeID portID (fields F) hv
      (capacity N siteID fit) z).trans (wire_relabel N siteID edgeID portID _ _)
  · have hd := hz.resolve_left hs
    subst v
    simp only [hs,decide_false,Layer.edgeEnd,Views.frame,Frame.subst_eval]
    exact (CellAddressViews.dest_value N siteID (fun _ => 0) siteID edgeID portID (fields F) hv
      (capacity N siteID fit) z).trans (wire_relabel N siteID edgeID portID _ _)

/-- Every exterior port can be read directly from the endpoint directory. -/
theorem attached_value (v : N.Site) (p : Attached N v) :
    value (fun j => (Views.frame F).eval x (.inl (.inr (portID p.val)),j)) = portStart N edgeID portID v p := by
  obtain ⟨p,rfl⟩ := p
  simp only [Views.frame,Frame.subst_eval]
  exact (CellAddressViews.port_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (virtual_rep N F siteID edgeID portID h) (capacity N siteID fit) p).trans (port_relabel N siteID edgeID portID _ _)

/-- The exact incoming width is available before any per-site auxiliary width has been installed. -/
theorem input_size (v : N.Site) :
    value (fun j => (Views.frame F).eval x (.inr (.inr (2,siteID v)),j)) = incoming N v := by
  have hv := CellAddressViews.marker_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (virtual_rep N F siteID edgeID portID h) (capacity N siteID fit) (siteID v) 2
  simpa [Views.frame,incoming,siteSize,guessed_relabel,supplied_relabel] using hv

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnTileFragments
section
/-! # Six typed public fragment slots per original team and tile

The static descriptors use the original grouped port, the true free port,
or the named end of the unique sewn exterior cable. The physical site
number and both local word starts are read from dynamic addressed columns.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

open Diagonal.ExternalSew Diagonal.ExternalSew.TileRuns Diagonal.ExternalSew.GridHosts
open CellAddressCircuit Inherited ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {R r field link g V groups copies old : ℕ}

/-- Row-major sparse rectangle, with the six probes varying fastest. -/
def ordinal (R V : ℕ) : (Fin (R+1) × Fin V × Fin 6) ≃ Fin (6*(R+1)*V) :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).trans (finCongr (by ring))

/-- Parameter-only fragment operands, with both directory coordinates bounded. -/
structure Item (p m n : ℕ) where
  /-- The previous grouped port whose input contains this interval. -/
  port : Fin p
  /-- First lane of this interval within the previous grouped port. -/
  offset : ℕ
  /-- Number of consecutive lanes in the interval. -/
  span : ℕ
  /-- New port or cable end supplying the interval, when it has a source. -/
  endpoint : Option (End m n)
  /-- First lane within the new supplying port or cable end. -/
  displacement : ℕ

/-- A genuine tile interval in the row-major physical schema. A low cable
endpoint selects the source and a high endpoint selects the destination. -/
def item (count : groups*copies=R+1) (u : Fin (R+1)) (tile : Fin V) (old : ℕ)
    (hg : 0<g) (small : g≤link) (room : r*(2*field+R*link)≤V*g)
    (a : Run R r field link g u tile.val) : Item (groups*V) (old+4*(R+1)*V) ((R+1)*V) :=
  let group := teamBlocks groups copies count u
  let dst := match a.kind with
    | .zero => none
    | .free => some (.inr (finProdFinEquiv (u,tile)))
    | .cable side c => some (Layer.edgeEnd (FourSlot.pieceOrdinal old V hg small (by omega) room c) (!side))
  ⟨finProdFinEquiv (group.1,tile),group.2.val*g+a.first,a.width,dst,(match a.kind with | .free => a.first | _ => 0)⟩

/-- Recover the numerical metadata of the published `copyRows` schema. -/
def Item.target {p m n : ℕ} (a : Item p m n) : Target :=
  match a.endpoint with
  | none => .zero
  | some (.inl (.inl e)) => .wire false e.val
  | some (.inl (.inr e)) => .wire true e.val
  | some (.inr port) => .port port.val

theorem item_metadata (count : groups*copies=R+1) (u : Fin (R+1)) (tile : Fin V) (old : ℕ)
    (hg : 0<g) (small : g≤link) (room : r*(2*field+R*link)≤V*g)
    (a : Run R r field link g u tile.val) :
    let b := item count u tile old hg small room a
    copyRow u tile copies old hg small room a =
      ⟨b.port.val,u.val%copies,b.offset,b.span,b.target,b.displacement⟩ := by
  intro b
  have parts := teamBlocks_coordinates groups copies count u
  have first := congrArg Prod.fst parts
  have second := congrArg Prod.snd parts
  change ((teamBlocks groups copies count) u).1.val = _ at first
  change ((teamBlocks groups copies count) u).2.val = _ at second
  cases h : a.kind with
  | zero | «free» =>
    simp [b,item,copyRow,h,Item.target,finProdFinEquiv_apply_val,first,second,Nat.mul_comm,Nat.add_comm]
  | cable side c =>
    cases side <;> simp [b,item,copyRow,h,Item.target,Layer.edgeEnd,finProdFinEquiv_apply_val,first,second,Nat.mul_comm,Nat.add_comm]

/-- The exact interval installed at one reserved public address. -/
noncomputable def slot (count : groups*copies=R+1) (old : ℕ) (hg : 0<g) (small : g≤link)
    (room : r*(2*field+R*link)≤V*g) (i : Fin (6*(R+1)*V)) :
    Option (Item (groups*V) (old+4*(R+1)*V) ((R+1)*V)) :=
  let a := (ordinal R V).symm i
  ((runs (r:=r) (w:=field) a.1 a.2.1.val hg small)[a.2.2.val]?).map (item count a.1 a.2.1 old hg small room)

/-- Each of the six fixed probes reads exactly the corresponding `copyRows` entry. -/
theorem slot_metadata (count : groups*copies=R+1) (old : ℕ) (hg : 0<g) (small : g≤link)
    (room : r*(2*field+R*link)≤V*g) (u : Fin (R+1)) (v : Fin V) (j : Fin 6) :
    (slot count old hg small room (ordinal R V (u,v,j))).map (fun b =>
      CopyRow.mk b.port.val (u.val%copies) b.offset b.span b.target b.displacement) =
      (copyRows u v copies old hg small room)[j.val]? := by
  unfold slot
  rw [Equiv.symm_apply_apply]
  simp only [copyRows,List.getElem?_map,Option.map_map]
  have h : (fun b => CopyRow.mk b.port.val (u.val%copies) b.offset b.span b.target b.displacement) ∘
      item count u v old hg small room = copyRow u v copies old hg small room := by
    funext a
    exact (item_metadata count u v old hg small room a).symm
  rw [h]

/-- Physical input wires for the old port owner and start, and the new
endpoint start. All three banks use most-significant-first words. -/
structure Inputs (σ : Type*) (p m n w : ℕ) where
  /-- Public bits of the original host site number for each old port. -/
  owner : Fin p → Fin w → σ
  /-- Public bits of the within-site base address of each old port. -/
  oldStart : Fin p → Fin w → σ
  /-- Public bits of the new within-site base address of each cable end or port. -/
  newStart : End m n → Fin w → σ

variable {σ : Type*} {p m n w slots : ℕ} [Fintype σ] (f : Inputs σ p m n w)

/-- The actual source site and interval obtained from the addressed bit columns. -/
def Inputs.parsed (x : σ → Bool) (a : Item p m n) : Parsed :=
  ⟨value (x ∘ f.owner a.port),⟨value (x ∘ f.oldStart a.port)+a.offset,a.span,
    a.endpoint.map fun e => value (x ∘ f.newStart e)+a.displacement⟩⟩

/-- The interval widths and both addressed starts are representable in the public word. -/
def Inputs.Fits (x : σ → Bool) (a : Item p m n) : Prop :=
  value (x ∘ f.oldStart a.port)+a.offset < 2^w ∧ a.span < 2^w ∧
    ∀ e, a.endpoint=some e → value (x ∘ f.newStart e)+a.displacement < 2^w

private def lit (v : ℕ) (j : Fin w) : Expr σ := .const (v.testBit (w-1-j.val))

private def plus (v : Fin w → σ) (a : ℕ) := addWord (fun j => .input (v j)) (lit a)

private def scalar (a : Item p m n) (k : Fin 4) : Fin w → Expr σ :=
  ![(fun j => .input (f.owner a.port j)),plus (f.oldStart a.port) a.offset,lit a.span,
    (match a.endpoint with | none => lit 0 | some e => plus (f.newStart e) a.displacement)] k

private def expr (rows : Fin slots → Option (Item p m n)) : Pin slots w → Expr σ
  | (i,c) => match rows i with
    | none => .const false
    | some a => match c with
      | .inl false => .const (decide (0<a.span))
      | .inl true => .const a.endpoint.isSome
      | .inr (k,j) => scalar f a k j

/-- Actual shared Boolean circuit. Each scalar is a selection or one
ordinary word addition with a static lane offset. -/
noncomputable def frame (rows : Fin slots → Option (Item p m n)) : Frame σ (Pin slots w) :=
  (Frame.initial id).step (expr f rows)

private theorem eval_expr (rows : Fin slots → Option (Item p m n)) (x : σ → Bool) (i : Pin slots w) :
    (frame f rows).eval x i = (expr f rows i).eval x := by
  have h : (Frame.initial (id : σ → σ)).eval x = x := funext (Frame.initial_eval id x)
  simp only [frame,Frame.step_eval,h]

omit [Fintype σ] in
private theorem plus_size (v : Fin w → σ) (a : ℕ) (j : Fin w) : (plus v a j).size ≤ 16*w+22 :=
  sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) _

/-- All probes cost linearly in the number of rows and quadratically in
the word width, including every inactive slot. -/
theorem frame_size (rows : Fin slots → Option (Item p m n)) :
    (frame f rows).size ≤ slots*(2+4*w)*(16*w+22) := by
  have each (i : Pin slots w) : (expr f rows i).size ≤ 16*w+22 := by
    obtain ⟨r,b|⟨k,j⟩⟩ := i
    · cases h : rows r <;> cases b <;> simp [expr,h,StatementCircuit.Expr.size]
    · cases h : rows r with
      | none => simp [expr,h,StatementCircuit.Expr.size]
      | some a =>
        simp only [expr,h]
        fin_cases k <;> first | exact plus_size .. | (change 1≤16*w+22; omega) | skip
        change ((match a.endpoint with | none => lit 0 | some e => plus (f.newStart e) a.displacement) j).size ≤ _
        cases a.endpoint <;> first | exact plus_size .. | (change 1≤16*w+22; omega)
  simpa only [frame,Frame.initial_size,zero_add,Pin,Column,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_sum] using Frame.step_size_le (Frame.initial (id : σ → σ)) (expr f rows) _ each

/-- The active flag is precisely a present interval of positive width. -/
theorem active_iff (rows : Fin slots → Option (Item p m n)) (x : σ → Bool) (i : Fin slots) :
    active ((frame f rows).eval x) i = true ↔ ∃ a, rows i=some a ∧ 0<a.span := by
  cases h : rows i <;> simp [active,eval_expr,expr,h,StatementCircuit.Expr.eval]

omit [Fintype σ] in
private theorem lit_value (x : σ → Bool) (a : ℕ) (fit : a<2^w) : wordValue x (lit (w:=w) a) = a :=
  (ParseRecords.bigValue_testBit w a).trans (Nat.mod_eq_of_lt fit)

omit [Fintype σ] in
private theorem plus_value (x : σ → Bool) (v : Fin w → σ) (a : ℕ) (fit : value (x ∘ v)+a<2^w) :
    wordValue x (plus v a) = value (x ∘ v)+a := by
  have constant := lit_value x a ((Nat.le_add_left _ _).trans_lt fit)
  have sum := addWord_value x (fun j => .input (v j)) (lit a) (by rw [constant]; exact fit)
  change wordValue x (addWord _ _) = wordValue x (fun j => .input (v j)) + a
  simpa only [constant] using sum

/-- For every true address the four emitted words give the actual source
site and the two within-site intervals. -/
theorem parse_eq (rows : Fin slots → Option (Item p m n)) (x : σ → Bool) {i : Fin slots} {a : Item p m n}
    (row : rows i = some a) (fit : f.Fits x a) : parse ((frame f rows).eval x) i = f.parsed x a := by
  have field (j : Fin 4) : word (fun c => (frame f rows).eval x (i,c)) j = wordValue x (scalar f a j) := by
    simp [word,eval_expr,expr,row,wordValue]
  have fst := plus_value x (f.oldStart a.port) a.offset fit.1
  have width := lit_value (w:=w) x a.span fit.2.1
  have owner : word (fun c => (frame f rows).eval x (i,c)) 0 = value (x ∘ f.owner a.port) := (field 0).trans rfl
  have off : word (fun c => (frame f rows).eval x (i,c)) 1 = value (x ∘ f.oldStart a.port)+a.offset :=
    (field 1).trans fst
  have span : word (fun c => (frame f rows).eval x (i,c)) 2 = a.span := (field 2).trans width
  have flag : (frame f rows).eval x (i,.inl true) = a.endpoint.isSome := by simp [eval_expr,expr,row,StatementCircuit.Expr.eval]
  simp only [parse,parseRow,owner,off,span,flag,Inputs.parsed]
  cases ht : a.endpoint with
  | none => rfl
  | some e =>
    have src := plus_value x (f.newStart e) a.displacement (fit.2.2 e ht)
    have last := field 3
    change _ = wordValue x (match a.endpoint with | none => lit 0 | some e => plus (f.newStart e) a.displacement) at last
    rw [ht] at last
    simp only [last,src,Option.isSome_some,ite_true,Option.map_some]

end Packing.SewnField.Fragment.Tile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTapeCarry
section
/-! # Carrying immutable public record fields across a parallel child merge

Only the owner key of a live frozen row changes when its child is placed in the
larger public site rectangle. One batched lookup per child translates these
keys. Every enable, tag and payload bit is forwarded without an arithmetic
gate, regardless of its field width or the private factor table behind it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Shortening.PublicParallel PackedHistogram ParseBatchSort VPVNP.VerifierNetwork Crossing
open scoped Classical

/-- One enable and one owner word per row, with independently named immutable payload pins. -/
abbrev Pins (Row Payload : Type*) (d : ℕ) := (Row × (Unit ⊕ Fin d)) ⊕ Payload

variable {Row Payload : Type*} [Fintype Row] [Fintype Payload] {copies V d d' : ℕ}
variable (oldCode : Fin V ↪ Fin (2^d)) (newCode : Fin (copies*V) ↪ Fin (2^d'))
private abbrev Source := Fin copies × Pins Row Payload d

private noncomputable def lookup (i : Fin copies) :
    Frame (Source (Row := Row) (Payload := Payload) (copies := copies) (d := d)) (Row × Fin d') :=
  PackedLookup.lookup (layout (Fin V) Row) oldCode (fun v => fixed (newCode (flat i v)))
    (fun r j => .input (i,.inl (r,.inr j)))

/-- The degree and the row-padding cost of a single fixed owner translation. -/
def lookupCost (slots queries d d' : ℕ) : ℕ :=
  let b := Nat.clog 2 (slots+queries)
  2^b * ((d+1+d') + ((d'+b)+1+d) + b^2*(24*((d'+b)+1+d)+1) +
    d'*(60*d+16*d'+33) + b^2*(24*(d'+b)+1))

private theorem lookup_size (i : Fin copies) :
    (lookup (Row := Row) (Payload := Payload) oldCode newCode i).size ≤ lookupCost V (Fintype.card Row) d d' := by
  have h := PackedHistogram.queries_size (layout (Fin V) Row)
    (fun v => fixed (σ := Source (Row := Row) (Payload := Payload) (copies := copies) (d := d)) (oldCode v))
    (fun v => fixed (newCode (flat i v))) (fun r j => .input (i,.inl (r,.inr j)))
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [lookup,PackedLookup.lookup,lookupCost,Fintype.card_fin,Nat.mul_one] using h

/-- Contract of the public parallel transfer, including raw payload bits and the exact
site rectangle of every live child record. -/
structure Carries (f : Frame (Fin copies × Pins Row Payload d) (Fin copies × Pins Row Payload d')) : Prop where
  /-- Presence is the original child's computed presence, including live zero-width rows. -/
  active : ∀ x i r, f.eval x (i,.inl (r,.inl ())) = x (i,.inl (r,.inl ()))
  /-- The immutable history payload is preserved bit-for-bit. -/
  payload : ∀ x i z, f.eval x (i,.inr z) = x (i,.inr z)
  /-- A live row naming an old site now names the public parallel copy of the same site. -/
  owner : ∀ x i r (v : Fin V), value (fun j => x (i,.inl (r,.inr j))) = (oldCode v).val →
    value (fun j => f.eval x (i,.inl (r,.inr j))) = (newCode (flat i v)).val

/-- One fixed pass for all child arrays. The explicit cost depends on the public row and
site rectangles and word widths and is independent of the private one-copy data. -/
theorem exists_carry :
    ∃ f : Frame (Fin copies × Pins Row Payload d) (Fin copies × Pins Row Payload d'),
      f.size ≤ 1 + copies * lookupCost V (Fintype.card Row) d d' ∧ Carries oldCode newCode f := by
  obtain ⟨all,hsize,heval⟩ := exists_parallelFrames (lookup (Row := Row) (Payload := Payload) oldCode newCode)
  let pick (z : Fin copies × Pins Row Payload d') : Source (Row := Row) (Payload := Payload) (copies := copies) (d := d) ⊕
      (Σ _ : Fin copies, Row × Fin d') :=
    match z.2 with
    | .inl (r,.inl ()) => .inl (z.1,.inl (r,.inl ()))
    | .inl (r,.inr j) => .inr ⟨z.1,r,j⟩
    | .inr payload => .inl (z.1,.inr payload)
  let f := all.withInput.select pick
  refine ⟨f,?_,⟨?_,?_,?_⟩⟩
  · have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => lookup_size (Row := Row) (Payload := Payload) oldCode newCode i
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hs
    simpa only [f,Frame.select_size,Frame.withInput_size] using hsize.trans (Nat.add_le_add_left hs 1)
  · intro x i r; simp [f,pick]
  · intro x i z; simp [f,pick]
  · intro x i r v hr
    simp only [f,Frame.select_eval,pick,Frame.withInput_eval_inr,heval]
    let request := fun (a : Row) (j : Fin d) => (BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.input (i,Sum.inl (a,Sum.inr j)) : VPVNP.VerifierNetwork.Expr (Fin copies × Pins Row Payload d))
    have h := PackedLookup.lookup_value (layout (Fin V) Row) oldCode
      (fun u => fixed (newCode (flat i u))) request x r v hr
    exact h.trans (fixed_value _ _)

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTapeRows
section
/-! # Stable record order in the parallel frozen history tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Shortening.PublicParallel ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {R B : Type*}

/-- Static field layout of a list of public records. The stored scalar width
belongs to the producing stage, and need not equal the later owner-key width. -/
structure Schema (R B : Type*) where
  /-- Source order in which this rectangle contributes to each site's row list. -/
  rows : List R
  /-- Each scalar has a fixed relocation role. -/
  tags : R → List Kind
  /-- Bit width at the stage at which the fields were frozen. -/
  width : R → ℕ
  /-- Actual immutable field bits inside the payload part of the pin array. -/
  pin : ∀ r, Fin (tags r).length → Fin (width r) → B

variable {d d' : ℕ} (S : Schema R B)

/-- The scalar and relocation tag actually stored for every field of this record. -/
def Schema.read (x : Pins R B d → Bool) (r : R) : List (Kind × ℕ) :=
  List.ofFn fun i : Fin (S.tags r).length => ((S.tags r)[i],value fun j => x (.inr (S.pin r i j)))

/-- Public owner word of a frozen row. -/
def owner (x : Pins R B d → Bool) (r : R) : ℕ := value fun j => x (.inl (r,.inr j))

/-- Extract the complete list of records tagged by one site, keeping every scalar of each row. -/
def Schema.atSite (x : Pins R B d → Bool) (key : ℕ) : List (List (Kind × ℕ)) :=
  S.rows.filterMap fun r => if x (.inl (r,.inl ())) ∧ owner x r = key then some (S.read x r) else none

/-- All live records belong to an actual named site, and each site's fields are
exactly its chronological sparse directory. -/
structure Schema.Image {V : Type*} (x : Pins R B d → Bool) (id : V ↪ ℕ) (states : V → Site) : Prop where
  /-- Every enabled row has an attained site owner. -/
  owners : ∀ r ∈ S.rows, x (.inl (r,.inl ())) = true → ∃ v, owner x r = id v
  /-- Complete canonical tagged rows, in their physical execution order. -/
  records : ∀ v, S.atSite x (id v) = (states v).rows.map marked

variable {copies V : ℕ} [Fintype R] [Fintype B]
variable (oldCode : Fin V ↪ Fin (2^d)) (newCode : Fin (copies*V) ↪ Fin (2^d'))
variable (f : Frame (Fin copies × Pins R B d) (Fin copies × Pins R B d'))
variable (carry : Carries oldCode newCode f) (x : Fin copies × Pins R B d → Bool)
variable (live : ∀ i r, r ∈ S.rows → x (i,.inl (r,.inl ())) = true → ∃ v, owner (fun z => x (i,z)) r = (oldCode v).val)

include carry in
private theorem read_carry (i : Fin copies) (r : R) :
    S.read (fun z => f.eval x (i,z)) r = S.read (fun z => x (i,z)) r := by
  simp only [Schema.read,carry.payload]

include carry live in
private theorem piece (j i : Fin copies) (v : Fin V) :
    S.atSite (fun z => f.eval x (j,z)) (newCode (flat i v)).val =
      if j=i then S.atSite (fun z => x (j,z)) (oldCode v).val else [] := by
  have equal (u : Fin V) : (newCode (flat j u)).val = (newCode (flat i v)).val ↔ j=i ∧ u=v := by
    simp only [Fin.val_inj,newCode.injective.eq_iff,flat,finProdFinEquiv.injective.eq_iff,Prod.mk.injEq]
  by_cases hi : j=i
  · subst i
    rw [ite_eq_left rfl,Schema.atSite,Schema.atSite]
    apply List.filterMap_congr
    intro r hr
    rw [carry.active,read_carry S oldCode newCode f carry]
    by_cases active : x (j,.inl (r,.inl ())) = true
    · obtain ⟨u,hu⟩ := live j r hr active
      have hv := carry.owner x j r u hu
      change owner (fun z => f.eval x (j,z)) r = _ at hv
      simp only [active,true_and,hu,hv,equal,Fin.val_inj,oldCode.injective.eq_iff]
    · simp [active]
  · rw [ite_eq_right hi,Schema.atSite,List.filterMap_eq_nil_iff]
    intro r hr
    rw [carry.active]
    by_cases active : x (j,.inl (r,.inl ())) = true
    · obtain ⟨u,hu⟩ := live j r hr active
      have hv := carry.owner x j r u hu
      change owner (fun z => f.eval x (j,z)) r = _ at hv
      simp [active,hv,equal,hi]
    · simp [active]

private theorem flat_single {A T : Type*} [DecidableEq A] (L : List A) (v : A) (g : A → List T)
    (h : L.Nodup) :
    (L.flatMap fun i => if i=v then g i else []) = if v ∈ L then g v else [] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp h
    by_cases ha : a=v
    · subst a; simp [ih nd,absent]
    · simp [ha,Ne.symm ha,ih nd]

include carry live in
/-- On a retained site, the global parallel tape contains exactly the one old child's
complete row list. The other child rectangles contribute no fields. -/
theorem parallel_rows (i : Fin copies) (v : Fin V) :
    (List.finRange copies).flatMap (fun j => S.atSite (fun z => f.eval x (j,z)) (newCode (flat i v)).val) =
    S.atSite (fun z => x (i,z)) (oldCode v).val := by
  simp_rw [piece S oldCode newCode f carry x live _ i v]
  simpa using flat_single (List.finRange copies) i (fun j => S.atSite (fun z => x (j,z)) (oldCode v).val)
    (List.nodup_finRange _)

include carry live in
/-- Fresh seed or relay names outside the retained rectangle have no inherited records. -/
theorem fresh_rows (key : ℕ) (fresh : ∀ i v, (newCode (flat i v)).val ≠ key) :
    (List.finRange copies).flatMap (fun j => S.atSite (fun z => f.eval x (j,z)) key) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro j _
  rw [Schema.atSite,List.filterMap_eq_nil_iff]
  intro r hr
  rw [carry.active]
  by_cases active : x (j,.inl (r,.inl ())) = true
  · obtain ⟨u,hu⟩ := live j r hr active
    have hv := carry.owner x j r u hu
    change owner (fun z => f.eval x (j,z)) r = _ at hv
    simp [active,hv,fresh]
  · simp [active]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTapeAssembly
section
/-! # Parallel child rectangles and chronological appends on the actual pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open ParseBatchSort VPVNP.VerifierNetwork Crossing
open scoped Classical

variable {R B R' B' σ : Type*} {d k : ℕ} (S : Schema R B) (T : Schema R' B')

/-- Parallel physical array. Old records and field-bit references keep their original
within-child order, and each child receives its own disjoint rectangle. -/
def Schema.parallel (k : ℕ) : Schema (Fin k × R) (Fin k × B) where
  rows := (List.finRange k).flatMap fun i => S.rows.map (i,·)
  tags z := S.tags z.2
  width z := S.width z.2
  pin z j u := (z.1,S.pin z.2 j u)

/-- Renaming between the parallel public rectangle's pins and the individual child arrays. -/
def parallelPin : Pins (Fin k × R) (Fin k × B) d → Fin k × Pins R B d
  | .inl (⟨i,r⟩,z) => (i,.inl (r,z))
  | .inr ⟨i,b⟩ => (i,.inr b)

/-- Restricting the parallel array to one owner is the concatenation of the
corresponding restrictions of its child rectangles, in chronological order. -/
theorem Schema.parallel_at (x : Fin k × Pins R B d → Bool) (key : ℕ) :
    (S.parallel k).atSite (x ∘ parallelPin) key =
      (List.finRange k).flatMap fun i => S.atSite (fun z => x (i,z)) key := by
  simp only [Schema.parallel,Schema.atSite,List.filterMap_flatMap,List.filterMap_map,Schema.read,owner,
    parallelPin,Function.comp_def]
  rfl

/-- Concatenate two physical row blocks. The first block's observation order
precedes the second, even when both contribute to a single site. -/
def Schema.append : Schema (R ⊕ R') (B ⊕ B') where
  rows := S.rows.map Sum.inl ++ T.rows.map Sum.inr
  tags := Sum.elim S.tags T.tags
  width := Sum.elim S.width T.width
  pin
    | .inl r,j,u => .inl (S.pin r j u)
    | .inr r,j,u => .inr (T.pin r j u)

/-- The chronological splice is a fixed relabeling of pins. -/
def appendPin : Pins (R ⊕ R') (B ⊕ B') d → Pins R B d ⊕ Pins R' B' d
  | .inl (.inl r,z) => .inl (.inl (r,z))
  | .inl (.inr r,z) => .inr (.inl (r,z))
  | .inr (.inl b) => .inl (.inr b)
  | .inr (.inr b) => .inr (.inr b)

/-- Source order at one site after the splice, including the row boundaries. -/
theorem Schema.append_at (x : Pins R B d → Bool) (y : Pins R' B' d → Bool) (key : ℕ) :
    (S.append T).atSite (Sum.elim x y ∘ appendPin) key = S.atSite x key ++ T.atSite y key := by
  simp only [Schema.append,Schema.atSite,List.filterMap_append,List.filterMap_map,Function.comp_def,
    Schema.read,owner,appendPin,Sum.elim_inl,Sum.elim_inr]
  rfl

variable [Fintype R] [Fintype B] [Fintype R'] [Fintype B'] [Fintype σ]

/-- Put a carried child pin array into the concrete parallel tape without a gate. -/
noncomputable def parallelFramePins (f : Frame σ (Fin k × Pins R B d)) : Frame σ (Pins (Fin k × R) (Fin k × B) d) :=
  f.select parallelPin

/-- Combine the physical emitters for two successive immutable blocks. -/
noncomputable def appendFrame (f : Frame σ (Pins R B d)) (g : Frame σ (Pins R' B' d)) :
    Frame σ (Pins (R ⊕ R') (B ⊕ B') d) := (parallelFrame f g).select appendPin

/-- No gate rewrites an existing row while assembling the two output blocks. -/
theorem appendFrame_size (f : Frame σ (Pins R B d)) (g : Frame σ (Pins R' B' d)) :
    (appendFrame f g).size = f.size+g.size := by simp [appendFrame]

/-- The executable chronological append gives exactly the two semantic row lists. -/
theorem appendFrame_at (f : Frame σ (Pins R B d)) (g : Frame σ (Pins R' B' d)) (x : σ → Bool) (key : ℕ) :
    (S.append T).atSite ((appendFrame f g).eval x) key = S.atSite (f.eval x) key ++ T.atSite (g.eval x) key := by
  have eval : (appendFrame f g).eval x = Sum.elim (f.eval x) (g.eval x) ∘ appendPin := by
    funext z
    rcases z with ⟨(r|r),j⟩ | (b|b) <;> simp [appendFrame,appendPin]
  rw [eval,S.append_at]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end
