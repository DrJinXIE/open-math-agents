-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0253x1
import OAI.Fused.B0208
import OAI.Fused.B0282x1b
import OAI.Fused.B0161
import OAI.Fused.B0283x0
import OAI.Fused.B0222
import OAI.Fused.B0254
import OAI.Fused.B0211
import OAI.Fused.B0197x1
import OAI.Fused.B0266x0
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost

-- SOURCE OAI.Computability.BorderVNP.CubeISASelectorRead
section
/-! # Reading the little-endian selector of one physical cube packet

Register 24 contains the packet prefix base, 41 the number of bits, and 42 the
exclusive number of valid selector ranks. The decoded rank returns in 43.
The loop visits the input positions backwards, accumulating high bits first.
Any nonbinary memory word or spare rank takes an actual rejection instruction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SelectorRead

open RoutingISA VPVNP.BurstRAM VPVNP.RAMSerialization Finset

/-- Interpret a possibly malformed word array by testing each addressed word for one.
The native test checks binarity separately, so this defines a value on every input. -/
def decoded (mem : ℕ → ℕ) (base width : ℕ) : Word width :=
  (wordBits width).symm (fun j => decide (mem (base+j.val) = 1))

/-- All input words are bits and the ordinal they encode lies in the selector range. -/
def Valid (mem : ℕ → ℕ) (base width count : ℕ) : Prop :=
  (∀ j < width, mem (base+j) < 2) ∧ (decoded mem base width).val < count

private theorem digit (mem : ℕ → ℕ) (base width k : ℕ) (hk : k < width) :
    (if mem (base+k) = 1 then 1 else 0) = (decoded mem base width).val / 2^k % 2 := by
  let a := decoded mem base width
  have h : a.val.testBit k = decide (mem (base+k)=1) :=
    (VPVNP.LiveHeader.testBit_wordBits a ⟨k,hk⟩).trans (congrFun ((wordBits width).apply_symm_apply _) ⟨k,hk⟩)
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  have e : a.val/2^k%2 = 1 ↔ mem (base+k)=1 := by simpa only [decide_eq_decide] using h
  change _ = a.val/2^k%2
  split <;> omega

/-- The two increments are the cursor and the two-valued alphabet limit. -/
def init : RoutingISA.Code := .block [.constant 50 0,.constant 43 0,.constant 51 1,.constant 52 2]

/-- Reject a nonbinary word. A one increments the doubled accumulator. -/
def appendBit : RoutingISA.Code := .ifLt 54 52
  (.ifEq 54 51 (.binary .add 43 43 51) .nop) .reject

/-- Read the next reverse-indexed input word and double the accumulated prefix. -/
def fetchBit : RoutingISA.Code := .block [.binary .sub 53 41 51,.binary .sub 53 53 50,
  .binary .add 53 24 53,.load 54 53,.binary .add 43 43 43]

/-- Read one addressed source word, starting at the most significant position. -/
def step : RoutingISA.Code := .seq fetchBit (.seq appendBit (.binary .add 50 50 51))

/-- The final unsigned comparison rejects unused ranks. -/
def reader : RoutingISA.Code := .seq init (.seq (.whileLt 50 41 step) (requireLt 43 42))

private theorem append_eval (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ)
    (one : reg 51 = 1) (two : reg 52 = 2) :
    appendBit.evalNat p mem reg =
      if reg 54 = 1 then Function.update reg 43 (reg 43+1) else reg := by
  by_cases h : reg 54 = 1 <;> simp [appendBit,Code.evalNat,addressOp,one,two,h]

private theorem append_safe {w : ℕ} (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ)
    (one : reg 51 = 1) (two : reg 52 = 2) (fits : reg 54 = 1 → reg 43+1 < 2^w) :
    appendBit.safeReadOnly w p mem reg ↔ reg 54 < 2 := by
  by_cases h : reg 54 = 1
  · simp [appendBit,Code.safeReadOnly,addressOpFits,one,two,h,fits h]
  · simp [appendBit,Code.safeReadOnly,one,two,h]

private theorem append_fit {w : ℕ} (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ)
    (one : reg 51 = 1) (two : reg 52 = 2) (fits : reg 54 = 1 → reg 43+1 < 2^w) :
    appendBit.relaxReject.safeReadOnly w p mem reg := by
  by_cases h : reg 54 = 1
  · simp [appendBit,Code.relaxReject,Code.safeReadOnly,addressOpFits,one,two,h,fits h]
  · simp [appendBit,Code.relaxReject,Code.safeReadOnly,one,two,h]

private structure At (mem : ℕ → ℕ) (base width count i : ℕ) (z : NatState) : Prop where
  memory : z.mem = mem
  packet : z.reg 24 = base
  bits : z.reg 41 = width
  choices : z.reg 42 = count
  ordinal : z.reg 43 = (decoded mem base width).val / 2^(width-i)
  cursor : z.reg 50 = i
  one : z.reg 51 = 1
  two : z.reg 52 = 2

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem step_test (mem : ℕ → ℕ) (base width count i : ℕ) (s : Bank w) (m : Memory w)
    (room : base+width ≤ 2^w) (word : width ≤ w) (hi : i < width)
    (hs : At mem base width count i (.ofWords s m)) :
    TestRun pub mac step s m step.slots (mem (base+(width-1-i)) < 2) (At mem base width count (i+1)) := by
  let k := width-1-i
  let q := (decoded mem base width).val
  let a := q/2^(k+1)
  let x := mem (base+k)
  have h24 : readings s 24 = base := hs.packet
  have h41 : readings s 41 = width := hs.bits
  have h42 : readings s 42 = count := hs.choices
  have prev : k+1 = width-i := by dsimp [k]; omega
  have h43 : readings s 43 = a := by change readings s 43 = q/2^(k+1); rw [prev]; exact hs.ordinal
  have h50 : readings s 50 = i := hs.cursor
  have h51 : readings s 51 = 1 := hs.one
  have h52 : readings s 52 = 2 := hs.two
  have hm : readings m = mem := hs.memory
  have hk : k < width := by dsimp [k]; omega
  have pfit : base+k < 2^w := by omega
  have ifit : i+1 < 2^w := lt_of_le_of_lt hi (h41 ▸ (s 41).isLt)
  have qfit : q < 2^w := (decoded mem base width).isLt.trans_le (Nat.pow_le_pow_right (by decide) word)
  have readBit := digit mem base width k hk
  have next : a+a+(if x = 1 then 1 else 0) = q/2^k := by
    rw [show (if x = 1 then 1 else 0) = q/2^k%2 from readBit]
    dsimp [a]
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    omega
  have nfit : q/2^k < 2^w := (Nat.div_le_self ..).trans_lt qfit
  have dbl : a+a < 2^w := by omega
  have plus : x = 1 → a+a+1 < 2^w := by intro hx; rw [ite_eq_left hx] at next; omega
  let t := fetchBit.evalNat (readings pub) (readings m) (readings s)
  have ht : t = Function.update (Function.update (Function.update (readings s) 53 (base+k)) 54 x) 43 (a+a) := by
    simp (config := {decide := true}) [t,fetchBit,Code.block,Code.evalNat,addressOp,h24,h41,h50,h51,h43,hm,k,x]
  have t54 : t 54 = x := by simp (config := {decide := true}) [ht]
  have t43 : t 43 = a+a := by simp [ht]
  have t51 : t 51 = 1 := by simp (config := {decide := true}) [ht,h51]
  have t52 : t 52 = 2 := by simp (config := {decide := true}) [ht,h52]
  have ok := append_safe (w := w) (readings pub) (readings m) t t51 t52 (by rw [t54,t43]; exact plus)
  have fit := append_fit (w := w) (readings pub) (readings m) t t51 t52 (by rw [t54,t43]; exact plus)
  have vals := append_eval (readings pub) (readings m) t t51 t52
  rw [t54,t43] at vals
  rw [t54] at ok
  have small : 1 ≤ width := by omega
  have sub : i ≤ width-1 := by omega
  change base+(width-1-i) < 2^w at pfit
  have same : width-(i+1) = k := by dsimp [k]; omega
  have fetch : fetchBit.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [fetchBit,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,
      h24,h41,h50,h51,h43,pfit,small,sub,dbl]
  let z := appendBit.evalNat (readings pub) (readings m) t
  have zz : z = Function.update t 43 (q/2^k) := by
    dsimp only [z]
    rw [vals,← next]
    by_cases hx : x = 1
    · simp [hx]
    · simp [hx,← t43]
  have inc : addressOpFits w .add (z 50) (z 51) := by
    simpa (config := {decide := true}) [zz,ht,addressOpFits,h50,h51] using ifit
  apply CubeLengths.readTest _ s m _ _ (by decide)
  · change fetchBit.safeReadOnly w _ _ _ ∧ appendBit.relaxReject.safeReadOnly w _ _ t ∧
      addressOpFits w .add ((appendBit.relaxReject.evalNat (readings pub) (readings m) t) 50)
        ((appendBit.relaxReject.evalNat (readings pub) (readings m) t) 51)
    exact ⟨fetch,fit,by simpa only [Code.evalNat_relaxReject] using inc⟩
  · change (fetchBit.safeReadOnly w _ _ _ ∧ appendBit.safeReadOnly w _ _ t ∧
      addressOpFits w .add (z 50) (z 51)) ↔ x < 2
    simp only [fetch,ok,inc,true_and,and_true]
  · let out := Function.update z (50 : Reg) (z 50+z 51)
    change At mem base width count (i+1) ⟨out,readings m⟩
    refine ⟨hm,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp (config := {decide := true}) [out,zz,ht,h24,h41,h42,h50,h51,h52,same,q]

/-- Registers changed by the selector reader. All other words survive. -/
def Scratch (j : Reg) : Prop := j = 43 ∨ j = 50 ∨ j = 51 ∨ j = 52 ∨ j = 53 ∨ j = 54

private theorem keeps (j : Reg) (h : ¬ Scratch j) : reader.keeps j = true := by
  simp only [Scratch,not_or] at h
  obtain ⟨h43,h50,h51,h52,h53,h54⟩ := h
  simp [reader,step,fetchBit,appendBit,init,requireLt,Code.block,Code.keeps,h43,h50,h51,h52,h53,h54]

/-- The actual fixed selector reader returns exactly on valid binary, in-range
inputs and outputs the precise rank. The two static words are the selector bit
width and count. Registers outside the declared scratch bank and all memory survive. -/
theorem reader_run (s : Bank w) (m : Memory w) (base width count : ℕ)
    (hb : readings s 24 = base) (hw : readings s 41 = width) (hc : readings s 42 = count)
    (two : 2 < 2^w) (word : width ≤ w) (room : base+width ≤ 2^w) :
    TestRun pub mac reader s m (init.slots+width*(step.slots+1)+1+(requireLt 43 42).slots)
      (Valid (readings m) base width count) (fun z => z.mem = readings m ∧
        z.reg 43 = (decoded (readings m) base width).val ∧ ∀ j, ¬ Scratch j → z.reg j = readings s j) := by
  let mem := readings m
  let I := At mem base width count
  let good i := mem (base+(width-1-i)) < 2
  have one : 1 < 2^w := by omega
  have zero : (decoded mem base width).val/2^width = 0 := Nat.div_eq_of_lt (decoded mem base width).isLt
  have start : TestRun pub mac init s m init.slots True (I 0) := by
    apply CubeLengths.readTest _ s m _ _ (by decide)
    · change init.safeReadOnly _ _ _ _
      simp [init,Code.block,Code.safeReadOnly,one,two]
    · simp [init,Code.block,Code.safeReadOnly,one,two]
    · refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [init,Code.block,Code.evalNat,hb,hw,hc,zero]
  have loop (u : Bank w) (mu : Memory w) (hs : I 0 (.ofWords u mu)) :
      TestRun pub mac (.whileLt 50 41 step) u mu (width*(step.slots+1)+1)
        (∀ j < width, mem (base+j) < 2) (I width) := by
    apply (test_counted_loop 50 41 step width (fun _ => step.slots) good I
      (fun _ _ hz => ⟨hz.cursor,hz.bits⟩) (fun i hi t mt hz => step_test mem base width count i t mt
        room word hi hz) 0 (Nat.zero_le _) u mu hs).mono (by simp) ?_ (fun _ hz => hz)
    constructor
    · intro h j hj
      have rev : width-1-(width-1-j) = j := by omega
      simpa only [good,rev] using h (width-1-j) (Nat.zero_le _) (by omega)
    · intro h j _ hj
      exact h (width-1-j) (by omega)
  have finish (u : Bank w) (mu : Memory w) (hs : I width (.ofWords u mu)) :
      TestRun pub mac (requireLt 43 42) u mu (requireLt 43 42).slots
        ((decoded mem base width).val < count) (I width) := by
    have h43 : readings u 43 = (decoded mem base width).val := by simpa [NatState.ofWords] using hs.ordinal
    have h42 : readings u 42 = count := hs.choices
    apply CubeLengths.readTest _ u mu _ _ (by decide)
    · simp [requireLt,Code.relaxReject,Code.safeReadOnly]
    · simp [requireLt,Code.safeReadOnly,h42,h43]
    · simpa [NatState.ofWords,requireLt,Code.evalNat] using hs
  have all := (start.seq fun u mu hz => (loop u mu hz).seq finish).mono
    (cost' := init.slots+width*(step.slots+1)+1+(requireLt 43 42).slots)
    (ok' := Valid mem base width count) (Q := I width) (by omega) (by simp [Valid]) (fun _ hp => hp)
  have post {es t mt} (r : Runs pub mac reader s m es t mt) (h : I width (.ofWords t mt)) :
      readings mt = mem ∧ readings t 43 = (decoded mem base width).val ∧
        ∀ j, ¬ Scratch j → readings t j = readings s j :=
    ⟨h.memory,by simpa [NatState.ofWords] using h.ordinal,fun j hj => congrArg Fin.val (r.keepsReg (keeps j hj))⟩
  constructor
  · intro valid
    obtain ⟨es,t,mt,r,cap,h⟩ := all.complete valid
    exact ⟨es,t,mt,r,cap,post r h⟩
  · intro es t mt r
    obtain ⟨valid,h⟩ := all.sound r
    exact ⟨valid,post r h⟩

open Tally

variable {n K h : ℕ}

/-- Concrete physical bits of an actual selector in its fixed-width prefix. -/
def Stored (mem : ℕ → ℕ) (base : ℕ) (u : Selector n K h) : Prop :=
  ∀ j : Fin (selectorWidth n K h), mem (base+j.val) =
    (wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j).toNat

/-- The RAM prefix decodes to the selector's actual mixed-radix rank. -/
theorem Stored.rank {mem : ℕ → ℕ} {base : ℕ} {u : Selector n K h} (stored : Stored mem base u) :
    (decoded mem base (selectorWidth n K h)).val = (selectorOrder n K h u).val := by
  let x : Word (selectorWidth n K h) := ⟨(selectorOrder n K h u).val,
    (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩
  have e : decoded mem base (selectorWidth n K h) = x := by
    apply (VPVNP.RAMSerialization.wordBits _).injective
    rw [decoded,Equiv.apply_symm_apply]
    funext j
    rw [stored j]
    change decide ((wordBits _ x j).toNat=1) = wordBits _ x j
    cases wordBits _ x j <;> decide
  exact congrArg Fin.val e

/-- The accepted raw prefixes are exactly the unique encodings of valid physical
selectors, including an empty range, a zero-bit field, and unused binary codes. -/
theorem valid_iff_existsUnique (mem : ℕ → ℕ) (base : ℕ) :
    Valid mem base (selectorWidth n K h) (Fintype.card (Selector n K h)) ↔
      ∃! u : Selector n K h, Stored mem base u := by
  constructor
  · rintro ⟨bits,rank⟩
    let v := decoded mem base (selectorWidth n K h)
    let u := (selectorOrder n K h).symm ⟨v.val,rank⟩
    have he : (selectorOrder n K h u).val = v.val := by simp [u]
    refine ⟨u,fun j => ?_,fun t ht => (selectorOrder n K h).injective (Fin.ext (ht.rank.symm.trans he.symm))⟩
    have wordEq : (⟨(selectorOrder n K h u).val,he ▸ v.isLt⟩ : Word (selectorWidth n K h)) = v := Fin.ext he
    change mem (base+j.val) = (VPVNP.RAMSerialization.wordBits (selectorWidth n K h)
      ⟨(selectorOrder n K h u).val,he ▸ v.isLt⟩ j).toNat
    rw [wordEq]
    have hb := bits j.val j.isLt
    have e : wordBits _ v j = decide (mem (base+j.val)=1) := congrFun ((VPVNP.RAMSerialization.wordBits _).apply_symm_apply _) j
    rw [e]
    by_cases one : mem (base+j.val)=1 <;> simp [one]
    omega
  · rintro ⟨u,stored,_⟩
    refine ⟨fun j hj => ?_,stored.rank ▸ (selectorOrder n K h u).isLt⟩
    rw [stored ⟨j,hj⟩]
    exact Nat.lt_succ_of_le (Bool.toNat_le _)

/-- On a physical selector bank, the checked native reader returns its true
ordinal to the packet decoder while preserving its caller's data. -/
theorem physical_run (s : Bank w) (m : Memory w) (base : ℕ) (u : Selector n K h)
    (stored : Stored (readings m) base u)
    (hb : readings s 24 = base) (hw : readings s 41 = selectorWidth n K h)
    (hc : readings s 42 = Fintype.card (Selector n K h)) (two : 2 < 2^w)
    (room : base+selectorWidth n K h ≤ 2^w) :
    BoundedRun pub mac reader s m (init.slots+selectorWidth n K h*(step.slots+1)+1+(requireLt 43 42).slots)
      (fun z => z.mem = readings m ∧ z.reg 43 = (selectorOrder n K h u).val ∧
        ∀ j, ¬ Scratch j → z.reg j = readings s j) := by
  have word : selectorWidth n K h ≤ w := Nat.clog_le_of_le_pow (hc ▸ (s 42).isLt.le)
  have run := reader_run (pub := pub) (mac := mac) s m base _ _ hb hw hc two word room
  have valid : Valid (readings m) base (selectorWidth n K h) (Fintype.card (Selector n K h)) := by
    refine ⟨fun j hj => ?_,stored.rank ▸ (selectorOrder n K h u).isLt⟩
    rw [stored ⟨j,hj⟩]
    exact Nat.lt_succ_of_le (Bool.toNat_le _)
  exact (run.complete valid).mono le_rfl (fun _ hz => ⟨hz.1,hz.2.1.trans stored.rank,hz.2.2⟩)

end Cube.SelectorRead

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderDecodeModel
section
/-! # Reading the compact cube declaration into its public word arrays

The source begins after the branch bit and epoch profile. Its first field
is the grouping coordinate. Only upper-triangular symbol pairs occupy input
bits. The RAM output has a zero-filled lower triangle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits Cube.SelectorRead

/-- Fixed scalar and array layout, before looking at any candidate bits. -/
structure Layout where
  /-- Address of the secondary declaration header. -/
  header : ℕ
  /-- First source bit address, after the branch and epoch profile. -/
  source : ℕ
  /-- Alphabet size. -/
  d : ℕ
  /-- Number of candidate directions. -/
  a : ℕ
  /-- Width of the grouping coordinate word. -/
  cw : ℕ
  /-- Width of one declared row entry. -/
  rw : ℕ
  /-- Largest legal row entry. -/
  cap : ℕ
  /-- Base of the dense claimed rows. -/
  dense : ℕ
  /-- Base of the public directional totals. -/
  totals : ℕ

/-- Number of physical dense entries, including the zero lower triangle. -/
def Layout.entries (l : Layout) := l.d*l.d*l.a

/-- Address of the next upper-triangular input field at a dense cursor. -/
def Layout.start (l : Layout) := fieldStart l.source l.d l.a l.cw l.rw

/-- The declared coordinate followed by every transmitted row word passes its
individual binary and range tests. -/
def Valid (l : Layout) (m : ℕ → ℕ) : Prop :=
  Cube.SelectorRead.Valid m l.source l.cw l.a ∧
    ∀ k < l.entries, upper l.d l.a k → Cube.SelectorRead.Valid m (l.start k) l.rw (l.cap+1)

/-- Value to store for one dense row entry. -/
def Layout.value (l : Layout) (m : ℕ → ℕ) (k : ℕ) :=
  if upper l.d l.a k then (decoded m (l.start k) l.rw).val else 0

/-- Complete memory image after the coordinate and a prefix of the dense array. -/
def Layout.image (l : Layout) (m : ℕ → ℕ) (k addr : ℕ) :=
  if l.dense ≤ addr ∧ addr < l.dense+k then l.value m (addr-l.dense)
  else if addr = l.header+5 then (decoded m l.source l.cw).val else m addr

/-- The input and all outputs have representable addresses and are disjoint. -/
structure Fits (l : Layout) (w : ℕ) : Prop where
  /-- Literals zero, one and two are available. -/
  small : 2 < 2^w
  /-- The exclusive range bound for row values is representable. -/
  bound : l.cap+1 < 2^w
  /-- Coordinate field fits the decoder's word. -/
  coordWidth : l.cw ≤ w
  /-- Row field fits the decoder's word. -/
  rowWidth : l.rw ≤ w
  /-- Positive cut dimension. -/
  dimension : 0 < l.a
  /-- Exclusive array count fits a counter. -/
  count : l.entries < 2^w
  /-- Last output address for the dense table fits. -/
  denseEnd : l.dense+l.entries ≤ 2^w
  /-- Coordinate cell is addressable. -/
  coordinate : l.header+5 < 2^w
  /-- All cursor positions up to the end are representable. -/
  stream : l.start l.entries < 2^w
  /-- No dense write aliases the coordinate cell. -/
  different : l.header+5 < l.dense ∨ l.dense+l.entries ≤ l.header+5
  /-- The compact input is disjoint from the dense output. -/
  sourceRows : l.start l.entries ≤ l.dense ∨ l.dense+l.entries ≤ l.source
  /-- The compact input is disjoint from the coordinate output. -/
  sourceCoordinate : l.header+5 < l.source ∨ l.start l.entries ≤ l.header+5

/-- Natural input address after the next candidate position. -/
theorem Layout.start_succ (l : Layout) (k : ℕ) :
    l.start (k+1) = l.start k + if upper l.d l.a k then l.rw else 0 := by
  by_cases h : upper l.d l.a k <;> simp [Layout.start,fieldStart,fieldsBefore,h,Nat.add_mul,Nat.add_assoc]

/-- The compact cursor never retreats. -/
theorem Layout.start_mono (l : Layout) : Monotone l.start :=
  monotone_nat_of_le_succ fun k => by rw [l.start_succ]; omega

/-- One dense store extends the exact memory image by a single word. -/
theorem Layout.image_step (l : Layout) (m : ℕ → ℕ) (k : ℕ) :
    Function.update (l.image m k) (l.dense+k) (l.value m k) = l.image m (k+1) := by
  funext addr
  by_cases h : addr = l.dense+k
  · subst addr
    simp [Layout.image]
  · rw [Function.update_of_ne h]
    have eq : l.dense ≤ addr ∧ addr < l.dense+k+1 ↔ l.dense ≤ addr ∧ addr < l.dense+k := by omega
    simp only [Layout.image,← Nat.add_assoc,eq]

/-- Every read in the compact input sees the original word throughout the traversal. -/
theorem Fits.input {l : Layout} {w k addr : ℕ} (room : Fits l w) (m : ℕ → ℕ) (hk : k ≤ l.entries)
    (lo : l.source ≤ addr) (hi : addr < l.start l.entries) : l.image m k addr = m addr := by
  have r := room.sourceRows
  have c := room.sourceCoordinate
  simp [Layout.image,show ¬(l.dense ≤ addr ∧ addr < l.dense+k) by omega,show addr ≠ l.header+5 by omega]

/-- Reader validity and decoded ordinal depend only on the visited compact bits. -/
theorem decoded_congr (m m' : ℕ → ℕ) (base bits count : ℕ) (h : ∀ j < bits, m (base+j) = m' (base+j)) :
    decoded m base bits = decoded m' base bits ∧
    (Cube.SelectorRead.Valid m base bits count ↔ Cube.SelectorRead.Valid m' base bits count) := by
  have he : decoded m base bits = decoded m' base bits := by
    apply congrArg (VPVNP.RAMSerialization.wordBits _).symm
    exact funext fun j => by rw [h j.val j.isLt]
  exact ⟨he,by unfold Cube.SelectorRead.Valid; rw [he]; exact and_congr_left' (forall_congr' fun j =>
    forall_congr' fun hj => by rw [h j hj])⟩

/-- Read primary and secondary metadata; registers 30--34 are also the input
registers for the subsequent column-total computation. -/
def setup : Code := .block [
  readFrame 28 62 63 59, CubeLengths.field 29 2, CubeLengths.field 30 1, CubeLengths.field 31 3,
  CubeLengths.field 32 4, .binary .mul 33 28 28, CubeLengths.field 34 12,
  CubeLengths.field 20 10,CubeLengths.field 21 11,readFrame 22 62 63 63,.constant 62 5,
  .binary .add 22 22 62,readFrame 24 62 63 25,.constant 25 1,.binary .add 24 24 25,
  CubeLengths.field 62 9,.binary .add 24 24 62,.constant 23 0,.copy 41 20,.copy 42 32]

/-- Store the chosen coordinate, advance over its encoded bits, and install the
decoder's width and exclusive bound for the row fields. -/
def beginRows : Code := .block [.store 22 43,.binary .add 24 24 20,.copy 41 21,.binary .add 42 34 25]

/-- Decode the row and column symbol indices from the dense ordinal. -/
def classify : Code := .block [.binary .div 35 23 32,.binary .div 36 35 28,.binary .mod 37 35 28]

/-- A real upper field consumes exactly one width; a lower field only supplies zero. -/
def fieldValue : Code := .ifLt 37 36 (.constant 43 0) (.seq reader (.binary .add 24 24 21))

/-- Store the decoded value or padding zero and advance the dense ordinal. -/
def writeValue : Code := .block [.binary .add 27 30 23,.store 27 43,.binary .add 23 23 25]

/-- One dense table iteration. -/
def step : Code := .seq classify (.seq fieldValue writeValue)

/-- Full fixed instruction sequence for the compact header. -/
def decode : Code := .seq setup (.seq reader (.seq beginRows (.whileLt 23 29 step)))

/-- The public registers retained for column aggregation after the header scan. -/
structure Static (l : Layout) (reg : Reg → ℕ) : Prop where
  /-- Coordinate bit width. -/
  cw : reg 20 = l.cw
  /-- Entry bit width. -/
  rw : reg 21 = l.rw
  /-- Chosen coordinate cell in the secondary header. -/
  chosen : reg 22 = l.header+5
  /-- Unit increment. -/
  one : reg 25 = 1
  /-- Symbol alphabet size. -/
  d : reg 28 = l.d
  /-- Dense loop bound. -/
  count : reg 29 = l.entries
  /-- Row array base. -/
  dense : reg 30 = l.dense
  /-- Total array base. -/
  totals : reg 31 = l.totals
  /-- Direction count. -/
  a : reg 32 = l.a
  /-- Square symbol-row count. -/
  rows : reg 33 = l.d*l.d
  /-- Largest legal entry. -/
  cap : reg 34 = l.cap

/-- The exact registers and prefix memory reached by the traversal. -/
structure State (l : Layout) (old : ℕ → ℕ) (k : ℕ) (z : NatState) : Prop where
  /-- Fixed loop data. -/
  fixed : Static l z.reg
  /-- Current dense entry. -/
  cursor : z.reg 23 = k
  /-- Actual compact-stream pointer. -/
  compact : z.reg 24 = l.start k
  /-- Width of the active row word. -/
  bits : z.reg 41 = l.rw
  /-- Exclusive bound on the active word. -/
  bound : z.reg 42 = l.cap+1
  /-- Image after the first dense entries. -/
  memory : z.mem = l.image old k

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderSpelling
section
/-! # The compact physical spelling of the cube declaration

The coordinate is followed by one fixed-width word for each genuine unordered
pair and cut. Dense lower-triangle entries consume no bits. The field positions
in this spelling are those used by the native decoder on the actual copy of
the common header, immediately following the geometry profile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open Physical RoutingISA RoutingISA.CubeLengths TeamContraction.JointHeader VPVNP.BurstRAM

variable {n d cap w : ℕ}

/-- The little-endian word of one genuine symbol-pair entry at a dense index. -/
def field (f : Broadcast n d cap) (t : Fin (d*d*(n+1))) : Physical.Code (cap+1) :=
  let p := (entryOrder d (n+1)).symm t
  f.2 (Sym2.mk p.1.1 p.1.2) p.2

/-- Bits emitted at one dense index, with an empty block below the diagonal. -/
def chunk (f : Broadcast n d cap) (t : Fin (d*d*(n+1))) : List Bool :=
  if upper d (n+1) t.val then List.ofFn (field f t) else []

/-- The concatenation of the first `k` row-major entry chunks. -/
def rowBits (f : Broadcast n d cap) : ℕ → List Bool
  | 0 => []
  | k+1 => rowBits f k ++ if hk : k < d*d*(n+1) then chunk f ⟨k,hk⟩ else []

/-- Compact bit spelling of one raw cube broadcast. -/
def spelling (f : Broadcast n d cap) : List Bool :=
  List.ofFn f.1 ++ rowBits f (d*d*(n+1))

/-- The prefix bit length counts exactly the genuine upper-triangle fields. -/
theorem length_rowBits (f : Broadcast n d cap) (k : ℕ) (hk : k ≤ d*d*(n+1)) :
    (rowBits f k).length = fieldsBefore d (n+1) k * Nat.clog 2 (cap+1) := by
  induction k with
  | zero => simp [rowBits, fieldsBefore]
  | succ k ih =>
    have hlt : k < d*d*(n+1) := hk
    by_cases h : upper d (n+1) k <;> simp [rowBits,hlt,chunk,h,ih hlt.le,fieldsBefore,Nat.add_mul]

private theorem earlier {f : Broadcast n d cap} {k l : ℕ} (hkl : k ≤ l) {m : Memory w} {base : ℕ}
    (h : FlatAt m base (rowBits f l)) : FlatAt m base (rowBits f k) := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact ih h.left

private theorem ofFn_bit (hw : 0 < w) {m : Memory w} {source len : ℕ} {bits : Fin len → Bool}
    (h : FlatAt m source (List.ofFn bits)) (j : Fin len) :
    readings m (source+j.val) = (bits j).toNat := by
  have e := h ⟨j.val,by simp⟩
  change (m _).val = _
  rw [show m (source+j.val) = DiagonalResidueRAM.word w (bits j).toNat by simpa using e]
  exact DiagonalResidueRAM.word_val w _ ((Bool.toNat_le _).trans_lt (Nat.one_lt_two_pow hw.ne'))

/-- Actual copied physical bits of the leading coordinate field. -/
theorem coordinate_bits (hw : 0 < w) {f : Broadcast n d cap} {m : Memory w} {source : ℕ}
    (h : FlatAt m source (spelling f)) (j : Fin (Nat.clog 2 (n+1))) :
    readings m (source+j.val) = (f.1 j).toNat :=
  ofFn_bit hw h.left j

/-- Actual copied physical bits of a row field, read by the native cursor. -/
theorem row_bits (hw : 0 < w) {f : Broadcast n d cap} {m : Memory w} {source : ℕ}
    (h : FlatAt m source (spelling f)) (t : Fin (d*d*(n+1))) (hu : upper d (n+1) t.val)
    (j : Fin (Nat.clog 2 (cap+1))) :
    readings m (fieldStart source d (n+1) (Nat.clog 2 (n+1)) (Nat.clog 2 (cap+1)) t.val+j.val) =
      (field f t j).toNat := by
  have hrows : FlatAt m (source+Nat.clog 2 (n+1)) (rowBits f (d*d*(n+1))) := by
    simpa only [List.length_ofFn] using (FlatAt.right (xs := List.ofFn f.1) (ys := rowBits f _) h)
  have hp := earlier (k := t.val+1) t.isLt hrows
  rw [rowBits, dite_eq_left t.isLt] at hp
  have hc := FlatAt.right hp
  simpa only [chunk,ite_eq_left hu,length_rowBits f t.val t.isLt.le,fieldStart] using ofFn_bit hw
    (show FlatAt m ((source+Nat.clog 2 (n+1))+(rowBits f t.val).length) (List.ofFn (field f t)) by
      simpa only [chunk,ite_eq_left hu] using hc) j

/-- The native unsigned decoder recovers exactly the corresponding raw code. -/
theorem read_bits {mem : ℕ → ℕ} {source limit : ℕ} {code : Physical.Code limit}
    (h : ∀ j, mem (source+j.val) = (code j).toNat) :
    (SelectorRead.decoded mem source (Nat.clog 2 limit)).val = readCode limit code := by
  have e : (fun j : Fin (Nat.clog 2 limit) => decide (mem (source+j.val) = 1)) = code := by
    funext j
    rw [h]
    cases code j <;> rfl
  simp only [SelectorRead.decoded,readCode,e]

/-- The dynamic bit decoder is reading the copied evaluation-mode header after
the geometry prefix and before the terminal subtotal fields. -/
theorem from_common_header {f : Broadcast n d cap} {m : Memory w} {base : ℕ} (geometry : List Bool)
    (claims : List (List Bool)) (extra : ℕ)
    (h : FlatAt m base (TeamContraction.JointHeader.padded
      (TeamContraction.JointHeader.spelling (geometry++spelling f) claims) extra)) :
    FlatAt m (base+1+geometry.length) (spelling f) := by
  have h₁ := FlatAt.left (xs := TeamContraction.JointHeader.spelling (geometry++spelling f) claims) h
  have h₂ : FlatAt m (base+1) ((geometry++spelling f)++claims.flatten) :=
    FlatAt.right (xs := [true]) h₁
  exact h₂.left.right

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderSpellingCard
section
/-! # Completeness of the compact cube broadcast representation

Sorting an unordered symbol pair supplies one upper-triangle row. Thus
the compact stream has exactly one bit position per broadcast bit, and
all raw streams of its fixed length correspond bijectively to raw broadcasts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open RoutingISA RoutingISA.CubeLengths Physical Finset VPVNP.BurstRAM

variable {n d cap : ℕ}

/-- Dense indices in the upper triangle index exactly the unordered pairs
and all of their coordinate entries. -/
def upperEntries (d a : ℕ) : {k : Fin (d*d*a) // upper d a k.val} ≃ Sym2 (Fin d) × Fin a :=
  let group : {p : (Fin d × Fin d) × Fin a // p.1.1 ≤ p.1.2} ≃
      {st : Fin d × Fin d // st.1 ≤ st.2} × Fin a :=
    ⟨fun x => (⟨x.val.1,x.property⟩,x.val.2), fun x => ⟨(x.1.val,x.2),x.1.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  ((Equiv.subtypeEquiv (entryOrder d a).symm (fun k => upper_iff k)).trans group).trans
    (Sym2.sortEquiv.symm.prodCongr (Equiv.refl _))

private theorem fieldsBefore_sum (d a k : ℕ) :
    fieldsBefore d a k = ∑ j ∈ range k, if upper d a j then 1 else 0 := by
  induction k with
  | zero => simp [fieldsBefore]
  | succ k ih =>
    rw [fieldsBefore, sum_range_succ, ih]
    by_cases h : upper d a k <;> simp [h]

/-- There is one emitted field per cut for every unordered symbol pair, including diagonal pairs. -/
theorem fieldsBefore_last (d a : ℕ) :
    fieldsBefore d a (d*d*a) = Fintype.card (Sym2 (Fin d))*a := by
  rw [fieldsBefore_sum,← Fin.sum_univ_eq_sum_range]
  calc
    _ = (univ.filter fun k : Fin (d*d*a) => upper d a k.val).card := by simp
    _ = Fintype.card {k : Fin (d*d*a) // upper d a k.val} := (Fintype.card_subtype _).symm
    _ = _ := by simpa using Fintype.card_congr (upperEntries d a)

/-- Exact physical length, omitting unused square-table entries. -/
def length (n d cap : ℕ) : ℕ :=
  Nat.clog 2 (n+1) + Fintype.card (Sym2 (Fin d))*(n+1)*Nat.clog 2 (cap+1)

/-- Every raw broadcast uses the same physical length. -/
theorem spelling_length (f : Broadcast n d cap) : (spelling f).length = length n d cap := by
  simp [spelling,length,length_rowBits f _ le_rfl,fieldsBefore_last]

private theorem pack_flat (xs : List Bool) :
    TeamContraction.JointHeader.FlatAt (w := 1)
      (fun j => DiagonalResidueRAM.word 1 (xs[j]?.getD false).toNat) 0 xs := by
  intro i
  simp

/-- Equality of the compact input words recovers every raw bit of the original
broadcast, regardless of whether its encoded integers are in range. -/
theorem spelling_injective : Function.Injective (spelling (n := n) (d := d) (cap := cap)) := by
  intro f g eqn
  let m : Memory 1 := fun j => DiagonalResidueRAM.word 1 ((spelling f)[j]?.getD false).toNat
  have hf : TeamContraction.JointHeader.FlatAt m 0 (spelling f) := pack_flat _
  have hg : TeamContraction.JointHeader.FlatAt m 0 (spelling g) := eqn ▸ hf
  have bi : Function.Injective Bool.toNat := by decide
  apply Prod.ext
  · funext j
    exact bi (((coordinate_bits (by decide) hf j).symm).trans (coordinate_bits (by decide) hg j))
  · funext pair j bit
    let st := Sym2.sortEquiv pair
    let k := entryOrder d (n+1) (st.val,j)
    have hu : upper d (n+1) k.val := (upper_iff _).mpr (by simpa only [k,Equiv.symm_apply_apply] using st.property)
    have ef : field f k = f.2 pair j := by
      simp only [field,k,Equiv.symm_apply_apply]
      rw [show Sym2.mk st.val.1 st.val.2 = pair from Sym2.sortEquiv.symm_apply_apply pair]
    have eg : field g k = g.2 pair j := by
      simp only [field,k,Equiv.symm_apply_apply]
      rw [show Sym2.mk st.val.1 st.val.2 = pair from Sym2.sortEquiv.symm_apply_apply pair]
    have h := ((row_bits (by decide) hf k hu bit).symm).trans (row_bits (by decide) hg k hu bit)
    rw [ef,eg] at h
    exact bi h

/-- The compact spelling as a fixed-width physical Boolean bank. -/
def spellingWord (f : Broadcast n d cap) (j : Fin (length n d cap)) : Bool :=
  (spelling f)[j.val]'(by simpa only [spelling_length] using j.isLt)

/-- Raw broadcasts and fixed-length header segments correspond in both directions.
Consequently the compact encoding introduces no additional guessed bits. -/
noncomputable def wordEquiv (n d cap : ℕ) : Broadcast n d cap ≃ (Fin (length n d cap) → Bool) := by
  let e := spellingWord (n := n) (d := d) (cap := cap)
  apply Equiv.ofBijective e
  apply (Fintype.bijective_iff_injective_and_card e).mpr
  constructor
  · intro f g he
    apply spelling_injective
    apply List.ext_getElem (by simp [spelling_length])
    intro i hi _
    exact congrFun he ⟨i, by simpa only [spelling_length] using hi⟩
  · classical
    have dom : Fintype.card (Broadcast n d cap) =
        2^(Nat.clog 2 (n+1)) * (2^(Nat.clog 2 (cap+1)*(n+1)*Fintype.card (Sym2 (Fin d)))) := by
      simp only [Broadcast,Physical.Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
        Fintype.card_bool,← pow_mul]
    have cod : Fintype.card (Fin (length n d cap) → Bool) = 2^(length n d cap) := by simp
    rw [dom,cod,length,pow_add]
    congr 2
    ac_rfl

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderDecodeStep
section
/-! # Exact native upper-field and padding iterations of the public declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits Cube.SelectorRead Finset

private def core (j : Reg) : Prop := j=20 ∨ j=21 ∨ j=22 ∨ j=25 ∨ j=28 ∨ j=29 ∨
  j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34

private theorem staticKeep {l : Layout} {r t : Reg → ℕ} (old : Static l r)
    (keep : ∀ j, core j → t j = r j) : Static l t := by
  obtain ⟨a,b,c,d,e,f,g,h,i,k,p⟩ := old
  exact ⟨(keep 20 (by simp [core])).trans a,(keep 21 (by simp [core])).trans b,
    (keep 22 (by simp [core])).trans c,(keep 25 (by simp [core])).trans d,
    (keep 28 (by simp [core])).trans e,(keep 29 (by simp [core])).trans f,
    (keep 30 (by simp [core])).trans g,(keep 31 (by simp [core])).trans h,
    (keep 32 (by simp [core])).trans i,(keep 33 (by simp [core])).trans k,
    (keep 34 (by simp [core])).trans p⟩

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Registers ready to store the next dense value; the compact cursor already
points at the following actual field. -/
private structure WriteState (l : Layout) (old : ℕ → ℕ) (k : ℕ) (z : NatState) : Prop where
  fixed : Static l z.reg
  cursor : z.reg 23 = k
  compact : z.reg 24 = l.start (k+1)
  bits : z.reg 41 = l.rw
  bound : z.reg 42 = l.cap+1
  value : z.reg 43 = l.value old k
  memory : z.mem = l.image old k

private theorem classify_run (l : Layout) (old : ℕ → ℕ) (k : ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hk : k < l.entries) (hs : State l old k (.ofWords s m)) :
    BoundedRun pub mac classify s m classify.slots (fun z => State l old k z ∧
      z.reg 36 = k/l.a/l.d ∧ z.reg 37 = k/l.a%l.d) := by
  have hd : 0 < l.d := by
    by_contra! zero
    have eq : l.d = 0 := by omega
    simp [Layout.entries,eq] at hk
  have c : readings s 23 = k := hs.cursor
  have a : readings s 32 = l.a := hs.fixed.a
  have d : readings s 28 = l.d := hs.fixed.d
  have safe : classify.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [classify,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,
      a,d,hd,room.dimension]
  obtain ⟨es,t,r,cost,eq⟩ := classify.runReadOnly pub mac m s safe
  have keep (j : Reg) (ne : j ≠ 35 ∧ j ≠ 36 ∧ j ≠ 37) : readings t j = readings s j := by
    simpa [classify,Code.block,Code.evalNat,ne.1,ne.2.1,ne.2.2] using congrFun eq j
  have low (j : Reg) (h : core j) : readings t j = readings s j := by
    apply keep
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨es,t,m,r,cost,⟨staticKeep hs.fixed low,(keep 23 (by decide)).trans hs.cursor,
    (keep 24 (by decide)).trans hs.compact,(keep 41 (by decide)).trans hs.bits,
    (keep 42 (by decide)).trans hs.bound,hs.memory⟩,?_,?_⟩
  · simpa (config := {decide := true}) [classify,Code.block,Code.evalNat,addressOp,a,d,c,NatState.ofWords] using congrFun eq 36
  · simpa (config := {decide := true}) [classify,Code.block,Code.evalNat,addressOp,a,d,c,NatState.ofWords] using congrFun eq 37

private theorem write_run (l : Layout) (old : ℕ → ℕ) (k : ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hk : k < l.entries) (hs : WriteState l old k (.ofWords s m)) :
    BoundedRun pub mac writeValue s m writeValue.slots (State l old (k+1)) := by
  let z := NatState.ofWords s m
  have h23 : z.reg 23 = k := hs.cursor
  have h30 : z.reg 30 = l.dense := hs.fixed.dense
  have h25 : z.reg 25 = 1 := hs.fixed.one
  have a : l.dense+k < 2^w := by have := room.denseEnd; omega
  have i : k+1 < 2^w := by have := room.count; omega
  have safe : writeValue.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [writeValue,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,Code.evalNat,
      addressOpFits,h23,h25,h30,i,a]
  apply (writeValue.runFixed pub mac s m safe).mono le_rfl
  intro t ht
  rw [ht]
  change State l old (k+1) (writeValue.fixedEval (readings pub) z)
  have kept (j : Reg) (hj : j ≠ 23 ∧ j ≠ 27) : (writeValue.fixedEval (readings pub) z).reg j = z.reg j := by
    simp [writeValue,Code.block,Code.fixedEval,Code.evalNat,hj.1,hj.2]
  have low (j : Reg) (hj : core j) := kept j (by rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have h43 : z.reg 43 = l.value old k := hs.value
  have hm : z.mem = l.image old k := hs.memory
  refine ⟨staticKeep hs.fixed low,?_,(kept 24 (by decide)).trans hs.compact,
    (kept 41 (by decide)).trans hs.bits,(kept 42 (by decide)).trans hs.bound,?_⟩
  · simp (config := {decide := true}) [writeValue,Code.block,Code.fixedEval,Code.evalNat,addressOp,h23,h25]
  · simp (config := {decide := true}) [writeValue,Code.block,Code.fixedEval,Code.evalNat,addressOp,h23,h30,h43,hm,l.image_step]

private theorem branch {x y : Reg} {yes no : Code} {s : Bank w} {m : Memory w} {T : ℕ} {ok : Prop} {P : NatState → Prop}
    (checked : TestRun pub mac (if s x < s y then yes else no) s m T ok P) :
    TestRun pub mac (.ifLt x y yes no) s m (T+1) ok P := by
  refine ⟨fun good => ?_,?_⟩
  · obtain ⟨es,t,mt,r,cost,post⟩ := checked.complete good
    exact ⟨_,t,mt,.ifLt r,show 1+traceCost es ≤ T+1 by omega,post⟩
  · intro es t mt r
    cases r with
    | atom atomic _ _ => cases atomic
    | ifLt sub => exact checked.sound sub

/-- A uniform physical allowance for one dense entry. It bounds both a zero
write to a padding row and a genuine binary field read. -/
def entryCost (rw : ℕ) := classify.slots + (Cube.SelectorRead.init.slots+rw*(Cube.SelectorRead.step.slots+1)+
  1+(requireLt 43 42).slots+1+1) + writeValue.slots

private theorem choose_run (l : Layout) (old : ℕ → ℕ) (k : ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hk : k < l.entries) (hs : State l old k (.ofWords s m))
    (low : readings s 36 = k/l.a/l.d) (high : readings s 37 = k/l.a%l.d) :
    TestRun pub mac fieldValue s m
      (Cube.SelectorRead.init.slots+l.rw*(Cube.SelectorRead.step.slots+1)+1+(requireLt 43 42).slots+1+1)
      (upper l.d l.a k → Cube.SelectorRead.Valid old (l.start k) l.rw (l.cap+1)) (WriteState l old k) := by
  let readCost := Cube.SelectorRead.init.slots+l.rw*(Cube.SelectorRead.step.slots+1)+1+(requireLt 43 42).slots
  have cond : s 37 < s 36 ↔ ¬upper l.d l.a k := by
    change readings s 37 < readings s 36 ↔ ¬_ ≤ _
    rw [high,low]; omega
  change TestRun pub mac (.ifLt 37 36 (.constant 43 0) (.seq reader (.binary .add 24 24 21))) s m
    (readCost+1+1) _ _
  apply branch
  by_cases h : upper l.d l.a k
  · rw [ite_eq_right (fun g => cond.mp g h)]
    have lo : l.source ≤ l.start k := by dsimp [Layout.start,fieldStart]; omega
    have finish : l.start k+l.rw ≤ l.start l.entries := by
      simpa only [l.start_succ k,ite_eq_left h] using l.start_mono (show k+1 ≤ l.entries from hk)
    have roomRead : l.start k+l.rw ≤ 2^w := finish.trans room.stream.le
    have hm : readings m = l.image old k := hs.memory
    have same (j : ℕ) (hj : j < l.rw) : readings m (l.start k+j) = old (l.start k+j) := by
      rw [hm]
      apply room.input old hk.le <;> omega
    have ⟨value,valid⟩ := decoded_congr (readings m) old (l.start k) l.rw (l.cap+1) same
    have rd := reader_run (pub := pub) (mac := mac) s m (l.start k) l.rw (l.cap+1)
      hs.compact hs.bits hs.bound room.small room.rowWidth roomRead
    have bump (t : Bank w) (mt : Memory w) (hr : (NatState.ofWords t mt).mem = readings m ∧
        (NatState.ofWords t mt).reg 43 = (decoded (readings m) (l.start k) l.rw).val ∧
        ∀ j, ¬Scratch j → (NatState.ofWords t mt).reg j = readings s j) :
        TestRun pub mac (.binary .add 24 24 21) t mt 1 True (WriteState l old k) := by
      have keep (j : Reg) (hj : ¬Scratch j) : readings t j = readings s j := hr.2.2 j hj
      have ht24 : readings t 24 = l.start k := (keep 24 (by simp [Scratch])).trans hs.compact
      have ht21 : readings t 21 = l.rw := (keep 21 (by simp [Scratch])).trans hs.fixed.rw
      let c := Code.binary .add 24 24 21
      have safe : c.safeReadOnly w (readings pub) (readings mt) (readings t) := by
        change readings t 24 + readings t 21 < 2^w; rw [ht24,ht21]; exact finish.trans_lt room.stream
      obtain ⟨es,u,r,cost,eq⟩ := c.runReadOnly pub mac mt t safe
      have untouched (j : Reg) (hj : j ≠ 24) : readings u j = readings t j := by simpa [c,Code.evalNat,hj] using congrFun eq j
      have stable (j : Reg) (hj : core j) : readings u j = readings s j := by
        rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact (untouched _ (by decide)).trans (keep _ (by simp [Scratch]))
      have hs43 : readings t 43 = (decoded old (l.start k) l.rw).val := hr.2.1.trans (congrArg Fin.val value)
      have run : BoundedRun pub mac c t mt 1 (WriteState l old k) := by
        refine ⟨es,u,mt,r,cost,staticKeep hs.fixed stable,
          (untouched 23 (by decide)).trans ((keep 23 (by simp [Scratch])).trans hs.cursor),?_,
          (untouched 41 (by decide)).trans ((keep 41 (by simp [Scratch])).trans hs.bits),
          (untouched 42 (by decide)).trans ((keep 42 (by simp [Scratch])).trans hs.bound),?_,hr.1.trans hm⟩
        · simpa [NatState.ofWords,c,Code.evalNat,addressOp,ht24,ht21,l.start_succ,h] using congrFun eq 24
        · simpa only [Layout.value,ite_eq_left h,NatState.ofWords] using (untouched 43 (by decide)).trans hs43
      exact run.asTest rfl
    apply (rd.seq bump).mono le_rfl ?_ (fun _ hp => hp)
    simp only [and_true,h,true_implies,valid]
  · rw [ite_eq_left (cond.mpr h)]
    let c := Code.constant 43 0
    obtain ⟨es,t,r,cost,eq⟩ := c.runReadOnly pub mac m s (show (0 : Word 8).val < 2^w from Nat.two_pow_pos _)
    have keep (j : Reg) (hj : j ≠ 43) : readings t j = readings s j := by simpa [c,Code.evalNat,hj] using congrFun eq j
    have core' (j : Reg) (hj : core j) : readings t j = readings s j := by
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact keep _ (by decide)
    have run : BoundedRun pub mac c s m 1 (WriteState l old k) := by
      refine ⟨es,t,m,r,cost,staticKeep hs.fixed core',(keep 23 (by decide)).trans hs.cursor,
        ?_,(keep 41 (by decide)).trans hs.bits,(keep 42 (by decide)).trans hs.bound,?_,hs.memory⟩
      · simpa only [l.start_succ k,ite_eq_right h,Nat.add_zero,NatState.ofWords] using (keep 24 (by decide)).trans hs.compact
      · simpa [c,Code.evalNat,Layout.value,h,NatState.ofWords] using congrFun eq 43
    exact (run.asTest rfl).mono (by omega) (by simp [h]) (fun _ hp => hp)

/-- Every returning dense iteration consumes exactly the prescribed input bits and
stores the prescribed value; malformed upper fields have no returning path. -/
theorem step_test (l : Layout) (old : ℕ → ℕ) (k : ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hk : k < l.entries) (hs : State l old k (.ofWords s m)) :
    TestRun pub mac step s m (entryCost l.rw)
      (upper l.d l.a k → Cube.SelectorRead.Valid old (l.start k) l.rw (l.cap+1))
      (State l old (k+1)) := by
  have first := (classify_run (pub := pub) (mac := mac) l old k s m room hk hs).asTest (by decide)
  apply (first.seq fun t mt hp => (choose_run l old k t mt room hk hp.1 hp.2.1 hp.2.2).seq
    (fun u mu hz => (write_run l old k u mu room hk hz).asTest (by decide))).mono
  · simp [entryCost,Nat.add_assoc]
  · simp
  · exact fun _ hp => hp

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderDecodeFrame
section
/-! # Installing the compact decoder from the actual primary and secondary frames -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits

/-- Meaning of the static words read by the compact header program. The source
starts one word past the branch bit and the specified number of epoch bits. -/
structure AtFrame (l : Layout) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Frame 63 supplies the secondary header pointer. -/
  header : frameField pub mem 63 = l.header
  /-- Frame 59 supplies the grouping alphabet. -/
  d : frameField pub mem 59 = l.d
  /-- Actual common-header bit location after the epoch words. -/
  source : frameField pub mem 25 + 1 + mem (l.header+9) = l.source
  /-- Static claimed table base. -/
  dense : mem (l.header+1) = l.dense
  /-- Static dense table length. -/
  entries : mem (l.header+2) = l.entries
  /-- Static totals table base. -/
  totals : mem (l.header+3) = l.totals
  /-- Direction count. -/
  dimension : mem (l.header+4) = l.a
  /-- Width of the coordinate field. -/
  cw : mem (l.header+10) = l.cw
  /-- Width of each subtotal field. -/
  rw : mem (l.header+11) = l.rw
  /-- Public cap of every subtotal. -/
  cap : mem (l.header+12) = l.cap

/-- State at the first coordinate bit, before any external header field is decoded. -/
structure Initial (l : Layout) (old : ℕ → ℕ) (z : NatState) : Prop where
  /-- All persistent dimensions and pointers are loaded from the physical frames. -/
  fixed : Static l z.reg
  /-- Initially no dense field is processed. -/
  cursor : z.reg 23 = 0
  /-- Source points at the first coordinate bit. -/
  source : z.reg 24 = l.source
  /-- The reader is set to the exact coordinate field width. -/
  width : z.reg 41 = l.cw
  /-- Coordinate limit is the physical direction count. -/
  bound : z.reg 42 = l.a
  /-- Setup reads only the physical memory. -/
  memory : z.mem = old

private theorem primarySafe {w : ℕ} (d : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (reg : Reg → ℕ)
    (h : p 0+f.val < 2^w) : (readFrame d 62 63 f).safeReadOnly w p m reg := by
  simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,h]
  omega

/-- Actual frame traversal leaves a fully initialized coordinate decoder and public
column-aggregation registers. The shared memory is retained byte for byte. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (frame : AtFrame l (readings pub) (readings m)) (room : Fits l w)
    (primary : readings pub 0 + 63 < 2^w) (header : l.header+12 < 2^w) :
    BoundedRun pub mac setup s m setup.slots (Initial l (readings m)) := by
  let p := readings pub
  let mem := readings m
  let reg := readings s
  have pr (d : Reg) (f : Word 8) (hf : f.val ≤ 63) (t : Reg → ℕ) :=
    primarySafe (w := w) d f p mem t (by change readings pub 0+_ < _; omega)
  have sec (d : Reg) (f : Word 8) (hf : f.val ≤ 12) (t : Reg → ℕ) :=
    CubeLengths.fieldSafe d f p mem t primary (by change frameField (readings pub) (readings m) 63+f.val < _
                                                  rw [frame.header]; omega)
  have p59 := pr 28 59 (by decide)
  have p63 := pr 22 63 (by decide)
  have p25 := pr 24 25 (by decide)
  have f2 := sec 29 2 (by decide)
  have f1 := sec 30 1 (by decide)
  have f3 := sec 31 3 (by decide)
  have f4 := sec 32 4 (by decide)
  have f12 := sec 34 12 (by decide)
  have f10 := sec 20 10 (by decide)
  have f11 := sec 21 11 (by decide)
  have f9 := sec 62 9 (by decide)
  obtain ⟨ptr,alphabet,source,dense,entries,totals,a,cw,rw,cap⟩ := frame
  change frameField p mem 63 = l.header at ptr
  change frameField p mem 59 = l.d at alphabet
  change frameField p mem 25 + 1 + mem (l.header+9) = l.source at source
  change mem (l.header+1) = l.dense at dense
  change mem (l.header+2) = l.entries at entries
  change mem (l.header+3) = l.totals at totals
  change mem (l.header+4) = l.a at a
  change mem (l.header+10) = l.cw at cw
  change mem (l.header+11) = l.rw at rw
  change mem (l.header+12) = l.cap at cap
  have lo : l.source ≤ l.start l.entries := by dsimp [Layout.start,fieldStart]; omega
  have sourceFit : l.source < 2^w := lo.trans_lt room.stream
  have start1 : frameField p mem 25 + 1 < 2^w := by omega
  have square : l.d*l.d < 2^w :=
    (Nat.le_mul_of_pos_right (l.d*l.d) room.dimension).trans_lt room.count
  have five : 5 < 2^w := by omega
  have one : 1 < 2^w := by omega
  have head5 : l.header+5 < 2^w := room.coordinate
  have safe : setup.safeReadOnly w p mem reg := by
    simp (config := {decide := true}) [setup,Code.block,Code.safeReadOnly,p59,p63,p25,f2,f1,f3,f4,f12,f10,f11,f9,
      CubeLengths.fieldValue,readFrameFixed,Code.evalNat,addressOpFits,addressOp,alphabet,ptr,source,sourceFit,start1,square,five,one,head5]
  obtain ⟨es,t,r,cost,eq⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,t,m,r,cost,?_⟩
  change Initial l mem ⟨readings t,mem⟩
  rw [eq]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,rfl⟩ <;>
    simp (config := {decide := true}) [setup,Code.block,Code.evalNat,readFrameFixed,CubeLengths.fieldValue,addressOp,
      ptr,alphabet,source,dense,entries,totals,a,cw,rw,cap,p,mem]

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderDecode
section
/-! # The complete native common-header declaration decoder

The program reads the coordinate and the packed upper-triangular words, writes
the full claimed table, and computes the ordinary column sums in a separate
array. Its success predicate checks every source word in its actual bit range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits Cube.SelectorRead Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem begin_run (l : Layout) (old : ℕ → ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hs : Initial l old (.ofWords s m))
    (rank : readings s 43 = (decoded old l.source l.cw).val) :
    BoundedRun pub mac beginRows s m beginRows.slots (State l old 0) := by
  let z := NatState.ofWords s m
  have v20 : z.reg 20 = l.cw := hs.fixed.cw
  have v21 : z.reg 21 = l.rw := hs.fixed.rw
  have v22 : z.reg 22 = l.header+5 := hs.fixed.chosen
  have v23 : z.reg 23 = 0 := hs.cursor
  have v24 : z.reg 24 = l.source := hs.source
  have v25 : z.reg 25 = 1 := hs.fixed.one
  have v34 : z.reg 34 = l.cap := hs.fixed.cap
  have v43 : z.reg 43 = (decoded old l.source l.cw).val := rank
  have hm : z.mem = old := hs.memory
  have end0 : l.source+l.cw = l.start 0 := by simp [Layout.start,fieldStart,fieldsBefore]
  have small : l.source+l.cw < 2^w := end0 ▸ (l.start_mono (Nat.zero_le _)).trans_lt room.stream
  have safe : beginRows.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [beginRows,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
      Code.evalNat,addressOpFits,v20,v24,v25,v34,small,room.bound]
  apply (beginRows.runFixed pub mac s m safe).mono le_rfl
  rintro t ht
  rw [ht]
  change State l old 0 (beginRows.fixedEval (readings pub) z)
  have keep (j : Reg) (hj : j ≠ 24 ∧ j ≠ 41 ∧ j ≠ 42) :
      (beginRows.fixedEval (readings pub) z).reg j = z.reg j := by
    simp [beginRows,Code.block,Code.fixedEval,Code.evalNat,hj.1,hj.2.1,hj.2.2]
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := hs.fixed
  refine ⟨⟨(keep 20 (by decide)).trans a,(keep 21 (by decide)).trans b,(keep 22 (by decide)).trans c,
    (keep 25 (by decide)).trans d,(keep 28 (by decide)).trans e,(keep 29 (by decide)).trans f,
    (keep 30 (by decide)).trans g,(keep 31 (by decide)).trans h,(keep 32 (by decide)).trans i,
    (keep 33 (by decide)).trans j,(keep 34 (by decide)).trans k⟩,(keep 23 (by decide)).trans v23,?_,?_,?_,?_⟩
  · simp (config := {decide := true}) [beginRows,Code.block,Code.fixedEval,Code.evalNat,addressOp,v24,v20,end0]
  · simp (config := {decide := true}) [beginRows,Code.block,Code.fixedEval,Code.evalNat,v21]
  · simp (config := {decide := true}) [beginRows,Code.block,Code.fixedEval,Code.evalNat,addressOp,v25,v34]
  · funext x
    by_cases hx : x = l.header+5 <;>
      simp [beginRows,Code.block,Code.fixedEval,Code.evalNat,Layout.image,v22,v43,hm,hx]

private theorem coordinate_run (l : Layout) (old : ℕ → ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hs : Initial l old (.ofWords s m)) :
    TestRun pub mac reader s m (Cube.SelectorRead.init.slots+l.cw*(Cube.SelectorRead.step.slots+1)+1+(requireLt 43 42).slots)
      (Cube.SelectorRead.Valid old l.source l.cw l.a)
      (fun z => Initial l old z ∧ z.reg 43 = (decoded old l.source l.cw).val) := by
  have end0 : l.source+l.cw = l.start 0 := by simp [Layout.start,fieldStart,fieldsBefore]
  have fit := (end0 ▸ (l.start_mono (Nat.zero_le _)).trans room.stream.le : l.source+l.cw ≤ 2^w)
  have hm : readings m = old := hs.memory
  apply (reader_run (pub := pub) (mac := mac) s m l.source l.cw l.a hs.source hs.width hs.bound
    room.small room.coordWidth fit).mono le_rfl (by rw [hm]) ?_
  rintro z ⟨mem,rank,keep⟩
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := hs.fixed
  refine ⟨⟨⟨(keep 20 (by simp [Scratch])).trans a,(keep 21 (by simp [Scratch])).trans b,
    (keep 22 (by simp [Scratch])).trans c,(keep 25 (by simp [Scratch])).trans d,(keep 28 (by simp [Scratch])).trans e,
    (keep 29 (by simp [Scratch])).trans f,(keep 30 (by simp [Scratch])).trans g,(keep 31 (by simp [Scratch])).trans h,
    (keep 32 (by simp [Scratch])).trans i,(keep 33 (by simp [Scratch])).trans j,(keep 34 (by simp [Scratch])).trans k⟩,
    (keep 23 (by simp [Scratch])).trans hs.cursor,(keep 24 (by simp [Scratch])).trans hs.source,
    (keep 41 (by simp [Scratch])).trans hs.width,(keep 42 (by simp [Scratch])).trans hs.bound,
    mem.trans hm⟩,hm ▸ rank⟩

/-- Cost of the coordinate reader and every entry in the rectangular scan. -/
def cost (l : Layout) := setup.slots + (Cube.SelectorRead.init.slots+l.cw*(Cube.SelectorRead.step.slots+1)+1+
  (requireLt 43 42).slots + (beginRows.slots + (l.entries*(entryCost l.rw+1)+1)))

/-- Exact native decoding of every compact field, including rejection of spare
binary codes. The declared table and coordinate are the only changed words. -/
theorem decode_run (l : Layout) (s : Bank w) (m : Memory w) (room : Fits l w)
    (frame : AtFrame l (readings pub) (readings m)) (primary : readings pub 0+63 < 2^w) (header : l.header+12 < 2^w) :
    TestRun pub mac decode s m (cost l) (Valid l (readings m)) (State l (readings m) l.entries) := by
  let old := readings m
  let first := (setup_run pub mac s m l frame room primary header).asTest (by decide)
  let good k := upper l.d l.a k → Cube.SelectorRead.Valid old (l.start k) l.rw (l.cap+1)
  have loop (t : Bank w) (mt : Memory w) (hs : State l old 0 (.ofWords t mt)) :=
    test_counted_loop (pub := pub) (macros := mac) 23 29 step l.entries (fun _ => entryCost l.rw) good (State l old)
      (fun _ _ hz => ⟨hz.cursor,hz.fixed.count⟩)
      (fun k hk u mu hz => step_test l old k u mu room hk hz) 0 (Nat.zero_le _) t mt hs
  apply (first.seq fun t mt hz => (coordinate_run l old t mt room hz).seq fun u mu hp =>
    ((begin_run l old u mu room hp.1 hp.2).asTest (by decide)).seq loop).mono
  · simp [cost]
  · simp [Valid,good,old]
  · exact fun _ hp => hp

/-- Compact decoding followed by the genuine column-total materialization pass. -/
def program : Code := .seq decode HeaderTotals.program

/-- Complete output image of the decoded coordinate, dense claim, and derived totals. -/
def Layout.finalImage (l : Layout) (mem : ℕ → ℕ) :=
  HeaderTotals.image (l.image mem l.entries) l.dense l.totals l.a (l.d*l.d) l.a

/-- The whole decoder including totals returns exactly on valid compact words. It
computes every total in native word operations, bounded by the public cap. -/
theorem program_run (l : Layout) (s : Bank w) (m : Memory w) (room : Fits l w)
    (frame : AtFrame l (readings pub) (readings m)) (primary : readings pub 0+63 < 2^w) (header : l.header+12 < 2^w)
    (totalsRoom : l.totals+l.a ≤ 2^w) (different : l.dense+l.entries ≤ l.totals ∨ l.totals+l.a ≤ l.dense)
    (sumRoom : l.d*l.d*l.cap < 2^w) :
    TestRun pub mac program s m (cost l + HeaderTotals.cost l.a (l.d*l.d)) (Valid l (readings m))
      (fun z => z.mem = l.finalImage (readings m)) := by
  let old := readings m
  have dec := decode_run (pub := pub) (mac := mac) l s m room frame primary header
  have strengthened : TestRun pub mac decode s m (cost l) (Valid l old)
      (fun z => State l old l.entries z ∧ Valid l old) := by
    exact ⟨fun ok => (dec.complete ok).mono le_rfl (fun _ hp => ⟨hp,ok⟩),
      fun r => ⟨(dec.sound r).1,(dec.sound r).2,(dec.sound r).1⟩⟩
  apply (strengthened.seq (b := HeaderTotals.program) (cb := HeaderTotals.cost l.a (l.d*l.d))
    (ob := True) (Q := fun z => z.mem = l.finalImage old) ?_).mono le_rfl (by simp [old]) (fun _ hp => hp)
  rintro t mt ⟨hs,valid⟩
  have hm : readings mt = l.image old l.entries := hs.memory
  have bounded (j : ℕ) (hj : j < l.a) (k : ℕ) (hk : k < l.d*l.d) :
      readings mt (l.dense+k*l.a+j) ≤ l.cap := by
    have key : k*l.a+j < l.entries := by
      calc _ < (k+1)*l.a := by rw [Nat.add_mul]; omega
           _ ≤ _ := Nat.mul_le_mul_right _ hk
    rw [hm]
    have inside : l.dense ≤ l.dense+k*l.a+j ∧ l.dense+k*l.a+j < l.dense+l.entries := by omega
    simp only [Layout.image,ite_eq_left inside,show l.dense+k*l.a+j-l.dense = k*l.a+j by omega,Layout.value]
    split
    · exact Nat.le_of_lt_succ ((valid.2 _ key ‹_›).2)
    · exact Nat.zero_le _
  apply ((HeaderTotals.run pub mac t mt l.dense l.totals l.a (l.d*l.d) l.cap hs.fixed.dense hs.fixed.totals
    hs.fixed.a hs.fixed.rows (by have := room.small; omega) room.denseEnd totalsRoom different sumRoom bounded).asTest (by decide)).mono
    le_rfl Iff.rfl
  intro z hz
  simpa only [hm,Layout.finalImage] using hz

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderDecodeReadout
section
/-! # Individual words returned by the native declaration decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open Cube.SelectorRead Finset

/-- A visited dense entry is exactly its decoded upper value or lower zero. -/
theorem Layout.imageEntry (l : Layout) (old : ℕ → ℕ) {k : ℕ} (hk : k < l.entries) :
    l.image old l.entries (l.dense+k) = l.value old k := by
  simp [Layout.image,hk]

/-- The compact decoder stores the precise coordinate word at the secondary
header's fifth offset. -/
theorem Layout.finalCoordinate (l : Layout) (old : ℕ → ℕ)
    (dense : l.header+5 < l.dense ∨ l.dense+l.entries ≤ l.header+5)
    (totals : l.header+5 < l.totals ∨ l.totals+l.a ≤ l.header+5) :
    l.finalImage old (l.header+5) = (decoded old l.source l.cw).val := by
  simp only [Layout.finalImage,HeaderTotals.image,Layout.image,
    ite_eq_right (show ¬(l.totals ≤ l.header+5 ∧ l.header+5 < l.totals+l.a) by omega),
    ite_eq_right (show ¬(l.dense ≤ l.header+5 ∧ l.header+5 < l.dense+l.entries) by omega),ite_true]

/-- The subsequent column pass preserves each decoded dense word. -/
theorem Layout.finalEntry (l : Layout) (old : ℕ → ℕ) {k : ℕ} (hk : k < l.entries)
    (separate : l.dense+l.entries ≤ l.totals ∨ l.totals+l.a ≤ l.dense) :
    l.finalImage old (l.dense+k) = l.value old k := by
  simp only [Layout.finalImage,HeaderTotals.image,
    ite_eq_right (show ¬(l.totals ≤ l.dense+k ∧ l.dense+k < l.totals+l.a) by omega),l.imageEntry old hk]

/-- Each public total is the exact natural sum of the dense decoded values in its column. -/
theorem Layout.finalTotal (l : Layout) (old : ℕ → ℕ) {j : ℕ} (hj : j < l.a) :
    l.finalImage old (l.totals+j) = ∑ k ∈ range (l.d*l.d), l.value old (k*l.a+j) := by
  simp only [Layout.finalImage,HeaderTotals.image,ite_eq_left (show l.totals ≤ l.totals+j ∧ l.totals+j < l.totals+l.a by omega),
    Nat.add_sub_cancel_left,HeaderTotals.sumAt]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [Nat.add_assoc]
  apply l.imageEntry
  calc k*l.a+j < (k+1)*l.a := by rw [Nat.add_mul]; omega
       _ ≤ _ := Nat.mul_le_mul_right l.a hk

/-- Every word outside the coordinate cell, dense claimed rows, and totals is
preserved, including the actual-row table in a disjoint allocation. -/
theorem Layout.finalOutside (l : Layout) (old : ℕ → ℕ) {x : ℕ} (coordinate : x ≠ l.header+5)
    (dense : x < l.dense ∨ l.dense+l.entries ≤ x) (totals : x < l.totals ∨ l.totals+l.a ≤ x) :
    l.finalImage old x = old x := by
  simp only [Layout.finalImage,HeaderTotals.image,Layout.image,
    ite_eq_right (show ¬(l.totals ≤ x ∧ x < l.totals+l.a) by omega),
    ite_eq_right (show ¬(l.dense ≤ x ∧ x < l.dense+l.entries) by omega),ite_eq_right coordinate]

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderBroadcast
section
/-! # The native common-header decoder computes the physical cube broadcast

Each field value below is the formal little-endian value in the manuscript's
raw declaration. The bounds checked by the machine accept every passing raw
declaration. Dense claimed rows and every column total have their mathematical
values after the ordinary word program, including empty or zero-valued fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open Physical RoutingISA VPVNP.BurstRAM TeamContraction.JointHeader

variable {n d cap w : ℕ}

/-- Instantiate the native layout with the fixed widths of the physical cube broadcast. -/
def layout (n d cap header source dense totals : ℕ) : HeaderDecode.Layout :=
  ⟨header,source,d,n+1,Nat.clog 2 (n+1),Nat.clog 2 (cap+1),cap,dense,totals⟩

/-- The source fields are binary, and the only additional native input tests
are the legal ranges for the grouping coordinate and for the actual row words. -/
theorem valid_iff {f : Broadcast n d cap} (header source dense totals : ℕ)
    (hw : 0 < w) {m : Memory w} (hs : FlatAt m source (spelling f)) :
    HeaderDecode.Valid (layout n d cap header source dense totals) (readings m) ↔
      readCode (n+1) f.1 < n+1 ∧ ∀ r j, readCode (cap+1) (f.2 r j) < cap+1 := by
  let l := layout n d cap header source dense totals
  have coord := read_bits (coordinate_bits hw hs)
  have check (k : Fin (d*d*(n+1))) (h : upper d (n+1) k.val) :
      SelectorRead.Valid (readings m) (l.start k.val) l.rw (cap+1) ↔ readCode (cap+1) (field f k) < cap+1 := by
    have digits := row_bits hw hs k h
    have hd := read_bits digits
    exact ⟨fun ok => hd ▸ ok.2, fun hr =>
      ⟨fun j hj => (digits ⟨j,hj⟩).trans_lt (Nat.lt_succ_of_le (Bool.toNat_le _)), hd.symm ▸ hr⟩⟩
  constructor
  · rintro ⟨hc,hr⟩
    refine ⟨coord ▸ hc.2, fun pair j => ?_⟩
    let st := Sym2.sortEquiv pair
    let k := CubeLengths.entryOrder d (n+1) (st.val,j)
    have h : upper d (n+1) k.val := (upper_iff _).mpr (by simpa [k] using st.property)
    have hh := (check k h).mp (hr k.val k.isLt h)
    simpa only [field,k,Equiv.symm_apply_apply,show Sym2.mk st.val.1 st.val.2 = pair from
      Sym2.sortEquiv.symm_apply_apply pair] using hh
  · rintro ⟨hc,hr⟩
    exact ⟨⟨fun j hj => (coordinate_bits hw hs ⟨j,hj⟩).trans_lt (Nat.lt_succ_of_le (Bool.toNat_le _)),
      coord.symm ▸ hc⟩, fun k hk h => (check ⟨k,hk⟩ h).mpr (hr _ _)⟩

/-- The row values of the decoder's actual shared-memory image agree with
all of the compact input words, with canonical zero padding below the diagonal. -/
theorem final_rows {f : Broadcast n d cap} (header source dense totals : ℕ)
    (hw : 0 < w) {m : Memory w} (hs : FlatAt m source (spelling f))
    (apart : dense+d*d*(n+1) ≤ totals ∨ totals+(n+1) ≤ dense) :
    let l := layout n d cap header source dense totals
    CubeLengths.StoredRows (l.finalImage (readings m)) dense (fun r j => readCode _ (f.2 r j)) := by
  intro l a b j
  let k := CubeLengths.entryOrder d (n+1) ((a,b),j)
  change l.finalImage (readings m) (l.dense+k.val) = _
  rw [l.finalEntry (readings m) k.isLt apart]
  have hu : upper d (n+1) k.val ↔ a ≤ b := by simpa only [k,Equiv.symm_apply_apply] using upper_iff k
  by_cases hab : a ≤ b
  · have h := hu.mpr hab
    have he := read_bits (row_bits hw hs k h)
    change (if upper d (n+1) k.val then _ else 0) = if a ≤ b then _ else _
    rw [ite_eq_left h, ite_eq_left hab]
    simpa only [l,layout,HeaderDecode.Layout.start,field,k,Equiv.symm_apply_apply] using he
  · change (if upper d (n+1) k.val then _ else 0) = if a ≤ b then _ else _
    rw [ite_eq_right (mt hu.mp hab),ite_eq_right hab]

/-- The columns built by the word program are the genuine sums over unordered
physical row declarations, counted once even on the diagonal. -/
theorem final_totals {f : Broadcast n d cap} (header source dense totals : ℕ)
    (hw : 0 < w) {m : Memory w} (hs : FlatAt m source (spelling f))
    (apart : dense+d*d*(n+1) ≤ totals ∨ totals+(n+1) ≤ dense) (j : Fin (n+1)) :
    let l := layout n d cap header source dense totals
    l.finalImage (readings m) (totals+j.val) = ∑ r, readCode _ (f.2 r j) := by
  intro l
  let z : CubeLengths.Layout := ⟨0,dense,l.entries,totals,n+1,0⟩
  have col := (final_rows header source dense totals hw hs apart).column_sum (l := z) rfl j
  change l.finalImage (readings m) (l.totals+j.val) = _
  rw [l.finalTotal (readings m) j.isLt,← col]
  apply Finset.sum_congr rfl
  intro k hk
  have lt : k*(n+1)+j.val < l.entries := by
    have h := Finset.mem_range.mp hk
    change k < d*d at h
    change k*(n+1)+j.val < (d*d)*(n+1)
    exact (Nat.add_lt_add_left j.isLt _).trans_le (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (n+1) h)
  exact (l.finalEntry (readings m) lt apart).symm

/-- A physically passing declaration always meets the native decoder's range
tests, because its entries are bounded by the actual column widths. -/
theorem valid_of_passing {blocks B K h s : ℕ} (select : Packet n d blocks → Selector n K h)
    (f : Broadcast n d (declarationCap n d blocks B h s)) (hf : passesBroadcast B s select f)
    (header source dense totals : ℕ) (hw : 0 < w) {m : Memory w} (hs : FlatAt m source (spelling f)) :
    HeaderDecode.Valid (layout n d (declarationCap n d blocks B h s) header source dense totals) (readings m) := by
  apply (valid_iff header source dense totals hw hs).mpr
  obtain ⟨i,hi,hr⟩ := hf
  exact ⟨hi ▸ i.isLt,fun r j => Nat.lt_succ_of_le
    ((declared_entry_le B s select _ hr r j).trans (cutWidth_le_cap B s select j))⟩

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderBroadcastRun
section
/-! # Physical execution of the compact cube header parser

The mode bit, geometry profile, and previous saved common-header copy fix the
source addresses. On a physical broadcast segment the native decoder rejects
precisely the out-of-range fields. Every returned row and total is read from
the shared memory produced by the actual ordinary team instruction sequence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open Physical RoutingISA VPVNP.BurstRAM TeamContraction.JointHeader

variable {n d cap w : ℕ}

/-- Execute the parser on the actual copied common header. The native test
accepts exactly the legal raw coordinate and entry values, and its concrete
memory image supplies the physical declaration arrays and their sums. -/
theorem program_from_copy (f : Broadcast n d cap) (geometry : List Bool) (claims : List (List Bool))
    (extra header saved dense totals : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w)
    (copied : FlatAt m saved (TeamContraction.JointHeader.padded
      (TeamContraction.JointHeader.spelling (geometry++spelling f) claims) extra)) :
    let source := saved+1+geometry.length
    let l := layout n d cap header source dense totals
    0 < w → HeaderDecode.Fits l w → HeaderDecode.AtFrame l (readings pub) (readings m) →
      (pub 0).val+63 < 2^w → header+12 < 2^w → totals+(n+1) ≤ 2^w →
      (dense+l.entries ≤ totals ∨ totals+(n+1) ≤ dense) →
      (header+5 < totals ∨ totals+(n+1) ≤ header+5) → d*d*cap < 2^w →
      TestRun pub mac HeaderDecode.program r m (HeaderDecode.cost l + HeaderTotals.cost (n+1) (d*d))
        (readCode (n+1) f.1 < n+1 ∧ ∀ pair j, readCode (cap+1) (f.2 pair j) < cap+1)
        (fun z => z.mem = l.finalImage (readings m) ∧ z.mem (header+5) = readCode (n+1) f.1 ∧
          CubeLengths.StoredRows z.mem dense (fun pair j => readCode (cap+1) (f.2 pair j)) ∧
          ∀ j : Fin (n+1), z.mem (totals+j.val) = ∑ pair, readCode (cap+1) (f.2 pair j)) := by
  intro source l hw fit atFrame primary head dst apart different sum
  have raw : FlatAt m source (spelling f) := from_common_header geometry claims extra copied
  apply (HeaderDecode.program_run (mac := mac) l r m fit atFrame primary head dst apart sum).mono le_rfl
    (valid_iff header source dense totals hw raw)
  intro z image
  rw [image]
  exact ⟨rfl,(l.finalCoordinate _ fit.different different).trans (read_bits (coordinate_bits hw raw)),
    final_rows header source dense totals hw raw apart,final_totals header source dense totals hw raw apart⟩

/-- Only the paper's unique passing raw word can represent a successful cube
length declaration. Conversely that word gives a successful length declaration. -/
theorem word_passes_iff {blocks B K h s : ℕ} (select : Packet n d blocks → Selector n K h)
    (raw : Fin (length n d (declarationCap n d blocks B h s)) → Bool) :
    passesBroadcast B s select ((wordEquiv n d _).symm raw) ↔
      raw = spellingWord (broadcast B s select) := by
  rw [passesBroadcast_iff,Equiv.symm_apply_eq]
  rfl

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterLayout
section
/-! # The scatter layout for an owned side of a physical cube packet

At each reserved endpoint the team guesses just the bits of its own demands.
A directed supply crossing the cut is copied from the shared group-pair list,
and a supply inside the group is guessed just once for both incident vertices.
Only positions below the selected edge width are used. The fixed table for a
selector, grouping coordinate and forced corner bit is independent of the input size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Tally VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM

variable {n b h K s : ℕ}

/-- Addressed positions of the two rectangles following a packet selector. -/
abbrev BodySlot (n b h s : ℕ) := (Ends n × Fin (h*b)) ⊕ (Edge (n+1) × Fin (h*s))

/-- Width of the demand and supply rectangles. -/
def bodyWidth (n b h s : ℕ) := Fintype.card (Ends n)*(h*b)+Fintype.card (Edge (n+1))*(h*s)

/-- Consecutive rectangle addresses following the selector use the native edge and end orders. -/
def bodyOrder (n b h s : ℕ) : BodySlot n b h s ≃ Fin (bodyWidth n b h s) :=
  (Equiv.sumCongr (((endOrder n).prodCongr (Equiv.refl _)).trans finProdFinEquiv)
    (((edgeOrder (n+1)).prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv

/-- An end's rectangular index agrees with the public bank offset. -/
theorem bodyOrder_end (e : Ends n) (j : Fin (h*b)) :
    selectorWidth n K h+(bodyOrder n b h s (.inl (e,j))).val = demandOffset n b h K e j := by
  change selectorWidth n K h+(j.val+(h*b)*(endOrder n e).val) = _+_*_+_
  ring

/-- A supply's reserved slot agrees with the table lookup's edge address. -/
theorem bodyOrder_supply (e : Edge (n+1)) (j : Fin (h*s)) :
    selectorWidth n K h+(bodyOrder n b h s (.inr (e,j))).val = supplyOffset n b h K s e j.val := by
  change selectorWidth n K h+(Fintype.card (Ends n)*(h*b)+(j.val+(h*s)*(edgeOrder (n+1) e).val)) = (_+_)+_*_+_
  ring

/-- The shared selector prefix uses the little-endian order expected by the lookup. -/
def selectorPositions (u : Selector n K h) : List Position :=
  List.ofFn fun j : Fin (selectorWidth n K h) => Position.selector
    (VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j)

/-- Placement and input bit of a single position of the two rectangles. -/
def ownedPosition (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    BodySlot n b h s → Position
  | .inl (e,j) =>
    if finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) = bit
    then .localBit (x e j) else .unused
  | .inr (e,j) =>
    if hj : j.val < payload (onEdge s) u.2 e then
      if e.2 = i then .crossing (z e ⟨j.val,hj⟩)
      else if finTwoEquiv (e.1 i) = bit then .localBit (z e ⟨j.val,hj⟩) else .unused
    else .unused

/-- The expected routed or private source at every bank offset after the selector. -/
def bodyPositions (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    List Position := List.ofFn fun j => ownedPosition u i bit x z ((bodyOrder n b h s).symm j)

/-- The fixed source modes depend on the decoded selector and chosen group only. -/
def bodyModes (b s : ℕ) (u : Selector n K h) (i : Fin (n+1)) (bit : Bool) : List Mode :=
  (bodyPositions (b := b) (s := s) u i bit (fun _ _ => false) (fun _ _ => false)).map
    (fun p => p.digit.mode)

/-- The mode table physically inserted in the instruction program applies to all assignments. -/
theorem bodyModes_eq (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    (bodyPositions u i bit x z).map (fun p => p.digit.mode) = bodyModes b s u i bit := by
  simp only [bodyModes,bodyPositions,List.map_ofFn,Function.comp_def]
  congr 1
  funext j
  cases (bodyOrder n b h s).symm j with
  | inl q => rcases q with ⟨e,k⟩; simp only [ownedPosition]; split_ifs <;> rfl
  | inr q => rcases q with ⟨e,k⟩; simp only [ownedPosition]; split_ifs <;> rfl

/-- The scatter creates all and only the data required to look up an owned vertex. -/
theorem image_vertexAt {w : ℕ} (hw : 0 < w) (base : ℕ) (m : Memory w) (u : Selector n K h)
    (i : Fin (n+1)) (bit : Bool) (v : Vertex (n+1)) (hv : finTwoEquiv (v i) = bit)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    let sel := image (selectorPositions u) base m
    let out := image (bodyPositions u i bit x z) (base+selectorWidth n K h) sel
    VertexAt out base u v x z := by
  intro sel out
  have bitval (t : Bool) : (wordBit w t).val = t.toNat := by
    apply Nat.mod_eq_of_lt
    have h : 1 < 2^w := one_lt_pow₀ (by decide) hw.ne'
    exact t.toNat_le.trans_lt h
  have body {q : BodySlot n b h s} {t : Bool} (hq : (ownedPosition u i bit x z q).value = some t) :
      (out (base+selectorWidth n K h+(bodyOrder n b h s q).val)).val = t.toNat := by
    let j := bodyOrder n b h s q
    have len : (bodyPositions u i bit x z).length = bodyWidth n b h s := List.length_ofFn
    have h := image_at (bodyPositions u i bit x z) (base+selectorWidth n K h) sel
      ⟨j.val, by rw [len]; exact j.isLt⟩ (b := t) (by simpa [bodyPositions,j] using hq)
    exact (congrArg Fin.val h).trans (bitval _)
  constructor
  · intro j
    have len : (selectorPositions u).length = selectorWidth n K h := List.length_ofFn
    change (image _ _ sel _).val = _
    rw [image_outside _ _ _ (Or.inl (by have := j.isLt; omega))]
    have hj := image_at (selectorPositions u) base m ⟨j.val,by rw [len]; exact j.isLt⟩
      (b := VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
        (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j)
      (by simp [selectorPositions,Position.value])
    exact (congrArg Fin.val hj).trans (bitval _)
  · intro e he j
    rw [← bodyOrder_end (s := s) e j, ← Nat.add_assoc]
    apply body
    simp [ownedPosition,he,hv,Position.value]
  · intro e he j
    let k : Fin (h*s) := ⟨j.val,j.isLt.trans_le (supplyWidth_le u e s)⟩
    rw [show j.val = k.val from rfl,← bodyOrder_supply (b := b) e k,← Nat.add_assoc]
    apply body
    simp only [ownedPosition,show k.val < payload (onEdge s) u.2 e from j.isLt,dite_eq_left]
    by_cases hi : e.2 = i
    · simp [hi,Position.value,k]
    · have localBit : finTwoEquiv (e.1 i) = bit := by
        obtain he | he := he
        · simpa [he] using hv
        · have eq : head e i = e.1 i := by simp [head, step, Pi.single_eq_of_ne (Ne.symm hi)]
          rw [← eq,he,hv]
      simp [hi,localBit,Position.value,k]

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterStreams
section
/-! # The selector and crossing streams consumed by a physical packet

The per-packet crossing stream visits the directed edges in bank order and copies
exactly the selected prefix of every edge in the chosen direction. The length
is the packet's contribution to its broadcast row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

/-- A bit in the routed selector prefix, if this is a selector position. -/
def Position.selectorBit : Position → Option Bool
  | .selector b => some b | _ => none

/-- A bit in the routed crossing suffix, if this position lies on the chosen cut. -/
def Position.crossBit : Position → Option Bool
  | .crossing b => some b | _ => none

/-- Values of the two routed input streams in memory. -/
def BitsAt {w : ℕ} (m : Memory w) (addr : ℕ) (bs : List Bool) : Prop :=
  ∀ j : Fin bs.length, m (addr+j.val) = wordBit w bs[j]

/-- The head of a routed word is the bit at its incoming cursor. -/
theorem BitsAt.head {w : ℕ} {m : Memory w} {addr : ℕ} {b : Bool} {bs : List Bool}
    (h : BitsAt m addr (b::bs)) : m addr = wordBit w b := by simpa using h 0

/-- Reading one routed word exposes the remaining stream at the next address. -/
theorem BitsAt.tail {w : ℕ} {m : Memory w} {addr : ℕ} {b : Bool} {bs : List Bool}
    (h : BitsAt m addr (b::bs)) : BitsAt m (addr+1) bs := by
  intro j
  simpa [Nat.add_assoc,Nat.add_comm 1] using h j.succ

/-- The physical cursor counters after this scatter. -/
theorem advance_counts (ps : List Position) (c : Cursor) :
    advance ps c = ⟨c.selector+(ps.filterMap Position.selectorBit).length,
      c.crossing+(ps.filterMap Position.crossBit).length,c.dest+ps.length⟩ := by
  induction ps generalizing c with
  | nil => simp [advance]
  | cons p ps ih =>
    rw [advance,ih]
    cases p <;> simp [List.filterMap_cons,Cursor.next,Position.selectorBit,Position.crossBit,Nat.add_assoc,Nat.add_comm 1]

/-- The two actual routed lists in their disjoint source region supply the hypotheses of the native image theorem. -/
theorem prepared_of_streams {w : ℕ} (src : Set ℕ) (ps : List Position) (c : Cursor) (m : Memory w)
    (sels : BitsAt m c.selector (ps.filterMap Position.selectorBit))
    (cross : BitsAt m c.crossing (ps.filterMap Position.crossBit))
    (selIn : ∀ j < (ps.filterMap Position.selectorBit).length, c.selector+j ∈ src ∧ c.selector+j < 2^w)
    (crossIn : ∀ j < (ps.filterMap Position.crossBit).length, c.crossing+j ∈ src ∧ c.crossing+j < 2^w)
    (destOut : ∀ j < ps.length, c.dest+j ∉ src ∧ c.dest+j < 2^w) : Prepared src ps c m := by
  induction ps generalizing c with
  | nil => trivial
  | cons p ps ih =>
    have dest := destOut 0 (by simp)
    simp only [Nat.add_zero] at dest
    have dest' (j : ℕ) (hj : j < ps.length) := destOut (j+1) (by simpa using hj)
    cases p with
    | selector b =>
      simp only [List.filterMap_cons,Position.selectorBit,Position.crossBit,List.length_cons] at sels cross selIn crossIn
      have hdr := selIn 0 (by omega)
      refine ⟨⟨dest.1,dest.2,by simpa using hdr.1,by simpa using hdr.2,sels.head⟩,?_⟩
      exact ih (c.next (.selector b)) sels.tail cross
        (fun j hj => by simpa [Cursor.next,Nat.add_assoc,Nat.add_comm 1] using selIn (j+1) (by omega))
        crossIn (fun j hj => by simpa [Cursor.next,Nat.add_assoc,Nat.add_comm 1] using dest' j hj)
    | crossing b =>
      simp only [List.filterMap_cons,Position.selectorBit,Position.crossBit,List.length_cons] at sels cross selIn crossIn
      have hdr := crossIn 0 (by omega)
      refine ⟨⟨dest.1,dest.2,by simpa using hdr.1,by simpa using hdr.2,cross.head⟩,?_⟩
      exact ih (c.next (.crossing b)) sels cross.tail selIn
        (fun j hj => by simpa [Cursor.next,Nat.add_assoc,Nat.add_comm 1] using crossIn (j+1) (by omega))
        (fun j hj => by simpa [Cursor.next,Nat.add_assoc,Nat.add_comm 1] using dest' j hj)
    | localBit b | unused =>
      refine ⟨⟨dest.1,dest.2,trivial⟩,?_⟩
      exact ih _ sels cross selIn crossIn (fun j hj => by simpa [Cursor.next,Nat.add_assoc,Nat.add_comm 1] using dest' j hj)

variable {n b h K s : ℕ}

private theorem filterMap_length {α β : Type*} (xs : List α) (f : α → Option β) :
    (xs.filterMap f).length = (xs.map fun x => (f x).isSome.toNat).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : f x <;> simp [hx,ih, Nat.add_comm]

private theorem prefix_count {m k : ℕ} (hk : k ≤ m) :
    (∑ j : Fin m, (if j.val < k then 1 else 0 : ℕ)) = k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then 1 else 0)]
  have cut : (Finset.range m).filter (· < k) = Finset.range k := by ext j; simp; omega
  rw [← Finset.sum_filter,cut]
  simp

/-- The number of copied crossing bits is independent of which of the two endpoint groups performs the scatter. -/
theorem body_cross_length (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    ((bodyPositions u i bit x z).filterMap Position.crossBit).length =
      ∑ v : Vertex (n+1), payload (onEdge s) u.2 (v,i) := by
  classical
  rw [filterMap_length]
  simp only [bodyPositions,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  rw [← Equiv.sum_comp (bodyOrder n b h s)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have hd (e : Ends n) (j : Fin (h*b)) :
      (Position.crossBit (ownedPosition u i bit x z (.inl (e,j)))).isSome.toNat = 0 := by
    simp only [ownedPosition]
    split_ifs <;> rfl
  have he (e : Edge (n+1)) (j : Fin (h*s)) :
      (Position.crossBit (ownedPosition u i bit x z (.inr (e,j)))).isSome.toNat =
        (if e.2 = i then (if j.val < payload (onEdge s) u.2 e then 1 else 0) else 0) := by
    simp only [ownedPosition]
    split_ifs <;> rfl
  simp only [hd,he,Finset.sum_const_zero,zero_add]
  simp [Finset.sum_ite_irrel,prefix_count (supplyWidth_le u _ s)]

/-- An owned physical packet consumes precisely its contribution to the verified declaration row. -/
theorem body_crossCount {d blocks : ℕ} (select : Packet n d blocks → Selector n K h)
    (p : Packet n d blocks) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool) :
    ((bodyPositions (select p) i bit x z).filterMap Position.crossBit).length =
      Physical.crossCount b s select (.inl p) i := body_cross_length ..

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterSingletonRun
section
/-! # Complete singleton callback and uniqueness of the physical guess trace -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Positions in the actual bank interval, using the current row's group equality. -/
def singlePositions (same : Bool) (bs : List Bool) : List Position :=
  bs.map (if same then Position.localBit else Position.crossing)

/-- A diagonal singleton family consumes no routed crossing bits. An off-diagonal
family consumes its full width, in endpoint-label order. -/
theorem single_advance (same : Bool) (bs : List Bool) (c : Cursor) :
    advance (singlePositions same bs) c =
      ⟨c.selector,c.crossing+(if same then 0 else bs.length),c.dest+bs.length⟩ := by
  rw [advance_counts]
  cases same <;> induction bs with
    | nil => simp [singlePositions]
    | cons x xs ih =>
      simp [singlePositions] at ih
      simp [singlePositions,List.filterMap_cons,Position.selectorBit,Position.crossBit]

/-- Complete singleton execution, including two actual frame reads, destination
arithmetic, the public diagonal test and all guessed or copied bit stores. -/
theorem scatterSingle_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ) (bs : List Bool)
    (bank alphabet u v sel cross : ℕ) (r : Bank w) (m : Memory w)
    (ru : readings r 24 = u) (rv : readings r 25 = v) (rl : readings r 21 = bs.length)
    (rsel : r 36 = word w sel) (rcross : r 37 = word w cross)
    (alphabetAt : readings m ((pub 0).val+56) = alphabet) (bankAt : readings m ((pub 0).val+88) = bank)
    (frameFit : (pub 0).val+88 < 2^w) (keyFit : u*alphabet+v < 2^w)
    (destFit : singleBase bank alphabet bs.length u v+bs.length < 2^w)
    (input : Prepared src (singlePositions (decide (r 14 = r 15)) bs)
      ⟨sel,cross,singleBase bank alphabet bs.length u v⟩ m) :
    let ps := singlePositions (decide (r 14 = r 15)) bs
    let c : Cursor := ⟨sel,cross,singleBase bank alphabet bs.length u v⟩
    ∃ t es, Runs pub mac scatterSingle r m es t (image ps c.dest m) ∧
      TraceOK es ((ps.map Position.digit).flatMap Digit.choices) es.length ∧
      traceCost es ≤ startSingle.slots+5*bs.length+2 ∧ (advance ps c).loaded t ∧
      ∀ j : Reg, j ∉ ([36,37,38,55,56,57,59,60,62,63] : List Reg) → t j = r j := by
  intro ps c
  obtain ⟨pre,t0,run,cost,h38,h57,h59,keep⟩ :=
    startSingle_run pub mac r m bank alphabet bs.length u v ru rv rl alphabetAt bankAt frameFit keyFit destFit
  let ds := ps.map Position.digit
  let final := result ds t0 m
  let path := walkTrace ds t0 m
  have hc : c.loaded t0 := ⟨(keep 36 (by decide)).trans rsel,(keep 37 (by decide)).trans rcross,h38,h59⟩
  have modes : ds.map Digit.mode =
      List.replicate bs.length (if t0 14 = t0 15 then Mode.privateBit else Mode.crossing) := by
    rw [keep 14 (by decide),keep 15 (by decide)]
    by_cases eq : r 14 = r 15 <;> simp [ds,ps,singlePositions,eq,List.map_map,Function.comp_def,Position.digit,Digit.mode]
  obtain ⟨ready,img,regs⟩ := result_image src ps c t0 m hc input
  have body : Runs pub mac singleBody t0 m (tick w::path) final.bank final.mem :=
    (singleBody_iff bs.length c.dest t0 m h59 h38 h57 destFit).mpr ⟨ds,modes,rfl,rfl,rfl⟩
  have headEvents := run.unsigned_events (by decide)
  have head : TraceOK pre [] pre.length := ⟨rfl,by
    apply List.flatMap_eq_nil_iff.mpr
    exact fun e he => (headEvents e he).1, fun e he => (headEvents e he).2⟩
  obtain ⟨trace,bound⟩ := walk_cost ds t0 m
  have len : ds.length = bs.length := by simp [ds,ps,singlePositions]
  refine ⟨final.bank,pre++(tick w::path),img ▸ run.seq body,?_,?_,ready,?_⟩
  · simpa [path] using head.append trace.cons_tick
  · change VPVNP.RAMBuckets.cost _ _ ≤ _
    rw [VPVNP.RAMBuckets.cost_append]
    change traceCost pre + (1+traceCost path) ≤ _
    change traceCost path ≤ 5*ds.length+1 at bound
    rw [len] at bound
    omega
  · intro j hj
    simp at hj
    exact (regs j (by simp [hj])).trans (keep j (by simp [hj]))

/-- Even for arbitrary returning runs, a fixed sequence of private bits fixes the
registers, memory and all probe events of the entire singleton callback. -/
theorem scatterSingle_unique {r : Bank w} {m : Memory w} {bank alphabet u v len : ℕ}
    (ru : readings r 24 = u) (rv : readings r 25 = v) (rl : readings r 21 = len)
    (alphabetAt : readings m ((pub 0).val+56) = alphabet) (bankAt : readings m ((pub 0).val+88) = bank)
    (frameFit : (pub 0).val+88 < 2^w) (keyFit : u*alphabet+v < 2^w)
    (destFit : singleBase bank alphabet len u v+len < 2^w) {es fs t mt t' mt'}
    (he : Runs pub mac scatterSingle r m es t mt) (hf : Runs pub mac scatterSingle r m fs t' mt')
    (choices : es.flatMap TeamRAM.Event.choices = fs.flatMap TeamRAM.Event.choices) :
    es = fs ∧ t = t' ∧ mt = mt' := by
  obtain ⟨pre,t0,run,_,h38,h57,h59,_⟩ :=
    startSingle_run pub mac r m bank alphabet len u v ru rv rl alphabetAt bankAt frameFit keyFit destFit
  obtain ⟨_,_,_,_,rfl,p₁,b₁⟩ := Runs.seq_iff.mp he
  obtain ⟨rfl,rfl,rfl⟩ := run.unique_of_deterministic (by decide) p₁
  obtain ⟨_,_,_,_,rfl,p₂,b₂⟩ := Runs.seq_iff.mp hf
  obtain ⟨rfl,rfl,rfl⟩ := run.unique_of_deterministic (by decide) p₂
  obtain ⟨xs,hxs,rfl,rfl,rfl⟩ := (singleBody_iff len _ _ _ h59 h38 h57 destFit).mp b₁
  obtain ⟨ys,hys,rfl,rfl,rfl⟩ := (singleBody_iff len _ _ _ h59 h38 h57 destFit).mp b₂
  have a := (walk_cost xs t0 m).1.2.1
  have b := (walk_cost ys t0 m).1.2.1
  simp only [List.flatMap_append,List.flatMap_cons,List.append_cancel_left_eq] at choices
  have eq := choices_injective (hxs.trans hys.symm) (a.symm.trans (choices.trans b))
  subst ys
  exact ⟨rfl,rfl,rfl⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end
