-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0250
import OAI.Fused.B0032
import OAI.Fused.B0223
import Mathlib.Data.Finset.Sort
import OAI.Fused.B0240
import OAI.Fused.B0254
import OAI.Fused.B0222
import OAI.Fused.B0221
import OAI.Fused.B0208
import OAI.Fused.B0241

-- SOURCE OAI.Computability.BorderVNP.CubeDirectedInterval
section
/-! # Directed label-pair intervals in the physical cable directory

The three words in each processed cable row are its source cell, destination
cell and width. A live row adds its width to the directed pair of its cell
labels, even when the two labels coincide. A cable internal to one cell has
already been absorbed, and receives a dummy ordinal of zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Addresses of the processed geometry, chosen cell labels and the two public output arrays. -/
structure Layout where
  /-- The address of the shared frame. -/
  frame : ℕ
  /-- Base of the three-word processed cable rows. -/
  cables : ℕ
  /-- Number of processed cable rows. -/
  count : ℕ
  /-- Base of the per-cell label array. -/
  labels : ℕ
  /-- Number of product-alphabet labels. -/
  alphabet : ℕ
  /-- Base of the directed square width table. -/
  widths : ℕ
  /-- Base of the cable-order interval start table. -/
  ordinals : ℕ

/-- The three processed columns and their label codes are read directly from the caller's RAM. -/
def Layout.src (l : Layout) (m : ℕ → ℕ) (i : ℕ) := m (l.cables+3*i)

/-- Destination cell number in the processed cable row. -/
def Layout.dst (l : Layout) (m : ℕ → ℕ) (i : ℕ) := m (l.cables+3*i+1)

/-- Public width of the processed cable. -/
def Layout.width (l : Layout) (m : ℕ → ℕ) (i : ℕ) := m (l.cables+3*i+2)

/-- Row-major directed pair address; the orientation is the cable's public source order. -/
def Layout.key (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  m (l.labels+l.src m i)*l.alphabet + m (l.labels+l.dst m i)

/-- Total width of the live cables in one directed bin up to a given row. -/
def Layout.prefix (l : Layout) (m : ℕ → ℕ) (j k : ℕ) :=
  ∑ i ∈ Finset.range j, if l.src m i ≠ l.dst m i ∧ l.key m i = k then l.width m i else 0

/-- The stored ordinal is the prefix width of the cable's ordered pair, for a live cable. -/
def Layout.ordinal (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  if l.src m i = l.dst m i then 0 else l.prefix m i (l.key m i)

/-- Configuration words read by the native setup. -/
def Layout.Fields (l : Layout) (m : ℕ → ℕ) : Prop :=
  m (l.frame+6) = l.cables ∧ m (l.frame+7) = l.count ∧ m (l.frame+48) = l.labels ∧
    m (l.frame+56) = l.alphabet ∧ m (l.frame+57) = l.widths ∧ m (l.frame+58) = l.ordinals

/-- Register values reserved throughout the native scan. -/
def Layout.regValue (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => l.cables | 4 => l.count
  | 5 => l.labels | 6 => l.alphabet | 7 => l.widths | 8 => l.ordinals | 9 => l.alphabet^2 | _ => 0

/-- Ready configuration with all cable and scratch pointers loaded. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop := ∀ j : Reg, j.val ≤ 9 → z.reg j = l.regValue j.val

/-- A scratch-only instruction block retains the persistent setup registers. -/
theorem Layout.Ready.fixed {l : Layout} {z : NatState} (h : l.Ready z)
    {c : Code} (hc : c.protects 10 = true) (pub : Arg → ℕ) : l.Ready (c.fixedEval pub z) :=
  fun j hj => (c.fixedEval_protected pub z hc j (by omega)).trans (h j hj)

/-- Input addresses, scratch allocations, and total directed widths fit the native word. -/
structure Layout.Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Frame pointer addition and its largest field offset fit. -/
  frameFit : l.frame+58 < 2^w
  /-- Cable scanning counter fits. -/
  countFit : l.count < 2^w
  /-- Clearing the square table uses a word-sized limit. -/
  squareFit : l.alphabet^2 < 2^w
  /-- Each three-word cable interval is addressable. -/
  cableFit : l.cables + 3*l.count ≤ 2^w
  /-- Every label read is addressable and contains an in-range product-alphabet code. -/
  labelsFit : ∀ i < l.count, ∀ c ∈ [l.src m i, l.dst m i], l.labels+c < 2^w ∧ m (l.labels+c) < l.alphabet
  /-- Width output interval fits. -/
  widthsFit : l.widths + l.alphabet^2 ≤ 2^w
  /-- Ordinal output interval fits. -/
  ordinalsFit : l.ordinals+l.count ≤ 2^w
  /-- The two output intervals are disjoint. -/
  disjoint : ∀ k < l.alphabet^2, ∀ i < l.count, l.widths+k ≠ l.ordinals+i
  /-- Every processed row and label lookup avoids both output intervals. -/
  input : ∀ i < l.count, ∀ a ∈ [l.cables+3*i,l.cables+3*i+1,l.cables+3*i+2,
    l.labels+l.src m i,l.labels+l.dst m i],
    (¬(l.widths ≤ a ∧ a < l.widths+l.alphabet^2)) ∧ (¬(l.ordinals ≤ a ∧ a < l.ordinals+l.count))
  /-- Cumulative bin widths do not overflow in the selected word size. -/
  volume : ∀ i ≤ l.count, ∀ k, l.prefix m i k < 2^w

/-- An exact prefix image of both output arrays, retaining all other memory. -/
structure Layout.Image (l : Layout) (before : ℕ → ℕ) (j : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Width after the first `j` descriptors. -/
  widths : ∀ k < l.alphabet^2, mem (l.widths+k) = l.prefix before j k
  /-- Ordinal of each completed descriptor. -/
  ordinals : ∀ i < j, mem (l.ordinals+i) = l.ordinal before i
  /-- Contents away from both output arrays. -/
  outside : ∀ x, ¬(l.widths ≤ x ∧ x < l.widths+l.alphabet^2) →
    ¬(l.ordinals ≤ x ∧ x < l.ordinals+l.count) → mem x = before x

/-- The directed ordered-pair index lies inside its square, even for matching labels. -/
theorem Layout.key_lt {l : Layout} {w : ℕ} {m : ℕ → ℕ} (h : l.Fits w m) {i : ℕ} (hi : i < l.count) :
    l.key m i < l.alphabet^2 := by
  have hs := (h.labelsFit i hi (l.src m i) (by simp)).2
  have hd := (h.labelsFit i hi (l.dst m i) (by simp)).2
  calc
    _ < (m (l.labels+l.src m i)+1)*l.alphabet := by dsimp [Layout.key]; rw [Nat.add_mul,one_mul]; omega
    _ ≤ _ := (Nat.mul_le_mul_right _ hs).trans_eq (pow_two l.alphabet).symm

/-- Saving the start and advancing a bin count only for a live crossing. -/
def Layout.store (l : Layout) (before mem : ℕ → ℕ) (i : ℕ) : ℕ → ℕ :=
  if l.src before i = l.dst before i then Function.update mem (l.ordinals+i) 0 else
    let a := l.widths+l.key before i
    Function.update (Function.update mem (l.ordinals+i) (mem a)) a (mem a+l.width before i)

/-- Prefix and ordinal identities are preserved by both genuine native stores. -/
theorem Layout.Image.store {l : Layout} {w j : ℕ} {before mem : ℕ → ℕ} (h : l.Image before j mem)
    (fit : l.Fits w before) (hj : j < l.count) : l.Image before (j+1) (l.store before mem j) := by
  have hkey := l.key_lt fit hj
  constructor
  · intro k hk
    have sep := fit.disjoint k hk j hj
    by_cases hc : l.src before j = l.dst before j
    · simp [Layout.store,hc, Function.update_of_ne sep, h.widths k hk, Layout.prefix, Finset.sum_range_succ]
    · by_cases he : k = l.key before j
      · subst k
        simp [Layout.store,hc,h.widths _ hkey,Layout.prefix,Finset.sum_range_succ]
      · have ha : l.widths+k ≠ l.widths+l.key before j := by omega
        simp [Layout.store,hc,Function.update_of_ne ha,Function.update_of_ne sep,
          h.widths k hk,Layout.prefix,Finset.sum_range_succ,Ne.symm he]
  · intro i hi
    have sep := (fit.disjoint _ hkey i (by omega)).symm
    by_cases eq : i = j
    · subst i
      by_cases hc : l.src before j = l.dst before j <;> simp [Layout.store,Layout.ordinal,hc,Function.update_of_ne sep,h.widths _ hkey]
    · have ha : l.ordinals+i ≠ l.ordinals+j := by omega
      have hv := h.ordinals i (by omega)
      by_cases hc : l.src before j = l.dst before j <;> simp [Layout.store,hc,Function.update_of_ne sep,Function.update_of_ne ha,hv]
  · intro x hx hy
    have hxo : x ≠ l.ordinals+j := by intro he; apply hy; omega
    have hxw : x ≠ l.widths+l.key before j := by intro he; apply hx; omega
    by_cases hc : l.src before j = l.dst before j <;> simp [Layout.store,hc,Function.update_of_ne hxo,
      Function.update_of_ne hxw,h.outside x hx hy]

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeDirectedIntervalInit
section
/-! # Native initialization of the directed cable interval scan

The public setup loads the six pointers and sizes from the frame. A counted loop
clears the entire square table, including equal-label pairs. It makes no writes
to cable ordinals. Their entries are assigned when the scan reaches the cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Load the geometry and scratch configuration, then compute the square table length. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 3,
  readFrame 3 62 63 6, readFrame 4 62 63 7, readFrame 5 62 63 48,
  readFrame 6 62 63 56, readFrame 7 62 63 57, readFrame 8 62 63 58,
  .binary .mul 9 6 6]

private theorem read_eval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (s : NatState) :
    (readFrame d 62 63 f).fixedEval pub s = ⟨Function.update
      (Function.update (Function.update s.reg 63 f.val) 62 (pub 0+f.val)) d
        (s.mem (pub 0+f.val)), s.mem⟩ := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.fixedEval, Code.evalNat, addressOp,
    Function.update_comm (show (62 : Reg) ≠ 63 by decide)]

private theorem read_safe (d : Reg) (f : Word 8) (pub : Arg → ℕ) (s : NatState)
    (w : ℕ) (hf : pub 0+f.val < 2^w) :
    (readFrame d 62 63 f).fixedSafe w pub s := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.fixedSafe, Code.fixedEval,
    Code.safeReadOnly, Code.evalNat, addressOpFits, hf]
  omega

/-- Execute the fixed configuration code from any incoming register bank. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub macros setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  obtain ⟨h3,h4,h5,h6,h7,h8⟩ := fields
  have hs : l.alphabet*l.alphabet < 2^w := by simpa only [pow_two] using fit.squareFit
  have ha := fit.frameFit
  have hf' : readings pub 0 = l.frame := hf
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 58) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    read_safe d f _ _ _ (by rw [hf']; omega)
  apply (Code.runFixed setup pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    constructor
    · intro j hj
      rcases j with ⟨j,hj'⟩
      change j ≤ 9 at hj
      interval_cases j <;>
        simp (config := { decide := true }) [setup, Code.block, read_eval, Code.fixedEval, Code.evalNat,
          addressOp, NatState.ofWords, hf', h3,h4,h5,h6,h7,h8, Layout.regValue, pow_two]
    · simp (config := { decide := true }) [setup, Code.block, read_eval, Code.fixedEval, Code.evalNat,
        NatState.ofWords]
  · simp (config := { decide := true }) [setup, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, read_eval, NatState.ofWords, hf', h6, hs,
      fs _ _ _ (by decide : (6 : Word 8).val ≤ 58), fs _ _ _ (by decide : (7 : Word 8).val ≤ 58),
      fs _ _ _ (by decide : (48 : Word 8).val ≤ 58), fs _ _ _ (by decide : (56 : Word 8).val ≤ 58),
      fs _ _ _ (by decide : (57 : Word 8).val ≤ 58), fs _ _ _ (by decide : (58 : Word 8).val ≤ 58)]
    constructor
    · rintro rfl
      simp at ha
    · omega

/-- Clear one directed label-pair entry on each loop iteration. -/
def clear : Code := .block [
  .copy 13 0, .whileLt 13 9 (.block [.binary .add 14 7 13, .store 14 0, .binary .add 13 13 1])]

private theorem zero_succ (base n : ℕ) (mem : ℕ → ℕ) :
    Function.update (zeroPrefix base n mem) (base+n) 0 = zeroPrefix base (n+1) mem := by
  funext a
  by_cases h : a = base+n
  · simp [h,zeroPrefix]
  · rw [Function.update_of_ne h]
    have he : (base ≤ a ∧ a < base+n) ↔ (base ≤ a ∧ a < base+(n+1)) := by omega
    simp only [zeroPrefix, he]

/-- After clearing, all directed widths are zero and the other addresses have their incoming words. -/
theorem run_clear {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m))
    (widthsFit : l.widths+l.alphabet^2 ≤ 2^w) (squareFit : l.alphabet^2 < 2^w) :
    BoundedRun pub macros clear s m (4*l.alphabet^2+2)
      (fun z => l.Ready z ∧ z.mem = zeroPrefix l.widths (l.alphabet^2) (readings m)) := by
  let b := Code.block [.binary .add 14 7 13, .store 14 0, .binary .add 13 13 1]
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 13 = i ∧ z.mem = zeroPrefix l.widths i (readings m)
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 13 = i ∧ z.reg 9 = l.alphabet^2 :=
    ⟨h.2.1, h.1 9 (by decide)⟩
  have step (i : ℕ) (hi : i < l.alphabet^2) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros b u mu 3 (P (i+1)) := by
    let z := NatState.ofWords u mu
    have h0 : z.reg 0 = 0 := h.1 0 (by decide)
    have h1 : z.reg 1 = 1 := h.1 1 (by decide)
    have h7 : z.reg 7 = l.widths := h.1 7 (by decide)
    have h13 : z.reg 13 = i := h.2.1
    have fit : l.widths+i < 2^w := by omega
    have inc : i+1 < 2^w := by omega
    have hs : b.fixedSafe w (readings pub) z := by
      simp (config := { decide := true }) [b, Code.block, Code.fixedSafe, Code.fixedEval,
        Code.safeReadOnly, Code.evalNat, addressOpFits, h1,h7,h13,fit,inc]
    apply (b.runFixed pub macros u mu hs).mono (by decide)
    rintro y rfl
    refine ⟨Layout.Ready.fixed h.1 (c := b) (by decide) _, ?_, ?_⟩
    · change (b.fixedEval (readings pub) z).reg 13 = i+1
      simp (config := { decide := true }) [b, Code.block, Code.fixedEval, Code.evalNat, addressOp,h13,h1]
    · change (b.fixedEval (readings pub) z).mem = _
      simp (config := { decide := true }) [b, Code.block, Code.fixedEval, Code.evalNat, addressOp,h7,h13,h0]
      rw [show z.mem = _ from h.2.2, zero_succ]
  have start := (Code.copy 13 0).runFixed pub macros s m trivial
  have run := start.seq (b := .whileLt 13 9 b) (t := (l.alphabet^2-0)*(3+1)+1) (Q := P (l.alphabet^2))
    (fun u mu hu => run_counted_loop pub macros 13 9 b (l.alphabet^2) 3 P regs step 0 (Nat.zero_le _) u mu (by
      rw [hu]
      refine ⟨Layout.Ready.fixed ready (c := .copy 13 0) (by decide) _, ?_, ?_⟩
      · simp [Code.fixedEval,Code.evalNat, show (NatState.ofWords s m).reg 0 = 0 from ready 0 (by decide)]
      · funext a
        simp [zeroPrefix, Code.fixedEval, NatState.ofWords]))
  exact run.mono (by change 1+(l.alphabet^2-0)*(3+1)+1 ≤ _; omega) fun _ h => ⟨h.1,h.2.2⟩

/-- Load the geometry configuration and initialize its pair-width scratch array. -/
def init : Code := .seq setup clear

/-- Full native initialization, with the instruction budget uniform in the incoming bank and memory. -/
theorem run_init {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub macros init s m (setup.slots+(4*l.alphabet^2+2))
      (fun z => l.Ready z ∧ z.mem = zeroPrefix l.widths (l.alphabet^2) (readings m)) := by
  apply (run_setup pub macros s m l fit hf fields).seq
  intro u mu hu
  exact (run_clear pub macros l u mu hu.1 fit.widthsFit fit.squareFit).mono le_rfl
    fun z hz => ⟨hz.1, by rw [hz.2, show readings mu = readings m from hu.2]⟩

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeDirectedIntervalPhysical
section
/-! # Physical addresses recovered by the directed interval pass

The physical enumeration skips the internal cables and padding of the processed
directory. Their contribution to every prefix is zero. The native ordinal of
each crossing is therefore its start in the physical slot embedding, even when
distinct endpoint cells have the same product label.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open Physical Crossing

/-- Enumerate the occupied rows of a padded directory in increasing address order. -/
theorem exists_ordered_rows {E : Type*} [Fintype E] {c : ℕ} (addr : E ↪ Fin c) :
    ∃ (ord : E ≃ Fin (Fintype.card E)) (row : Fin (Fintype.card E) ↪o Fin c),
      ∀ e, row (ord e) = addr e := by
  classical
  let s := Finset.univ.map addr
  have hcard : s.card = Fintype.card E := by simp [s]
  let loc (e : E) : s := ⟨addr e, Finset.mem_map.mpr ⟨e, Finset.mem_univ e, rfl⟩⟩
  have hloc : Function.Bijective loc := by
    constructor
    · intro e f h
      exact addr.injective (congrArg Subtype.val h)
    · rintro ⟨r, hr⟩
      obtain ⟨e, _, he⟩ := Finset.mem_map.mp hr
      exact ⟨e, Subtype.ext he⟩
  refine ⟨(Equiv.ofBijective loc hloc).trans (s.orderIsoOfFin hcard).symm.toEquiv,
    s.orderEmbOfFin hcard, fun e => ?_⟩
  change ((s.orderIsoOfFin hcard) ((s.orderIsoOfFin hcard).symm (loc e))).val = addr e
  rw [OrderIso.apply_symm_apply]

/-- Row-major address of a pair in the RAM square. -/
def pairCode {L : Type*} {z : ℕ} (enc : L ↪ Fin z) (u : L × L) : ℕ :=
  (enc u.1).val*z + (enc u.2).val

private theorem pairCode_eq {L : Type*} {z : ℕ} (enc : L ↪ Fin z) (u : L × L) :
    pairCode enc u = (finProdFinEquiv (enc u.1,enc u.2)).val := by
  dsimp [pairCode,finProdFinEquiv]
  ac_rfl

/-- Different ordered label pairs have different addresses. -/
theorem pairCode_injective {L : Type*} {z : ℕ} (enc : L ↪ Fin z) :
    Function.Injective (pairCode enc) := by
  intro u v h
  simp only [pairCode_eq] at h
  have hv := finProdFinEquiv.injective (Fin.ext h)
  exact Prod.ext (enc.injective (congrArg Prod.fst hv)) (enc.injective (congrArg Prod.snd hv))

/-- A pair address lies within the native square width table. -/
theorem pairCode_lt {L : Type*} {z : ℕ} (enc : L ↪ Fin z) (u : L × L) :
    pairCode enc u < z^2 := by
  rw [pairCode_eq, pow_two]
  exact (finProdFinEquiv (enc u.1,enc u.2)).isLt

variable {D m n d : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable {N : Network D P bits} {cell : N.Site → Cell}
variable {l : Layout} {before mem : ℕ → ℕ}
variable {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin l.count}
variable {code : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {enc : Label (n+1) d ↪ Fin l.alphabet}

/-- Physical interpretation of the input columns. Rows outside the crossings may
be internal to a cell or zero-width padding. -/
structure PhysicalRows (N : Network D P bits) (cell : N.Site → Cell) (l : Layout)
    (before : ℕ → ℕ) (ord : N.CrossingEdge cell ≃ Fin m) (row : Fin m ↪o Fin l.count)
    (code : Cell ↪ ℕ) (label : Cell → Label (n+1) d) (enc : Label (n+1) d ↪ Fin l.alphabet) : Prop where
  /-- The live row retains both cell names and its width. A zero-width cable
  may instead occupy an internal or empty dummy row. -/
  cable : ∀ i,
    (l.src before (row i) = code (crossSrc N cell (ord.symm i)) ∧
      l.dst before (row i) = code (crossDst N cell (ord.symm i)) ∧
      l.width before (row i) = crossWidth N cell (ord.symm i)) ∨
    ((l.src before (row i) = l.dst before (row i) ∨ l.width before (row i) = 0) ∧
      crossWidth N cell (ord.symm i) = 0)
  /-- The cell table contains the chosen product-label code. -/
  labels : ∀ c, before (l.labels + code c) = (enc (label c)).val
  /-- All positive-width cables between distinct cells occur in the enumeration. -/
  holes : ∀ r : Fin l.count, r ∉ Set.range row →
    l.src before r = l.dst before r ∨ l.width before r = 0

private abbrev pairs (N : Network D P bits) (cell : N.Site → Cell) (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) := cablePair ord (crossSrc N cell) (crossDst N cell) label

private abbrev widths (N : Network D P bits) (cell : N.Site → Cell) (ord : N.CrossingEdge cell ≃ Fin m) :=
  crossWidth N cell ∘ ord.symm

private def weight (l : Layout) (before : ℕ → ℕ) (key i : ℕ) :=
  if l.src before i ≠ l.dst before i ∧ l.key before i = key then l.width before i else 0

variable (h : PhysicalRows N cell l before ord row code label enc)

include h in
private theorem PhysicalRows.columns (i : Fin m) (hw : 0 < crossWidth N cell (ord.symm i)) :
    l.src before (row i) = code (crossSrc N cell (ord.symm i)) ∧
    l.dst before (row i) = code (crossDst N cell (ord.symm i)) ∧
    l.width before (row i) = crossWidth N cell (ord.symm i) :=
  (h.cable i).resolve_right fun z => hw.ne' z.2

include h in
private theorem PhysicalRows.live (i : Fin m) (hw : 0 < crossWidth N cell (ord.symm i)) :
    l.src before (row i) ≠ l.dst before (row i) := by
  rw [(h.columns i hw).1, (h.columns i hw).2.1]
  exact fun e => (ord.symm i).property (code.injective e)

include h in
/-- A live row uses the physical endpoint labels in their original order. -/
theorem PhysicalRows.key (i : Fin m) (hw : 0 < crossWidth N cell (ord.symm i)) :
    l.key before (row i) = pairCode enc (cablePair ord (crossSrc N cell) (crossDst N cell) label i) := by
  simp only [Layout.key, (h.columns i hw).1, (h.columns i hw).2.1, h.labels, pairCode, cablePair]

include h in
private theorem PhysicalRows.weight_eq (u : Label (n+1) d × Label (n+1) d) (i : Fin m) :
    weight l before (pairCode enc u) (row i) = binWidth (pairs N cell ord label) (widths N cell ord) u i := by
  by_cases hw : 0 < crossWidth N cell (ord.symm i)
  · simp [weight, h.live i hw, h.key i hw, (pairCode_injective enc).eq_iff, binWidth, (h.columns i hw).2.2]
  · have hz := Nat.eq_zero_of_not_pos hw
    have empty : l.src before (row i) = l.dst before (row i) ∨ l.width before (row i) = 0 :=
      (h.cable i).elim (fun col => Or.inr (col.2.2.trans hz)) And.left
    rcases empty with hs | hs <;> simp [weight,binWidth,widths,hs,hz]

include h in
private theorem PhysicalRows.emptyWeight (k : ℕ) (r : Fin l.count) (hr : r ∉ Set.range row) :
    weight l before k r = 0 := by
  rcases h.holes r hr with eq | zero <;> simp [weight, *]

include h in
/-- The final square table stores the exact physical bit count in each directed label bin. -/
theorem PhysicalRows.image_load (image : l.Image before l.count mem) (u : Label (n+1) d × Label (n+1) d) :
    mem (l.widths + pairCode enc u) =
      load (cablePair ord (crossSrc N cell) (crossDst N cell) label) (crossWidth N cell ∘ ord.symm) u := by
  rw [image.widths _ (pairCode_lt enc u)]
  change (∑ r ∈ Finset.range l.count, weight l before (pairCode enc u) r) = _
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_of_injective row row.injective _ _
    (h.emptyWeight (pairCode enc u)) (fun i => (h.weight_eq u i).symm)).symm

include h in
/-- The start stored at a crossing row equals the physical prefix in the compact cable order. -/
theorem PhysicalRows.image_intervalStart (image : l.Image before l.count mem) (e : Fin m)
    (hw : 0 < crossWidth N cell (ord.symm e)) :
    mem (l.ordinals + (row e).val) =
      intervalStart (cablePair ord (crossSrc N cell) (crossDst N cell) label) (crossWidth N cell ∘ ord.symm) e := by
  let u := pairs N cell ord label e
  rw [image.ordinals _ (row e).isLt, Layout.ordinal, ite_eq_right (h.live e hw), h.key e hw]
  change (∑ r ∈ Finset.range (row e).val, weight l before (pairCode enc u) r) = _
  rw [← Fin.sum_univ_eq_sum_range]
  let earlier (i : Fin e.val) : Fin (row e).val :=
    ⟨(row (Fin.castLE e.isLt.le i)).val, row.strictMono (show Fin.castLE e.isLt.le i < e from i.isLt)⟩
  have inj : Function.Injective earlier := by
    intro i j he
    have hv := congrArg (fun k : Fin (row e).val => k.val) he
    have hr := row.injective (Fin.ext hv : row (Fin.castLE e.isLt.le i) = row (Fin.castLE e.isLt.le j))
    exact Fin.ext (congrArg (fun k : Fin m => k.val) hr)
  apply (Fintype.sum_of_injective earlier inj _ _ ?_ ?_).symm
  · intro r hr
    let x : Fin l.count := ⟨r.val,r.isLt.trans (row e).isLt⟩
    apply h.emptyWeight (pairCode enc u) x
    rintro ⟨j, hj⟩
    have he : row j < row e := hj ▸ r.isLt
    have lt : j < e := row.lt_iff_lt.mp he
    apply hr
    exact ⟨⟨j.val,lt⟩, Fin.ext (congrArg (fun k : Fin l.count => k.val) hj)⟩
  · intro i
    exact (h.weight_eq u (Fin.castLE e.isLt.le i)).symm

include h in
/-- The native RAM values determine the full bin and offset of every real crossing bit. -/
theorem PhysicalRows.packedSlot (image : l.Image before l.count mem) (blocks bc : ℕ) (cap)
    (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let s := packedSlotEmbedding N cell ord label blocks bc cap ⟨e,j⟩
    l.key before (row (ord e)) = pairCode enc s.1 ∧
      s.2.val = mem (l.ordinals + (row (ord e)).val) + j.val := by
  obtain ⟨hp, hs⟩ := packedSlot_address N cell ord label blocks bc cap e j
  have hw : 0 < crossWidth N cell (ord.symm (ord e)) := by
    rw [ord.symm_apply_apply]; exact Nat.zero_lt_of_lt j.isLt
  constructor
  · rw [hp, h.key _ hw, cablePair, ord.symm_apply_apply]
  · exact (h.image_intervalStart image (ord e) hw) ▸ hs

/-- The native directory recovers the incident-row chooser's actual balanced embedding. -/
theorem PhysicalRows.meanPackedSlot [Fintype Cell] [DecidableEq Cell] {A : Type*} [Fintype A]
    (recv : A → Cell) (dataWidth : A → ℕ) (cs : List Cell) (nodup : cs.Nodup)
    (cover : cs.toFinset = Finset.univ) (hd : 0 < d) {bc : ℕ} (hb : 0 < bc) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (rows : PhysicalRows N cell l before ord row code (meanPackedLabel N cell recv dataWidth cs n d hd) enc)
    (image : l.Image before l.count mem) (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let s := meanPackedEmbedding N cell recv dataWidth ord cs nodup cover n d hd hb budget ⟨e,j⟩
    l.key before (row (ord e)) = pairCode enc s.1 ∧
      s.2.val = mem (l.ordinals + (row (ord e)).val) + j.val :=
  rows.packedSlot image _ _ _ e j

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeDirectedIntervalKernel
section
/-! # Native per-cable instruction block for the public cube-packet interval pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Read the two processed cells and their width. Preserve direction, and add the
whole live cable to its ordered-label counter with one native store per result. -/
def cableStep : Code := .block [
  .binary .mul 14 2 13, .binary .add 14 3 14, .load 15 14,
  .binary .add 14 14 1, .load 16 14, .binary .add 14 14 1, .load 17 14,
  .binary .add 18 8 13,
  .ifEq 15 16 (.store 18 0) (.block [
    .binary .add 19 5 15, .load 19 19, .binary .add 20 5 16, .load 20 20,
    .binary .mul 19 19 6, .binary .add 19 19 20, .binary .add 19 7 19,
    .load 20 19, .store 18 20, .binary .add 20 20 17, .store 19 20]),
  .binary .add 13 13 1]

set_option maxHeartbeats 2000000 in
/-- The fixed native instruction block reads this cable's real row and label words,
stores its correct ordered-bin ordinal, and retains every other completed interval. -/
theorem run_cableStep {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count)
    (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i)
    (image : l.Image before i (readings m)) :
    BoundedRun pub macros cableStep s m cableStep.slots (fun z =>
      l.Ready z ∧ z.reg 13 = i+1 ∧ l.Image before (i+1) z.mem) := by
  let z := NatState.ofWords s m
  have r0 : z.reg 0 = 0 := ready 0 (by decide)
  have r1 : z.reg 1 = 1 := ready 1 (by decide)
  have r2 : z.reg 2 = 3 := ready 2 (by decide)
  have r3 : z.reg 3 = l.cables := ready 3 (by decide)
  have r5 : z.reg 5 = l.labels := ready 5 (by decide)
  have r6 : z.reg 6 = l.alphabet := ready 6 (by decide)
  have r7 : z.reg 7 = l.widths := ready 7 (by decide)
  have r8 : z.reg 8 = l.ordinals := ready 8 (by decide)
  have r13 : z.reg 13 = i := idx
  have same (a : ℕ) (ha : a ∈ [l.cables+3*i,l.cables+3*i+1,l.cables+3*i+2,
      l.labels+l.src before i,l.labels+l.dst before i]) : z.mem a = before a :=
    image.outside _ (fit.input i hi a ha).1 (fit.input i hi a ha).2
  have e0 : z.mem (l.cables+3*i) = l.src before i := same _ (by simp)
  have e1 : z.mem (l.cables+3*i+1) = l.dst before i := same _ (by simp)
  have e2 : z.mem (l.cables+3*i+1+1) = l.width before i := same (l.cables+3*i+2) (by simp)
  have ls : z.mem (l.labels+l.src before i) = before (l.labels+l.src before i) := same _ (by simp)
  have ld : z.mem (l.labels+l.dst before i) = before (l.labels+l.dst before i) := same _ (by simp)
  have key := l.key_lt fit hi
  have width := image.widths _ key
  change z.mem (l.widths+l.key before i) = l.prefix before i (l.key before i) at width
  have keyEq : before (l.labels+l.src before i)*l.alphabet+before (l.labels+l.dst before i) = l.key before i := rfl
  have a0 : 3*i < 2^w := by have := fit.cableFit; omega
  have a1 : l.cables+3*i < 2^w := by have := fit.cableFit; omega
  have a2 : l.cables+3*i+1 < 2^w := by have := fit.cableFit; omega
  have a3 : l.cables+3*i+1+1 < 2^w := by have := fit.cableFit; omega
  have ao : l.ordinals+i < 2^w := by have := fit.ordinalsFit; omega
  have ai : i+1 < 2^w := by have := fit.countFit; omega
  have asrc := (fit.labelsFit i hi (l.src before i) (by simp)).1
  have adst := (fit.labelsFit i hi (l.dst before i) (by simp)).1
  have ak : l.key before i < 2^w := key.trans fit.squareFit
  have am : before (l.labels+l.src before i)*l.alphabet < 2^w := by omega
  have aw : l.widths+l.key before i < 2^w := by have := fit.widthsFit; omega
  have updateFits (hc : l.src before i ≠ l.dst before i) :
      z.mem (l.widths+l.key before i)+l.width before i < 2^w := by
    rw [width]
    simpa [Layout.prefix,Finset.sum_range_succ,hc] using fit.volume (i+1) hi (l.key before i)
  have safe : cableStep.fixedSafe w (readings pub) z := by
    by_cases eq : l.src before i = l.dst before i
    · simp (config := {decide := true}) [cableStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r0,r1,r2,r3,r8,r13,e0,e1,e2,
        eq,a0,a1,a2,a3,ai,ao]
    · simp (config := {decide := true}) [cableStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r1,r2,r3,r5,r6,r7,r8,r13,e0,e1,e2,ls,ld,
        keyEq,eq,a0,a1,a2,a3,ai,ao,asrc,adst,ak,am,aw,updateFits eq]
  apply (cableStep.runFixed pub macros s m safe).mono le_rfl
  rintro t rfl
  refine ⟨ready.fixed (c := cableStep) (by decide) _,?_,?_⟩
  · change (cableStep.fixedEval (readings pub) z).reg 13 = i+1
    by_cases eq : l.src before i = l.dst before i <;>
      simp (config := {decide := true}) [cableStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,
        r0,r1,r2,r3,r5,r6,r7,r8,r13,e0,e1,eq]
  have wrote : (cableStep.fixedEval (readings pub) z).mem = l.store before z.mem i := by
    by_cases eq : l.src before i = l.dst before i <;>
      simp (config := {decide := true}) [cableStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,
        r0,r1,r2,r3,r5,r6,r7,r8,r13,e0,e1,e2,ls,ld,keyEq,eq,Layout.store]
  rw [wrote]
  exact image.store fit hi

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeDirectedIntervalTables
section
/-! # Constructing the ordered physical intervals from the chooser's real cable table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open Physical Crossing MeanChoice

/-- Interval layout sharing the chooser's processed three-word table and alphabet. -/
def chooserLayout (t : LabelIndex.Layout) (frame labels widths ordinals : ℕ) : Layout :=
  ⟨frame,t.cables,t.cableCount,labels,t.labels,widths,ordinals⟩

/-- The product label's actual radix code in the public alphabet. -/
def productCode (n d z : ℕ) (h : d^(n+1) = z) : Label (n+1) d ↪ Fin z :=
  (finFunctionFinEquiv.trans (finCongr h)).toEmbedding

private theorem empty_iff (t : LabelIndex.Cable) : LabelIndex.liveWidth t = 0 ↔ t.src = t.dst ∨ t.width = 0 := by
  by_cases h : t.src = t.dst <;> simp [LabelIndex.liveWidth,h]

/-- Numbering the chooser's occupied cable rows in increasing address order
gives a physical interval directory for the actual mean-chosen labels. The
hypotheses describe the sparse traffic table and the resident chooser output. -/
theorem physicalRows_of_chooser {D n d : ℕ} {P : Type*} {bits : P → ℕ} {C : Type}
    [Fintype C] [DecidableEq C] {A : Type*} [Fintype A]
    (N : Network D P bits) (cell : N.Site → C) (recv : A → C) (dataWidth : A → ℕ)
    (t : LabelIndex.Layout) (before : ℕ → ℕ) (ep : LabelIndex.Endpoints t before)
    (cells : C ≃ Fin t.cells) (edges : N.CrossingEdge cell ↪ Fin t.cableCount)
    (data : A ↪ Fin t.deliveryCount) (hd : 0 < d) (hz : d^(n+1) = t.labels)
    (placement : RowPlacement (networkRows N cell recv dataWidth) (LabelIndex.fromTables t before ep)
      cells (edges.sumMap data)) (frame labels widths ordinals : ℕ)
    (assigned : ∀ c, before (labels+(cells c).val) = (tableCodes t before ep (d^(n+1)-1) (cells c)).val) :
    let l := chooserLayout t frame labels widths ordinals
    let cs := (List.finRange t.cells).map cells.symm
    ∃ (ord : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
      (row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin l.count),
      (∀ e, row (ord e) = edges e) ∧ PhysicalRows N cell l before ord row
        (cells.toEmbedding.trans Fin.valEmbedding) (meanPackedLabel N cell recv dataWidth cs n d hd)
        (productCode n d t.labels hz) := by
  classical
  obtain ⟨ord,row,loc⟩ := exists_ordered_rows edges
  refine ⟨ord,row,loc,?_,?_,?_⟩
  · intro i
    let e := ord.symm i
    have hi : row i = edges e := by simpa only [e,Equiv.apply_symm_apply] using loc e
    have hval : (row i).val = (edges e).val := congrArg Fin.val hi
    let r := LabelIndex.cableAt t before (edges e)
    have equiv := placement.live (.inl e)
    change rowEquivalent (.cable ⟨r.src,_⟩ ⟨r.dst,_⟩ (LabelIndex.liveWidth r))
      (.cable (cells (crossSrc N cell e)) (cells (crossDst N cell e)) (crossWidth N cell e)) at equiv
    change (before (t.cables+3*(row i).val) = _ ∧ before (t.cables+3*(row i).val+1) = _ ∧
      before (t.cables+3*(row i).val+2) = _) ∨
      ((before (t.cables+3*(row i).val) = before (t.cables+3*(row i).val+1) ∨
        before (t.cables+3*(row i).val+2) = 0) ∧ _)
    rw [hval,Nat.mul_comm 3]
    change (r.src = (cells (crossSrc N cell e)).val ∧ r.dst = (cells (crossDst N cell e)).val ∧
      r.width = crossWidth N cell e) ∨ ((r.src = r.dst ∨ r.width = 0) ∧ crossWidth N cell e = 0)
    rcases equiv with he | ⟨hr,hw⟩
    · obtain ⟨hs,ht,hw⟩ := Traffic.cable.inj he
      have a := congrArg (fun j : Fin t.cells => j.val) hs
      have b := congrArg (fun j : Fin t.cells => j.val) ht
      have distinct : r.src ≠ r.dst := by
        intro eq
        exact e.property (cells.injective (Fin.ext (a.symm.trans (eq.trans b))))
      exact Or.inl ⟨a,b,by simpa only [LabelIndex.liveWidth,ite_eq_right distinct] using hw⟩
    · exact Or.inr ⟨(empty_iff r).mp hr,hw⟩
  · intro c
    rw [← decoded_tableCodes N cell recv dataWidth t before ep cells placement n d hd c]
    change before (labels+(cells c).val) = (finFunctionFinEquiv (finFunctionFinEquiv.symm _)).val
    rw [Equiv.apply_symm_apply]
    exact assigned c
  · intro r hr
    have hx : Sum.inl r ∉ Set.range (edges.sumMap data) := by
      rintro ⟨e|a,he⟩
      · exact hr ⟨ord e,(loc e).trans (Sum.inl.inj he)⟩
      · cases he
    have hz := placement.unused (.inl r) hx
    change LabelIndex.liveWidth (LabelIndex.cableAt t before r) = 0 at hz
    simpa only [Layout.src,Layout.dst,Layout.width,chooserLayout,LabelIndex.cableAt,Nat.mul_comm 3]
      using (empty_iff _).mp hz

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeDirectedIntervalPass
section
/-! # Native scan of all processed cable descriptors in their public row order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Scan only cable rows, independently of their widths. -/
def cablePass : Code := .block [.copy 13 0,.whileLt 13 4 cableStep]

/-- The native pass consumes one fixed block per input descriptor and leaves the
entire directed width and ordinal image in RAM. It accepts empty directories. -/
theorem run_cablePass {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) (s : Bank w) (m : Memory w)
    (ready : l.Ready (.ofWords s m)) (image : l.Image before 0 (readings m)) :
    BoundedRun pub macros cablePass s m (2+l.count*(cableStep.slots+1))
      (fun z => l.Ready z ∧ l.Image before l.count z.mem) := by
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 13 = i ∧ l.Image before i z.mem
  have regs (i : ℕ) (z : NatState) (hz : P i z) : z.reg 13 = i ∧ z.reg 4 = l.count :=
    ⟨hz.2.1,hz.1 4 (by decide)⟩
  have step (i : ℕ) (hi : i < l.count) (s : Bank w) (m : Memory w) (hz : P i (.ofWords s m)) :
      BoundedRun pub macros cableStep s m cableStep.slots (P (i+1)) :=
    run_cableStep pub macros l before fit hi s m hz.1 hz.2.1 hz.2.2
  have init := (Code.copy 13 0).runFixed pub macros s m trivial
  have run := init.seq (b := .whileLt 13 4 cableStep) (t := (l.count-0)*(cableStep.slots+1)+1) (Q := P l.count)
    (fun u mu hu => run_counted_loop pub macros 13 4 cableStep l.count cableStep.slots P regs step
      0 (Nat.zero_le _) u mu (by
        rw [hu]
        exact ⟨ready.fixed (c := .copy 13 0) (by decide) _,ready 0 (by decide),image⟩))
  exact run.mono (by change 1+((l.count-0)*(cableStep.slots+1)+1) ≤ _; rw [Nat.sub_zero]; omega) fun _ h => ⟨h.1,h.2.2⟩

/-- The cleared square array is the image of the empty prefix, with arbitrary previous memory. -/
theorem cleared_image (l : Layout) (before : ℕ → ℕ) :
    l.Image before 0 (zeroPrefix l.widths (l.alphabet^2) before) := by
  constructor
  · intro k hk
    simp [zeroPrefix,Layout.prefix,hk]
  · intro i hi
    omega
  · intro x hx _
    simp [zeroPrefix,hx]

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeDirectedIntervalPrepare
section
/-! # Setting up and running the directed interval pass on the real public frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Complete native program for the ordered-pair intervals at the beginning of Section 8.2. -/
def prepare : Code := .seq init cablePass

/-- Exact postcondition and a linear cost in the square label array and number of
cable descriptors. The cost is independent of the sum of the cable widths. -/
theorem run_prepare {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub macros prepare s m (setup.slots + (4*l.alphabet^2+2) + (2+l.count*(cableStep.slots+1)))
      (fun z => l.Ready z ∧ l.Image (readings m) l.count z.mem) := by
  apply (run_init pub macros l s m fit hf fields).seq
  intro u mu hu
  exact run_cablePass pub macros l (readings m) fit u mu hu.1 (by rw [show readings mu = _ from hu.2]; exact cleared_image l _)

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterSingleton
section
/-! # Native scatter from a classified singleton row

The chosen symbol row is diagonal precisely when its singleton bits are
private to one group. Otherwise the shared suffix supplies the bits. A row
contains the runtime block count times the fixed block width, and the native
setup calculates its destination from the two actual label codes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The endpoint label codes occupy registers 24 and 25, and 21 holds the interval length.
The product alphabet and singleton bank are read from their physical frame positions. -/
def startSingle : Code := .block [
  readFrame 55 62 63 56,readFrame 56 62 63 88,.constant 59 1,
  .binary .mul 38 24 55,.binary .add 38 38 25,.binary .mul 38 38 21,
  .binary .add 38 38 56,.binary .add 57 38 21]

/-- Row-major destination of the entire singleton family. -/
def singleBase (bank alphabet len u v : ℕ) := bank+(u*alphabet+v)*len

private theorem frame_safe (d : Reg) (f : Word 8) (pub : Arg → ℕ) (st : NatState)
    (w : ℕ) (hf : pub 0+f.val < 2^w) :
    (readFrame d 62 63 f).fixedSafe w pub st := by
  simp (config := {decide := true}) [readFrame,Code.block,Code.fixedSafe,Code.fixedEval,
    Code.safeReadOnly,Code.evalNat,addressOpFits,hf]
  omega

private theorem frame_eval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (st : NatState) :
    (readFrame d 62 63 f).fixedEval pub st = ⟨Function.update
      (Function.update (Function.update st.reg 63 f.val) 62 (pub 0+f.val)) d
        (st.mem (pub 0+f.val)), st.mem⟩ := by
  simp (config := {decide := true}) [readFrame,Code.block,Code.fixedEval,Code.evalNat,addressOp,
    Function.update_comm (show (62 : Reg) ≠ 63 by decide)]

/-- The concrete frame reads and mixed-radix multiplication produce the exact start/end sentinels. -/
theorem startSingle_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (bank alphabet len u v : ℕ) (ru : readings r 24 = u) (rv : readings r 25 = v) (rl : readings r 21 = len)
    (alphabetAt : readings m ((pub 0).val+56) = alphabet) (bankAt : readings m ((pub 0).val+88) = bank)
    (frameFit : (pub 0).val+88 < 2^w) (keyFit : u*alphabet+v < 2^w)
    (destFit : singleBase bank alphabet len u v+len < 2^w) :
    ∃ es t, Runs pub mac startSingle r m es t m ∧ traceCost es ≤ startSingle.slots ∧
      t 38 = word w (singleBase bank alphabet len u v) ∧
      t 57 = word w (singleBase bank alphabet len u v+len) ∧ t 59 = 1 ∧
      ∀ j : Reg, j ∉ ([38,55,56,57,59,62,63] : List Reg) → t j = r j := by
  let st := NatState.ofWords r m
  have hz : readings m (readings pub 0 + 56) = alphabet := alphabetAt
  have hb : readings m (readings pub 0 + 88) = bank := bankAt
  have ha (z : NatState) := frame_safe (55 : Reg) (56 : Word 8) (readings pub) z w (by change (pub 0).val+56 < _; omega)
  have ha' (z : NatState) := frame_safe (56 : Reg) (88 : Word 8) (readings pub) z w frameFit
  have hdest : bank+(u*alphabet+v)*len+len < 2^w := destFit
  have safe : startSingle.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [startSingle,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.evalNat,Code.safeReadOnly,addressOpFits,addressOp,ha,ha',frame_eval,st,NatState.ofWords,hz,hb,
      ru,rv,rl]
    have small : w ≠ 0 := by rintro rfl; simp at frameFit
    omega
  obtain ⟨es,t,mt,run,cost,post⟩ := startSingle.runFixed pub mac r m safe
  have out : readings mt = readings m := by
    have hm := congrArg NatState.mem post
    simpa (config := {decide := true}) [startSingle,Code.block,Code.fixedEval,frame_eval,NatState.ofWords] using hm
  have eq : mt = m := funext fun j => Fin.ext (congrFun out j)
  subst mt
  have bankRead (j : Reg) := congrArg (fun z : NatState => z.reg j) post
  have read38 : (t 38).val = singleBase bank alphabet len u v := by
    change readings t 38 = _
    have eq := bankRead 38
    simp (config := {decide := true}) [startSingle,Code.block,Code.fixedEval,Code.evalNat,
      frame_eval,addressOp,NatState.ofWords,hz,hb,ru,rv,rl] at eq
    simpa only [singleBase,Nat.add_comm bank] using eq
  have read57 : (t 57).val = singleBase bank alphabet len u v+len := by
    change readings t 57 = _
    have eq := bankRead 57
    simp (config := {decide := true}) [startSingle,Code.block,Code.fixedEval,Code.evalNat,
      frame_eval,addressOp,NatState.ofWords,hz,hb,ru,rv,rl] at eq
    simpa only [singleBase,Nat.add_comm bank] using eq
  have read59 : (t 59).val = 1 := by
    change readings t 59 = 1
    simpa (config := {decide := true}) [startSingle,Code.block,Code.fixedEval,Code.evalNat,frame_eval,NatState.ofWords] using bankRead 59
  refine ⟨es,t,run,cost,Fin.ext (read38.trans (word_val _ _ (by omega)).symm),
    Fin.ext (read57.trans (word_val _ _ destFit).symm),Fin.ext (read59.trans (word_val _ 1 (by omega)).symm),?_⟩
  intro j hj
  simp at hj
  apply Fin.ext
  change readings t j = readings r j
  simpa [startSingle,Code.block,Code.fixedEval,Code.evalNat,frame_eval,Function.update,hj,NatState.ofWords] using bankRead j

/-- The native branch uses one private bit per singleton on a diagonal symbol row and
copies the crossing suffix in the same ordinal order on an off-diagonal row. -/
def singleBody : Code := .ifEq 14 15 (.whileLt 38 57 Mode.privateBit.code) (.whileLt 38 57 Mode.crossing.code)

/-- Scatter one classified singleton family into its actual bank interval. -/
def scatterSingle : Code := .seq startSingle singleBody

/-- Both the forward and reverse descriptions of the singleton family use the
same native chronological trace. The shared interval contributes no private choices. -/
theorem singleBody_iff (len start : ℕ) (r : Bank w) (m : Memory w)
    (one : r 59 = 1) (cur : r 38 = word w start) (stop : r 57 = word w (start+len))
    (fits : start+len < 2^w) {es t mt} :
    Runs pub mac singleBody r m es t mt ↔
      ∃ ds : List Digit, ds.map Digit.mode = List.replicate len
        (if r 14 = r 15 then Mode.privateBit else Mode.crossing) ∧
        es = tick w :: walkTrace ds r m ∧ t = (result ds r m).bank ∧ mt = (result ds r m).mem := by
  by_cases same : r 14 = r 15
  all_goals
    simp only [same,ite_true,ite_false]
    constructor
    · intro run
      cases run with
      | atom ha _ _ => cases ha
      | ifEq branch =>
        simp only [same,ite_true,ite_false] at branch
        obtain ⟨ds,hs,rfl,ht,hm⟩ := (walk_iff _ len start r m one cur stop fits).mp branch
        exact ⟨ds,hs,rfl,ht,hm⟩
    · rintro ⟨ds,hs,rfl,ht,hm⟩
      apply Runs.ifEq
      simp only [same,ite_true,ite_false]
      exact (walk_iff _ len start r m one cur stop fits).mpr ⟨ds,hs,rfl,ht,hm⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterRawSingletonFrame
section
/-! # Write confinement for singleton scatters on arbitrary routed words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA RoutingISA.CellDispatch VPVNP.BurstRAM DiagonalResidueRAM
/-- Inverting a real singleton family scatter gives its exact write interval without
any precondition on the routed source. -/
theorem scatterSingle_raw_outside {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r : Bank w} {m : Memory w} {es t mt} (bank alphabet len u v : ℕ)
    (ru : readings r 24 = u) (rv : readings r 25 = v) (rl : readings r 21 = len)
    (alphabetAt : readings m ((pub 0).val+56) = alphabet) (bankAt : readings m ((pub 0).val+88) = bank)
    (frameFit : (pub 0).val+88 < 2^w) (keyFit : u*alphabet+v < 2^w)
    (destFit : singleBase bank alphabet len u v+len < 2^w) (run : Runs pub mac scatterSingle r m es t mt) :
    ∀ x, x < singleBase bank alphabet len u v ∨ singleBase bank alphabet len u v+len ≤ x → mt x = m x := by
  obtain ⟨_,r',m',_,_,init,body⟩ := seq_split run
  obtain ⟨_,z,native,_,dst,stop,one,_⟩ := startSingle_run pub mac r m bank alphabet len u v ru rv rl
    alphabetAt bankAt frameFit keyFit destFit
  obtain ⟨_,rfl,rfl⟩ := native.unique_of_deterministic (by decide) init
  obtain ⟨ds,modes,_,_,image⟩ := (singleBody_iff len _ z m one dst stop destFit).mp body
  have size : ds.length = len := by simpa only [List.length_map,List.length_replicate] using congrArg List.length modes
  intro x hx
  rw [image]
  exact (result_frame ds z m _ one dst (size ▸ destFit.le)).2.2.1 x (size ▸ hx)

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterLayout
section
/-! # Actual public pointers for restoring each cell's external cable inputs

The directed-bin prefix and the canonical pair metadata determine the source.
The supplied two-sided physical slot directory determines the destination.
A team touches a bit only at a crossing endpoint of a cell that it owns.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Physical bases and sizes of the inputs to the final host-cable scatter. -/
structure Layout where
  /-- Common public frame. -/
  frame : ℕ
  /-- Three-word cable directory. -/
  cables : ℕ
  /-- Number of cable rows. -/
  count : ℕ
  /-- Per-cell chosen label. -/
  labels : ℕ
  /-- Number of product-alphabet labels. -/
  alphabet : ℕ
  /-- Within-bin starting ordinal per cable. -/
  ordinals : ℕ
  /-- Two words per cell, its owner and external bit-bank base. -/
  cells : ℕ
  /-- Two relative external offsets per cable, in source/destination order. -/
  relative : ℕ
  /-- Kind, first packet and antipodal vertex number per ordered label pair. -/
  pairs : ℕ
  /-- Base of the padded singleton bit array. -/
  singles : ℕ
  /-- Base of the packet bit banks. -/
  packets : ℕ
  /-- Number of blocks per directed pair. -/
  blocks : ℕ
  /-- Fixed block width. -/
  bc : ℕ
  /-- Uniform packet bank width. -/
  bankWidth : ℕ
  /-- Number of selector bits before the demand-end slots. -/
  selectorWidth : ℕ
  /-- Executing physical team. -/
  team : ℕ

/-- Persistent native registers occupied by the public configuration. -/
def Layout.regValue (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => l.cables | 5 => l.count | 6 => l.labels
  | 7 => l.alphabet | 8 => l.ordinals | 9 => l.cells | 10 => l.relative | 11 => l.pairs | 12 => l.singles
  | 24 => l.packets | 25 => l.blocks | 26 => l.bc | 27 => l.bankWidth | 28 => l.selectorWidth | 29 => l.team
  | _ => 0

/-- Configuration words already loaded from the public frame. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  ∀ j : Reg, (j.val ≤ 12 ∨ 24 ≤ j.val ∧ j.val ≤ 29) → z.reg j = l.regValue j.val

/-- Endpoint cell in the real cable directory. -/
def Layout.cell (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) := m (l.cables+3*i+side.toNat)

/-- Width of the real cable. -/
def Layout.width (l : Layout) (m : ℕ → ℕ) (i : ℕ) := m (l.cables+3*i+2)

/-- The directed ordered-label key read from the two chosen labels. -/
def Layout.key (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  m (l.labels+l.cell m i false)*l.alphabet+m (l.labels+l.cell m i true)

/-- The corresponding endpoint's physical owner. -/
def Layout.owner (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) := m (l.cells+2*l.cell m i side)

/-- Test before entering the bit loop, retaining arbitrary padding rows and internal cell cables. -/
def Layout.Owned (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) : Prop :=
  l.width m i ≠ 0 ∧ l.cell m i false ≠ l.cell m i true ∧ l.owner m i side = l.team

instance (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) : Decidable (l.Owned m i side) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The absolute start of this cable's exterior interval in its endpoint's cell. -/
def Layout.dest (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) :=
  m (l.cells+2*l.cell m i side+1) + m (l.relative+2*i+side.toNat)

/-- Read the appropriate singleton slot or packet's antipodal demand end, using the
within-pair ordinal, packet block division and the two public endpoint orientations. -/
def Layout.source (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) (j : ℕ) :=
  let k := l.key m i
  let a := l.pairs+3*k
  let ord := m (l.ordinals+i)+j
  if m a = 0 then l.singles + k*(l.blocks*l.bc) + ord else
    l.packets+(m (a+1)+ord/l.bc)*l.bankWidth+l.selectorWidth+
      (2*m (a+2)+side.toNat)*l.bc+ord%l.bc

/-- Header and metadata reads needed before the bit loop. -/
def Layout.rowReads (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) : List ℕ :=
  let c := l.cell m i side
  let a := l.pairs+3*l.key m i
  [l.cables+3*i,l.cables+3*i+1,l.cables+3*i+2,l.cells+2*c,l.cells+2*c+1,
   l.relative+2*i+side.toNat,l.labels+l.cell m i false,l.labels+l.cell m i true,
   l.ordinals+i,a,a+1,a+2]

/-- Input metadata and source-bit addresses whose initial values are retained throughout the pass. -/
def Layout.Input (l : Layout) (m : ℕ → ℕ) (a : ℕ) : Prop :=
  ∃ i < l.count, ∃ side : Bool, a ∈ l.rowReads m i side ∨
    (l.Owned m i side ∧ ∃ j < l.width m i, a = l.source m i side j)

/-- Memory agrees with the input on all future directory and bit-source reads. -/
def Layout.Frozen (l : Layout) (before mem : ℕ → ℕ) : Prop :=
  ∀ a, l.Input before a → mem a = before a

/-- One endpoint pass copies only its actual contiguous interval. -/
def Layout.copyEnd (l : Layout) (before mem : ℕ → ℕ) (i : ℕ) (side : Bool) (a : ℕ) :=
  if l.Owned before i side ∧ l.dest before i side ≤ a ∧ a < l.dest before i side+l.width before i
  then before (l.source before i side (a-l.dest before i side)) else mem a

/-- Entire memory after scanning the first `i` cables and visiting both endpoints. -/
def Layout.prefix (l : Layout) (before : ℕ → ℕ) : ℕ → (ℕ → ℕ)
  | 0 => before
  | i+1 => l.copyEnd before (l.copyEnd before (l.prefix before i) i false) i true

/-- Count of physical bit copies at an endpoint, including zero copies for nonowned or internal cables. -/
def Layout.bits (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) :=
  if l.Owned m i side then l.width m i else 0

/-- Total bit work is the incident width of crossing endpoints assigned to this team. -/
def Layout.incident (l : Layout) (m : ℕ → ℕ) :=
  ∑ i ∈ Finset.range l.count, (l.bits m i false + l.bits m i true)

/-- Finite word and separation conditions for the native cable pass. The source bits
and dynamic metadata avoid the written external interval of every owned endpoint. -/
structure Layout.Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Positive block and packet width allow the native division and products. -/
  positive : 0 < l.bc ∧ 0 < l.bankWidth
  /-- The loop's terminal counter fits. -/
  countFit : l.count < 2^w
  /-- The three-word directory fits. -/
  directory : l.cables+3*l.count ≤ 2^w
  /-- The selected owner's table is readable even for nonowned live endpoints. -/
  ownerFit : ∀ i < l.count, ∀ side, l.width m i ≠ 0 → l.cell m i false ≠ l.cell m i true →
    l.cells+2*l.cell m i side < 2^w
  /-- Metadata reads of owned endpoints fit. -/
  rowFit : ∀ i < l.count, ∀ side, l.Owned m i side → ∀ a ∈ l.rowReads m i side, a < 2^w
  /-- Absolute source address of every copied bit fits. -/
  sourceFit : ∀ i < l.count, ∀ side, l.Owned m i side → ∀ j < l.width m i, l.source m i side j < 2^w
  /-- Padded bin stride and the starting-ordinal counter fit even at zero key. -/
  stride : l.blocks*l.bc < 2^w
  /-- Starting ordinal plus the occupied width stays in the padded interval. -/
  ordFit : ∀ i < l.count, ∀ side, l.Owned m i side → m (l.ordinals+i)+l.width m i ≤ l.blocks*l.bc
  /-- Each written interval is addressable. -/
  destFit : ∀ i < l.count, ∀ side, l.Owned m i side → l.dest m i side+l.width m i ≤ 2^w
  /-- All metadata and source bits lie outside every actual write interval. -/
  disjoint : ∀ i < l.count, ∀ side, l.Owned m i side → ∀ a, l.Input m a →
    a < l.dest m i side ∨ l.dest m i side+l.width m i ≤ a

/-- One copied destination interval preserves every immutable metadata and source word. -/
theorem Layout.Frozen.copyEnd {l : Layout} {w i : ℕ} {before mem : ℕ → ℕ} (h : l.Frozen before mem)
    (fit : l.Fits w before) (hi : i < l.count) (side : Bool) : l.Frozen before (l.copyEnd before mem i side) := by
  intro a ha
  by_cases ho : l.Owned before i side
  · have hx := fit.disjoint i hi side ho a ha
    simp only [Layout.copyEnd,ho,true_and]
    rw [ite_eq_right (by omega)]
    exact h a ha
  · simp only [Layout.copyEnd,ho,false_and,ite_false]
    exact h a ha

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterRows
section
/-! # Native row and owner tests before entering the per-bit host scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The public registers and the outer index survive the read-only address stages. -/
def KeepsDirectory (c : Code) : Prop := ∀ j : Reg,
  (j.val ≤ 13 ∨ 24 ≤ j.val ∧ j.val ≤ 29) → c.keeps j = true

instance (c : Code) : Decidable (KeepsDirectory c) := inferInstanceAs (Decidable (∀ j : Reg, (j.val ≤ 13 ∨ 24 ≤ j.val ∧ j.val ≤ 29) → c.keeps j = true))

/-- Extend a bounded run with the configuration and index retained by its actual instruction sequence. -/
theorem keep_directory {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {l : Layout} {i cost : ℕ} {P : NatState → Prop} {s : Bank w} {m : Memory w}
    (run : BoundedRun pub macros c s m cost P) (hk : KeepsDirectory c)
    (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i) :
    BoundedRun pub macros c s m cost (fun z => l.Ready z ∧ z.reg 13 = i ∧ P z) := by
  obtain ⟨es,t,mt,hr,hc,hpost⟩ := run
  refine ⟨es,t,mt,hr,hc,?_,?_,hpost⟩
  · intro j hj
    have keep := hr.keepsReg (hk j (by omega))
    exact (congrArg Fin.val keep).trans (ready j hj)
  · exact (congrArg Fin.val (hr.keepsReg (hk 13 (by decide)))).trans idx

/-- Load both cells and the width from the actual three-word record. -/
def readRow : Code := .block [
  .binary .mul 30 3 13,.binary .add 30 4 30,.load 31 30,
  .binary .add 30 30 1,.load 32 30,.binary .add 30 30 1,.load 15 30]

/-- Actual input columns resident before a team decides whether it owns this endpoint. -/
structure Header (l : Layout) (before : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop where
  /-- Stable configuration and row index. -/
  ready : l.Ready z
  /-- Current physical cable row. -/
  index : z.reg 13 = i
  /-- Actual width and both old cell numbers. -/
  fields : z.reg 15 = l.width before i ∧ z.reg 31 = l.cell before i false ∧ z.reg 32 = l.cell before i true

/-- Every address in this row's physical input list still contains its original word. -/
theorem Layout.Frozen.read {l : Layout} {before mem : ℕ → ℕ} (f : l.Frozen before mem) {i : ℕ}
    (hi : i < l.count) (side : Bool) (x : ℕ) (hx : x ∈ l.rowReads before i side) :
    mem x = before x := f x ⟨i,hi,side,Or.inl hx⟩

/-- The actual native descriptor read returns the untouched source, destination and width words. -/
theorem run_readRow {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count)
    (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i)
    (frozen : l.Frozen before (readings m)) :
    BoundedRun pub macros readRow s m readRow.slots (fun z => Header l before i z ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  have r1 : z.reg 1 = 1 := ready 1 (by decide)
  have r3 : z.reg 3 = 3 := ready 3 (by decide)
  have r4 : z.reg 4 = l.cables := ready 4 (by decide)
  have r13 : z.reg 13 = i := idx
  have rsrc : z.mem (l.cables+3*i) = l.cell before i false := frozen.read hi false _ (by simp [Layout.rowReads])
  have rdst : z.mem (l.cables+3*i+1) = l.cell before i true := frozen.read hi false _ (by simp [Layout.rowReads])
  have rwid : z.mem (l.cables+3*i+1+1) = l.width before i := frozen.read hi false (l.cables+3*i+2) (by simp [Layout.rowReads])
  have safe : readRow.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [readRow,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,r1,r3,r4,r13]
    have := fit.directory
    omega
  have base := keep_directory (readRow.runFixed pub macros s m safe) (by decide) ready idx
  apply base.mono le_rfl
  rintro _ ⟨hready,hi',rfl⟩
  change Header l before i (readRow.fixedEval (readings pub) z) ∧ (readRow.fixedEval (readings pub) z).mem = z.mem
  refine ⟨⟨hready,hi',?_⟩,?_⟩ <;>
    simp (config := {decide := true}) [readRow,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      r1,r3,r4,r13,rsrc,rdst,rwid]

/-- The real cell-owner lookup uses the first word of the two-word per-cell directory. -/
def readOwner (side : Bool) : Code := .block [
  .copy 33 (if side then 32 else 31), .binary .mul 34 2 33,.binary .add 34 9 34,.load 35 34]

/-- Resident header and owner address, before the conditional branch. -/
structure Owner (l : Layout) (before : ℕ → ℕ) (i : ℕ) (side : Bool) (z : NatState) extends Header l before i z where
  /-- Pointer to this cell's two-word owner and bit-bank entry. -/
  pointer : z.reg 34 = l.cells+2*l.cell before i side
  /-- Actual team read from the pointed cell. -/
  owner : z.reg 35 = l.owner before i side

/-- Executing the live row's owner lookup does not visit any of its bits. -/
theorem run_readOwner {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count) (side : Bool)
    (s : Bank w) (m : Memory w) (head : Header l before i (.ofWords s m)) (frozen : l.Frozen before (readings m))
    (nonzero : l.width before i ≠ 0) (cross : l.cell before i false ≠ l.cell before i true) :
    BoundedRun pub macros (readOwner side) s m (readOwner side).slots (fun z => Owner l before i side z ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  have r2 : z.reg 2 = 2 := head.ready 2 (by decide)
  have r9 : z.reg 9 = l.cells := head.ready 9 (by decide)
  have r15 : z.reg 15 = l.width before i := head.fields.1
  have r31 : z.reg 31 = l.cell before i false := head.fields.2.1
  have r32 : z.reg 32 = l.cell before i true := head.fields.2.2
  have ptr := fit.ownerFit i hi side nonzero cross
  have rmem : z.mem (l.cells+2*l.cell before i side) = l.owner before i side := frozen.read hi side _ (by simp [Layout.rowReads])
  have safe : (readOwner side).fixedSafe w (readings pub) z := by
    cases side <;> simp (config := {decide := true}) [readOwner,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,r2,r9,r31,r32] <;> omega
  have base := keep_directory ((readOwner side).runFixed pub macros s m safe) (by cases side <;> decide) head.ready head.index
  apply base.mono le_rfl
  rintro _ ⟨hready,hidx,rfl⟩
  change Owner l before i side ((readOwner side).fixedEval (readings pub) z) ∧ ((readOwner side).fixedEval (readings pub) z).mem = z.mem
  refine ⟨⟨⟨hready,hidx,?_⟩,?_,?_⟩,?_⟩
  all_goals cases side <;> simp (config := {decide := true}) [readOwner,Code.block,Code.fixedEval,Code.evalNat,
    addressOp,r2,r9,r15,r31,r32,rmem]

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterCoupling
section
/-! # The checked bit loop reads the actual directed-bin and endpoint descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The concrete field values for a cable end in the real directory. -/
def Layout.cached (l : Layout) (before : ℕ → ℕ) (i : ℕ) (side : Bool) : BitFields :=
  let k := l.key before i
  let a := l.pairs+3*k
  ⟨l.width before i,k,before (l.ordinals+i),before a,before (a+1),before (a+2),side.toNat,
    l.dest before i side,l.singles,l.packets,l.blocks,l.bc,l.bankWidth,l.selectorWidth⟩

/-- Each cached source address is exactly the singleton or packet address of the real bit. -/
theorem Layout.cached_source (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) (j : ℕ) :
    (l.cached m i side).source j = l.source m i side j := rfl

/-- The word bounds for the native inner loop follow from the actual allocated addresses. -/
theorem Layout.Fits.cached {l : Layout} {before : ℕ → ℕ} {w i : ℕ} (fit : l.Fits w before)
    (hi : i < l.count) {side : Bool} (owned : l.Owned before i side) : (l.cached before i side).Fits w := by
  let f := l.cached before i side
  have room (j : ℕ) (hj : j < f.width) : f.source j < 2^w := fit.sourceFit i hi side owned j hj
  have pos : 0 < f.bankWidth := fit.positive.2
  have bc : 0 < f.bc := fit.positive.1
  change f.Fits w
  refine ⟨(fit.ordFit i hi side owned).trans fit.stride.le,fit.destFit i hi side owned,
    fun _ => fit.stride,fun _ _ => bc,?_,?_,room⟩
  · intro j hj hk
    have h := room j hj
    simp only [BitFields.source,ite_eq_right hk] at h
    have hle := Nat.le_mul_of_pos_right (f.first+(f.start+j)/f.bc) pos
    omega
  · intro hk hw
    have h := room 0 hw
    simp only [BitFields.source,ite_eq_right hk] at h
    have hle := Nat.le_mul_of_pos_right (2*f.vertex+f.side) bc
    omega

/-- Sources are outside this owned write interval. -/
theorem Layout.Fits.source_outside {l : Layout} {before : ℕ → ℕ} {w i : ℕ} (fit : l.Fits w before)
    (hi : i < l.count) {side : Bool} (owned : l.Owned before i side) (j : ℕ) (hj : j < l.width before i) :
    l.source before i side j < l.dest before i side ∨
      l.dest before i side+l.width before i ≤ l.source before i side j :=
  fit.disjoint i hi side owned _ ⟨i,hi,side,Or.inr ⟨owned,j,hj,rfl⟩⟩

/-- The image of an owned native bit copy restores the original sources, including
after previous cells have already populated their own external banks. -/
theorem Layout.Frozen.image_eq {l : Layout} {before mem : ℕ → ℕ} {i : ℕ} {side : Bool}
    (frozen : l.Frozen before mem) (hi : i < l.count) (owned : l.Owned before i side) :
    (l.cached before i side).image mem (l.width before i) = l.copyEnd before mem i side := by
  funext a
  simp only [BitFields.image,Layout.copyEnd,owned,true_and]
  change (if l.dest before i side ≤ a ∧ a < l.dest before i side+l.width before i then
    mem (l.source before i side (a-l.dest before i side)) else mem a) = _
  split_ifs with hx
  · have hj : a-l.dest before i side < l.width before i := by omega
    exact frozen _ ⟨i,hi,side,Or.inr ⟨owned,_,hj,rfl⟩⟩
  · rfl

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end
