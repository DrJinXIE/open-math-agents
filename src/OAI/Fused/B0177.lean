-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0153x2
import Mathlib.Order.Interval.Finset.Fin
import OAI.Fused.B0026
import Mathlib.Order.Hom.Set
import OAI.Fused.B0103x4
import OAI.Fused.B0022
import OAI.Fused.B0108x0
import OAI.Computability.BorderVNP.TeamPrivateTape
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import OAI.Fused.B0137
import OAI.Computability.BorderVNP.TeamPrivateCleanup
import OAI.Fused.B0135

-- SOURCE OAI.Computability.BorderVNP.ShortenSeedDescriptorRanks
section
/-!
# Computing a bin ordinal from public cable names and widths

The order is exactly the allocator's lexicographic order. A segmented prefix
sum over the cable descriptors therefore supplies the ordinal of every bit
of a cable, without enumerating its bit positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A)

/-- Public finite name used in the allocator's cable sort. -/
noncomputable def cableName (e : N.Edge) : ℕ := (Fintype.equivFin N.Edge e).val

/-- Prefix sum of all earlier cable widths in the same bin. -/
noncomputable def cableOffset (a : A) (e : N.Edge) : ℕ :=
  ∑ c : {c : N.Edge // bin c = some a},
    if cableName N c.val < cableName N e then N.width c.val else 0

private theorem count_below {n : ℕ} (k : Fin n) : (∑ i : Fin n, if i < k then 1 else 0) = k.val := by
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter fun i => i < k) = Finset.Iio k := by ext; simp
  rw [h]
  simp [Fin.card_Iio]

private theorem rank_lt_iff (a : A) (u v : BinBits N bin a) :
    rank N bin a u < rank N bin a v ↔ cableName N u.1.val < cableName N v.1.val ∨
      ∃ h : u.1 = v.1, h ▸ u.2 < v.2 := by
  let : LinearOrder N.Edge := LinearOrder.lift' (Fintype.equivFin N.Edge) (Fintype.equivFin N.Edge).injective
  let iso := (Fintype.orderIsoFinOfCardEq (Lex (BinBits N bin a)) rfl).symm
  exact iso.lt_iff_lt.trans Sigma.Lex.lt_def

/-- The sorted global ordinal equals the segmented prefix sum plus the original local ordinal. -/
theorem rank_eq_offset (a : A) (e : {e : N.Edge // bin e = some a}) (k : Fin (N.width e.val)) :
    (rank N bin a ⟨e,k⟩).val = cableOffset N bin a e.val + k.val := by
  let r := rank N bin a
  let x : BinBits N bin a := ⟨e,k⟩
  rw [← count_below (r x), ← r.sum_comp (fun i => if i < r x then 1 else 0), Fintype.sum_sigma]
  have hf (c : {c : N.Edge // bin c = some a}) :
      (∑ t : Fin (N.width c.val), if r ⟨c,t⟩ < r x then 1 else 0) =
        (if cableName N c.val < cableName N e.val then N.width c.val else 0) +
          (if c = e then k.val else 0) := by
    by_cases he : c = e
    · subst c
      simp only [lt_irrefl, ite_false, ite_true, zero_add]
      have h (t : Fin (N.width e.val)) : r ⟨e,t⟩ < r x ↔ t < k := by
        rw [rank_lt_iff]
        simp [x]
      simp_rw [h]
      exact count_below k
    · have h (t : Fin (N.width c.val)) :
          r ⟨c,t⟩ < r x ↔ cableName N c.val < cableName N e.val := by
        rw [rank_lt_iff]
        simp [x, he]
      simp_rw [h]
      by_cases hl : cableName N c.val < cableName N e.val <;> simp [hl, he]
  simp_rw [hf]
  rw [Finset.sum_add_distrib]
  simp [cableOffset]

/-- Equivalent formula on the complete descriptor list, masking other bins. -/
theorem cableOffset_eq_sum (a : A) (e : N.Edge) :
    cableOffset N bin a e = ∑ c, if bin c = some a ∧ cableName N c < cableName N e
      then N.width c else 0 := by
  unfold cableOffset
  rw [← Finset.sum_subtype (p := fun c => bin c = some a) (Finset.univ.filter (fun c => bin c = some a)) (fun c => by simp)
    (fun c => if cableName N c < cableName N e then N.width c else 0), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> grind

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSeedDescriptor
section
/-!
# Interval descriptor arithmetic for shortening

A cable record has a public name, bin, bin offset and width. A pool interval
has two cut positions in the same bin. These six words determine the retained
width and the ordinal read at either terminal using only word arithmetic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing
open scoped Classical BigOperators

/-- Six public integer fields locating a cable interval inside one direction pool. -/
structure CutDescriptor where
  /-- The old cable name. -/
  cableId : ℕ
  /-- The bin number in the public ordering. -/
  binId : ℕ
  /-- Sum of earlier cable widths in this bin. -/
  start : ℕ
  /-- Original cable width. -/
  width : ℕ
  /-- Left cut position in the bin. -/
  lo : ℕ
  /-- Right cut position in the bin. -/
  hi : ℕ

namespace CutDescriptor

/-- First retained position in the original cable. -/
def localStart (d : CutDescriptor) := cutOffset d.start d.width d.lo

/-- Number of retained bits. -/
def span (d : CutDescriptor) := overlapWidth d.start d.width d.lo d.hi

/-- First retained position in the pool interval. -/
def ordinal (d : CutDescriptor) := d.start + d.localStart - d.lo

/-- Read one bit of the original word by adding its relative offset. -/
def oldBit (d : CutDescriptor) (i : ℕ) := d.localStart + i

/-- Read the corresponding bit in the concatenation at either terminal. -/
def terminalBit (d : CutDescriptor) (i : ℕ) := d.ordinal + i

/-- Seven-word public record; the final word caches the terminal offset for direct lookup. -/
def record (d : CutDescriptor) : Fin 7 → ℕ :=
  ![d.cableId, d.binId, d.start, d.width, d.lo, d.hi, d.ordinal]

/-- Endpoint formula for an intersection of two half-open integer intervals. -/
theorem span_eq_intersection (d : CutDescriptor) : d.span =
    min (d.start + d.width) d.hi - max d.start d.lo := by
  unfold span overlapWidth cutOffset
  omega

/-- The two arithmetic lookups name the same global ordinal on every retained bit. -/
theorem sameOrdinal (d : CutDescriptor) {i : ℕ} (h : i < d.span) :
    d.lo + d.terminalBit i = d.start + d.oldBit i := by
  simp only [terminalBit, ordinal, oldBit, localStart, span, overlapWidth, cutOffset] at *
  omega

end CutDescriptor

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ)

/-- Endpoints of a prefix, a pool residue, or the final tail in the sorted bin. -/
def bandCuts (count pool : ℕ) (take : Fin D → ℕ) : Band D → ℕ × ℕ
  | none => (D * pool, count)
  | some (d,true) => (d.val * pool, d.val * pool + take d)
  | some (d,false) => (d.val * pool + take d, (d.val + 1) * pool)

/-- The public arithmetic record for one labelled cable of the actual split network. -/
noncomputable def descriptor {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D) :
    CutDescriptor :=
  let n := count N bin c
  let cuts := bandCuts n (n / D) (take N bin perm m c) b
  ⟨cableName N e.val, binName c, cableOffset N bin c e.val, N.width e.val, cuts.1, cuts.2⟩

private theorem global_mem {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D)
    (k : Fin (N.width e.val)) :
    label N bin perm m e.val k = b ↔
      (descriptor N bin perm m binName e b).lo ≤ cableOffset N bin c e.val + k.val ∧
        cableOffset N bin c e.val + k.val < (descriptor N bin perm m binName e b).hi := by
  rw [label_at]
  have hr := rank_eq_offset N bin c e k
  cases b with
  | none =>
    rw [poolLabel_tail (take_le N bin perm m c), hr]
    exact (and_iff_left (hr ▸ (rank N bin c ⟨e,k⟩).isLt)).symm
  | some z =>
    rcases z with ⟨d,b⟩
    cases b
    · rw [poolLabel_residual (take_le N bin perm m c), hr]
      rfl
    · rw [poolLabel_prefix (take_le N bin perm m c), hr]
      rfl

/-- Membership in the allocated physical band is exactly the interval test on word offsets. -/
theorem label_iff_descriptor {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D)
    (k : Fin (N.width e.val)) : label N bin perm m e.val k = b ↔
      let d := descriptor N bin perm m binName e b
      d.localStart ≤ k.val ∧ k.val < cutOffset d.start d.width d.hi := by
  exact (global_mem N bin perm m binName e b k).trans (in_overlap_iff _ _ _ _ k.val k.isLt).symm

private noncomputable def offsetOrder {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D) :
    Fin (descriptor N bin perm m binName e b).span ≃o N.BandBits (label N bin perm m) e.val b := by
  let d := descriptor N bin perm m binName e b
  let last := cutOffset d.start d.width d.hi
  have hend : last ≤ N.width e.val := min_le_left _ _
  have hspan : d.span = last - d.localStart := rfl
  refine {
    toFun := fun i => ⟨⟨d.oldBit i.val, ?_⟩, ?_⟩
    invFun := fun k => ⟨k.val.val - d.localStart, ?_⟩
    left_inv := ?_
    right_inv := ?_
    map_rel_iff' := ?_ }
  · change d.localStart + i.val < _
    have hi := i.isLt
    change i.val < d.span at hi
    omega
  · apply (label_iff_descriptor N bin perm m binName e b _).mpr
    change d.localStart ≤ d.localStart + i.val ∧ d.localStart + i.val < last
    have hi := i.isLt
    change i.val < d.span at hi
    omega
  · have hk := (label_iff_descriptor N bin perm m binName e b k.val).mp k.property
    change d.localStart ≤ k.val.val ∧ k.val.val < last at hk
    change k.val.val - d.localStart < d.span
    omega
  · intro i; apply Fin.ext; exact Nat.add_sub_cancel_left _ _
  · intro k
    apply Subtype.ext
    apply Fin.ext
    exact Nat.add_sub_of_le ((label_iff_descriptor N bin perm m binName e b k.val).mp k.property).1
  · intro i j
    change d.localStart + i.val ≤ d.localStart + j.val ↔ i.val ≤ j.val
    omega

/-- The stored intersection width is the actual width of the named new cable. -/
theorem descriptor_width {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D) :
    (layout N bin perm m).width (e.val,b) = (descriptor N bin perm m binName e b).span := by
  let E := (N.bandOrder (label N bin perm m) e.val b).toEquiv.trans
    (offsetOrder N bin perm m binName e b).symm.toEquiv
  simpa only [Fintype.card_fin] using Fintype.card_congr E

/-- The allocator's increasing lookup on the old cable is exactly addition of one word offset. -/
theorem bandOrder_eq_oldBit {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D)
    (k : Fin ((layout N bin perm m).width (e.val,b))) :
    ((N.bandOrder (label N bin perm m) e.val b k).val).val =
      (descriptor N bin perm m binName e b).oldBit k.val := by
  let alt := (Fin.castOrderIso (descriptor_width N bin perm m binName e b)).trans
    (offsetOrder N bin perm m binName e b)
  exact congrArg (fun f : Fin ((layout N bin perm m).width (e.val,b)) ≃o
      N.BandBits (label N bin perm m) e.val b => (f k).val.val)
    (Subsingleton.elim (N.bandOrder (label N bin perm m) e.val b) alt)

/-- At both ends of the actual seed bundle the matching ordinal is the cached base plus the
piece-relative index. Orientation only selects the terminal. -/
theorem bundle_order_eq_terminalBit (positive : N.Edge → Bool) (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)})
    (k : Fin ((layout N bin perm m).width (e.val,some (d,true)))) :
    ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).val =
      (descriptor N bin perm m binName e (some (d,true))).terminalBit k.val := by
  let desc := descriptor N bin perm m binName e (some (d,true))
  have hk : k.val < desc.span := k.isLt.trans_eq (descriptor_width N bin perm m binName e _)
  rw [bundle_order_rank, rank_eq_offset, bandOrder_eq_oldBit N bin perm m binName]
  change desc.start + desc.oldBit k.val - desc.lo = desc.terminalBit k.val
  have h := desc.sameOrdinal hk
  omega

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNames
section
/-! # Stable public cable numbers under adaptive replacement

The order used by the formal interval allocator is the one induced by `Fintype.equivFin`.
After each dynamic epoch we may choose any injective public row numbers, padding unoccupied rows
by zero-width loops. The construction below presents the same tensor with the requested *actual*
allocator order. No runtime lookup of a permutation depending on the chosen profile is required.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening.SeedIntervals Epoch
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M) (dummy : Fin M → N.Site)

private noncomputable def namePerm (M : ℕ) : Fin M ≃ Fin M :=
  (Fintype.equivFin (Fin M)).trans (finCongr (Fintype.card_fin M))

/-- Translate a public row number to the edge of the padded layout carrying that name. -/
noncomputable def rowSlot {M : ℕ} (r : Fin M) : Fin M := (namePerm M).symm r

/-- Physical edge in the padded layout whose allocator name is the assigned public row. -/
noncomputable def slot (e : N.Edge) : Fin M := rowSlot (rows e)

/-- Reindexing by a bijective row map uses every actual slot exactly once. -/
noncomputable def slotEquiv (number : N.Edge ≃ Fin M) : N.Edge ≃ Fin M :=
  number.trans (namePerm M).symm

/-- The bijective presentation uses the same slot convention as the padded presentation. -/
theorem slotEquiv_apply (number : N.Edge ≃ Fin M) (e : N.Edge) :
    slotEquiv N number e = slot N number.toEmbedding e := rfl

private noncomputable def decode (i : Fin M) : Option N.Edge :=
  if h : ∃ e, slot N rows e = i then some h.choose else none

private theorem decode_slot (e : N.Edge) : decode N rows (slot N rows e) = some e := by
  unfold decode
  rw [dite_eq_left ⟨e,rfl⟩]
  congr 1
  exact rows.injective ((namePerm M).symm.injective (Exists.choose_spec (show ∃ i, slot N rows i = slot N rows e from ⟨e,rfl⟩)))

private theorem slot_decode {i : Fin M} {e : N.Edge} (h : decode N rows i = some e) :
    slot N rows e = i := by
  unfold decode at h
  split at h
  · rename_i he
    have hx := Option.some.inj h
    exact hx ▸ he.choose_spec
  · contradiction

/-- A public array with one row per candidate cable. Unoccupied rows are harmless loops of
width zero, placed at the caller's own reserved site for that row. -/
noncomputable abbrev layout : Network D P bits where
  Site := N.Site
  Edge := Fin M
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src i := ((decode N rows i).map N.src).getD (dummy i)
  dst i := ((decode N rows i).map N.dst).getD (dummy i)
  width i := ((decode N rows i).map N.width).getD 0
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

/-- The interval allocator reads exactly the assigned public name. -/
theorem cableName_slot (e : N.Edge) : cableName (layout N rows dummy) (slot N rows e) = (rows e).val :=
  congrArg Fin.val ((namePerm M).apply_symm_apply _)

/-- The allocator name also agrees with the requested row at unoccupied positions. -/
theorem cableName_rowSlot (r : Fin M) : cableName (layout N rows dummy) (rowSlot r) = r.val :=
  congrArg Fin.val ((namePerm M).apply_symm_apply r)

/-- An occupied public row retains the original cable width. -/
theorem width_slot (e : N.Edge) :
    (layout N rows dummy).width (slot N rows e) = N.width e := by simp [decode_slot]

/-- An occupied public row retains the original source site. -/
theorem src_slot (e : N.Edge) :
    (layout N rows dummy).src (slot N rows e) = N.src e := by simp [layout,decode_slot]

/-- An occupied public row retains the original destination site. -/
theorem dst_slot (e : N.Edge) :
    (layout N rows dummy).dst (slot N rows e) = N.dst e := by simp [layout,decode_slot]

/-- An unused public row has both endpoints at its reserved site and has width zero. -/
theorem unused_row (r : Fin M) (hr : r ∉ Set.range rows) :
    let i := rowSlot r
    (layout N rows dummy).src i = dummy i ∧ (layout N rows dummy).dst i = dummy i ∧
      (layout N rows dummy).width i = 0 := by
  have hn : ¬ ∃ e, slot N rows e = rowSlot r :=
    fun ⟨e,he⟩ => hr ⟨e, (namePerm M).symm.injective he⟩
  simp [layout,decode,hn]

/-- The original local tensors read only occupied row slots, at their own endpoints. -/
noncomputable def tables {R : Type*} (T : N.Tables R) : (layout N rows dummy).Tables R :=
  fun v a x => T v (fun e j => a ⟨slot N rows e.val, e.property.imp
    (fun h => (src_slot N rows dummy e.val).trans h) (fun h => (dst_slot N rows dummy e.val).trans h)⟩
    (Fin.cast (width_slot N rows dummy e.val).symm j)) x

private theorem same_bit {E : Type*} (width : E → ℕ) (a : ∀ e, Fin (width e) → Bool)
    {e e' : E} (he : e = e') (i : Fin (width e)) (j : Fin (width e')) (hi : i.val = j.val) :
    a e i = a e' j := by subst e'; exact congrArg (a e) (Fin.ext hi)

/-- Assigning all words on the public grid is equivalent to assigning the real wires. -/
noncomputable def assignmentEquiv : (layout N rows dummy).Assignment ≃ N.Assignment where
  toFun a e j := a (slot N rows e) (Fin.cast (width_slot N rows dummy e).symm j)
  invFun a i j := if h : ∃ e, slot N rows e = i then
      a h.choose ⟨j.val, by
        exact j.isLt.trans_eq ((congrArg (layout N rows dummy).width h.choose_spec).symm.trans (width_slot N rows dummy h.choose))⟩
    else false
  left_inv a := by
    funext i j
    by_cases h : ∃ e, slot N rows e = i
    · dsimp only
      rw [dite_eq_left h]
      exact same_bit (layout N rows dummy).width a h.choose_spec _ _ rfl
    · have hd : decode N rows i = none := by simp [decode,h]
      have : (layout N rows dummy).width i = 0 := by simp [hd]
      exact False.elim (Nat.not_lt_zero j.val (this ▸ j.isLt))
  right_inv a := by
    funext e j
    have h : ∃ i, slot N rows i = slot N rows e := ⟨e,rfl⟩
    dsimp only
    rw [dite_eq_left h]
    have hc : h.choose = e := rows.injective ((namePerm M).symm.injective h.choose_spec)
    exact same_bit N.width a hc _ _ rfl

set_option maxHeartbeats 1000000 in
/-- Re-presenting a pack in stable row order leaves its full tensor unchanged. -/
theorem value_layout {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports bits) :
    (layout N rows dummy).value (tables N rows dummy T) x = N.value T x := by
  let _ : DecidableEq (layout N rows dummy).Edge := Classical.decEq _
  unfold Network.value
  refine @Fintype.sum_equiv (layout N rows dummy).Assignment N.Assignment R _ _ _
    (assignmentEquiv N rows dummy) (fun a => ∏ v, (layout N rows dummy).read (tables N rows dummy T) a x v)
    (fun a => ∏ v, N.read T a x v) ?_
  exact fun _ => rfl

/-- The lengths and concentration estimates can ignore unused rows; they have zero width. -/
theorem sum_rows {R : Type*} [AddCommMonoid R] (f : N.Edge → R) :
    (∑ i : Fin M, ((decode N rows i).map f).getD 0) = ∑ e, f e := by
  classical
  have per (i : Fin M) :
      ((decode N rows i).map f).getD 0 = ∑ e : N.Edge, if slot N rows e = i then f e else 0 := by
    cases h : decode N rows i with
    | none =>
      have hn : ∀ e, slot N rows e ≠ i := by intro e he; subst i; rw [decode_slot] at h; contradiction
      simp [hn]
    | some e =>
      have hs := slot_decode N rows h
      subst i
      have hinj : Function.Injective (slot N rows) := (namePerm M).symm.injective.comp rows.injective
      simp [hinj.eq_iff]
  simp_rw [per]
  rw [Finset.sum_comm]
  simp

/-- The charged bit length is identical on the padded public presentation. -/
theorem chargedLength_layout {H : Type*} [PseudoMetricSpace H] (place : N.Site → H)
    (charged : N.Edge → Bool) :
    chargedLength (layout N rows dummy) place (fun i => ((decode N rows i).map charged).getD false) =
      chargedLength N place charged := by
  let f := fun e : N.Edge => if charged e then (N.width e : ℝ) * dist (place (N.src e)) (place (N.dst e)) else 0
  apply Eq.trans _ (sum_rows N rows f)
  apply Finset.sum_congr rfl
  intro i _
  cases h : decode N rows i <;> simp [h,f]

end Packing.Names

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSeedDescriptorPorts
section
/-!
# Wiring the compressed interval descriptors into sparse cells

A slice advances only the lane base of the original port. The copy and lane
strides may be arbitrary. Every matched interval is represented by a single
repeated equality record between its old-cable and crossing-terminal slices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing CellSparse

namespace CutDescriptor

/-- Advance a port by an offset in lanes; its two strides are preserved. -/
def slice (p : Port) (offset : ℕ) : Port :=
  ⟨p.base + offset * p.laneStride, p.copyStride, p.laneStride⟩

/-- Looking up a lane in a shifted port adds the offset to its original lane index. -/
theorem slice_atBit (p : Port) (offset copy lane : ℕ) :
    (slice p offset).atBit copy lane = p.atBit copy (offset + lane) := by
  unfold slice Port.atBit
  ring

/-- The slice on the old cable, in original bit order. -/
def oldPort (d : CutDescriptor) (p : Port) := slice p d.localStart

/-- The slice on the crossing terminal, in common matched-prefix order. -/
def terminalPort (d : CutDescriptor) (p : Port) := slice p d.ordinal

/-- One sparse concatenation record for all retained lanes across all copies. -/
def concatRow (d : CutDescriptor) (copies : ℕ) (old terminal : Port) : Record :=
  .equal copies d.span (d.oldPort old) (d.terminalPort terminal)

end CutDescriptor

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ)

/-- The source address of the sparse equality is the old allocation's physical bit address. -/
theorem oldPort_atBit {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D)
    (old : Port) (copy : ℕ) (k : Fin ((layout N bin perm m).width (e.val,b))) :
    ((descriptor N bin perm m binName e b).oldPort old).atBit copy k.val =
      old.atBit copy (N.bandOrder (label N bin perm m) e.val b k).val.val := by
  rw [bandOrder_eq_oldBit N bin perm m binName]
  exact CutDescriptor.slice_atBit old _ _ _

/-- The destination address is the bundle's original, public matched ordinal in every copy. -/
theorem terminalPort_atBit (positive : N.Edge → Bool) (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)}) (terminal : Port) (copy : ℕ)
    (k : Fin ((layout N bin perm m).width (e.val,some (d,true)))) :
    ((descriptor N bin perm m binName e (some (d,true))).terminalPort terminal).atBit copy k.val =
      terminal.atBit copy ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).val := by
  rw [bundle_order_eq_terminalBit N bin perm m binName]
  exact CutDescriptor.slice_atBit terminal _ _ _

/-- Equality of the sparse slices checks exactly the original cable-to-terminal concatenation
at both endpoint orientations, including empty intervals and zero copies. -/
theorem concatRow_iff (positive : N.Edge → Bool) (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)}) (old terminal : Port) (copies : ℕ)
    (bank : ℕ → Bool) :
    let desc := descriptor N bin perm m binName e (some (d,true))
    (∀ copy < copies, ∀ i < desc.span,
      bank ((desc.oldPort old).atBit copy i) = bank ((desc.terminalPort terminal).atBit copy i)) ↔
      ∀ copy < copies, ∀ k : Fin ((layout N bin perm m).width (e.val,some (d,true))),
        bank (old.atBit copy (N.bandOrder (label N bin perm m) e.val (some (d,true)) k).val.val) =
          bank (terminal.atBit copy
            ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).val) := by
  dsimp only
  let hw := descriptor_width N bin perm m binName e (some (d,true))
  constructor
  · intro h copy hc k
    rw [← oldPort_atBit N bin perm m binName e (some (d,true)),
      ← terminalPort_atBit N bin perm m binName positive a d e]
    exact h copy hc k.val (k.isLt.trans_eq hw)
  · intro h copy hc i hi
    let k : Fin ((layout N bin perm m).width (e.val,some (d,true))) := ⟨i, hi.trans_eq hw.symm⟩
    exact (congrArg bank (oldPort_atBit N bin perm m binName e (some (d,true)) old copy k)).trans
      ((h copy hc k).trans (congrArg bank (terminalPort_atBit N bin perm m binName positive a d e terminal copy k)).symm)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSeedDescriptorFrozen
section
/-!
# Uncharged cable rows

A cable outside the matching bins travels intact in its tail. All its
other reserved band rows are empty. The stable serializer therefore uses the
original width and local bit ordinal, independent of the size of the word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing
open scoped Classical

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Frozen cable record: the tail spans the old width and all direction pieces have width zero. -/
noncomputable def frozenDescriptor (unusedBin : ℕ) (e : N.Edge) (b : Band D) : CutDescriptor :=
  ⟨cableName N e, unusedBin, 0, N.width e, 0, if b.isNone then N.width e else 0⟩

private theorem frozen_label (e : N.Edge) (he : bin e = none) (k : Fin (N.width e)) :
    label N bin perm m e k = none := by
  unfold label
  split
  · rfl
  · rename_i c hc
    cases he.symm.trans hc

private noncomputable def frozenOrder (e : N.Edge) (he : bin e = none) :
    Fin (N.width e) ≃o N.BandBits (label N bin perm m) e none where
  toFun k := ⟨k, frozen_label N bin perm m e he k⟩
  invFun k := k.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private theorem frozen_tail (e : N.Edge) (he : bin e = none) :
    (layout N bin perm m).width (e,none) = N.width e := by
  let E := (N.bandOrder (label N bin perm m) e none).toEquiv.trans (frozenOrder N bin perm m e he).symm.toEquiv
  simpa only [Fintype.card_fin] using Fintype.card_congr E

/-- Frozen width records agree with every actual reserved row, including empty direction rows. -/
theorem frozen_width (unusedBin : ℕ) (e : N.Edge) (he : bin e = none) (b : Band D) :
    (layout N bin perm m).width (e,b) = (frozenDescriptor N unusedBin e b).span := by
  cases b with
  | none => simpa [frozenDescriptor, CutDescriptor.span, overlapWidth, cutOffset] using frozen_tail N bin perm m e he
  | some z =>
    simp only [frozenDescriptor, Option.isNone_some, Bool.false_eq_true, ite_false, CutDescriptor.span,
      overlapWidth, cutOffset, Nat.min_zero, Nat.sub_self]
    by_contra hn
    let k : Fin ((layout N bin perm m).width (e,some z)) := ⟨0,Nat.pos_of_ne_zero hn⟩
    let u := N.bandOrder (label N bin perm m) e (some z) k
    cases (frozen_label N bin perm m e he u.val).symm.trans u.property

/-- The frozen tail reads the identical ordinal of the old cable. -/
theorem frozen_oldBit (e : N.Edge) (he : bin e = none) (k : Fin ((layout N bin perm m).width (e,none))) :
    (N.bandOrder (label N bin perm m) e none k).val.val = k.val := by
  let alt := (Fin.castOrderIso (frozen_tail N bin perm m e he)).trans (frozenOrder N bin perm m e he)
  exact congrArg (fun f : Fin ((layout N bin perm m).width (e,none)) ≃o
    N.BandBits (label N bin perm m) e none => (f k).val.val)
    (Subsingleton.elim (N.bandOrder (label N bin perm m) e none) alt)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSeedDescriptorEndpoints
section
/-!
# Names of the two endpoint records of a matched segment

The seed ID, direction and side identify the terminal. The old site name and
source/destination bit identify the retained slot. The two rows share the same
cable name, width and starting ordinal in the common terminal word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing

/-- Public fields identifying one endpoint of a matched piece. -/
structure EndpointRecord where
  /-- Cable descriptor, including its original local offset and common matched ordinal. -/
  wire : CutDescriptor
  /-- Public address of the seed. -/
  seedId : ℕ
  /-- Axis of the terminal pair. -/
  axis : ℕ
  /-- Which end of the old cable this row represents. -/
  source : Bool
  /-- Positive or negative crossing terminal. -/
  side : Bool
  /-- Public name of the retained endpoint's site. -/
  oldSite : ℕ

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ) (siteName : N.Site → ℕ) (positive : N.Edge → Bool)

/-- Serialize the actual old site, seed, direction, sign and interval at a single cut end. -/
noncomputable def endpointRecord (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)}) (source : Bool) : EndpointRecord :=
  ⟨descriptor N bin perm m binName e (some (d,true)), binName a, d.val, source,
    if source then positive e.val else !(positive e.val),
    siteName (if source then N.src e.val else N.dst e.val)⟩

/-- The actual cut slot to which one public endpoint record refers. -/
noncomputable def cutSlot (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)})
    (source : Bool) : (layout N bin perm m).CutPorts ((partition N bin perm m).part a) :=
  if source then .inl (prefixEdge N bin perm m a d e).val else .inr (prefixEdge N bin perm m a d e).val

/-- The public site name agrees with the old endpoint's actual attachment in the cut network. -/
theorem endpointRecord_attach (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)})
    (source : Bool) :
    let row := endpointRecord N bin perm m binName siteName positive a d e source
    siteName (((layout N bin perm m).cut ((partition N bin perm m).part a)).attach
      (.inr (cutSlot N bin perm m a d e source))) = row.oldSite := by
  cases source <;> rfl

/-- The axis and sign fields of the record agree with the bundle's actual terminal map. -/
theorem endpointRecord_terminal (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)})
    (source : Bool) :
    let row := endpointRecord N bin perm m binName siteName positive a d e source
    let terminal := (bundle N bin perm m positive a).terminal (cutSlot N bin perm m a d e source)
    (terminal.1.val, terminal.2) = (row.axis, row.side) := by
  cases source <;> rfl

/-- The record's terminal-side field and relative ordinal read the old source or destination
slot, even when the orientation flag reverses the pair of terminals. -/
theorem endpointRecord_gather (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)})
    (source : Bool) (s : Ports ((layout N bin perm m).cutWidths ((partition N bin perm m).part a)))
    (k : Fin ((layout N bin perm m).width (e.val,some (d,true)))) :
    let row := endpointRecord N bin perm m binName siteName positive a d e source
    let b := bundle N bin perm m positive a
    b.gather s (d, row.side) (b.order d ⟨prefixEdge N bin perm m a d e,k⟩) =
      if source then s (.inl (prefixEdge N bin perm m a d e).val) k
      else s (.inr (prefixEdge N bin perm m a d e).val) k := by
  let b := bundle N bin perm m positive a
  let z := (prefixEdge N bin perm m a d e).val
  cases source with
  | false =>
    have h := b.gather_order s z k (!(positive e.val))
    change b.gather s (d, !(positive e.val)) (b.order d ⟨⟨z,rfl⟩, k⟩) = s (.inr z) k
    change b.gather s (d, !(positive e.val)) (b.order d ⟨⟨z,rfl⟩, k⟩) = (if positive e.val = !(positive e.val) then s (.inl z) k else s (.inr z) k) at h
    cases hp : positive e.val <;> simpa only [hp, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      Bool.true_eq_false, ite_false] using h
  | true =>
    have h := b.gather_order s z k (positive e.val)
    change b.gather s (d, positive e.val) (b.order d ⟨⟨z,rfl⟩, k⟩) = s (.inl z) k
    change b.gather s (d, positive e.val) (b.order d ⟨⟨z,rfl⟩, k⟩) = (if positive e.val = positive e.val then s (.inl z) k else s (.inr z) k) at h
    simpa only [ite_true] using h

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSeedDescriptorBank
section
/-!
# Capacity of local bank slices for repeated interval records

A cable name identifies the record. Bit lookups use the bank addresses of
the owning cell. Restricting an existing rectangular port to any selected
interval preserves the cell's address bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing CellSparse

/-- Every copy and lane of a rectangular port lies in the given cell's local bit bank. -/
def FitsBank (capacity copies width : ℕ) (p : Port) : Prop :=
  ∀ copy < copies, ∀ lane < width, p.atBit copy lane < capacity

/-- A single upper-endpoint test suffices for a nonempty repeated, strided port. -/
theorem fitsBank_iff (capacity copies width : ℕ) (p : Port) :
    FitsBank capacity copies width p ↔ copies = 0 ∨ width = 0 ∨
      p.atBit (copies-1) (width-1) < capacity := by
  constructor
  · intro h
    by_cases hc : copies = 0
    · exact Or.inl hc
    by_cases hw : width = 0
    · exact Or.inr (Or.inl hw)
    exact Or.inr (Or.inr (h _ (by omega) _ (by omega)))
  · rintro (rfl | rfl | hend) copy hc lane hl
    · omega
    · omega
    · apply lt_of_le_of_lt _ hend
      unfold Port.atBit
      gcongr <;> omega

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Both sides of the sparse concatenation row stay in their owning cell's bank whenever the
original full cable port and the common terminal-word port fit there. -/
theorem concatRow_fits (binName : A → ℕ) (positive : N.Edge → Bool) (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)}) (capacity copies : ℕ) (old terminal : Port)
    (ho : FitsBank capacity copies (N.width e.val) old)
    (ht : FitsBank capacity copies (blocks N bin perm m a * m) terminal) :
    let desc := descriptor N bin perm m binName e (some (d,true))
    FitsBank capacity copies desc.span (desc.oldPort old) ∧
      FitsBank capacity copies desc.span (desc.terminalPort terminal) := by
  dsimp only
  have hw := descriptor_width N bin perm m binName e (some (d,true))
  constructor <;> intro copy hc lane hl
  · let k : Fin ((layout N bin perm m).width (e.val,some (d,true))) := ⟨lane,hl.trans_eq hw.symm⟩
    exact (oldPort_atBit N bin perm m binName e (some (d,true)) old copy k).trans_lt
      (ho copy hc _ (N.bandOrder (label N bin perm m) e.val (some (d,true)) k).val.isLt)
  · let k : Fin ((layout N bin perm m).width (e.val,some (d,true))) := ⟨lane,hl.trans_eq hw.symm⟩
    exact (terminalPort_atBit N bin perm m binName positive a d e terminal copy k).trans_lt
      (ht copy hc _ ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).isLt)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankHooks
section
/-! # Canonical hook words at a sewn terminal

A physical hook in the sewn layout already carries only the clipped interval.
Its local source index therefore starts at zero. At the gathered terminal the
interval starts at its public ordinal. Both orientation choices use that same
ordinal. The complete set of sparse rows forces every bit of the gathered word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open CellSparse Shortening Shortening.SeedIntervals Crossing
open scoped Classical

/-- Bind an already clipped physical hook to the common terminal word. -/
def directHook (desc : CutDescriptor) (hook gathered : Port) : Record :=
  .equal 1 desc.span hook (desc.terminalPort gathered)

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ) (siteName : N.Site → ℕ) (positive : N.Edge → Bool) (a : A)

private abbrev Old (d : Fin D) := {e : N.Edge // bin e = some (perm d a)}

private noncomputable abbrev W (d : Fin D) (e : Old N bin perm a d) := (layout N bin perm m).width (e.val,some (d,true))

/-- Every axis interval in the ordered matched bundle has its public old-cable preimage. -/
theorem prefixEdge_onto (d : Fin D) : Function.Surjective (prefixEdge N bin perm m a d) := by
  intro z
  have hbin := (bin_selected N bin perm m z.val).trans (by rw [z.property])
  refine ⟨⟨z.val.val.1,hbin⟩,Subtype.ext (Subtype.ext (Prod.ext rfl ?_))⟩
  have h := (Finset.mem_filter.mp z.val.property).2.1
  rw [z.property] at h
  exact h.symm

variable (s : Ports ((layout N bin perm m).cutWidths ((partition N bin perm m).part a)))

/-- The physical value on a specific retained source or destination hook. -/
noncomputable def hookBit (d : Fin D) (e : Old N bin perm a d) (source : Bool) (k : Fin (W N bin perm m a d e)) : Bool :=
  let z := (prefixEdge N bin perm m a d e).val
  if source then s (.inl z) k else s (.inr z) k

variable (hooks : ∀ d, Old N bin perm a d → Bool → Port) (terminal : Fin D × Bool → Port)
private theorem hook_interval_iff (d : Fin D) (e : Old N bin perm a d) (source : Bool)
    (boxes : List (List Factor)) (bank : ℕ → Bool)
    (hread : ∀ k, bank ((hooks d e source).atBit 0 k.val) = hookBit N bin perm m a s d e source k) :
    let B := bundle N bin perm m positive a
    let r := endpointRecord N bin perm m binName siteName positive a d e source
    (directHook r.wire (hooks d e source) (terminal (d,r.side))).Valid boxes bank ↔
        ∀ k : Fin (W N bin perm m a d e), let i := B.order d ⟨prefixEdge N bin perm m a d e,k⟩
          bank ((terminal (d,r.side)).atBit 0 i.val) = B.gather s (d,r.side) i := by
  intro B r
  have hw := descriptor_width N bin perm m binName e (some (d,true))
  have hslot (k : Fin (W N bin perm m a d e)) :=
    terminalPort_atBit N bin perm m binName positive a d e (terminal (d,r.side)) 0 k
  have hvalue (k : Fin (W N bin perm m a d e)) :=
    endpointRecord_gather N bin perm m binName siteName positive a d e source s k
  constructor
  · intro h k i
    exact (congrArg bank (hslot k)).symm.trans
      ((h 0 (by decide) k.val (k.isLt.trans_eq hw)).symm.trans
        ((hread k).trans (hvalue k).symm))
  · intro h copy hcopy k hk
    have hzero : copy = 0 := by omega
    subst copy
    let i : Fin (W N bin perm m a d e) := ⟨k,hk.trans_eq hw.symm⟩
    exact (hread i).trans ((hvalue i).symm.trans
      ((h i).symm.trans (congrArg bank (hslot i)).symm))


/-- Exactly the clipped rows owned by a specified terminal fix its gathered word;
the other cells' wire assignments can be chosen independently. -/
theorem directHooksOne_iff (t : Fin D × Bool) (boxes : List (List Factor)) (bank : ℕ → Bool)
    (hread : ∀ d e src, let r := endpointRecord N bin perm m binName siteName positive a d e src
      (d,r.side) = t → ∀ k, bank ((hooks d e src).atBit 0 k.val) = hookBit N bin perm m a s d e src k) :
    (∀ d e src, let r := endpointRecord N bin perm m binName siteName positive a d e src
      (d,r.side) = t → (directHook r.wire (hooks d e src) (terminal t)).Valid boxes bank) ↔
      ∀ k, bank ((terminal t).atBit 0 k.val) = (bundle N bin perm m positive a).gather s t k := by
  let B := bundle N bin perm m positive a
  obtain ⟨d,side⟩ := t
  constructor
  · intro h k
    obtain ⟨⟨z,i⟩,rfl⟩ := (B.order d).surjective k
    obtain ⟨e,rfl⟩ := prefixEdge_onto N bin perm m a d z
    have fromSide (src : Bool) (hs : (endpointRecord N bin perm m binName siteName positive a d e src).side = side) :
        bank ((terminal (d,side)).atBit 0 (B.order d ⟨prefixEdge N bin perm m a d e,i⟩).val) =
          B.gather s (d,side) (B.order d ⟨prefixEdge N bin perm m a d e,i⟩) := by
      have hpair := congrArg (Prod.mk d) hs
      have hi := hook_interval_iff N bin perm m binName siteName positive a s hooks terminal d e src boxes bank
        (hread d e src hpair)
      dsimp only at hi
      rw [hs] at hi
      exact hi.mp (h d e src hpair) i
    by_cases hs : positive e.val = side
    · exact fromSide true hs
    · have hn : (!(positive e.val)) = side := by cases he : positive e.val <;> cases side <;> simp_all
      exact fromSide false hn
  · intro h d' e src r he
    have hi := hook_interval_iff N bin perm m binName siteName positive a s hooks terminal d' e src boxes bank
      (hread d' e src he)
    dsimp only at hi
    change (directHook r.wire (hooks d' e src) (terminal (d',r.side))).Valid boxes bank ↔ _ at hi
    rw [he] at hi
    exact hi.mpr (fun _ => h _)

/-- In the assignment bank of each terminal's owning cell, the clipped-hook rows
recover the concatenated word at every public ordinal and both orientations. -/
theorem directHooksAt_iff
    (boxesAt : Fin D × Bool → List (List Factor)) (bankAt : Fin D × Bool → ℕ → Bool)
    (hread : ∀ d e source k, let r := endpointRecord N bin perm m binName siteName positive a d e source
      bankAt (d,r.side) ((hooks d e source).atBit 0 k.val) =
      hookBit N bin perm m a s d e source k) :
    (∀ d e source,
      let r := endpointRecord N bin perm m binName siteName positive a d e source
      (directHook r.wire (hooks d e source) (terminal (d,r.side))).Valid (boxesAt (d,r.side)) (bankAt (d,r.side))) ↔
      ∀ t k, bankAt t ((terminal t).atBit 0 k.val) = (bundle N bin perm m positive a).gather s t k := by
  let B := bundle N bin perm m positive a
  have one (d : Fin D) (e : Old N bin perm a d) (source : Bool) :=
    let r := endpointRecord N bin perm m binName siteName positive a d e source
    hook_interval_iff N bin perm m binName siteName positive a s hooks terminal d e source
      (boxesAt (d,r.side)) (bankAt (d,r.side)) (fun k => hread d e source k)
  constructor
  · intro h ⟨d,side⟩ k
    obtain ⟨⟨z,t⟩,rfl⟩ := (B.order d).surjective k
    obtain ⟨e,rfl⟩ := prefixEdge_onto N bin perm m a d z
    by_cases hs : positive e.val = side
    · exact hs ▸ (one d e true).mp (h d e true) t
    · have hn : (!(positive e.val)) = side := by
        cases he : positive e.val <;> cases side <;> simp_all
      exact hn ▸ (one d e false).mp (h d e false) t
  · intro h d e source
    exact (one d e source).mpr (fun _ => h _ _)

variable (boxes : List (List Factor)) (bank : ℕ → Bool)

/-- All the physical clipped-hook rows are valid exactly when the bank's gathered
terminal words agree with the bundle's true concatenation, at every public ordinal. -/
theorem directHooks_iff
    (hread : ∀ d e source k, bank ((hooks d e source).atBit 0 k.val) =
      hookBit N bin perm m a s d e source k) :
    (∀ d e source,
      let r := endpointRecord N bin perm m binName siteName positive a d e source
      (directHook r.wire (hooks d e source) (terminal (d,r.side))).Valid boxes bank) ↔
      ∀ t k, bank ((terminal t).atBit 0 k.val) = (bundle N bin perm m positive a).gather s t k :=
  directHooksAt_iff N bin perm m binName siteName positive a s hooks terminal (fun _ => boxes) (fun _ => bank) hread

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCanonicalChart
section
/-!
# Choosing canonical representatives for occupied crossing bins

The seed bin itself can be empty in the moved pack. If any selected bin
`A_j b` contains a unit segment, involutivity of its signed flip nevertheless
provides a unit representative of `b` in the same center window. The choice
therefore works at every matched slot. Unoccupied seeds can use a fixed
fallback point and unit direction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Epoch Crossing Set
open scoped Classical

variable {D : ℕ}

/-- A public seed's actual signed endpoint, with the negative port denoted by `true`. -/
noncomputable def endpoint (c : HyperbolicHost (Cube D)) (v : Direction D ℂ) (s : ℝ) (neg : Bool) :=
  shiftTo c (productLine (if neg then -v else v) s)

/-- Finite relative tests and canonical seed sites at one scale and speed class. -/
structure BinChart (D : ℕ) (window : Set (HyperbolicHost (Cube D))) (s η : ℝ) where
  /-- Number of relative bin names. -/
  bins : ℕ
  /-- Actual bin test, evaluated on a center and its whole product direction. -/
  code : HyperbolicHost (Cube D) × Direction D ℂ → Fin bins
  /-- Direction action on the finite names. -/
  perm : Fin D → Equiv.Perm (Fin bins)
  /-- This code transforms under the actual signed axis maps. -/
  equivariant : ∀ j c v, code (c,signedFlip j v) = perm j (code (c,v))
  /-- Chosen center for every seed. -/
  center : Fin bins → HyperbolicHost (Cube D)
  /-- Chosen unit direction giving all the perpendicular axes at once. -/
  vector : Fin bins → Direction D ℂ
  /-- Each chosen direction has unit norm. -/
  unit : ∀ b, ‖vector b‖ = 1
  /-- Each slot in a matched direction has the correct signed terminal tolerance. -/
  close : ∀ b j, ∀ c ∈ window, ∀ v : Direction D ℂ, ‖v‖ = 1 → code (c,v) = perm j b →
    ∀ sign, dist (endpoint c v s sign) (endpoint (center b) (signedFlip j (vector b)) s sign) ≤ η*s

/-- The physical Euclidean gadget is embedded along the perpendicular signed-flip axes. -/
noncomputable def BinChart.seed {window : Set (HyperbolicHost (Cube D))} {s η : ℝ}
    (C : BinChart D window s η) (b : Fin C.bins) : SeedChart (Cube D) D :=
  ⟨s,crossingAxes (C.vector b) (C.unit b),C.center b⟩

/-- The terminal positions of the actual gadget are the two signed geodesic endpoints. -/
theorem BinChart.terminal_eq {window : Set (HyperbolicHost (Cube D))} {s η : ℝ}
    (C : BinChart D window s η) (b : Fin C.bins) (j : Fin D) (neg : Bool) :
    (C.seed b).atTerminal (j,neg) = endpoint (C.center b) (signedFlip j (C.vector b)) s neg := by
  cases neg <;> simp [SeedChart.atTerminal,BinChart.seed,antipodalPosition,endpoint,crossingAxes_axis]

/-- Canonical representatives exist at every sufficiently short scale, with the
Haar-null frontier and invariant masses of the same tests used in the motion law. -/
theorem exists_binChart_subset {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Ioc (0:ℝ) h, ∀ (position : MeasureTheory.Measure (HyperbolicHost (Cube D)))
      [MeasureTheory.SFinite position] (speed : Cube D → ℝ)
      (window : Set (HyperbolicHost (Cube D))), IsCompact window →
      ∀ (allowed : Set (HyperbolicHost (Cube D))), allowed ⊆ window →
      ∀ (c₀ : HyperbolicHost (Cube D)) (u₀ : Direction D ℂ), ‖u₀‖ = 1 →
      ∃ C : BinChart D allowed s η,
        (∀ b, C.center b ∈ allowed ∨ C.center b = c₀) ∧
        (∀ b, MeasurableSet (C.code ⁻¹' {b}) ∧
          configurationLaw position speed (frontier (C.code ⁻¹' {b})) = 0) ∧
        (∀ j b, configurationLaw position speed (C.code ⁻¹' {C.perm j b}) =
          configurationLaw position speed (C.code ⁻¹' {b})) := by
  obtain ⟨h,hh,hbins⟩ := canonical_crossing_bins (D := D) hη
  refine ⟨h,hh,?_⟩
  intro s hs pos inst speed window hwin allowed hal c₀ u₀ hu₀
  obtain ⟨n,code,A,ha,hnull,hinv,_,hnear⟩ := hbins s hs pos speed hwin
  let good (b : Fin n) (x : HyperbolicHost (Cube D) × Direction D ℂ) :=
    x.1 ∈ allowed ∧ ‖x.2‖ = 1 ∧ code x = b
  let rep (b : Fin n) := if H : ∃ x, good b x then H.choose else (c₀,u₀)
  have hrs (b : Fin n) (H : ∃ x, good b x) : good b (rep b) := by simpa only [rep,dite_eq_left H] using H.choose_spec
  have hu (b : Fin n) : ‖(rep b).2‖ = 1 := by
    by_cases H : ∃ x, good b x
    · exact (hrs b H).2.1
    · simpa only [rep,dite_eq_right H] using hu₀
  refine ⟨⟨n,code,A,ha,fun b => (rep b).1,fun b => (rep b).2,hu,?_⟩,?_,hnull,hinv⟩
  swap
  · intro b
    by_cases H : ∃ x, good b x
    · exact Or.inl (hrs b H).1
    · exact Or.inr (by simp only [rep,dite_eq_right H])
  intro b j c hc v hv hcode sign
  have hx : code (c,signedFlip j v) = b := by
    apply (A j).injective
    rw [← ha, signedFlip_involutive]
    exact hcode
  have hr := hrs b ⟨(c,signedFlip j v),hc,(signedFlip_orthonormal v hv).1 j,hx⟩
  have hsame : code (c,v) = code ((rep b).1,signedFlip j (rep b).2) := by rw [ha,hr.2.2,hcode]
  have hterminal := hnear c (hal hc) (rep b).1 (hal hr.1) v (signedFlip j (rep b).2) hv.le
    ((signedFlip_orthonormal _ (hu b)).1 j).le hsame (!sign)
  cases sign <;> exact hterminal

/-- Canonical charts for the full compact center window. -/
theorem exists_binChart {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Ioc (0:ℝ) h, ∀ (position : MeasureTheory.Measure (HyperbolicHost (Cube D)))
      [MeasureTheory.SFinite position] (speed : Cube D → ℝ)
      (window : Set (HyperbolicHost (Cube D))), IsCompact window →
      ∀ (u₀ : Direction D ℂ), ‖u₀‖ = 1 →
      ∃ C : BinChart D window s η,
        (∀ b, MeasurableSet (C.code ⁻¹' {b}) ∧
          configurationLaw position speed (frontier (C.code ⁻¹' {b})) = 0) ∧
        (∀ j b, configurationLaw position speed (C.code ⁻¹' {C.perm j b}) =
          configurationLaw position speed (C.code ⁻¹' {b})) := by
  obtain ⟨h,hh,hbin⟩ := exists_binChart_subset (D := D) hη
  refine ⟨h,hh,?_⟩
  intro s hs pos inst speed window hwin u₀ hu₀
  obtain ⟨C,_,hreg,hinv⟩ := hbin s hs pos speed window hwin window Subset.rfl
    (WithLp.toLp 2 (fun _ => UpperHalfPlane.I)) u₀ hu₀
  exact ⟨C,hreg,hinv⟩

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateRepresentation
section
/-!
# Ordinary finite-alphabet multitapes in the private stack interpreter

All bit tracks of a tape share its head movement. Every finite alphabet admits
a fixed-width encoding whose blank is all zero. The width and number of tapes
are constants of a private routine, independent of its input and clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTape

variable {Q Γ : Type*} {m g d : ℕ}

/-- Finite-width symbol encoding with the correct implicit symbol past either end. -/
structure Alphabet (Γ : Type*) (g : ℕ) where
  /-- Blank symbol beyond the visited cells. -/
  blank : Γ
  /-- Injective fixed-width representation. -/
  bits : Γ ↪ (Fin g → Bool)
  /-- Empty bit stacks give the native blank symbol. -/
  blank_bits : bits blank = fun _ => false

/-- A one-hot track encoding with the blank assigned the all-zero word. -/
noncomputable def Alphabet.ofFintype [Fintype Γ] (blank : Γ) : Alphabet Γ (Fintype.card Γ) := by
  classical
  let e := Fintype.equivFin Γ
  let f (x : Γ) (i : Fin (Fintype.card Γ)) := decide (x ≠ blank ∧ e x = i)
  refine ⟨blank, ⟨f, ?_⟩, ?_⟩
  · intro x y h
    by_contra hxy
    by_cases hx : x = blank
    · have hy : y ≠ blank := by rintro rfl; exact hxy hx
      have h' := congrFun h (e y)
      simp [f, hx, hy] at h'
    · have h' := congrFun h (e x)
      have hyx : e y ≠ e x := fun he => hxy (e.injective he).symm
      simp [f, hx, hyx] at h'
  · funext i; simp [f]

/-- Decode a symbol in the fixed control, treating an unused bit pattern as blank. -/
noncomputable def Alphabet.read (a : Alphabet Γ g) (b : Fin g → Bool) : Γ :=
  open Classical in if h : ∃ x, a.bits x = b then h.choose else a.blank

/-- The decoded head of an encoded tape has exactly the original symbol. -/
theorem Alphabet.read_bits (a : Alphabet Γ g) (x : Γ) : a.read (a.bits x) = x := by
  unfold Alphabet.read
  split
  · rename_i h; exact a.bits.injective h.choose_spec
  · rename_i h; exact (h ⟨x, rfl⟩).elim

/-- Ordinary two-sided tape with an arbitrary symbol type. -/
structure SymbolTape (Γ : Type*) where
  /-- Nearest left neighbor first. -/
  left : List Γ
  /-- The scanned symbol. -/
  head : Γ
  /-- Nearest right neighbor first. -/
  right : List Γ

/-- Simultaneous write and stay/left/right transition at a native tape. -/
def SymbolTape.move (t : SymbolTape Γ) (blank write : Γ) : Option Bool → SymbolTape Γ
  | none => { t with head := write }
  | some false => ⟨t.left.tail, t.left.head?.getD blank, write :: t.right⟩
  | some true => ⟨write :: t.left, t.right.head?.getD blank, t.right.tail⟩

/-- One bit plane of a symbol tape. -/
def SymbolTape.track (t : SymbolTape Γ) (a : Alphabet Γ g) (j : Fin g) : Track :=
  ⟨t.left.map (fun x => a.bits x j), a.bits t.head j, t.right.map (fun x => a.bits x j)⟩

/-- Each synchronized bit-track move implements the exact symbol-tape move, including
when the first step enters previously unvisited blank cells. -/
theorem SymbolTape.track_move (t : SymbolTape Γ) (a : Alphabet Γ g) (j : Fin g)
    (write : Γ) (dir : Option Bool) :
    (t.move a.blank write dir).track a j = (t.track a j).move (a.bits write j) dir := by
  rcases t with ⟨l, x, r⟩
  cases dir with
  | none => rfl
  | some dir =>
    cases dir <;> cases l <;> cases r <;> simp [SymbolTape.move, SymbolTape.track, Track.move, a.blank_bits]

/-- A finite native transition on `m` symbol tapes. -/
structure TapeCommand (Q Γ : Type*) (m : ℕ) where
  /-- Next machine state. -/
  next : Q
  /-- Symbols written in parallel. -/
  write : Fin m → Γ
  /-- Directions assigned to the tapes. -/
  direction : Fin m → Option Bool

/-- One native simultaneous multitape step. -/
def TapeCommand.apply (cmd : TapeCommand Q Γ m) (blank : Γ) (ts : Fin m → SymbolTape Γ) :
    Fin m → SymbolTape Γ := fun i => (ts i).move blank (cmd.write i) (cmd.direction i)

/-- Synchronize all bit tracks of each tape while writing its new symbol. -/
def TapeCommand.tracks (c : TapeCommand Q Γ m) (a : Alphabet Γ g) : Command Q (m*g) :=
  ⟨c.next, fun j => a.bits (c.write (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2,
    fun j => c.direction (finProdFinEquiv.symm j).1⟩

/-- Flatten tape and bit coordinates into the interpreter's fixed finite track set. -/
def tracks (a : Alphabet Γ g) (ts : Fin m → SymbolTape Γ) : Fin (m*g) → Track :=
  fun j => (ts (finProdFinEquiv.symm j).1).track a (finProdFinEquiv.symm j).2

/-- Applying the compiled parallel movement commutes with encoding. -/
theorem tracks_apply (a : Alphabet Γ g) (c : TapeCommand Q Γ m) (ts : Fin m → SymbolTape Γ) :
    (c.tracks a).apply (tracks a ts) = tracks a (c.apply a.blank ts) := by
  funext j
  exact (SymbolTape.track_move ..).symm

/-- Native table choices on the entire tuple of scanned symbols. -/
inductive TapeChoice (Q Γ : Type*) (m : ℕ) where
  | halt (accept negative : Bool)
  | one (cmd : TapeCommand Q Γ m)
  | two (low high : TapeCommand Q Γ m)

/-- Fixed finite-state, finite-alphabet multitape transition table. -/
abbrev TapeTable (Q Γ : Type*) (m : ℕ) := Q → (Fin m → Γ) → TapeChoice Q Γ m

/-- The table after compiling symbols into fixed bit tracks. -/
noncomputable def trackTable (a : Alphabet Γ g) (P : TapeTable Q Γ m) : Table Q (m*g) := fun q h =>
  match P q (fun i => a.read (fun j => h (finProdFinEquiv (i,j)))) with
  | .halt accept sign => .halt accept sign
  | .one c => .one (c.tracks a)
  | .two l r => .two (l.tracks a) (r.tracks a)

/-- Signed multiplicity of the finite-alphabet native paths. -/
def tapePaths (P : TapeTable Q Γ m) (blank : Γ) : ℕ → Q → (Fin m → SymbolTape Γ) → ℤ
  | 0, _, _ => 0
  | t+1, q, ts => match P q (fun i => (ts i).head) with
    | .halt accept sign => TeamTape.haltWeight accept sign
    | .one c => tapePaths P blank t c.next (c.apply blank ts)
    | .two l r => tapePaths P blank t l.next (l.apply blank ts) +
        tapePaths P blank t r.next (r.apply blank ts)

/-- The bit-track simulation preserves every signed accepting multiplicity and its clock. -/
theorem track_paths (a : Alphabet Γ g) (P : TapeTable Q Γ m) (fuel : ℕ)
    (q : Q) (ts : Fin m → SymbolTape Γ) :
    paths (trackTable a P) fuel q (tracks a ts) = tapePaths P a.blank fuel q ts := by
  induction fuel generalizing q ts with
  | zero => rfl
  | succ n ih =>
    have he : (fun i : Fin m => a.read (fun j => heads (tracks a ts) (finProdFinEquiv (i,j)))) =
        (fun i => (ts i).head) := by
      funext i
      simpa only [heads, tracks, Equiv.symm_apply_apply, SymbolTape.track] using a.read_bits (ts i).head
    rw [paths, tapePaths]
    unfold trackTable
    rw [he]
    cases P q (fun i => (ts i).head) with
    | halt => rfl
    | one c =>
      change paths (trackTable a P) n c.next ((c.tracks a).apply (tracks a ts)) = _
      rw [tracks_apply, ih]
    | two l r =>
      change paths (trackTable a P) n l.next ((l.tracks a).apply (tracks a ts)) +
        paths (trackTable a P) n r.next ((r.tracks a).apply (tracks a ts)) = _
      rw [tracks_apply, tracks_apply, ih, ih]

/-- Arbitrary binary input is placed on the selected tape, with its first cell scanned.
All other tapes start blank. -/
def input (blank : Γ) (digit : Bool → Γ) (inputTape : Fin m) (bs : List Bool) : Fin m → SymbolTape Γ :=
  fun i => if i = inputTape then ⟨[], (bs.map digit).head?.getD blank, (bs.map digit).tail⟩
    else ⟨[], blank, []⟩

/-- Total number of occupied unbounded bit-stack cells. -/
def cells (t : Fin d → Track) : ℕ := ∑ j, ((t j).left.length + (t j).right.length)

/-- The total length of all private bit stacks is exactly the occupied-cell count. -/
theorem bank_cells (t : Fin d → Track) : (∑ i : Port d, (bank t i).length) = cells t := by
  rw [Fintype.sum_prod_type]
  simp [cells, bank, Nat.add_comm]

/-- One native transition adds at most one occupied cell on each track. -/
theorem cells_apply_le (c : Command Q d) (t : Fin d → Track) : cells (c.apply t) ≤ cells t + d := by
  calc
    _ ≤ ∑ j, (((t j).left.length + (t j).right.length) + 1) := by
      apply Finset.sum_le_sum
      intro j _
      cases h : c.direction j with
      | none => simp [Command.apply, h, Track.move]
      | some dir =>
        cases dir <;> simp [Command.apply, h, Track.move] <;> omega
    _ = _ := by simp [cells, Finset.sum_add_distrib]

/-- The binary input occupies at most its length times the fixed symbol width. -/
theorem input_cells_le (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool) :
    cells (tracks a (input a.blank digit i bs)) ≤ bs.length * g := by
  unfold cells tracks
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun z : Fin m × Fin g =>
    ((input a.blank digit i bs z.1).track a z.2).left.length +
      ((input a.blank digit i bs z.1).track a z.2).right.length) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ j : Fin m, ∑ _ : Fin g, if j = i then bs.length else 0 := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      by_cases he : j = i <;> simp [input, SymbolTape.track, he]
    _ = _ := by simp [Nat.mul_comm]

end TeamPrivateTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateInput
section
/-! # Loading a binary string onto the input tape of a private machine

The first pop supplies the scanned symbol. The loader reverses the remaining bits onto
scratch, then pops them in reverse order and pushes each digit onto the input tape's right
bit stacks. The two passes restore the original order and empty the scratch stack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateInput

open VPVNP.RAMTape TeamPrivateTape

variable {g m : ℕ} {Γ R : Type*}

/-- Ports touched by the input loader. Each lane is one right-neighbor stack. -/
inductive Port (g : ℕ)
  /-- Unconsumed binary input, first bit at the top. -/
  | raw
  /-- Holds the reversed tail while the loader fills the output lanes. -/
  | scratch
  /-- Right-neighbor bits of one symbol track of the selected input tape. -/
  | lane (j : Fin g)
  deriving DecidableEq, Fintype

/-- The first digit, the digit being distributed, and the bounded lane cursor are finite. -/
inductive State (g : ℕ)
  /-- Pop the initial scanned digit, including the empty-input case. -/
  | start
  /-- Read the next bit of the tail. -/
  | reverse (head : Option Bool)
  /-- Save one tail bit on the reversal stack. -/
  | stash (head : Option Bool) (b : Bool)
  /-- Read the next bit from the reversed tail. -/
  | take (head : Option Bool)
  /-- Push the encoded digit onto the remaining symbol tracks. -/
  | spread (head : Option Bool) (b : Bool) (j : Fin (g+1))
  /-- Return the original first digit to the simulator. -/
  | done (head : Option Bool)
  deriving Fintype

/-- Fixed elementary instructions for any binary-to-symbol encoding. -/
def code (enc : Bool → Fin g → Bool) : StackCode (Port g) (State g)
  | .start => .pop .raw .reverse
  | .reverse h => .pop .raw fun b => b.elim (.take h) (.stash h)
  | .stash h b => .push .scratch b (.reverse h)
  | .take h => .pop .scratch fun b => b.elim (.done h) (fun x => .spread h x 0)
  | .spread h b j => if hj : j.val < g then
      .push (.lane ⟨j.val, hj⟩) (enc b ⟨j.val, hj⟩) (.spread h b (⟨j.val, hj⟩ : Fin g).succ)
    else .goto (.take h)
  | .done _ => .halt false

/-- Raw stack, reversal scratch, and the right neighbors in each bit plane. -/
def store (raw scratch : List Bool) (lanes : Fin g → List Bool) : Stacks (Port g)
  | .raw => raw
  | .scratch => scratch
  | .lane j => lanes j

private theorem setRaw (x y : List Bool) (z : Fin g → List Bool) (w : List Bool) :
    Function.update (store x y z) .raw w = store w y z := by
  funext j; cases j <;> simp [store]

private theorem setScratch (x y : List Bool) (z : Fin g → List Bool) (w : List Bool) :
    Function.update (store x y z) .scratch w = store x w z := by
  funext j; cases j <;> simp [store]

private theorem setLane (x y : List Bool) (z : Fin g → List Bool) (i : Fin g) (w : List Bool) :
    Function.update (store x y z) (.lane i) w = store x y (Function.update z i w) := by
  funext j
  cases j with
  | raw | scratch => simp [store]
  | lane j => by_cases he : j = i <;> simp [store, he]

variable (enc : Bool → Fin g → Bool) (h : Option Bool)

private theorem reverse_run (xs acc : List Bool) (z : Fin g → List Bool) :
    StackRuns (code enc) (2*xs.length+1) (.reverse h) (store xs acc z)
      (.take h) (store [] (xs.reverse ++ acc) z) := by
  induction xs generalizing acc with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_nil, Option.elim_none, List.tail_nil, List.reverse_nil,
      List.nil_append, setRaw]
    exact .nil ..
  | cons b xs ih =>
    rw [List.length_cons, Nat.mul_succ, show 2*xs.length+2+1 = (2*xs.length+1)+1+1 by omega]
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_cons, Option.elim_some, List.tail_cons, setRaw]
    refine .cons (.push rfl) ?_
    simpa only [store, setScratch, List.reverse_cons, List.append_assoc, List.singleton_append]
      using ih (b :: acc)

private def filledLanes (b : Bool) (z : Fin g → List Bool) (n : ℕ) (j : Fin g) : List Bool :=
  if j.val < n then enc b j :: z j else z j

private theorem spread_run (b : Bool) (scratch : List Bool) (z : Fin g → List Bool)
    (n : ℕ) (i : Fin (g+1)) (hn : i.val + n = g) :
    StackRuns (code enc) (n+1) (.spread h b i) (store [] scratch (filledLanes enc b z i.val))
      (.take h) (store [] scratch (fun j => enc b j :: z j)) := by
  induction n generalizing i with
  | zero =>
    have hi : i.val = g := by omega
    have hz : filledLanes enc b z i.val = fun j => enc b j :: z j := by
      funext j; simp [filledLanes, hi, j.isLt]
    rw [hz]
    exact .cons (.goto (by simp [code, hi])) (.nil ..)
  | succ n ih =>
    let j : Fin g := ⟨i.val, by omega⟩
    have hc : code enc (.spread h b i) = .push (.lane j) (enc b j) (.spread h b j.succ) := by
      simp [code, j.isLt, j]
    have hz : Function.update (filledLanes enc b z i.val) j (enc b j :: filledLanes enc b z i.val j) =
        filledLanes enc b z j.succ.val := by
      funext l
      by_cases hl : l = j
      · subst l; simp [filledLanes, j]
      · have hd : l.val ≠ i.val := fun he => hl (Fin.ext he)
        have he : l.val < i.val+1 ↔ l.val < i.val := by omega
        simp [filledLanes, hl, j, he]
    refine .cons (.push hc) ?_
    rw [setLane]
    simp only [store]
    rw [hz]
    exact ih j.succ (by dsimp [j]; omega)

private theorem take_run (xs : List Bool) (z : Fin g → List Bool) :
    StackRuns (code enc) ((g+2)*xs.length+1) (.take h) (store [] xs z)
      (.done h) (store [] [] (fun j => (xs.map (fun b => enc b j)).reverse ++ z j)) := by
  induction xs generalizing z with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_nil, List.tail_nil, Option.elim_none, setScratch,
      List.map_nil, List.reverse_nil, List.nil_append]
    exact .nil ..
  | cons b xs ih =>
    have hs := spread_run enc h b xs z g 0 (by simp)
    have hz : filledLanes enc b z 0 = z := by funext j; simp [filledLanes]
    rw [Fin.val_zero, hz] at hs
    have hr := hs.trans (ih (fun j => enc b j :: z j))
    rw [List.length_cons, Nat.mul_succ, show (g+2)*xs.length+(g+2)+1 =
      (g+1 + ((g+2)*xs.length+1))+1 by omega]
    refine .cons (.pop rfl) ?_
    simpa only [store, List.head?_cons, List.tail_cons, Option.elim_some, setScratch,
      List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using hr

/-- Exact loading time, valid also for an empty input or zero symbol tracks. -/
def steps (g : ℕ) (bs : List Bool) : ℕ := (g+4)*bs.tail.length+3

/-- The first bit is retained in control and all remaining bits occur in their original order
in every lane. Both unbounded auxiliary stacks are empty on return. -/
theorem runs (bs : List Bool) :
    StackRuns (code enc) (steps g bs) .start (store bs [] (fun _ => []))
      (.done bs.head?) (store [] [] (fun j => bs.tail.map (fun b => enc b j))) := by
  have r := reverse_run enc bs.head? bs.tail [] (fun _ => [])
  have t := take_run enc bs.head? bs.tail.reverse (fun _ => [])
  simp only [List.append_nil, List.length_reverse, List.map_reverse, List.reverse_reverse] at r t
  have he : steps g bs = ((2*bs.tail.length+1)+((g+2)*bs.tail.length+1))+1 := by
    unfold steps; ring
  rw [he]
  refine .cons (.pop rfl) ?_
  simpa only [store, setRaw] using r.trans t

/-- Raw and scratch stacks alongside the full bank of native tape bit tracks. -/
abbrev NativePort (m g : ℕ) := Bool ⊕ TeamPrivateTape.Port (m*g)

/-- Install the loader's output lanes as the selected tape's right-neighbor stacks. -/
def ports (i : Fin m) : Port g → NativePort m g
  | .raw => .inl false
  | .scratch => .inl true
  | .lane j => .inr (finProdFinEquiv (i,j), true)

/-- Every stack used by the loader has a distinct physical port. -/
theorem ports_injective (i : Fin m) : Function.Injective (ports (g := g) i) := by
  intro p q h
  cases p <;> cases q <;> simp_all [ports]

/-- Before loading, only the raw binary input port is occupied. -/
def initial (bs : List Bool) : Stacks (NativePort m g) :=
  Sum.elim (fun b => if b then [] else bs) (fun _ => [])

/-- The native simulator sees its prescribed tape bank, with both loader auxiliaries empty. -/
def loaded (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool) :
    Stacks (NativePort m g) := Sum.elim (fun _ => []) (bank (tracks a (input a.blank digit i bs)))

/-- Fixed lookup of the initial scanned bits from the first pop of the input stack. -/
def headBits (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (b : Option Bool) :
    Fin (m*g) → Bool := fun j =>
  let p := finProdFinEquiv.symm j
  if p.1 = i then a.bits ((b.map digit).getD a.blank) p.2 else false

/-- Initial head bits agree with the native tape input, including its empty case. -/
theorem headBits_eq (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool) :
    headBits a digit i bs.head? = heads (tracks a (input a.blank digit i bs)) := by
  funext j
  obtain ⟨⟨t, k⟩, rfl⟩ := finProdFinEquiv.surjective j
  by_cases he : t = i <;>
    simp [headBits, heads, tracks, input, SymbolTape.track, he, a.blank_bits, List.head?_map]

/-- Replace the return for each possible first pop by the caller's simulator entry for
the corresponding native tuple of scanned bits. -/
def withHead (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (label : State g → R)
    (entry : (Fin (m*g) → Bool) → R) : State g → R
  | .done h => entry (headBits a digit i h)
  | q => label q

private theorem loaded_at (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool)
    (j : Port g) :
    loaded a digit i bs (ports i j) =
      store [] [] (fun k => bs.tail.map (fun b => a.bits (digit b) k)) j := by
  cases j with
  | raw | scratch => rfl
  | lane k =>
    cases bs <;> simp [loaded, ports, store, bank, tracks, input, SymbolTape.track, List.map_map,
      Function.comp_def]

private theorem loaded_outside (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool)
    (p : NativePort m g) (hp : ∀ j, ports i j ≠ p) :
    loaded a digit i bs p = initial bs p := by
  rcases p with (b | ⟨k, side⟩)
  · cases b
    · exact (hp .raw rfl).elim
    · rfl
  · obtain ⟨⟨t, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    by_cases ht : t = i
    · subst t
      cases side
      · simp [loaded, initial, bank, tracks, input, SymbolTape.track]
      · exact (hp (.lane j) rfl).elim
    · cases side <;> simp [loaded, initial, bank, tracks, input, SymbolTape.track, ht]

/-- Link the loader to an arbitrary native simulator entry. On every raw binary string its
deterministic run prepares exactly the native input tapes and scanned bits in linear time. -/
theorem native_runs (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool)
    (target : StackCode (NativePort m g) R) (label : State g → R)
    (entry : (Fin (m*g) → Bool) → R)
    (rows : ∀ q, ((code (fun b => a.bits (digit b))) q).returns = false →
      target (withHead a digit i label entry q) =
        ((code (fun b => a.bits (digit b))) q).rename (ports i) (withHead a digit i label entry)) :
    StackRuns target (steps g bs) (label .start) (initial bs)
      (entry (heads (tracks a (input a.blank digit i bs)))) (loaded a digit i bs) := by
  have r := (runs (fun b => a.bits (digit b)) bs).lift (ports i) (ports_injective i)
    (withHead a digit i label entry) (initial bs) rows
  have hin (p : Port g) : initial bs (ports i p) = store bs [] (fun _ => []) p := by
    cases p <;> rfl
  rw [installStacks_eq (ports_injective i) _ _ hin, installStacks_frame (ports_injective i)
    (loaded_at a digit i bs) (loaded_outside a digit i bs)] at r
  simpa only [withHead, headBits_eq] using r

end TeamPrivateInput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateFragment
section
/-!
# Linking a private multitape call to the processor validator

The outer finite control designates a continuation for each of the three returned
weights. A native branch uses exactly one bit on its choice tape. Movement of
the bit planes and cleanup of every private work stack are deterministic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateFragment

open VPVNP.RAMTape TeamPrivateTape

variable {K R : Type} {Q : Type*} {d : ℕ}

/-- A path with its exact list of binary choices. Its natural index counts continuing
transitions, and the result records the sign on the terminal (or zero on rejection). -/
inductive Run (P : Table Q d) : ℕ → Q → (Fin d → Track) → List Bool → Option Bool →
    (Fin d → Track) → Prop
  | stop {q t accept neg} (h : P q (heads t) = .halt accept neg) :
    Run P 0 q t [] (if accept then some neg else none) t
  | one {q t c n bs out u} (h : P q (heads t) = .one c) (rest : Run P n c.next (c.apply t) bs out u) :
    Run P (n+1) q t bs out u
  | two {q t l r n bs out u} (b : Bool) (h : P q (heads t) = .two l r)
    (rest : let c := if b then r else l; Run P n c.next (c.apply t) bs out u) :
    Run P (n+1) q t (b :: bs) out u

/-- Space along a native path grows by at most one cell per track per transition. -/
theorem Run.cells_le {P : Table Q d} {n q t bs out u} (run : Run P n q t bs out u) :
    cells u ≤ cells t + n * d := by
  induction run with
  | stop => simp
  | @one q t c n bs out u _ _ ih =>
    have := cells_apply_le c t
    exact ih.trans (by rw [Nat.succ_mul]; omega)
  | @two q t l r n bs out u b _ _ ih =>
    have := cells_apply_le (if b then r else l) t
    exact ih.trans (by rw [Nat.succ_mul]; omega)

/-- An auxiliary deterministic replay of a stack code on a supplied list of choice bits.
Ordinary instructions preserve the entire list and a binary row consumes its head. -/
def replay (C : StackCode K R) : StackCode K (R × List Bool)
  | (q, bs) => match C q with
    | .choose l r => match bs with
      | [] => .halt false
      | b :: tail => .goto ((if b then r else l), tail)
    | op => op.rename id (fun q' => (q', bs))

/-- Lifting a deterministic stack segment to replay leaves all choice bits untouched. -/
theorem replay_segment [DecidableEq K] {C : StackCode K R} {n q s q' s'}
    (run : StackRuns C n q s q' s') (bs : List Bool) :
    StackRuns (replay C) n (q, bs) s (q', bs) s' := by
  induction run with
  | nil => exact .nil ..
  | cons step _ ih =>
    cases step with
    | push h => exact .cons (.push (by simp [replay, h])) ih
    | @pop k f h => exact .cons (.pop (k := k) (f := fun b => (f b, bs)) (by simp [replay, h, Function.comp_def])) ih
    | goto h => exact .cons (.goto (by simp [replay, h])) ih

/-- Named fragment labels, including separate cleanup controls for the three possible returns. -/
abbrev Label (Q : Type*) (d : ℕ) := State Q d ⊕ (Option Bool × (TeamPrivateCleanup.all (Port d)).State)

/-- Install the private code at caller labels. Every halt first jumps into cleanup and
resumes at the caller's continuation for that sign. -/
noncomputable def rows (P : Table Q d) (ports : Port d → K) (label : Label Q d → R)
    (resume : Option Bool → R) : Label Q d → StackOp K R
  | .inl q => match code P q with
    | .halt accept => .goto (label (.inr (if accept then some (negative P q) else none,
        (TeamPrivateCleanup.all (Port d)).body.entry)))
    | op => op.rename ports (label ∘ Sum.inl)
  | .inr (out, z) => ((TeamPrivateCleanup.all (Port d)).body.code z).rename ports
      (fun next => next.elim (resume out) (fun z' => label (.inr (out, z'))))

/-- Entry label of the installed routine with the prescribed initial scanned symbols. -/
def entry (label : Label Q d → R) (start : Q) (t : Fin d → Track) : R :=
  label (.inl (.ready start (heads t)))

private theorem install_twice (ports : Port d → K) (hp : Function.Injective ports)
    (base : Stacks K) (s u : Stacks (Port d)) :
    installStacks ports (installStacks ports base s) u = installStacks ports base u := by
  funext k
  by_cases hk : ∃ j, ports j = k
  · obtain ⟨j, rfl⟩ := hk; simp [installStacks_at hp]
  · simp [installStacks_outside (hl := not_exists.mp hk)]

private theorem linked_sweep [DecidableEq K] (P : Table Q d) (ports : Port d → K)
    (hp : Function.Injective ports) (label : Label Q d → R) (resume : Option Bool → R)
    (C : StackCode K R) (hr : ∀ z, C (label z) = rows P ports label resume z)
    (base : Stacks K) (c : Command Q d) (t : Fin d → Track) (bits : List Bool) :
    StackRuns (replay C) (2*d+1) (label (.inl (.sweep c 0 (heads t))), bits)
      (installStacks ports base (bank t)) (entry label c.next (c.apply t), bits)
      (installStacks ports base (bank (c.apply t))) := by
  apply replay_segment
  apply (sweep_run P c t).lift ports hp (label ∘ Sum.inl) base
  intro u hu
  rw [Function.comp_apply, hr]
  cases h : code P u <;> simp_all [rows]

/-- Replay of an actual native path enters the specified sign continuation with its exact
choices consumed, all private bit stacks empty, and every caller stack outside the bank
preserved. The exact cost includes clearing all occupied cells and checking each empty port. -/
theorem run_linked [DecidableEq K] {P : Table Q d} {n q t bs out u} (native : Run P n q t bs out u)
    (ports : Port d → K) (hp : Function.Injective ports) (label : Label Q d → R)
    (resume : Option Bool → R) (C : StackCode K R) (hr : ∀ z, C (label z) = rows P ports label resume z)
    (base : Stacks K) (suffix : List Bool) :
    StackRuns (replay C) (n * (2*d+2) + 1 + TeamPrivateCleanup.steps (bank u))
      (entry label q t, bs ++ suffix) (installStacks ports base (bank t))
      (resume out, suffix) (installStacks ports base (fun _ => [])) := by
  induction native with
  | @stop q t accept neg h =>
    let out := if accept then some neg else none
    have hc := TeamPrivateCleanup.all_linked C ports hp (fun z => label (.inr (out,z))) (resume out)
      (installStacks ports base (bank t)) (fun z => hr (.inr (out,z)))
    have hb : installStacks ports base (bank t) ∘ ports = bank t := funext (fun j => installStacks_at hp base (bank t) j)
    rw [hb, install_twice ports hp] at hc
    have he : C (entry label q t) =
        .goto (label (.inr (out, (TeamPrivateCleanup.all (Port d)).body.entry))) := by
      rw [entry, hr]; simp [rows, code, h, negative, out]
    simpa only [Nat.zero_mul, Nat.zero_add, Nat.add_comm 1, List.nil_append] using
      (StackRuns.cons (StackStep.goto (by simp [replay, he])) (replay_segment hc suffix))
  | @one q t c n bs out u h _ ih =>
    have he : C (entry label q t) = .goto (label (.inl (.sweep c 0 (heads t)))) := by
      rw [entry, hr]; simp [rows, code, h]
    have sweep := linked_sweep P ports hp label resume C hr base c t (bs ++ suffix)
    rw [show (n+1)*(2*d+2) + 1 + TeamPrivateCleanup.steps (bank u) =
      ((2*d+1) + (n*(2*d+2)+1+TeamPrivateCleanup.steps (bank u))) + 1 by ring]
    exact .cons (.goto (by simp [replay, he])) (sweep.trans ih)
  | @two q t l r n bs out u b h _ ih =>
    have he : C (entry label q t) = .choose (label (.inl (.sweep l 0 (heads t))))
        (label (.inl (.sweep r 0 (heads t)))) := by rw [entry, hr]; simp [rows, code, h]
    have sweep := linked_sweep P ports hp label resume C hr base (if b then r else l) t (bs ++ suffix)
    rw [show (n+1)*(2*d+2) + 1 + TeamPrivateCleanup.steps (bank u) =
      ((2*d+1) + (n*(2*d+2)+1+TeamPrivateCleanup.steps (bank u))) + 1 by ring]
    exact .cons (.goto (by cases b <;> simp [replay, he])) (sweep.trans ih)

/-- The total elementary time, including cleanup, is linear in the private input space
and native transition bound for fixed track count. -/
theorem run_cost_le {P : Table Q d} {n q t bs out u} (native : Run P n q t bs out u) :
    n * (2*d+2) + 1 + TeamPrivateCleanup.steps (bank u) ≤
      n * (3*d+2) + cells t + 2*d + 2 := by
  have h := native.cells_le
  rw [TeamPrivateCleanup.steps, bank_cells, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  calc
    _ ≤ n*(2*d+2)+1 + (cells t + n*d + d*2 + 1) := by omega
    _ = _ := by ring

end TeamPrivateFragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateCall
section
/-!
# Private tape calls in the signed team RAM

A private routine receives the concatenation of the fixed-width binary words it
read. At a signed halt it returns its weight to the outer RAM. The exact list
of branch choices is passed only to that routine.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCall

open TeamPrivateTape TeamPrivateFragment VPVNP.RAMTape
open VPVNP.BurstRAM (Word)

variable {Q Γ S : Type*} {w m g d : ℕ}

/-- Replay an exact private choice tape for at most `fuel` native steps, counting
the final halt check. Running out of fuel or bits, or leaving surplus bits, rejects. -/
def evaluate (P : Table Q d) : ℕ → Q → (Fin d → Track) → List Bool → Option (Option Bool × (Fin d → Track))
  | 0, _, _, _ => none
  | f+1, q, t, bits => match P q (heads t) with
    | .halt accept neg => if bits = [] then some (if accept then some neg else none, t) else none
    | .one c => evaluate P f c.next (c.apply t) bits
    | .two l r => match bits with
      | [] => none
      | b :: tail => let c := if b then r else l; evaluate P f c.next (c.apply t) tail

/-- Successful native replay yields an exact bounded path with all private choices. -/
theorem evaluate_spec {P : Table Q d} {fuel q t bits out u}
    (h : evaluate P fuel q t bits = some (out,u)) :
    ∃ n < fuel, Run P n q t bits out u := by
  induction fuel generalizing q t bits with
  | zero => simp [evaluate] at h
  | succ f ih =>
    cases ht : P q (heads t) with
    | halt a s =>
      by_cases hb : bits = []
      · subst bits
        obtain ⟨rfl, rfl⟩ : (if a then some s else none) = out ∧ t = u := by simpa [evaluate, ht] using h
        exact ⟨0, Nat.zero_lt_succ _, .stop ht⟩
      · simp [evaluate, ht, hb] at h
    | one c =>
      obtain ⟨n, hn, hr⟩ := ih (by simpa [evaluate, ht] using h)
      exact ⟨n+1, Nat.succ_lt_succ hn, .one ht hr⟩
    | two l r =>
      cases bits with
      | nil => simp [evaluate, ht] at h
      | cons b bs =>
        obtain ⟨n, hn, hr⟩ := ih (by simpa [evaluate, ht] using h)
        exact ⟨n+1, Nat.succ_lt_succ hn, .two b ht hr⟩

/-- Every native path is accepted by the choice-tape decoder at all sufficient clocks. -/
theorem evaluate_of_run {P : Table Q d} {n q t bits out u} (r : Run P n q t bits out u)
    {fuel : ℕ} (hf : n < fuel) : evaluate P fuel q t bits = some (out,u) := by
  induction r generalizing fuel with
  | stop h => cases fuel <;> simp_all [evaluate]
  | one h _ ih => cases fuel <;> simp_all [evaluate]
  | two b h _ ih => cases fuel <;> simp_all [evaluate]

/-- Little-endian fixed-width encoding of the words supplied to one private call. -/
def inputBits (vs : List (Word w)) : List Bool :=
  vs.flatMap (fun x => List.ofFn (fun i : Fin w => x.val.testBit i.val))

/-- Input preparation uses exactly the advertised word width per probe. -/
theorem inputBits_length (vs : List (Word w)) : (inputBits vs).length = vs.length * w := by
  induction vs with
  | nil => simp [inputBits]
  | cons v vs ih =>
    change (List.ofFn (fun i : Fin w => v.val.testBit i.val) ++ inputBits vs).length = (vs.length+1)*w
    rw [List.length_append, List.length_ofFn, ih, Nat.succ_mul, Nat.add_comm]

/-- Decode the three possible terminal weights. -/
def sign : Option Bool → TeamRAM.Sign
  | none => .zero
  | some false => .plus
  | some true => .minus

/-- Actual finite-alphabet private routine as a RAM instruction. The original outer
register state fixes its address, read length and next state. Private tapes are
unavailable to the resumed RAM. -/
noncomputable def call (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (entry : Q) (fuel : ℕ) (address : Word w) (len : ℕ) (next : S) : TeamRAM.Instr w S :=
  .call address len (fun vs bits =>
    let t := tracks a (input a.blank digit i (inputBits vs))
    (evaluate (trackTable a P) fuel entry t bits).map (fun result => sign result.1)) next

/-- The RAM's private transition accepts precisely the signed native paths on the
read interval. The resulting outer state is its prescribed continuation. -/
theorem call_advance_iff (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (entry : Q) (fuel : ℕ) (address : Word w) (len : ℕ) (next : S) (vs : List (Word w))
    (bits : List Bool) (result : TeamRAM.Sign) :
    (call a digit i P entry fuel address len next).advance bits vs = some (next, result) ↔
      vs.length = len ∧ ∃ n < fuel, ∃ o u,
        Run (trackTable a P) n entry (tracks a (input a.blank digit i (inputBits vs))) bits o u ∧
          sign o = result := by
  simp only [call, TeamRAM.Instr.advance]
  split
  · rename_i hl
    rw [and_iff_right hl]
    cases he : evaluate (trackTable a P) fuel entry (tracks a (input a.blank digit i (inputBits vs))) bits with
    | none =>
      simp only [Option.map_none, reduceCtorEq, false_iff]
      rintro ⟨n, hn, o, u, hrun, _⟩
      rw [evaluate_of_run hrun hn] at he
      contradiction
    | some outcome =>
      obtain ⟨o, u⟩ := outcome
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · intro hs
        obtain ⟨n, hn, hrun⟩ := evaluate_spec he
        exact ⟨n, hn, o, u, hrun, hs⟩
      · rintro ⟨n, hn, o', u', hrun, hs⟩
        have heq := Option.some.inj (he.symm.trans (evaluate_of_run hrun hn))
        exact (congrArg sign (congrArg Prod.fst heq)).trans hs
  · rename_i hl; simp [hl]

end TeamPrivateCall

end BorderVNP
end Computability
end OAI
end
