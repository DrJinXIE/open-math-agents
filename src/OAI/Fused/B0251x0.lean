-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0239
import OAI.Fused.B0107x1
import OAI.Fused.B0223
import OAI.Fused.B0061x2
import OAI.Fused.B0233x0
import OAI.Fused.B0107x0
import OAI.Fused.B0222

-- SOURCE OAI.Computability.BorderVNP.PrivatePlacementImage
section
/-! # Running counts and output slots in the private placement pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.PrivatePlacement

/-- Concrete frame words needed to initialize the placement registers. -/
structure Layout.Fields (l : Layout) (before : ℕ → ℕ) : Prop where
  /-- Placement pointer, number of original sites, and description width. -/
  raw : before (l.frame+64) = l.raw ∧ before (l.frame+66) = l.entries ∧ before (l.frame+69) = l.desc
  /-- Incidence pointer, cell count, and cable count. -/
  geometry : before (l.frame+87) = l.incidence ∧ before (l.frame+11) = l.cells ∧ before (l.frame+7) = l.cables
  /-- The task-control subdirectory stores the reserved tail capacity at offset eight. -/
  gap : before (before (l.frame+92)+8) = l.gap

/-- Word fit and separation of the three addressed arrays. -/
structure Layout.Fits (l : Layout) (w : ℕ) (before : ℕ → ℕ) : Prop where
  /-- Frame fields fit their physical addresses. -/
  frame : l.frame+92 < 2^w
  /-- The tail-capacity word in the secondary control directory is addressable. -/
  control : before (l.frame+92)+8 < 2^w
  /-- The initialized scratch pointer fits even when its array is empty. -/
  base : l.scratch < 2^w
  /-- Both count arrays fit, including the last scratch cell. -/
  counts : l.scratch+l.cells ≤ 2^w
  /-- Every two-word raw placement record is addressable. -/
  raw : l.raw+2*l.entries ≤ 2^w
  /-- Placements are outside both consecutive count arrays. -/
  apart : l.scratch+l.cells ≤ l.raw ∨ l.raw+2*l.entries ≤ l.supplied
  /-- Each genuine record names a final cell. -/
  owners : ∀ i < l.entries, l.owner before i < l.cells
  /-- The two values stored for this record are representable machine words. -/
  values : ∀ i < l.entries, let c := l.owner before i
    let n := prefixCounts (l.owner before) l.desc i c
    before (l.supplied+c)+l.gap+n < 2^w ∧ n+l.desc < 2^w

/-- Exact partial output, running count for every cell, and every untouched word. -/
structure Layout.Image (l : Layout) (before : ℕ → ℕ) (i : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Every counter is the total width of the already visited descriptions for that cell. -/
  counters : ∀ c < l.cells, mem (l.scratch+c) = prefixCounts (l.owner before) l.desc i c
  /-- Completed slots follow the supplied inputs and the reserved report-tail capacity for each cell. -/
  slots : ∀ j < i, let c := l.owner before j
    mem (l.raw+2*j+1) = before (l.supplied+c)+l.gap+prefixCounts (l.owner before) l.desc j c
  /-- The entire complement of the counters and populated slot words is preserved. -/
  outside : ∀ x, (∀ j < i, x ≠ l.raw+2*j+1) → (x < l.scratch ∨ l.scratch+l.cells ≤ x) → mem x = before x

private theorem apart (l : Layout) {w : ℕ} {before : ℕ → ℕ} (fit : l.Fits w before)
    {x : ℕ} (lo : l.raw ≤ x) (hi : x < l.raw+2*l.entries) :
    x < l.supplied ∨ l.scratch+l.cells ≤ x := by rcases fit.apart with h|h <;> omega

/-- The first word of each record retains its original destination cell. -/
theorem Layout.Image.owner_eq {l : Layout} {before mem : ℕ → ℕ} {i j w : ℕ}
    (image : l.Image before i mem) (fit : l.Fits w before) (hj : j < l.entries) :
    mem (l.raw+2*j) = l.owner before j := by
  apply image.outside _ (fun k _ => by omega)
  have := apart l fit (x := l.raw+2*j) (by omega) (by omega)
  dsimp only [Layout.scratch] at *
  omega

/-- The supplied-count array survives all writes by the placement pass. -/
theorem Layout.Image.supplied_eq {l : Layout} {before mem : ℕ → ℕ} {i w c : ℕ}
    (image : l.Image before i mem) (fit : l.Fits w before) (hi : i ≤ l.entries) (hc : c < l.cells) :
    mem (l.supplied+c) = before (l.supplied+c) := by
  apply image.outside
  · intro j hj
    have := apart l fit (x := l.raw+2*j+1) (by omega) (by omega)
    dsimp only [Layout.scratch] at *
    omega
  · left; dsimp only [Layout.scratch]; omega

private theorem prefix_next (owner : ℕ → ℕ) (desc i c : ℕ) :
    prefixCounts owner desc (i+1) c = prefixCounts owner desc i c + if owner i=c then desc else 0 :=
  Finset.sum_range_succ ..

/-- The two stores extend the exact placement image by one original site. -/
theorem Layout.Image.step {l : Layout} {before mem : ℕ → ℕ} {i w : ℕ}
    (image : l.Image before i mem) (fit : l.Fits w before) (hi : i < l.entries) :
    let c := l.owner before i
    let n := prefixCounts (l.owner before) l.desc i c
    l.Image before (i+1) (Function.update (Function.update mem (l.raw+2*i+1)
      (before (l.supplied+c)+l.gap+n)) (l.scratch+c) (n+l.desc)) := by
  intro c n
  have hc : c < l.cells := fit.owners i hi
  have sep {j b : ℕ} (hj : j < l.entries) (hb : b < l.cells) : l.raw+2*j+1 ≠ l.scratch+b := by
    have := apart l fit (x := l.raw+2*j+1) (by omega) (by omega)
    dsimp only [Layout.scratch] at *
    omega
  constructor
  · intro b hb
    rw [prefix_next]
    by_cases eq : c=b
    · subst b
      rw [Function.update_self,ite_eq_left (show l.owner before i = c from rfl)]
    · rw [ite_eq_right eq,Nat.add_zero,Function.update_of_ne (by omega : l.scratch+b ≠ l.scratch+c),
        Function.update_of_ne (sep hi hb).symm,image.counters b hb]
      exact (Nat.add_zero _).symm
  · intro j hj
    rw [Function.update_of_ne (sep (by omega : j < l.entries) hc)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
    · rw [Function.update_of_ne (by omega : l.raw+2*j+1 ≠ l.raw+2*i+1)]
      exact image.slots j hj
    · exact Function.update_self ..
  · intro x notSlot notCounter
    rw [Function.update_of_ne (by omega : x ≠ l.scratch+c),Function.update_of_ne (notSlot i i.lt_succ_self)]
    exact image.outside x (fun j hj => notSlot j (hj.trans i.lt_succ_self)) notCounter

end RoutingISA.PrivatePlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PrivatePlacementProof
section
/-! # Native execution and cost of the original-site placement pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.PrivatePlacement

open VPVNP.BurstRAM

private def ready (l : Layout) (z : NatState) : Prop :=
  z.reg 1 = 1 ∧ z.reg 2 = 2 ∧ z.reg 3 = l.raw ∧ z.reg 4 = l.entries ∧ z.reg 5 = l.desc ∧
    z.reg 6 = l.supplied ∧ z.reg 7 = l.scratch ∧ z.reg 9 = l.gap

private def state (l : Layout) (before : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop :=
  ready l z ∧ z.reg 10 = i ∧ l.Image before i z.mem

set_option maxHeartbeats 1200000 in
private theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (frame : (pub 0).val = l.frame) (h : l.Fields (readings m))
    (zero : ∀ c < l.cells, readings m (l.scratch+c) = 0) :
    BoundedRun pub macros setup s m setup.slots (state l (readings m) 0) := by
  have hp : readings pub 0 = l.frame := frame
  have read (d : Reg) (f : Word 8) (z : NatState) (small : f.val ≤ 92) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by rw [hp]; have := fit.frame; omega)
  obtain ⟨⟨hraw,hn,hd⟩,⟨hinc,hc,hm⟩,hgap⟩ := h
  have hcap := fit.base
  dsimp only [Layout.scratch,Layout.supplied] at hcap
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,readFrame_fixedEval,NatState.ofWords,hp,addressOpFits,addressOp,hinc,hc,hm,
      read _ _ _ (by decide : (64 : Word 8).val ≤ 92),read _ _ _ (by decide : (66 : Word 8).val ≤ 92),
      read _ _ _ (by decide : (69 : Word 8).val ≤ 92),read _ _ _ (by decide : (87 : Word 8).val ≤ 92),
      read _ _ _ (by decide : (92 : Word 8).val ≤ 92),
      read _ _ _ (by decide : (11 : Word 8).val ≤ 92),read _ _ _ (by decide : (7 : Word 8).val ≤ 92)]
    have := fit.control
    have := fit.frame
    have hw : w ≠ 0 := by rintro rfl; simp at this
    omega
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro z rfl
  have img : l.Image (readings m) 0 (readings m) := ⟨by simpa [prefixCounts] using zero,by simp,by simp⟩
  simpa (config := {decide := true}) [state,ready,setup,Code.block,Code.fixedEval,Code.evalNat,
    readFrame_fixedEval,NatState.ofWords,hp,addressOp,hraw,hn,hd,hinc,hc,hm,hgap,Layout.scratch,Layout.supplied] using img

set_option maxHeartbeats 1200000 in
private theorem run_step {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.entries)
    (s : Bank w) (m : Memory w) (hs : state l before i (.ofWords s m)) :
    BoundedRun pub macros step s m step.slots (state l before (i+1)) := by
  let z := NatState.ofWords s m
  change state l before i z at hs
  obtain ⟨hr,idx,img⟩ := hs
  obtain ⟨one,two,raw,entries,desc,supplied,scratch,gap⟩ := hr
  let c := l.owner before i
  let n := prefixCounts (l.owner before) l.desc i c
  have owner : z.mem (l.raw+2*i) = c := img.owner_eq fit hi
  have hc : c < l.cells := fit.owners i hi
  have total : z.mem (l.supplied+c) = before (l.supplied+c) := img.supplied_eq fit hi.le hc
  have seen : z.mem (l.scratch+c) = n := img.counters c hc
  obtain ⟨slotFit,nextFit⟩ := fit.values i hi
  change before (l.supplied+c)+l.gap+n < 2^w at slotFit
  change n+l.desc < 2^w at nextFit
  have rawFit := fit.raw
  have countsFit := fit.counts
  have totalFit : l.supplied+c < 2^w := by dsimp only [Layout.scratch] at countsFit; omega
  have safe : step.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [step,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,one,two,raw,desc,supplied,scratch,gap,idx,owner,total,seen]
    omega
  apply (step.runFixed pub macros s m safe).mono le_rfl
  rintro u rfl
  have stable (r : Reg) (h : r.val < 10) := step.fixedEval_protected (readings pub) z (by decide) r h
  refine ⟨?_,?_,?_⟩
  · exact ⟨(stable 1 (by decide)).trans one,(stable 2 (by decide)).trans two,
      (stable 3 (by decide)).trans raw,(stable 4 (by decide)).trans entries,
      (stable 5 (by decide)).trans desc,(stable 6 (by decide)).trans supplied,
      (stable 7 (by decide)).trans scratch,(stable 9 (by decide)).trans gap⟩
  · change (step.fixedEval (readings pub) z).reg 10 = i+1
    simp (config := {decide := true}) [step,Code.block,Code.fixedEval,Code.evalNat,addressOp,one,idx]
  · change l.Image before (i+1) (step.fixedEval (readings pub) z).mem
    simpa (config := {decide := true}) [step,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      one,two,raw,desc,supplied,scratch,gap,idx,owner,total,seen] using img.step fit hi

/-- Starting at an arbitrary register bank with the geometry publisher's zero counters,
the actual pass writes the complete ordered private placement and returns within a
fixed setup charge plus fifteen ticks per original site and the exit guard. -/
theorem run_program {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (frame : (pub 0).val = l.frame) (fields : l.Fields (readings m))
    (zero : ∀ c < l.cells, readings m (l.scratch+c) = 0) :
    BoundedRun pub macros program s m (setup.slots + (l.entries*15+1))
      (fun z => l.Image (readings m) l.entries z.mem) := by
  apply (run_setup pub macros l s m fit frame fields zero).seq
  intro u mu init
  apply (run_counted_loop pub macros 10 4 step l.entries step.slots (state l (readings m))
    (fun _ _ h => ⟨h.2.1,h.1.2.2.2.1⟩) (fun _ hi b v h => run_step pub macros l _ fit hi b v h)
    0 (Nat.zero_le _) u mu init).mono
  · simp only [Nat.sub_zero]; exact le_rfl
  · exact fun _ h => h.2.2

end RoutingISA.PrivatePlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PrivatePlacementBank
section
/-! # Separation of supplied inputs and staged private metadata in each cell

The original description records follow the complete supplied region. Their order inside
a cell is the order of the public original-site indices. No metadata bit has to be
interpreted as a live algebraic input to obtain its physical address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.PrivateBank

open Function
open scoped Classical

variable {A : Type*} [Fintype A] {entries cells M : ℕ}

/-- Concatenated public numbering, with the bounded IDs of genuine supplied words
before every original private metadata row. -/
def numbered (id : A ↪ Fin M) : (A ⊕ Fin entries) ↪ ℕ where
  toFun := Sum.elim (fun a => (id a).val) (fun j => M+j.val)
  inj' := by
    rintro (a|i) (b|j) h
    · exact congrArg Sum.inl (id.injective (Fin.ext h))
    · change (id a).val = M+j.val at h; have := (id a).isLt; omega
    · change M+i.val = (id b).val at h; have := (id b).isLt; omega
    · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel h))

omit [Fintype A] in
private theorem numbered_left (id : A ↪ Fin M) (a : A) :
    numbered (entries := entries) id (.inl a) = (id a).val := rfl

omit [Fintype A] in
private theorem numbered_right (id : A ↪ Fin M) (j : Fin entries) :
    numbered id (.inr j) = M+j.val := rfl

variable (supplyCell : A → Fin cells) (originalCell : Fin entries → Fin cells)
    (id : A ↪ Fin M) (width : A → ℕ) (desc : ℕ)

/-- Supplied bit displacements are identical after appending the metadata suffix. -/
theorem base_supplied (a : A) :
    DataSlabs.base (Sum.elim supplyCell originalCell) (numbered id) (Sum.elim width (fun _ => desc)) (.inl a) =
      DataSlabs.base supplyCell (id.trans Fin.valEmbedding) width a := by
  simp only [DataSlabs.base,CellSlabs.start,Fintype.sum_sum_type,numbered_left,numbered_right,
    Sum.elim_inl,Sum.elim_inr,Embedding.trans_apply,Fin.valEmbedding_apply]
  have no (j : Fin entries) : ¬M+j.val < (id a).val := by have := (id a).isLt; omega
  simp only [no,ite_false,Finset.sum_const_zero,Nat.add_zero]
  apply Finset.sum_congr rfl
  intro x _; by_cases h : supplyCell x = supplyCell a <;> split_ifs <;> simp_all

/-- The starting offset of a private metadata row is the complete supplied width
plus exactly the increments written by the native per-cell counter. -/
theorem base_private (old : ℕ → ℕ) (owners : ∀ i : Fin entries, old i.val = (originalCell i).val)
    (i : Fin entries) :
    DataSlabs.base (Sum.elim supplyCell originalCell) (numbered id) (Sum.elim width (fun _ => desc)) (.inr i) =
      DataSlabs.size supplyCell width (originalCell i) +
        RoutingISA.PrivatePlacement.prefixCounts old desc i.val (originalCell i).val := by
  simp only [DataSlabs.base,CellSlabs.start,Fintype.sum_sum_type,numbered_left,numbered_right,
    Sum.elim_inl,Sum.elim_inr, Nat.add_lt_add_iff_left,DataSlabs.size]
  have first (a : A) : (id a).val < M+i.val := by have := (id a).isLt; omega
  simp only [first,ite_true]
  apply congrArg (_ + ·)
  have owner (j : Fin entries) : originalCell j = originalCell i ↔ old j.val = (originalCell i).val :=
    (Fin.ext_iff).trans (by rw [owners])
  simp only [owner,RoutingISA.PrivatePlacement.prefixCounts]
  let f := fun j : ℕ => if j < i.val then (if old j = (originalCell i).val then desc else 0) else 0
  change (∑ j : Fin entries, f j.val) = _
  rw [Fin.sum_univ_eq_sum_range f]
  calc
    _ = ∑ j ∈ Finset.range i.val, f j := (Finset.sum_subset (Finset.range_mono i.isLt.le) (by
      intro j _ hj
      simp only [Finset.mem_range] at hj
      simp [f,hj])).symm
    _ = _ := Finset.sum_congr rfl fun j hj => by simp [f, Finset.mem_range.mp hj]

/-- The metadata table produced by the native prefix pass and the live supplied-slot
table together realize an injective compact placement in the combined physical cell bank. -/
def placement {d : Layout} (pp lp : ℕ → ℕ × ℕ)
    (oldCell : Fin d.entries → Fin cells) (old : ℕ → ℕ)
    (owners : ∀ j : Fin d.entries, old j.val = (oldCell j).val)
    (live : (Fin d.teams × Fin d.sites) ↪ A) (liveWidth : ∀ k, width (live k) = d.block)
    (privateRows : ∀ j : Fin d.entries, pp j.val = ((oldCell j).val,
      DataSlabs.size supplyCell width (oldCell j) +
        RoutingISA.PrivatePlacement.prefixCounts old d.description j.val (oldCell j).val))
    (liveRows : ∀ k : Fin d.teams × Fin d.sites, lp (k.1.val*d.sites+k.2.val) =
      ((supplyCell (live k)).val,DataSlabs.base supplyCell (id.trans Fin.valEmbedding) width (live k))) :
    BankPlacement d pp lp (A ⊕ Fin d.entries) (Sum.elim supplyCell oldCell) (numbered id)
      (Sum.elim width fun _ => d.description) where
  key := { toFun := Sum.elim Sum.inr (Sum.inl ∘ live)
           inj' := by
             rintro (a|b) (c|e) h
             · exact congrArg Sum.inl (Sum.inr.inj h)
             · cases h
             · cases h
             · exact congrArg Sum.inr (live.injective (Sum.inl.inj h)) }
  width_eq k := by cases k with | inl j => rfl | inr t => exact liveWidth t
  entry k := by
    cases k with
    | inl j => exact (privateRows j).trans (congrArg (Prod.mk (oldCell j).val)
        (base_private supplyCell oldCell id width d.description old owners j).symm)
    | inr t => exact (liveRows t).trans (congrArg (Prod.mk (supplyCell (live t)).val)
        (base_supplied supplyCell oldCell id width d.description (live t)).symm)

end Packing.Directory.PrivateBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PrivatePlacementAddressed
section
/-! # The populated native frame supplies the separated cell-bank placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.PrivateBank

open Function RoutingISA
open scoped Classical

/-- The first placement table is the actual output of the per-cell native prefix
pass. Its second word follows the entire supplied-input region. The live placement
table stays verbatim in the protected suffix and addresses the supplied words. -/
def ofNativeImage {d : Layout} {w cells M : ℕ} {A : Type*} [Fintype A]
    (supplyCell : A → Fin cells) (id : A ↪ Fin M) (width : A → ℕ)
    (oldCell : Fin d.entries → Fin cells) (live : (Fin d.teams × Fin d.sites) ↪ A)
    (liveWidth : ∀ k, width (live k) = d.block)
    (l : PrivatePlacement.Layout) (before after : ℕ → ℕ)
    (image : l.Image before l.entries after) (fit : l.Fits w before)
    (entries : l.entries = d.entries) (desc : l.desc = d.description)
    (owners : ∀ j : Fin d.entries, l.owner before j.val = (oldCell j).val)
    (counts : ∀ c : Fin cells, before (l.supplied+c.val)+l.gap = DataSlabs.size supplyCell width c)
    (liveBase : ℕ) (separateRaw : l.raw+2*l.entries ≤ liveBase)
    (separateCounters : l.scratch+l.cells ≤ liveBase)
    (liveRows : ∀ k : Fin d.teams × Fin d.sites, ISA.placement before liveBase (k.1.val*d.sites+k.2.val) =
      ((supplyCell (live k)).val, DataSlabs.base supplyCell (id.trans Fin.valEmbedding) width (live k))) :
    BankPlacement d (ISA.placement after l.raw) (ISA.placement after liveBase) (A ⊕ Fin d.entries)
      (Sum.elim supplyCell oldCell) (numbered id) (Sum.elim width fun _ => d.description) := by
  apply placement supplyCell id width _ _ oldCell (l.owner before) owners live liveWidth
  · intro j
    have hj : j.val < l.entries := by simpa only [entries] using j.isLt
    have first := image.owner_eq fit hj
    have second := image.slots j.val hj
    simp only [owners j,counts,desc] at second
    exact Prod.ext (by simpa only [ISA.placement,Nat.mul_comm j.val 2] using first.trans (owners j))
      (by simpa only [ISA.placement,Nat.mul_comm j.val 2] using second)
  · intro k
    have unchanged (x : ℕ) (hx : liveBase ≤ x) : after x = before x :=
      image.outside x (fun j hj => by omega) (Or.inr (separateCounters.trans hx))
    rw [← liveRows k]
    apply Prod.ext
    · exact unchanged _ (Nat.le_add_right ..)
    · exact unchanged _ (by omega)

end Packing.Directory.PrivateBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PrivatePlacementNetwork
section
/-! # Native placement for the packed network with private report-tail capacity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.PrivateBank

open Crossing CellAddresses RoutingISA Function
open scoped Classical

/-- Extend bounded supplied IDs by one reserved report region per cell. -/
def reserveID {A : Type*} {M C : ℕ} (id : A ↪ Fin M) : (A ⊕ Fin C) ↪ Fin (M+C) where
  toFun a := ⟨numbered id a, by
    cases a with
    | inl a => change (id a).val < M+C; have := (id a).isLt; omega
    | inr c => change M+c.val < M+C; exact Nat.add_lt_add_left c.isLt _⟩
  inj' := fun _ _ e => (numbered id).injective (congrArg Fin.val e)

private theorem reserve_val {A : Type*} {M C : ℕ} (id : A ↪ Fin M) :
    ((reserveID (C := C) id).trans Fin.valEmbedding) = numbered id := by ext x; rfl

/-- One fixed reserved interval follows the true supplied words of each cell. It is
used only for address capacity; the machine never guesses or scans its unused suffix. -/
theorem reservedSize {A : Type*} [Fintype A] {C : ℕ} (sc : A → Fin C) (sw : A → ℕ) (gap : ℕ) (c : Fin C) :
    DataSlabs.size (Sum.elim sc id) (Sum.elim sw (fun _ : Fin C => gap)) c = DataSlabs.size sc sw c + gap := by
  simp only [DataSlabs.size, Fintype.sum_sum_type, Sum.elim_inl,Sum.elim_inr,id_eq]
  congr 1
  rw [Finset.sum_eq_single c]
  · exact ite_eq_left rfl
  · intro a _ h; exact ite_eq_right h
  · simp

variable {D C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- The actual frame64 image from the native prefix pass, together with frame65's true
network-port offsets, gives separated absolute addresses for every private or live
data lane. This includes the complete crossing-incidence prefix and the fixed report
capacity before any private description. -/
noncomputable def networkPlacement (d : Layout) {w : ℕ} (l : PrivatePlacement.Layout)
    (before after : ℕ → ℕ) (image : l.Image before l.entries after) (fit : l.Fits w before)
    (entries : l.entries = d.entries) (desc : l.desc = d.description)
    (oldCell : Fin d.entries → Fin C) (owners : ∀ j : Fin d.entries, l.owner before j.val = (oldCell j).val)
    (live : (Fin d.teams × Fin d.sites) ↪ P) (liveWidth : ∀ k, bits (live k) = d.block)
    (counts : ∀ c : Fin C, before (l.supplied+c.val) = suppliedSize N cell c)
    (liveBase : ℕ) (separateRaw : l.raw+2*l.entries ≤ liveBase) (separateCounters : l.scratch+l.cells ≤ liveBase)
    (liveRows : ∀ k : Fin d.teams × Fin d.sites,
      let p := live k
      let c := cell (N.attach p)
      ISA.placement before liveBase (k.1.val*d.sites+k.2.val) =
        (c.val,CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (.inr ⟨p,rfl⟩))) :
    let genuine := SuppliedWord N cell
    let sc := Sum.elim (fun x : genuine => x.1) (id : Fin C → Fin C)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin C => l.gap)
    let si := reserveID (C := C) (suppliedID N cell edgeID portID)
    BankPlacement d (ISA.placement after l.raw) (ISA.placement after liveBase) ((genuine ⊕ Fin C) ⊕ Fin d.entries)
      (Sum.elim sc oldCell) (numbered si) (Sum.elim sw fun _ => d.description) := by
  intro genuine sc sw si
  let keys : (Fin d.teams × Fin d.sites) ↪ genuine ⊕ Fin C :=
    (live.trans (suppliedPort N cell)).trans Embedding.inl
  apply ofNativeImage sc si sw oldCell keys liveWidth l before after image fit entries desc owners _ liveBase
    separateRaw separateCounters
  · intro k
    rw [liveRows k]
    congr 1
    change _ = DataSlabs.base (Sum.elim (fun x : genuine => x.1) id)
      ((reserveID (C := C) (suppliedID N cell edgeID portID)).trans Fin.valEmbedding)
      (Sum.elim (supplyWidth N cell) (fun _ => l.gap)) (.inl (suppliedPort N cell (live k)))
    rw [reserve_val,base_supplied]
    exact (dataSlabs_base N cell edgeID portID _ (.inr ⟨live k,rfl⟩)).symm
  · intro c
    rw [counts, reservedSize, dataSlabs_size]

end Packing.Directory.PrivateBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryFrame
section
/-! # Frame setup and output-count publication for the public delivery directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word word_val)

private theorem readFrame_fit {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0 + f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,addressOpFits]
  omega

/-- It suffices to fit the frame, the total candidate count and the full processor
stride. This ensures all intermediate loop-counter products fit as well. -/
theorem setup_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    let d := frameLayout pub mem
    0 < d.teams → 0 < d.processors → 0 < d.block →
    pub 0 + 70 < 2^w → d.candidates < 2^w → d.stride < 2^w →
    setup.safeReadOnly w pub mem s := by
  intro d ht hr hg hframe hc hs
  have hf : 0 < d.fields := Nat.zero_lt_succ _
  let count := d.teams*d.processors*d.fields
  let pieces := d.literal/d.block+2
  have hcount : 0 < count := by dsimp [count]; positivity
  have hpieces : 0 < pieces := Nat.zero_lt_succ _
  have one := Nat.le_mul_of_pos_right count hpieces
  have two := Nat.le_mul_of_pos_left pieces hcount
  have three := Nat.le_mul_of_pos_right (d.teams*d.processors) hf
  have four := Nat.le_mul_of_pos_left d.fields (Nat.mul_pos ht hr)
  have five := Nat.le_mul_of_pos_left d.literal hf
  dsimp only [count,pieces,d,frameLayout,Layout.candidates,Layout.stride] at *
  simp (config := { decide := true }) [setup,Code.block,Code.safeReadOnly,Code.evalNat,readFrameFixed,
    readFrame_fit,addressOpFits,addressOp]
  repeat' apply And.intro
  all_goals first | omega | (intro hw; subst w; simp at hframe)

/-- Publish the final count into the real frame word 9. The preceding loop advanced its
cursor by exactly seven words for each populated row. -/
theorem finish_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base rows : ℕ) (hstart : (s 21).val = base)
    (hend : (s 20).val = base+7*rows) (hframe : (pub 0).val+9 < 2^w) :
    ∃ es t, Runs pub macros finish s m es t
      (Function.update m ((pub 0).val+9) (word w rows)) ∧ traceCost es ≤ 7 := by
  have safe : finishCalc.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [finishCalc,Code.safeReadOnly,Code.evalNat,Code.block,
      addressOp,addressOpFits,readings,hstart,hend]
    omega
  obtain ⟨es,t,run,ct,values⟩ := finishCalc.runReadOnly pub macros m s safe
  have addr : (t 62).val = (pub 0).val+9 := by
    simpa (config := { decide := true }) [finishCalc,Code.block,Code.evalNat,readings,addressOp] using congrFun values 62
  have value : (t 40).val = rows := by
    simpa (config := { decide := true }) [finishCalc,Code.block,Code.evalNat,readings,addressOp,
      hstart,hend] using congrFun values 40
  have wordValue : t 40 = word w rows := Fin.ext (value.trans (word_val w rows (value ▸ (t 40).isLt)).symm)
  have store := Runs.store pub macros 62 40 t m
  rw [addr,wordValue] at store
  refine ⟨_,_,run.seq store,?_⟩
  rw [show traceCost (es++_) = traceCost es+1 from VPVNP.RAMBuckets.cost_append ..]
  change traceCost es ≤ 6 at ct
  omega

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryLoop
section
/-! # Running the compact directory loop on the shared team memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word word_val word_add)

variable {w : ℕ}

/-- The memory words emitted by a positive candidate; empty candidates emit none. -/
def output (w : ℕ) (r : Row) : List (Word w) :=
  if r.width = 0 then [] else r.words.map (word w)

/-- Each populated record occupies seven words; a skipped record occupies zero. -/
theorem output_length (w : ℕ) (r : Row) : (output w r).length = if r.width = 0 then 0 else 7 := by
  by_cases h : r.width = 0 <;> simp [output,h,Row.words]

private theorem prepared_congr {d : Layout} {p l : ℕ} {s t : Reg → ℕ} (h : Prepared d p l s)
    (ht : ∀ i : Reg, i.val ≤ 18 → t i = s i) : Prepared d p l t := by
  rcases h with ⟨hc,hs,hb,hd⟩
  constructor <;> simp (config := { decide := true }) [ht,hc,hs,hb,hd]

private theorem result_words (s : Bank w) :
    [32,33,34,35,36,37,38].map s = (result (readings s)).words.map (word w) := by
  simp [result,Row.words,readings,word]

/-- Execute a single candidate, skipping it if its width vanishes. The candidate counter
advances in both cases, but the output address advances only on a populated row. -/
theorem rowStep_runs {d : Layout} {p l : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a : ℕ) (prepared : Prepared d p l (readings s))
    (ptr : (s 20).val = a) (room : a+7 < 2^w) (next : (s 19).val+1 < 2^w)
    (safe : candidate.safeReadOnly w (readings pub) (readings m) (readings s)) :
    let row := d.row (placement (readings m) p) (placement (readings m) l) (s 19).val
    ∃ es t, Runs pub macros rowStep s m es t (putWords m a (output w row)) ∧
      traceCost es ≤ candidate.slots+18 ∧ Prepared d p l (readings t) ∧
      (t 19).val = (s 19).val+1 ∧ (t 20).val = a+(output w row).length ∧ t 21 = s 21 := by
  let row := d.row (placement (readings m) p) (placement (readings m) l) (s 19).val
  obtain ⟨es,u,hcalc,hcost,hu⟩ := candidate.runReadOnly pub macros m s safe
  have hlow (i : Reg) (hi : i.val < 22) : u i = s i := by
    apply Fin.ext
    exact (congrFun hu i).trans (candidate.evalNat_protected _ _ _ (by decide : candidate.protects 22 = true) i hi)
  have hres : result (readings u) = row :=
    (congrArg result hu).trans (candidate_eval _ _ _ prepared)
  have hzero : (u 0).val = 0 := (congrArg Fin.val (hlow 0 (by decide))).trans prepared.constants.1
  have hone : u 1 = 1 := by
    have h : (u 1).val = 1 := (congrArg Fin.val (hlow 1 (by decide))).trans prepared.constants.2.1
    apply Fin.ext
    simpa only [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2^w)] using h
  have hptr : u 20 = word w a := Fin.ext (by rw [hlow _ (by decide),ptr,word_val w a (by omega)])
  have hw : (u 38).val = row.width := congrArg Row.width hres
  let branch : Code := .ifLt 0 38 (pushWords [32,33,34,35,36,37,38]) .nop
  have emit : ∃ fs v, Runs pub macros branch u m fs v (putWords m a (output w row)) ∧
      traceCost fs ≤ 16 ∧ (∀ i : Reg, i ≠ 20 → v i = u i) ∧
      (v 20).val = a+(output w row).length := by
    by_cases hz : row.width = 0
    · have guard : ¬ u 0 < u 38 := by change ¬ (u 0).val < (u 38).val; omega
      have r := Runs.ifLt (pub := pub) (macros := macros) (s := u) (m := m) (x := 0) (y := 38) (a := pushWords [32,33,34,35,36,37,38]) (b := .nop)
        (by simpa only [guard,ite_false] using (Runs.localStep (pub := pub) (macros := macros)
          (c := .nop) (s := u) m rfl rfl))
      refine ⟨[tick w,tick w],u,?_,by change 2 ≤ 16; decide, fun _ _ => rfl,?_⟩
      · simpa [branch,output,hz,putWords] using r
      · simpa [output,hz] using (congrArg Fin.val (hlow 20 (by decide))).trans ptr
    · have guard : u 0 < u 38 := by change (u 0).val < (u 38).val; omega
      obtain ⟨fs,run,ct⟩ := pushWords_runs pub macros [32,33,34,35,36,37,38] u m a hptr hone room (by decide)
      have words : [32,33,34,35,36,37,38].map u = output w row := by
        rw [result_words,hres,output,ite_eq_right hz]
      rw [words] at run
      refine ⟨_,_,Runs.ifLt (by simpa only [guard,ite_true] using run),?_,
        fun i hi => Function.update_of_ne hi ..,?_⟩
      · change 1+traceCost fs ≤ 16
        simp only [List.length_cons,List.length_nil] at ct
        omega
      · rw [Function.update_self,output_length,ite_eq_right hz]
        exact word_val w (a+7) room
  obtain ⟨fs,v,r,hc,hkeep,hv⟩ := emit
  let m' := putWords m a (output w row)
  let t := Function.update v 19 (v 19 + v 1)
  have advance : Runs pub macros (.binary .add 19 19 1) v m' [tick w] t m' := Runs.localStep _ rfl rfl
  have keep (i : Reg) (hi : i.val ≤ 18) : t i = s i := by
    have h19 : i ≠ 19 := by intro e; subst i; omega
    have h20 : i ≠ 20 := by intro e; subst i; omega
    exact (Function.update_of_ne h19 ..).trans ((hkeep i h20).trans (hlow i (by omega)))
  refine ⟨_,t,.seq hcalc (.seq r advance),?_,prepared_congr prepared (fun i hi => congrArg Fin.val (keep i hi)),?_,?_,?_⟩
  · rw [show traceCost (es ++ (fs ++ [tick w])) = traceCost es + (traceCost fs + 1) by
      simp only [traceCost,VPVNP.RAMBuckets.cost_append]; rfl]
    omega
  · rw [show t 19 = v 19+v 1 from Function.update_self .., hkeep 19 (by decide), hkeep 1 (by decide),
      hlow 19 (by decide), hone, Fin.val_add]
    simp only [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2^w),Nat.mod_eq_of_lt next]
  · simpa [t] using hv
  · change Function.update v 19 (v 19+v 1) 21 = s 21
    rw [Function.update_of_ne (by decide : (21:Reg) ≠ 19),hkeep 21 (by decide),hlow 21 (by decide)]

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryScan
section
/-! # Sparse native traversal of all Section 7.3 delivery records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Consecutive emitted words for a range of candidate indices. -/
def stream (row : ℕ → Row) (w i n : ℕ) : List (Word w) :=
  (List.range' i n).flatMap fun j => output w (row j)

private theorem placement_putWords {w : ℕ} (m : Memory w) (a base : ℕ) (xs : List (Word w))
    (h : a+xs.length ≤ base) :
    placement (readings (putWords m a xs)) base = placement (readings m) base := by
  funext j
  simp only [placement,readings]
  rw [putWords_outside _ _ _ _ (Or.inr (by omega : a+xs.length ≤ base+j*2)),
    putWords_outside _ _ _ _ (Or.inr (by omega : a+xs.length ≤ base+j*2+1))]

/-- Scanning a suffix from a populated prefix emits its live rows exactly in order. Its
cost is linear in the number of public candidates even when the rows carry many bits. -/
theorem scan_runs (d : Layout) (pb lb : ℕ) (pp lp : ℕ → ℕ × ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (i n : ℕ) (hindex : i+n = d.candidates)
    (positive : 0 < d.processors ∧ 0 < d.fields)
    (fits : ∀ j < d.candidates, if j < 2*d.entries then LayoutFitsPrivate d w pb pp j
      else LayoutFitsLive d w lb lp j)
    (s : Bank w) (m : Memory w) (a : ℕ) (h : Prepared d pb lb (readings s))
    (hi : (s 19).val = i) (ha : (s 20).val = a)
    (hp : placement (readings m) pb = pp) (hl : placement (readings m) lb = lp)
    (bounds : a+7*n < 2^w ∧ a+7*n ≤ pb ∧ a+7*n ≤ lb) :
    let words := stream (d.row pp lp) w i n
    ∃ es t, Runs pub macros (.whileLt 19 18 rowStep) s m es t (putWords m a words) ∧
      traceCost es ≤ (candidate.slots+19)*n+1 ∧ (t 20).val = a+words.length ∧ t 21 = s 21 := by
  induction n generalizing i a s m with
  | zero =>
    have endLoop : ¬ s 19 < s 18 := by
      change ¬ (s 19).val < (s 18).val
      have last : (s 18).val = d.candidates := h.derived.2.2.2.2.2
      omega
    exact ⟨_,s,.whileDone endLoop,le_rfl,by simpa [stream] using ha,rfl⟩
  | succ n ih =>
    let row := d.row pp lp i
    let first := output w row
    have size : first.length ≤ 7 := by rw [show first = output w row by rfl,output_length]; split <;> decide
    have lt : i < d.candidates := by omega
    have hn : d.candidates < 2^w := (h.derived.2.2.2.2.2 ▸ (s 18).isLt)
    have go : s 19 < s 18 := by
      change (s 19).val < (s 18).val
      rw [hi,show (s 18).val = d.candidates from h.derived.2.2.2.2.2]
      exact lt
    have valid := candidate_safe (readings pub) (readings m) (readings s) h positive.1 positive.2
      (by simpa only [readings,hi,hp,hl] using fits i lt)
    obtain ⟨es,t,run,ct,stable,next,ptr,h21⟩ :=
      rowStep_runs pub macros s m a h ha (by omega) (by omega) valid
    simp only [hp,hl,hi] at run next ptr
    let m' := putWords m a first
    have hp' : placement (readings m') pb = pp := (placement_putWords m a pb first (by omega)).trans hp
    have hl' : placement (readings m') lb = lp := (placement_putWords m a lb first (by omega)).trans hl
    obtain ⟨fs,z,loop,ft,addr,end21⟩ := ih (i+1) (by omega) t m' (a+first.length) stable
      next ptr hp' hl' (by omega)
    let words := stream (d.row pp lp) w (i+1) n
    have join : stream (d.row pp lp) w i (n+1) = first ++ words := by
      simp only [stream,List.range'_succ,List.flatMap_cons,first,row,words]
    refine ⟨tick w :: (es++fs),z,?_,?_,?_,end21.trans h21⟩
    · rw [join,putWords_append]
      exact .whileStep go run loop
    · change 1+traceCost (es++fs) ≤ (candidate.slots+19)*(n+1)+1
      rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..,
        Nat.mul_succ]
      omega
    · rw [join,List.length_append]
      simpa [words,Nat.add_assoc] using addr

/-- Expanding the completed compact directory gives exactly the native word stream. -/
theorem stream_directory (d : Layout) (pp lp : ℕ → ℕ × ℕ) (w : ℕ) :
    stream (d.row pp lp) w 0 d.candidates =
      (d.directory pp lp).flatMap fun r => r.words.map (DiagonalResidueRAM.word w) := by
  simp only [stream,← List.range_eq_range',Layout.directory]
  generalize List.range d.candidates = xs
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    by_cases h : (d.row pp lp j).width = 0 <;>
      simpa [List.flatMap_cons,List.map_cons,output,h,Nat.pos_iff_ne_zero] using ih

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryProgram
section
/-! # The executable public placement directory in Proposition 7.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word)

/-- Wire encoding of the populated seven-word demand rows. -/
def encodeRows (w : ℕ) (rows : List Row) : List (Word w) :=
  rows.flatMap fun r => r.words.map (word w)

/-- No hidden padding or record separator intervenes between the seven-word rows. -/
theorem encodeRows_length (w : ℕ) (rows : List Row) :
    (encodeRows w rows).length = 7*rows.length := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change ((r.words.map (word w)) ++ encodeRows w rs).length = 7*(rs.length+1)
    rw [List.length_append,List.length_map,ih]
    change 7+7*rs.length = _
    omega

/-- The final word memory is the compact row directory together with its true populated
count. The output base remains in frame word 8. -/
def publish {w : ℕ} (m : Memory w) (frame base : ℕ) (rows : List Row) : Memory w :=
  Function.update (putWords m base (encodeRows w rows)) (frame+9) (word w rows.length)

/-- Given the reconstructed placements and word room, the actual fixed RAM table returns
the complete seven-word directory and its count. There is one constant number of native
ticks per candidate, including the empty candidates and terminal loop test. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let d := frameLayout (readings pub) (readings m)
    let f := frameField (readings pub) (readings m)
    let pp := placement (readings m) (f 64)
    let lp := placement (readings m) (f 65)
    let rows := d.directory pp lp
    0 < d.teams → 0 < d.processors → 0 < d.block →
    (pub 0).val+70 < f 8 → d.stride < 2^w → f 8+7*d.candidates < 2^w →
    f 8+7*d.candidates ≤ f 64 → f 8+7*d.candidates ≤ f 65 →
    (∀ i < d.candidates, if i < 2*d.entries then LayoutFitsPrivate d w (f 64) pp i
      else LayoutFitsLive d w (f 65) lp i) →
    ∃ es t, Runs pub macros program s m es t (publish m (pub 0).val (f 8) rows) ∧
      traceCost es ≤ setup.slots + (candidate.slots+19)*d.candidates + 8 := by
  intro d f pp lp rows ht hr hb before stride room hpb hlb fits
  have safe := setup_safe (w := w) (readings pub) (readings m) (readings s) ht hr hb (by
    change (pub 0).val+70 < 2^w
    omega) (by change d.candidates < 2^w; omega) stride
  obtain ⟨es,u,hsetup,ct,values⟩ := setup.runReadOnly pub macros m s safe
  have ready := setup_eval (readings pub) (readings m) (readings s)
  rw [← values] at ready
  obtain ⟨prepared,hi,ha,base⟩ := ready
  have hf : 0 < d.fields := Nat.zero_lt_succ _
  obtain ⟨fs,v,loop,ft,ptr,end21⟩ := scan_runs d (f 64) (f 65) pp lp pub macros 0
    d.candidates (Nat.zero_add _) ⟨hr,hf⟩ fits u m (f 8) prepared hi ha rfl rfl ⟨room,hpb,hlb⟩
  have eq : stream (d.row pp lp) w 0 d.candidates = encodeRows w rows :=
    stream_directory d pp lp w
  rw [eq] at loop ptr
  rw [encodeRows_length] at ptr
  have vbase : (v 21).val = f 8 := (congrArg Fin.val end21).trans base
  obtain ⟨gs,t,finishRun,gt⟩ := finish_runs pub macros v (putWords m (f 8) (encodeRows w rows))
    (f 8) rows.length vbase ptr (by omega)
  refine ⟨_,_,.seq hsetup (.seq loop finishRun),?_⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at *
  omega

/-- The populated count and every occupied output address can be read by the next stage. -/
theorem publish_read {w : ℕ} (m : Memory w) (frame base : ℕ) (rows : List Row)
    (before : frame+9 < base) :
    publish m frame base rows (frame+9) = word w rows.length ∧
      ∀ i : Fin (encodeRows w rows).length, publish m frame base rows (base+i) = (encodeRows w rows)[i] := by
  refine ⟨Function.update_self ..,fun i => ?_⟩
  rw [publish,Function.update_of_ne (by omega : base+i.val ≠ frame+9)]
  exact putWords_read ..

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryRoom
section
/-! # A polynomial word range suffices for every placement-directory operation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

/-- A common bound for public parameters, array indices and the stored cell offsets.
Only the second word of a descriptor is subsequently used in address arithmetic. -/
structure Sizes (d : Layout) (pb lb : ℕ) (pp lp : ℕ → ℕ × ℕ) (B : ℕ) : Prop where
  /-- All enumerated candidate indices. -/
  candidates : d.candidates ≤ B
  /-- Processor literal width. -/
  literal : d.literal ≤ B
  /-- Padded private-description width. -/
  description : d.description ≤ B
  /-- Width of an initial site block. -/
  block : d.block ≤ B
  /-- Number of sites. -/
  sites : d.sites ≤ B
  /-- Consecutive slot distance between processors. -/
  stride : d.stride ≤ B
  /-- Offset of the extra field after literal and exterior inputs. -/
  extraStart : d.literal+(d.teams-1)*d.link ≤ B
  /-- The two placement-table base addresses. -/
  bases : pb ≤ B ∧ lb ≤ B
  /-- The offsets actually fetched in the private and live placement arrays, including
  the unused terminal candidates. -/
  offsets : (∀ j ≤ B, (pp j).2 ≤ B) ∧ (∀ j ≤ B^2+(2*B^2+B), (lp j).2 ≤ B)

/-- A common polynomial in the public scalar bounds for all intermediate words. -/
def wordBound (B : ℕ) : ℕ := 32*(B+1)^4

private theorem poly_bound (B : ℕ) :
    2*B^2+B ≤ wordBound B ∧ (2*B^2+B)*B + 2*B ≤ wordBound B ∧
    B+(B^2+(2*B^2+B))*2+1 ≤ wordBound B ∧ 2*B^2+B+B ≤ wordBound B := by
  unfold wordBound
  repeat' apply And.intro
  all_goals nlinarith [Nat.zero_le (B^4),Nat.zero_le (B^3),Nat.zero_le (B^2)]

private theorem geometry_bound {w B start len block step : ℕ} (hstart : start ≤ 2*B^2)
    (hlen : len ≤ B) (hb : 0 < block) (hblock : block ≤ B) (hstep : step ≤ B)
    (room : wordBound B < 2^w) :
    EndpointsFit w start len block step ∧
      B + max start ((start/block+step)*block) < 2^w ∧ start/block+step ≤ 2*B^2+B := by
  have hi := Nat.add_le_add ((Nat.div_le_self start block).trans hstart) hstep
  have hl := Nat.mul_le_mul hi hblock
  obtain ⟨hp,hq,_,_⟩ := poly_bound B
  refine ⟨⟨hb,hi.trans_lt (hp.trans_lt room),?_,?_⟩,?_,hi⟩ <;> omega

/-- The test used by the native traversal follows for every candidate from one
quartic address bound. There is no hypothesis about an execution or a trace. -/
theorem candidates_fit {d : Layout} {w B pb lb : ℕ} {pp lp : ℕ → ℕ × ℕ}
    (size : Sizes d pb lb pp lp B) (tailPos : 0 < d.literal/2) (blockPos : 0 < d.block)
    (room : wordBound B < 2^w) (i : ℕ) (hi : i < d.candidates) :
    if i < 2*d.entries then LayoutFitsPrivate d w pb pp i else LayoutFitsLive d w lb lp i := by
  have hI := hi.le.trans size.candidates
  obtain ⟨_,_,address,_⟩ := poly_bound B
  by_cases h : i < 2*d.entries
  · rw [ite_eq_left h]
    let j := i/2
    let start := j*d.description
    have hj : j ≤ B := (Nat.div_le_self ..).trans hI
    have hs : start ≤ 2*B^2 := by
      have := Nat.mul_le_mul hj size.description
      dsimp only [start]; rw [sq]; omega
    have ht : d.literal/2 ≤ B := (Nat.div_le_self ..).trans size.literal
    obtain ⟨ends,off,_⟩ := geometry_bound hs size.description tailPos ht ((Nat.mod_le i 2).trans hI) room
    have a : pb+j*2+1 < 2^w := by
      have hp := size.bases.1
      omega
    have hd := size.offsets.1 j hj
    have hl := size.literal
    exact ⟨ends,a,(Nat.add_le_add_right hl _).trans_lt off,(Nat.add_le_add_right hd _).trans_lt off⟩
  · rw [ite_eq_right h]
    let j := i-2*d.entries
    let k := d.literal/d.block+2
    let u := j/k
    let a := u/d.fields
    let t := a/d.processors
    let p := a%d.processors
    let f := u%d.fields
    let start := p*d.stride+f*(d.literal+(d.teams-1)*d.link)
    let site := start/d.block+j%k
    let entry := t*d.sites+site
    have hj : j ≤ B := (Nat.sub_le ..).trans hI
    have hu : u ≤ B := (Nat.div_le_self ..).trans hj
    have ha : a ≤ B := (Nat.div_le_self ..).trans hu
    have ht : t ≤ B := (Nat.div_le_self ..).trans ha
    have hproc : p ≤ B := (Nat.mod_le ..).trans ha
    have hf : f ≤ B := (Nat.mod_le ..).trans hu
    have hstart : start ≤ 2*B^2 := by
      have hl := Nat.mul_le_mul hproc size.stride
      have hr := Nat.mul_le_mul hf size.extraStart
      dsimp only [start]; rw [sq]; omega
    obtain ⟨ends,off,hsite⟩ := geometry_bound hstart size.literal blockPos size.block ((Nat.mod_le ..).trans hj) room
    have he : entry ≤ B^2+(2*B^2+B) := by
      dsimp only [entry,site]
      rw [sq]
      simpa only [sq] using Nat.add_le_add (Nat.mul_le_mul ht size.sites) hsite
    have hd := size.offsets.2 entry he
    have hl := size.bases.2
    refine ⟨ends,by change lb+entry*2+1 < 2^w; omega,?_⟩
    exact (Nat.add_le_add hd (Nat.sub_le ..)).trans_lt off

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryNative
section
/-! # Native execution and uniqueness of the populated delivery table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- For a sufficiently large word and disjoint placement tables, the actual signed native
machine accepts the directory construction uniquely. It publishes the required ordered
intervals, makes no guesses, and adds only positive signs. The tick cost is at most a
constant per team/site in the sparse grid. -/
theorem native_directory {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (B : ℕ) :
    let d := frameLayout (readings pub) (readings m)
    let f := frameField (readings pub) (readings m)
    let pp := placement (readings m) (f 64)
    let lp := placement (readings m) (f 65)
    let rows := d.directory pp lp
    0 < d.teams → 0 < d.processors → 0 < d.block → 0 < d.literal/2 →
    d.fields ≤ 2 → d.processors*d.literal ≤ d.sites*d.block → d.processors ≤ d.sites →
    d.entries ≤ d.teams*d.sites → Sizes d (f 64) (f 65) pp lp B →
    wordBound B < 2^w → (pub 0).val+70 < f 8 → f 8+7*d.candidates ≤ f 64 →
    f 8+7*d.candidates ≤ f 65 →
    ∃ es t, Runs pub macros program s m es t (publish m (pub 0).val (f 8) rows) ∧
      traceCost es ≤ setup.slots + (candidate.slots+19)*(8*(d.teams*d.sites)) + 8 ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus) ∧
      (∀ bits fs, TeamRAM.execute (program.program.fetch pub macros) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices) := by
  intro d f pp lp rows ht hr hb htail hfields capacity sites entries sz wordRoom before privateRoom liveRoom
  have small : B ≤ wordBound B := by
    unfold wordBound
    nlinarith [Nat.zero_le (B^4),Nat.zero_le (B^3),Nat.zero_le (B^2)]
  have bound : d.stride < 2^w := sz.stride.trans_lt (small.trans_lt wordRoom)
  have room : f 8 + 7*d.candidates < 2^w :=
    privateRoom.trans_lt (sz.bases.1.trans_lt (small.trans_lt wordRoom))
  obtain ⟨es,t,run,ct⟩ := program_runs pub macros s m ht hr hb before bound room privateRoom liveRoom
    (candidates_fit sz htail hb wordRoom)
  have cost := d.candidates_le hb hfields capacity sites entries
  refine ⟨es,t,run,?_,run.unsigned_events (by decide),fun bits fs => ?_⟩
  · exact ct.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _) _)
  · rw [Code.execute_iff_runs (by decide : program.withoutAccept = true)]
    constructor
    · rintro ⟨⟨u,mu,r⟩,hbits⟩
      obtain ⟨rfl,_,_⟩ := r.unique_of_deterministic deterministic run
      exact ⟨rfl,hbits.symm⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨⟨t,_,run⟩,rfl⟩

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryOccupiedRoom
section
/-! # Native directory safety on its real private and live entries

A terminal candidate may fetch two words beyond a team's site interval. Its start is then
at the candidate block boundary, its destination displacement is zero, and its width is
zero. The machine consequently handles arbitrary words at unused addresses. Only the
actual private and live placement offsets require a polynomial size bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM
open scoped Classical

/-- A common bound formed from public scalar dimensions, the true placement bases, and the
maximum occupied receiving offset. -/
def placementBound (d : Layout) (pb lb extent : ℕ) :=
  d.candidates+d.literal+d.description+d.block+d.sites+d.stride+
    (d.literal+(d.teams-1)*d.link)+pb+lb+extent

private def limited (p : ℕ → ℕ × ℕ) (count i : ℕ) := if i < count then p i else (0,0)

private theorem limitedSizes (d : Layout) (pb lb extent : ℕ) (pp lp : ℕ → ℕ × ℕ)
    (privateRoom : ∀ j < d.entries, (pp j).2 ≤ extent)
    (liveRoom : ∀ a < d.teams*d.sites, (lp a).2 ≤ extent) :
    Sizes d pb lb (limited pp d.entries) (limited lp (d.teams*d.sites)) (placementBound d pb lb extent) := by
  unfold placementBound
  constructor
  case offsets =>
    constructor
    · intro j _
      by_cases h : j<d.entries
      · simp only [limited,h,ite_true]
        have := privateRoom j h
        omega
      · simp [limited,h]
    · intro a _
      by_cases h : a<d.teams*d.sites
      · simp only [limited,h,ite_true]
        have := liveRoom a h
        omega
      · simp [limited,h]
  all_goals omega

private theorem fieldStart_le (d : Layout) (bounds : d.DestinationBounds) (p f : ℕ)
    (hp : p < d.processors) (hf : f < d.fields) :
    p*d.stride + f*(d.literal+(d.teams-1)*d.link) ≤ d.sites*d.block := by
  have last : f*(d.literal+(d.teams-1)*d.link) ≤ d.stride := by
    have cases : f=0 ∨ (f=1 ∧ d.fields=2) := by have := bounds.fields; omega
    rcases cases with h|⟨h,hf⟩
    · simp [h]
    · simp [h,hf,Layout.stride,Nat.two_mul]
  have limit := Nat.mul_le_mul_right d.stride hp
  rw [Nat.succ_mul] at limit
  exact ((Nat.add_le_add_left last _).trans limit).trans bounds.room

private theorem fieldTeam_lt (d : Layout) {i : ℕ} (hi : i < d.candidates) (live : 2*d.entries ≤ i)
    (hp : 0 < d.processors) (hf : 0 < d.fields) :
    ((i-2*d.entries)/(d.literal/d.block+2)/d.fields)/d.processors < d.teams := by
  have step : 0 < d.literal/d.block+2 := Nat.zero_lt_succ _
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  apply (Nat.div_lt_iff_lt_mul hf).mpr
  apply (Nat.div_lt_iff_lt_mul step).mpr
  change i < 2*d.entries + d.teams*d.processors*d.fields*(d.literal/d.block+2) at hi
  omega

/-- The complete candidate loop is safe in actual word memory. The hypotheses on fetched
offsets apply to just the occupied placement table entries, even for the final empty slices. -/
theorem occupied_candidates_fit {d : Layout} {w pb lb extent : ℕ} (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (privateRoom : ∀ j < d.entries, (pp j).2 ≤ extent)
    (liveRoom : ∀ a < d.teams*d.sites, (lp a).2 ≤ extent)
    (word : ∀ a, (lp a).2 < 2^w) (room : wordBound (placementBound d pb lb extent) < 2^w)
    (i : ℕ) (hi : i < d.candidates) :
    if i < 2*d.entries then LayoutFitsPrivate d w pb pp i else LayoutFitsLive d w lb lp i := by
  have clipped := candidates_fit (limitedSizes d pb lb extent pp lp privateRoom liveRoom)
    bounds.tail bounds.block room i hi
  by_cases priv : i < 2*d.entries
  · have hj : i/2 < d.entries := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by omega)
    simpa only [priv,ite_true,LayoutFitsPrivate,limited,hj] using clipped
  · simp only [priv,ite_false,LayoutFitsLive] at clipped ⊢
    let j := i-2*d.entries
    let pieces := d.literal/d.block+2
    let u := j/pieces
    let a := u/d.fields
    let team := a/d.processors
    let start := (a%d.processors)*d.stride+(u%d.fields)*(d.literal+(d.teams-1)*d.link)
    let site := start/d.block+j%pieces
    let entry := team*d.sites+site
    change EndpointsFit w start d.literal d.block (j%pieces) ∧ lb+entry*2+1 < 2^w ∧
      (limited lp (d.teams*d.sites) entry).2+(max start (site*d.block)-site*d.block) < 2^w at clipped
    refine ⟨clipped.1,clipped.2.1,?_⟩
    change (lp entry).2+(max start (site*d.block)-site*d.block) < 2^w
    by_cases inside : entry < d.teams*d.sites
    · simpa only [limited,inside,ite_true] using clipped.2.2
    · have ht : team < d.teams := fieldTeam_lt d hi (by omega) bounds.processors fields
      have hs : d.sites ≤ site := by
        have h := Nat.mul_le_mul_right d.sites ht
        rw [Nat.succ_mul] at h
        dsimp only [entry] at inside
        omega
      have startRoom : start ≤ site*d.block :=
        (fieldStart_le d bounds _ _ (Nat.mod_lt _ bounds.processors) (Nat.mod_lt _ fields)).trans
          (Nat.mul_le_mul_right _ hs)
      simpa only [max_eq_right startRoom,Nat.sub_self,Nat.add_zero] using word entry

/-- Four operand-width multiples and ten extra bits suffice for the quartic intermediate
bound, including the entire private and live address space. -/
theorem placement_word_room {B b W : ℕ} (bound : B < 2^b) (wide : 4*b+6 ≤ W) :
    wordBound B < 2^W := by
  have h := Nat.pow_le_pow_left (show B+1 ≤ 2^b by omega) 4
  have eq : (2^b)^4 = 2^(4*b) := by rw [←pow_mul,Nat.mul_comm]
  have half : 32*(2^(4*b)) < 2^(4*b+6) := by rw [pow_add]; have := Nat.two_pow_pos (4*b); norm_num; omega
  exact ((Nat.mul_le_mul_left 32 (h.trans_eq eq)).trans_lt half).trans_le (Nat.pow_le_pow_right (by decide) wide)

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end
