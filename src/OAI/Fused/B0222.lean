-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0208
import OAI.Fused.B0076x4
import OAI.Fused.B0197x1
import OAI.Fused.B0211
import OAI.Fused.B0032
import OAI.Fused.B0028

-- SOURCE OAI.Computability.BorderVNP.RoutingISAAddressFit
section
/-! # Arithmetic fit at the physical routing addresses

These tests refer to the sizes of the public tables and the physical memory
positions, and do not quantify over machine traces.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

private theorem readFrameSafe {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0 + f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,
    addressOpFits]
  omega

/-- Fitting the stride, the frame, and the final physical address suffices for
every intermediate arithmetic operation and the positive link divisor. -/
theorem physicalAddress_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (frameRoom : pub 0 + 4 < 2^w) (teamsPos : 0 < frameField pub mem 1)
    (linkPos : 0 < frameField pub mem 4) (distinct : s 30 ≠ frameField pub mem 0)
    (strideRoom : 2 * frameField pub mem 3 + (frameField pub mem 1 - 1) * frameField pub mem 4 < 2^w)
    (addrRoom : physicalBitAddress (frameField pub mem 0) (frameField pub mem 1) (frameField pub mem 3)
      (frameField pub mem 4) (s 30) (s 31) < 2^w) :
    physicalAddress.safeReadOnly w pub mem s := by
  have nonzero : w ≠ 0 := by rintro rfl; simp at frameRoom
  by_cases side : s 30 < frameField pub mem 0 <;>
    simp (config := { decide := true }) [physicalAddress, Code.block, Code.safeReadOnly, readFrameSafe,
      readFrameFixed, Code.evalNat, addressOp, addressOpFits, side] <;>
    simp only [physicalBitAddress, side, ite_true, ite_false] at addrRoom <;>
    rw [Nat.mul_comm 2, Nat.add_comm (frameField pub mem 3 * 2)] at strideRoom addrRoom <;>
    omega

/-- Physical word-space assumptions for a single two-hop table lookup. -/
structure LegRoom (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) (u v y q : ℕ) : Prop where
  /-- The frame contains the ordered-leg total directory field. -/
  frame : pub 0 + 18 < 2^w
  /-- At least one team. -/
  teamsPos : 0 < frameField pub mem 1
  /-- Positive processor exterior width. -/
  linkPos : 0 < frameField pub mem 4
  /-- The partner computed for this call differs from the local team. -/
  distinct : (if frameField pub mem 0 = u then v else u) ≠ frameField pub mem 0
  /-- The two literal-width fields and all exterior fields fit in one word. -/
  stride : 2 * frameField pub mem 3 + (frameField pub mem 1 - 1) * frameField pub mem 4 < 2^w
  /-- Address of the accessed prefix table entry. -/
  triple : tripleIndex (frameField pub mem 17) (frameField pub mem 1) u v y < 2^w
  /-- Address of the accessed reverse total if this is the reverse orientation. -/
  pair : v < u → pairIndex (frameField pub mem 18) (frameField pub mem 1) v u < 2^w
  /-- The bit offset including broadcast, direction and preceding partners. -/
  position : legPosition pub mem u v y q < 2^w
  /-- The final word address in actual processor initialization memory. -/
  address : routedAddress pub mem u v y q < 2^w

/-- Physical array space, the fitted block position and fitted final address give
all no-wrap and division checks in the compiled leg address program. -/
theorem legAddress_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (room : LegRoom w pub mem (s 32) (s 33) (s 34) (s 35)) :
    legAddress.safeReadOnly w pub mem s := by
  obtain ⟨frame,teamsPos,linkPos,distinct,stride,triple,pair,position,address⟩ := room
  have mulBound : s 32 * frameField pub mem 1 + s 33 ≤
      (s 32 * frameField pub mem 1 + s 33) * frameField pub mem 1 :=
    Nat.le_mul_of_pos_right _ teamsPos
  by_cases reverse : s 33 < s 32 <;> by_cases localEnd : frameField pub mem 0 = s 32 <;>
    simp (config := { decide := true }) [legAddress, Code.block, readFrameSafe, readFrameFixed,
      Code.safeReadOnly, Code.evalNat, pairAddress, tripleAddress, addressOpFits, addressOp, reverse, localEnd] <;>
    simp only [tripleIndex, pairIndex, legPosition, routedAddress, reverse, localEnd, ite_true, ite_false,
      add_zero, true_implies, false_implies] at distinct triple pair position address
  all_goals repeat' first | apply physicalAddress_safe | apply And.intro
  all_goals first | assumption | omega | (simp (config := { decide := true }); first | assumption | rwa [localEnd])

/-- The positive relay period and fitted team count keep the quotient and both
ordinal skips in range. The selected leg then satisfies its own space checks. -/
theorem endpointAddress_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (teams : 2 < frameField pub mem 1) (fits : frameField pub mem 1 < 2^w)
    (room : LegRoom w pub mem (frameField pub mem 0)
      (endpointRelay (frameField pub mem 1) (frameField pub mem 0) (s 30) (s 31)) (s 30)
      (s 31 / (frameField pub mem 1 - 2))) :
    endpointAddress.safeReadOnly w pub mem s := by
  have frame := room.frame
  have nonzero : w ≠ 0 := by rintro rfl; simp at frame
  have modBound := Nat.mod_lt (s 31) (by omega : 0 < frameField pub mem 1 - 2)
  by_cases side : frameField pub mem 0 < s 30
  · by_cases first : s 31 % (frameField pub mem 1 - 2) < frameField pub mem 0 <;>
      by_cases second : Routing.skip (frameField pub mem 0) (s 31 % (frameField pub mem 1 - 2)) < s 30 <;>
      simp only [Routing.skip, first, ite_true, ite_false] at second <;>
      simp (config := { decide := true }) [endpointAddress, Code.block, readFrameSafe, readFrameFixed,
        Code.evalNat, Code.safeReadOnly, skipRegister, addressOp, addressOpFits, side, first, second] <;>
      simp only [endpointRelay, min_eq_left side.le, max_eq_right side.le, Routing.skip, first, second,
        ite_true, ite_false] at room
    all_goals repeat' first | apply legAddress_safe | apply And.intro
    all_goals first | omega | simpa (config := { decide := true }) using room
  · by_cases first : s 31 % (frameField pub mem 1 - 2) < s 30 <;>
      by_cases second : Routing.skip (s 30) (s 31 % (frameField pub mem 1 - 2)) < frameField pub mem 0 <;>
      simp only [Routing.skip, first, ite_true, ite_false] at second <;>
      simp (config := { decide := true }) [endpointAddress, Code.block, readFrameSafe, readFrameFixed,
        Code.evalNat, Code.safeReadOnly, skipRegister, addressOp, addressOpFits, side, first, second] <;>
      simp only [endpointRelay, min_eq_right (le_of_not_gt side), max_eq_left (le_of_not_gt side), Routing.skip,
        first, second, ite_true, ite_false] at room
    all_goals repeat' first | apply legAddress_safe | apply And.intro
    all_goals first | omega | simpa (config := { decide := true }) using room

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingWireMessages
section
/-! # A bijection on the actual exterior wire assignment

For an unordered pair the RAM layout concatenates the common prefix, the leg
with the lower-numbered endpoint, the opposite leg, and the zero-padding
suffix. The two-leg order and the quotients agree with the computed addresses.
This identifies the physical processor-by-partner bit variables with precisely
the message variables used in the multiplicity proof.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

/-- A leg starts at an endpoint distinct from its relay. -/
theorem hop_ne_relay {R : ℕ} {hR : 2 < R} {width : Fin R → Fin R → ℕ}
    {u v : Fin R} (p : Hop hR width u v) : u ≠ v := by
  obtain ⟨j,i,hi⟩ := p
  by_cases h : u = j
  · simp only [pairBits,dite_eq_right (not_ne_iff.mpr h),Finset.notMem_empty] at hi
  · rw [pairBits,dite_eq_left h] at hi
    exact (Finset.mem_filter.mp hi).2 ▸ (relay_ne_endpoints hR h i).1.symm

/-- Geometry of the four consecutive regions in every unordered physical block. -/
structure WireLayout (R r link : ℕ) where
  /-- Enough teams for a nonempty relay pool. -/
  three : 2 < R
  /-- All teams use the same public unordered demand lists. -/
  width : Fin R → Fin R → ℕ
  /-- Length of the common broadcast in each block. -/
  header : ℕ
  /-- Both directed uses and the header fit in the real physical block. -/
  fits (b : Block R) : header + legLoad three width b.val.1 b.val.2 +
    legLoad three width b.val.2 b.val.1 ≤ r*link

namespace WireLayout

variable {R r link : ℕ} (L : WireLayout R r link)

/-- The number of unused physical bits on one block. -/
def slack (b : Block R) : ℕ :=
  r*link-(L.header+legLoad L.three L.width b.val.1 b.val.2+legLoad L.three L.width b.val.2 b.val.1)

/-- Every unused physical bit carries its unordered block and its suffix index. -/
abbrev Padding := (b : Block R) × Fin (L.slack b)

/-- The logical variable occupying a word of the physical unordered block. -/
abbrev Slot (b : Block R) :=
  Fin L.header ⊕ Hop L.three L.width b.val.1 b.val.2 ⊕
  Hop L.three L.width b.val.2 b.val.1 ⊕ Fin (L.slack b)

/-- The four regions, in the exact order tested by the word RAM. -/
def position (b : Block R) : L.Slot b ≃ Fin (r*link) :=
  let hi := (Equiv.sumCongr (legEquiv L.three L.width b.val.2 b.val.1) (Equiv.refl _)).trans finSumFinEquiv
  let lo := (Equiv.sumCongr (legEquiv L.three L.width b.val.1 b.val.2) hi).trans finSumFinEquiv
  ((Equiv.sumCongr (Equiv.refl _) lo).trans finSumFinEquiv).trans (finCongr (by
    dsimp [slack]
    have := L.fits b
    omega))

/-- Header bits occupy the unshifted prefix. -/
theorem position_header (b : Block R) (i : Fin L.header) :
    (L.position b (.inl i)).val = i.val := rfl

/-- Ordinal of a used leg with the lower team as its endpoint. -/
theorem position_low (b : Block R) (p : Hop L.three L.width b.val.1 b.val.2) :
    (L.position b (.inr (.inl p))).val = L.header + (legEquiv L.three L.width _ _ p).val := rfl

/-- Ordinal of a used leg with the higher team as its endpoint. -/
theorem position_high (b : Block R) (p : Hop L.three L.width b.val.2 b.val.1) :
    (L.position b (.inr (.inr (.inl p)))).val =
      L.header + (legLoad L.three L.width b.val.1 b.val.2 + (legEquiv L.three L.width _ _ p).val) := rfl

/-- Unused bits start immediately after both complete legs. -/
theorem position_padding (b : Block R) (i : Fin (L.slack b)) :
    (L.position b (.inr (.inr (.inr i)))).val =
      L.header + (legLoad L.three L.width b.val.1 b.val.2 +
        (legLoad L.three L.width b.val.2 b.val.1 + i.val)) := rfl

/-- The actual bit-coordinate space, per block, is processor number times
local link position in row-major order. -/
def coordinates (b : Block R) : L.Slot b ≃ Fin r × Fin link :=
  (L.position b).trans finProdFinEquiv.symm

/-- The typed message value in each of the four regions. -/
def regionValues (m : Messages L.three L.width (Fin L.header → Bool) L.Padding)
    (b : Block R) : L.Slot b → Bool :=
  Sum.elim (m.broadcast b) (Sum.elim (m.hop b.val.1 b.val.2)
    (Sum.elim (m.hop b.val.2 b.val.1) (fun i ↦ m.padding ⟨b,i⟩)))

/-- Recover a typed message from the bit values on the four regions. -/
def fromRegions (value : (b : Block R) → L.Slot b → Bool) :
    Messages L.three L.width (Fin L.header → Bool) L.Padding where
  broadcast b i := value b (.inl i)
  hop u v p := if h : u < v then value ⟨(u,v),h⟩ (.inr (.inl p))
    else if h' : v < u then value ⟨(v,u),h'⟩ (.inr (.inr (.inl p)))
    else false
  padding i := value i.1 (.inr (.inr (.inr i.2)))

private theorem values_fromRegions (value : (b : Block R) → L.Slot b → Bool) :
    L.regionValues (L.fromRegions value) = value := by
  funext b s
  rcases s with a | a | a | a
  · rfl
  · simp [regionValues,fromRegions,b.property]
  · simp [regionValues,fromRegions,b.property,not_lt.mpr b.property.le]
  · rfl

private theorem from_regionValues (m : Messages L.three L.width (Fin L.header → Bool) L.Padding) :
    L.fromRegions (L.regionValues m) = m := by
  cases m with
  | mk broadcast hop pad =>
    unfold fromRegions
    congr 1
    funext u v p
    rcases lt_or_gt_of_ne (hop_ne_relay p) with h | h
    · simp [regionValues,h]
    · simp [regionValues,h,not_lt.mpr h.le]

/-- No physical wire bits or message variables are gained or lost when
partitioning the actual exterior array into common headers, both legs, and padding. -/
def exteriorEquiv : (Block R × Fin r × Fin link → Bool) ≃
    Messages L.three L.width (Fin L.header → Bool) L.Padding where
  toFun ext := L.fromRegions (fun b s ↦ ext (b,L.coordinates b s))
  invFun m := fun x ↦ L.regionValues m x.1 ((L.coordinates x.1).symm x.2)
  left_inv ext := by
    funext x
    dsimp only
    rw [L.values_fromRegions]
    simp
  right_inv m := by
    have h : (fun b s ↦ L.regionValues m b ((L.coordinates b).symm (L.coordinates b s))) =
        L.regionValues m := by funext b s; simp
    dsimp only
    rw [h,L.from_regionValues]

/-- Every logical term has exactly one actual exterior bit assignment, with
all unused wire bits forced to zero by the checked message conditions. -/
theorem existsUnique_exterior (fixedBlock : Block R) (header : Fin L.header → Bool)
    (sourceHigh : Fin R → Fin R → ℕ → Bool) (payload : Fin R → Fin R → ℕ → Bool) :
    ∃! ext : Block R × Fin r × Fin link → Bool,
      Checks L.three L.width fixedBlock header sourceHigh payload (L.exteriorEquiv ext) := by
  obtain ⟨m,valid,unique⟩ := existsUnique_messages (Pad := L.Padding) L.three L.width fixedBlock
    header sourceHigh payload
  exact ⟨L.exteriorEquiv.symm m,by simpa using valid, fun ext h ↦
    L.exteriorEquiv.injective (by simpa using unique (L.exteriorEquiv ext) h)⟩

end WireLayout
end Routing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableState
section
/-! # Straight-line natural semantics for the scheduling table

The scheduler writes memory in its loop bodies. The pair of register and memory
functions here records the result of every store. The guard for each arithmetic
instruction checks its actual operands before using the unsigned word operation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Unbounded natural readings of a register bank and its addressed shared memory. -/
structure NatState where
  /-- All 64 register values. -/
  reg : Reg → ℕ
  /-- Value at each shared-memory address. -/
  mem : ℕ → ℕ

/-- Read the physical words into the natural state. -/
def NatState.ofWords {w : ℕ} (s : Bank w) (m : Memory w) : NatState :=
  ⟨readings s, readings m⟩

/-- Natural state returned by a straight-line block with conditional branches and stores. -/
def Code.fixedEval (pub : Arg → ℕ) : Code → NatState → NatState
  | .seq a b, s => b.fixedEval pub (a.fixedEval pub s)
  | .ifLt x y a b, s => if s.reg x < s.reg y then a.fixedEval pub s else b.fixedEval pub s
  | .ifEq x y a b, s => if s.reg x = s.reg y then a.fixedEval pub s else b.fixedEval pub s
  | .store a v, s => ⟨s.reg, Function.update s.mem (s.reg a) (s.reg v)⟩
  | c, s => ⟨c.evalNat pub s.mem s.reg, s.mem⟩

/-- Every register below the protected boundary survives all conditional paths, including
paths with writes to shared memory. -/
theorem Code.fixedEval_protected (c : Code) (pub : Arg → ℕ) (z : NatState) {lo : ℕ}
    (hc : c.protects lo = true) (j : Reg) (hj : j.val < lo) :
    (c.fixedEval pub z).reg j = z.reg j := by
  induction c generalizing z with
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    exact (ihb _ hb).trans (iha z ha)
  | ifEq x y a b iha ihb | ifLt x y a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    simp only [Code.fixedEval]
    split
    · exact iha _ ha
    · exact ihb _ hb
  | store => rfl
  | _ => exact Code.evalNat_protected _ pub z.mem z.reg hc j hj

/-- No rejection, overflow or unsupported instruction on the taken straight-line path. -/
def Code.fixedSafe (w : ℕ) (pub : Arg → ℕ) : Code → NatState → Prop
  | .seq a b, s => a.fixedSafe w pub s ∧ b.fixedSafe w pub (a.fixedEval pub s)
  | .ifLt x y a b, s => if s.reg x < s.reg y then a.fixedSafe w pub s else b.fixedSafe w pub s
  | .ifEq x y a b, s => if s.reg x = s.reg y then a.fixedSafe w pub s else b.fixedSafe w pub s
  | .store .., _ => True
  | c, s => c.safeReadOnly w pub s.mem s.reg

/-- Bounded native execution reaching a postcondition on the full physical state. -/
def BoundedRun {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (c : Code)
    (s : Bank w) (m : Memory w) (bound : ℕ) (post : NatState → Prop) : Prop :=
  ∃ es t mt, Runs pub macros c s m es t mt ∧ traceCost es ≤ bound ∧ post (.ofWords t mt)

private theorem ofWords_update_mem {w : ℕ} (s : Bank w) (m : Memory w) (a : ℕ) (v : Word w) :
    NatState.ofWords s (Function.update m a v) =
      ⟨readings s, Function.update (readings m) a v.val⟩ := by
  apply congrArg (NatState.mk (readings s))
  funext i
  by_cases h : i = a <;> simp [readings, h]

/-- Every safe straight-line path of the natural evaluator executes at word width
`w` with the exact final register and memory readings. -/
theorem Code.runFixed {w : ℕ} (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (safe : c.fixedSafe w (readings pub) (.ofWords s m)) :
    BoundedRun pub macros c s m c.slots (· = c.fixedEval (readings pub) (.ofWords s m)) := by
  induction c generalizing s m with
  | seq a b iha ihb =>
    obtain ⟨es,t,mt,ra,ha,he⟩ := iha s m safe.1
    obtain ⟨fs,u,mu,rb,hb,hf⟩ := ihb t mt (he ▸ safe.2)
    refine ⟨_,u,mu,ra.seq rb,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add ha hb),?_⟩
    simpa only [Code.fixedEval, ← he] using hf
  | ifLt x y a b iha ihb =>
    by_cases h : s x < s y
    · have h' : (NatState.ofWords s m).reg x < (NatState.ofWords s m).reg y := h
      obtain ⟨es,t,mt,r,hc,he⟩ := iha s m (by simpa [Code.fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifLt (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
    · have h' : ¬ (NatState.ofWords s m).reg x < (NatState.ofWords s m).reg y := h
      obtain ⟨es,t,mt,r,hc,he⟩ := ihb s m (by simpa [Code.fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifLt (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
  | ifEq x y a b iha ihb =>
    by_cases h : s x = s y
    · have h' : (NatState.ofWords s m).reg x = (NatState.ofWords s m).reg y := congrArg Fin.val h
      obtain ⟨es,t,mt,r,hc,he⟩ := iha s m (by simpa [fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifEq (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
    · have h' : (NatState.ofWords s m).reg x ≠ (NatState.ofWords s m).reg y := fun e => h (Fin.ext e)
      obtain ⟨es,t,mt,r,hc,he⟩ := ihb s m (by simpa [fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifEq (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
  | store a v => exact ⟨_,_,_,Runs.store pub macros a v s m,le_rfl,ofWords_update_mem ..⟩
  | nop | constant | publicWord | copy | binary | load =>
    obtain ⟨es,t,r,hc,he⟩ := Code.runReadOnly _ pub macros m s safe
    exact ⟨es,t,m,r,hc,congrArg (fun z => NatState.mk z (readings m)) he⟩
  | _ => exact safe.elim

/-- Sequencing bounded executions adds the two time allowances. -/
theorem BoundedRun.seq {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {a b : Code} {s : Bank w} {m : Memory w} {v t : ℕ} {P Q : NatState → Prop}
    (first : BoundedRun pub macros a s m v P)
    (next : ∀ u mu, P (.ofWords u mu) → BoundedRun pub macros b u mu t Q) :
    BoundedRun pub macros (.seq a b) s m (v+t) Q := by
  obtain ⟨es,u,mu,r,hr,hp⟩ := first
  obtain ⟨fs,z,mz,r',hr',hq⟩ := next u mu hp
  exact ⟨_,z,mz,r.seq r',(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hr hr'),hq⟩

/-- Weaken a postcondition or enlarge the allowed tick budget. -/
theorem BoundedRun.mono {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m : Memory w} {v t : ℕ} {P Q : NatState → Prop}
    (run : BoundedRun pub macros c s m v P) (hb : v ≤ t) (hq : ∀ z, P z → Q z) :
    BoundedRun pub macros c s m t Q := by
  obtain ⟨es,u,mu,r,hc,hp⟩ := run
  exact ⟨es,u,mu,r,hc.trans hb,hq _ hp⟩

/-- A native counted loop consumes one guard tick per iteration and one final guard tick.
The supplied invariant includes the actual counter and bound registers at every stage. -/
theorem run_counted_loop {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (x y : Reg) (body : Code) (N cost : ℕ) (P : ℕ → NatState → Prop)
    (regs : ∀ i z, P i z → z.reg x = i ∧ z.reg y = N)
    (step : ∀ i < N, ∀ s m, P i (.ofWords s m) → BoundedRun pub macros body s m cost (P (i+1)))
    (i : ℕ) (hi : i ≤ N) (s : Bank w) (m : Memory w) (hp : P i (.ofWords s m)) :
    BoundedRun pub macros (.whileLt x y body) s m ((N-i)*(cost+1)+1) (P N) := by
  obtain ⟨hx,hy⟩ := regs i _ hp
  change (s x).val = i at hx
  change (s y).val = N at hy
  by_cases h : i = N
  · rw [h] at hp ⊢
    exact ⟨_,s,m,Runs.whileDone (show ¬ (s x).val < (s y).val by omega),by simp [traceCost,tick,
      VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],hp⟩
  · have hlt : i < N := by omega
    obtain ⟨es,u,mu,r,hc,hq⟩ := step i hlt s m hp
    obtain ⟨fs,z,mz,r',hc',hp'⟩ := run_counted_loop pub macros x y body N cost P regs step
      (i+1) hlt u mu hq
    refine ⟨_,z,mz,Runs.whileStep (show (s x).val < (s y).val by omega) r r',?_,hp'⟩
    change 1 + traceCost (es ++ fs) ≤ _
    rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    have he : N-i = (N-(i+1))+1 := by omega
    rw [he, Nat.add_mul, one_mul]
    omega
termination_by N-i

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableModel
section
/-! # Allocated arrays and their mathematical scheduling image

The input frame names all six disjoint address intervals. Transmission records use seven
words. The scheduler reads their kind, endpoints, and width. The remaining fields describe
payload locations and are left untouched. The output width table is upper triangular and
the ordinal of a record is the prefix width of its endpoint pair.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- Memory intervals occupied by the scheduler. -/
inductive TableArray where
  | frame | records | widths | offsets | used | ordinals
  deriving DecidableEq

/-- Addresses and dimensions carried by the packed scheduling frame. -/
structure TableLayout where
  /-- Base of the public frame. -/
  frame : ℕ
  /-- Number of physical teams. -/
  teams : ℕ
  /-- Number of transmission records. -/
  count : ℕ
  /-- Base of the array of seven-word transmission records. -/
  records : ℕ
  /-- Base of the square table of pair widths. -/
  widths : ℕ
  /-- Base of the cubic table of partner offsets. -/
  offsets : ℕ
  /-- Base of the square table of oriented leg totals. -/
  used : ℕ
  /-- Base of the transmission record prefix ordinals. -/
  ordinals : ℕ

/-- Initial address of an allocated interval. -/
def TableLayout.base (l : TableLayout) : TableArray → ℕ
  | .frame => l.frame
  | .records => l.records
  | .widths => l.widths
  | .offsets => l.offsets
  | .used => l.used
  | .ordinals => l.ordinals

/-- Number of words occupied by the corresponding interval. -/
def TableLayout.length (l : TableLayout) : TableArray → ℕ
  | .frame => 21
  | .records => 7*l.count
  | .widths | .used => l.teams^2
  | .offsets => l.teams^3
  | .ordinals => l.count

/-- Membership in the allocated half-open interval, using ordinary word addresses. -/
def TableLayout.contains (l : TableLayout) (a : TableArray) (i : ℕ) : Prop :=
  l.base a ≤ i ∧ i < l.base a+l.length a

/-- The six intervals are disjoint and addressable, including the square loop bound
stored as a word and the positive relay period `teams-2`. -/
structure TableLayout.Allocated (l : TableLayout) (w : ℕ) : Prop where
  /-- At least three teams are available. -/
  teamCount : 2 < l.teams
  /-- The squared team count itself fits a register. -/
  square : l.teams^2 < 2^w
  /-- Every occupied address fits an unsigned word. -/
  fits : ∀ a, l.base a + l.length a ≤ 2^w
  /-- Distinct arrays occupy disjoint intervals. -/
  separate : ∀ a b i, a ≠ b → l.contains a i → ¬ l.contains b i

/-- Public transmission columns accessed during schedule construction. -/
structure TableRow where
  /-- Kind zero or one. -/
  kind : ℕ
  /-- First team endpoint. -/
  first : ℕ
  /-- Second team endpoint. -/
  second : ℕ
  /-- The number of wire bits carried by this record. -/
  width : ℕ

/-- Register values shared by the setup and the scheduling loops. -/
def TableLayout.regValue (l : TableLayout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => l.teams | 4 => l.teams*l.teams | 5 => l.teams-2
  | 6 => l.records | 7 => l.count | 8 => l.widths | 9 => l.offsets | 10 => l.used
  | 11 => l.ordinals | 12 => 7 | _ => 0

/-- The thirteen persistent configuration registers have their declared contents. -/
def TableLayout.ready (l : TableLayout) (s : NatState) : Prop :=
  ∀ j : Reg, j.val ≤ 12 → s.reg j = l.regValue j.val

/-- Straight-line code writing only scratch registers preserves the scheduling configuration. -/
theorem TableLayout.ready_fixed {l : TableLayout} {z : NatState} (h : l.ready z)
    {c : Code} (hc : c.protects 13 = true) (pub : Arg → ℕ) : l.ready (c.fixedEval pub z) := by
  intro j hj
  exact (c.fixedEval_protected pub z hc j (by omega)).trans (h j hj)

/-- The frame slot values loaded by the scheduler. -/
def TableLayout.frameFields (l : TableLayout) (mem : ℕ → ℕ) : Prop :=
  mem (l.frame+1) = l.teams ∧ mem (l.frame+12) = l.records ∧ mem (l.frame+13) = l.count ∧
  mem (l.frame+16) = l.widths ∧ mem (l.frame+17) = l.offsets ∧ mem (l.frame+18) = l.used ∧
  mem (l.frame+20) = l.ordinals

/-- Contents of the four columns of the transmission record used by the public pass. -/
def TableLayout.recordsMatch (l : TableLayout) (row : ℕ → TableRow) (mem : ℕ → ℕ) : Prop :=
  ∀ i < l.count, let b := 7*i+l.records
    mem b = (row i).kind ∧ mem (b+1) = (row i).first ∧
      mem (b+2) = (row i).second ∧ mem (b+3) = (row i).width

/-- Row-major unordered pair key, always in the upper triangle. -/
def TableLayout.pairKey (l : TableLayout) (u v : ℕ) : ℕ := min u v*l.teams+max u v

/-- Width contributed to a specific pair by a prefix of the descriptor table. -/
def TableLayout.pairWidth (l : TableLayout) (row : ℕ → TableRow) (i key : ℕ) : ℕ :=
  ∑ j ∈ range i, if (row j).first ≠ (row j).second ∧ l.pairKey (row j).first (row j).second = key
    then (row j).width else 0

/-- The starting ordinal assigned to a transmission interval by the public pass. -/
def TableLayout.ordinal (l : TableLayout) (row : ℕ → TableRow) (i : ℕ) : ℕ :=
  if (row i).first = (row i).second then 0 else l.pairWidth row i (l.pairKey (row i).first (row i).second)

/-- One partner's length on an oriented leg, from the actual round-robin schedule. -/
def TableLayout.partnerLength (l : TableLayout) (row : ℕ → TableRow) (u v j : ℕ) : ℕ :=
  if h : u < l.teams ∧ v < l.teams ∧ j < l.teams then
    Routing.scheduledLength ⟨u,h.1⟩ ⟨j,h.2.2⟩ ⟨v,h.2.1⟩ (l.pairWidth row l.count (l.pairKey u j))
  else 0

/-- Offset of partner `j`, or total length at the terminal index `j=teams`. -/
def TableLayout.legPrefix (l : TableLayout) (row : ℕ → TableRow) (u v j : ℕ) : ℕ :=
  ∑ k ∈ range j, l.partnerLength row u v k

/-- Well-formed public endpoint descriptors with addressable total widths. -/
structure TableLayout.RowsFit (l : TableLayout) (w : ℕ) (row : ℕ → TableRow) : Prop where
  /-- All records have a valid kind and two in-range endpoints. -/
  labels : ∀ i < l.count, (row i).kind < 2 ∧ (row i).first < l.teams ∧ (row i).second < l.teams
  /-- Sum of every recorded width fits in one word. -/
  widths : (∑ i ∈ range l.count, (row i).width) < 2^w

/-- A stored index has the form base plus an offset within the corresponding array. -/
theorem TableLayout.contains_offset (l : TableLayout) {a : TableArray} {i : ℕ} (hi : i < l.length a) :
    l.contains a (l.base a+i) := ⟨Nat.le_add_right .., Nat.add_lt_add_left hi _⟩

/-- Prefix pair width is at most the sum of the original widths, independent of the number
of represented bits. -/
theorem TableLayout.pairWidth_le_sum (l : TableLayout) (row : ℕ → TableRow) {i : ℕ}
    (hi : i ≤ l.count) (key : ℕ) : l.pairWidth row i key ≤ ∑ j ∈ range l.count, (row j).width :=
  (Finset.sum_le_sum fun j _ => by split <;> omega).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hi) fun _ _ _ => Nat.zero_le _)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableEvents
section
/-! # Choice-free, positive traces of the native scheduling instructions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- An ordinary unsigned fragment has no private calls, binary choices, or sign operations. -/
def Code.unsigned : Code → Bool
  | .sign .. | .call .. | .choose .. => false
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b => a.unsigned && b.unsigned
  | .whileLt _ _ a => a.unsigned
  | _ => true

private theorem atom_positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {bs : List Bool} {v : List (Word w)} {z : TeamRAM.Sign}
    (hc : c.unsigned = true) (ha : (c.atom pub macros s).advance bs v = some (t,z)) :
    bs = [] ∧ z = .plus := by
  cases c with
  | binary op d x y =>
    by_cases h : (op = .div ∨ op = .mod) ∧ s y = 0
    · simp only [Code.atom, ite_eq_left h, TeamRAM.Instr.advance, reduceCtorEq] at ha
    · simp only [Code.atom, ite_eq_right h] at ha
      cases bs <;> cases v <;> simp_all [TeamRAM.Instr.advance]
  | load | store =>
    cases bs <;> cases v with
    | nil => simp_all [Code.atom, TeamRAM.Instr.advance]
    | cons v vs => cases vs <;> simp_all [Code.atom, TeamRAM.Instr.advance]
  | _ => cases bs <;> cases v <;> simp_all [Code.unsigned, Code.atom, TeamRAM.Instr.advance]

/-- Every recorded event in a successfully executed unsigned program consumes no
choices and contributes positive sign. This includes all loop guards. -/
theorem Runs.unsigned_events {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) (hc : c.unsigned = true) :
    ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus := by
  induction r with
  | atom _ _ ha =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact atom_positive hc ha
  | seq _ _ ih ih' =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    exact fun e he => (List.mem_append.mp he).elim (ih hl e) (ih' hr e)
  | ifLt _ ih | ifEq _ ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨rfl,rfl⟩
    · exact ih (by split <;> assumption) e he
  | choose => contradiction
  | whileDone =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨rfl,rfl⟩
  | whileStep _ _ _ ih ih' =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨rfl,rfl⟩
    · exact (List.mem_append.mp he).elim (ih hc e) (ih' hc e)

/-- The scheduling program has only deterministic unsigned opcodes. -/
theorem scheduleTable_unsigned : scheduleTable.unsigned = true := by decide

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.LabelIndex
section
/-! # Sparse incidence directories for the public label chooser (§8.1)

The input consists of three-word oriented cables and seven-word deliveries. Two
four-word incidence nodes are reserved per cable. A node stores the previous head,
orientation, opposite endpoint and full width. Zero is the empty list and node
ordinal `j` is referenced by `j+1`. Per-cell data demand is aggregated in one
word. Both mean tables use denominator `Z²`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- Addressed input and output arrays of the chooser. -/
structure Layout where
  /-- Oriented cable triples. -/
  cables : ℕ
  /-- Cable count. -/
  cableCount : ℕ
  /-- Seven-word delivery rows. -/
  deliveries : ℕ
  /-- Delivery count. -/
  deliveryCount : ℕ
  /-- Number of cells in public order. -/
  cells : ℕ
  /-- Per-cell incidence heads. -/
  heads : ℕ
  /-- Four-word incidence nodes. -/
  nodes : ℕ
  /-- Per-cell total delivery width. -/
  data : ℕ
  /-- Ordered-pair cable mean numerators. -/
  cableMean : ℕ
  /-- Per-label data mean numerators. -/
  dataMean : ℕ
  /-- Number of labels. -/
  labels : ℕ

/-- Decode the words used by the reconstruction and chooser. -/
def layout (frame : ℕ) (m : ℕ → ℕ) : Layout :=
  let f j := m (frame+j)
  ⟨f 6,f 7,f 8,f 9,f 11,f 49,f 50,f 51,f 52,f 53,f 56⟩

/-- A persistent sparse-list insertion in the natural memory model. -/
def push (m : ℕ → ℕ) (heads nodes ordinal cell dir other width : ℕ) : ℕ → ℕ :=
  let b := nodes+ordinal*4
  let h := heads+cell
  Function.update (Function.update (Function.update (Function.update
    (Function.update m b (m h)) (b+1) dir) (b+2) other) (b+3) width) h (ordinal+1)

/-- Working memory and the two original total volumes. -/
structure Acc where
  /-- Sparse directory in ordinary addressed memory. -/
  mem : ℕ → ℕ
  /-- Cumulative cable volume. -/
  cableTotal : ℕ
  /-- Cumulative data volume. -/
  dataTotal : ℕ

/-- The five passes of the directory builder. -/
inductive Phase where
  | clear | cable | delivery | cableBins | dataBins
  deriving DecidableEq

/-- Number of rows scanned in each pass. -/
def Phase.count (l : Layout) : Phase → ℕ
  | .clear => l.cells
  | .cable => l.cableCount
  | .delivery => l.deliveryCount
  | .cableBins => l.labels*l.labels
  | .dataBins => l.labels

/-- One reference row, reading its actual input columns and writing only its
heads, nodes, demand, or initial means. -/
def Phase.step (p : Phase) (l : Layout) (i : ℕ) (a : Acc) : Acc :=
  let m := a.mem
  match p with
  | .clear => { a with mem := Function.update (Function.update m (l.heads+i) 0) (l.data+i) 0 }
  | .cable =>
    let b := l.cables+i*3
    let x := m b
    let y := m (b+1)
    let d := m (b+2)
    let m' := push m l.heads l.nodes (i*2) x 0 y d
    if x = y then a else { a with mem := push m' l.heads l.nodes (i*2+1) y 1 x d, cableTotal := a.cableTotal+d }
  | .delivery =>
    let b := l.deliveries+i*7
    let dest := l.data+m (b+4)
    let d := m (b+6)
    { a with mem := Function.update m dest (m dest+d), dataTotal := a.dataTotal+d }
  | .cableBins => { a with mem := Function.update m (l.cableMean+i) a.cableTotal }
  | .dataBins => { a with mem := Function.update m (l.dataMean+i) (a.dataTotal*l.labels) }

/-- Memory and volumes after a prefix of a pass. -/
def Phase.prefix (p : Phase) (l : Layout) (a : Acc) : ℕ → Acc
  | 0 => a
  | i+1 => p.step l i (p.prefix l a i)

/-- Full addressed result including preservation outside the written locations. -/
def image (l : Layout) (m : ℕ → ℕ) : Acc :=
  ([.clear,.cable,.delivery,.cableBins,.dataBins] : List Phase).foldl
    (fun a p => p.prefix l a (p.count l)) ⟨m,0,0⟩

/-- Registers 0–17 hold the constants, addresses and dimensions during all passes. -/
def Layout.param (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 7
  | 6 => l.cables | 7 => l.cableCount | 8 => l.deliveries | 9 => l.deliveryCount
  | 10 => l.cells | 11 => l.heads | 12 => l.nodes | 13 => l.data
  | 14 => l.cableMean | 15 => l.dataMean | 16 => l.labels | 17 => l.labels*l.labels | _ => 0

/-- The physical registers and memory agree with the sparse directory and its totals. -/
def Ready (l : Layout) (a : Acc) (z : NatState) : Prop :=
  (∀ j : Reg, j.val < 18 → z.reg j = l.param j.val) ∧
    z.reg 18 = a.cableTotal ∧ z.reg 19 = a.dataTotal ∧ z.mem = a.mem

/-- Load the actual public frame and initialize both volumes. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,.constant 4 4,.constant 5 7,
  readFrame 6 62 63 6,readFrame 7 62 63 7,readFrame 8 62 63 8,readFrame 9 62 63 9,
  readFrame 10 62 63 11,readFrame 11 62 63 49,readFrame 12 62 63 50,readFrame 13 62 63 51,
  readFrame 14 62 63 52,readFrame 15 62 63 53,readFrame 16 62 63 56,.binary .mul 17 16 16,
  .copy 18 0,.copy 19 0]

/-- Prepend the node with ordinal in register 25 to the incidence list of `cell`. -/
def insertNode (cell other dir : Reg) : Code := .block [
  .binary .add 26 11 cell,.load 27 26,.binary .mul 28 25 4,.binary .add 28 12 28,
  .store 28 27,.binary .add 28 28 1,.store 28 dir,.binary .add 28 28 1,.store 28 other,
  .binary .add 28 28 1,.store 28 24,.binary .add 29 25 1,.store 26 29]

/-- Native calculation for one compressed descriptor or initial bin. -/
def Phase.row : Phase → Code
  | .clear => .block [.binary .add 21 11 20,.store 21 0,.binary .add 21 13 20,.store 21 0]
  | .cable => .block [
    .binary .mul 21 20 3,.binary .add 21 6 21,.load 22 21,.binary .add 21 21 1,
    .load 23 21,.binary .add 21 21 1,.load 24 21,.ifEq 22 23 .nop (.block [.binary .mul 25 20 2,
      insertNode 22 23 0,.binary .add 25 25 1,insertNode 23 22 1,.binary .add 18 18 24])]
  | .delivery => .block [
    .binary .mul 21 20 5,.binary .add 21 8 21,.binary .add 21 21 4,.load 22 21,
    .binary .add 21 21 2,.load 24 21,.binary .add 26 13 22,.load 27 26,
    .binary .add 27 27 24,.store 26 27,.binary .add 19 19 24]
  | .cableBins => .block [.binary .add 21 14 20,.store 21 18]
  | .dataBins => .block [.binary .add 21 15 20,.binary .mul 24 19 16,.store 21 24]

/-- Register that holds a pass's length. -/
def Phase.boundReg : Phase → Reg
  | .clear => 10 | .cable => 7 | .delivery => 9 | .cableBins => 17 | .dataBins => 16

/-- One pass is a zero-initialized counted loop with a single cursor advance per row. -/
def Phase.scan (p : Phase) : Code := .seq (.constant 20 0)
  (.whileLt 20 p.boundReg (.seq p.row (.binary .add 20 20 1)))

/-- Fixed program that initializes the adjacency, per-cell loads and means. -/
def program : Code := .block [setup,Phase.clear.scan,Phase.cable.scan,Phase.delivery.scan,
  Phase.cableBins.scan,Phase.dataBins.scan]

/-- Initialization never branches nondeterministically or calls a private macro. -/
theorem program_deterministic : program.deterministic = true := by decide

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISARowAccum
section
/-! # Counting the selected directions of one physical cube packet

The selector supplies one directed edge per slot. A word encodes its vertex
followed by its direction in mixed radix, so its remainder modulo the cube
dimension is the candidate cut. Each slot causes one increment by the edge
width in the contiguous row array, irrespective of the size of the tensor table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase Physical
open scoped BigOperators

/-- The physical edge-width sum in a direction is the sum of selector slots in that direction. -/
theorem packet_direction_sum {n d blocks h K : ℕ} (b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (p : Packet n d blocks) (j : Fin (n+1)) :
    crossCount b s select (.inl p) j = ∑ k : Fin h, if ((select p).2 k).2 = j then s else 0 := by
  classical
  simp only [crossCount,payload]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨v,c⟩ := (select p).2 k
  by_cases eq : c = j
  · subst c
    simp [onEdge]
  · simp [onEdge, Ne.symm eq,eq]

/-- RAM image after the first `i` selected directions have been tallied. -/
def packetImage (original : ℕ → ℕ) (base width : ℕ) (dir : ℕ → ℕ) (i a : ℕ) : ℕ :=
  original a + ∑ k ∈ Finset.range i, if a = base + dir k then width else 0

private theorem packetImage_succ (old : ℕ → ℕ) (base width : ℕ) (dir : ℕ → ℕ) (i : ℕ) :
    Function.update (packetImage old base width dir i) (base+dir i)
      (packetImage old base width dir i (base+dir i) + width) =
      packetImage old base width dir (i+1) := by
  funext a
  by_cases eq : a = base+dir i <;>
    simp [packetImage,eq,Finset.sum_range_succ,Nat.add_assoc]

/-- The final RAM image adds exactly the physical packet's contribution in each candidate cut. -/
theorem packetImage_crossCount {n d blocks K h : ℕ} (b s base : ℕ)
    (select : Packet n d blocks → Selector n K h) (p : Packet n d blocks) (old dir : ℕ → ℕ)
    (digits : ∀ k : Fin h, dir k = ((select p).2 k).2.val) (j : Fin (n+1)) :
    packetImage old base s dir h (base+j) = old (base+j) + crossCount b s select (.inl p) j := by
  rw [packet_direction_sum, packetImage, ← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [digits, Nat.add_left_cancel_iff, Fin.val_inj]
  split <;> split <;> simp_all

/-- A fixed packet step. Registers 45–49 contain row base, dimension, selector base,
slot count and width. The cursor is 50, and 55 holds one. -/
def packetStep : RoutingISA.Code := .block [
  .binary .add 51 47 50, .load 52 51, .binary .mod 52 52 46,
  .binary .add 53 45 52, .load 54 53, .binary .add 54 54 49, .store 53 54,
  .binary .add 50 50 55]

/-- Initialize the two private loop registers and tally every selected slot. -/
def packetLoop : RoutingISA.Code := .seq (.block [.constant 50 0,.constant 55 1])
  (.whileLt 50 48 packetStep)

private def packetReady (base dim src count width : ℕ) (z : NatState) : Prop :=
  z.reg 45 = base ∧ z.reg 46 = dim ∧ z.reg 47 = src ∧ z.reg 48 = count ∧ z.reg 49 = width

private theorem packetReady_keep {base dim src count width : ℕ} {z : NatState} {c : RoutingISA.Code}
    (hz : packetReady base dim src count width z) (hc : c.protects 50 = true) (env : Arg → ℕ) :
    packetReady base dim src count width (c.fixedEval env z) := by
  obtain ⟨a,b,d,e,f⟩ := hz
  exact ⟨(c.fixedEval_protected env z hc 45 (by decide)).trans a,
    (c.fixedEval_protected env z hc 46 (by decide)).trans b,
    (c.fixedEval_protected env z hc 47 (by decide)).trans d,
    (c.fixedEval_protected env z hc 48 (by decide)).trans e,
    (c.fixedEval_protected env z hc 49 (by decide)).trans f⟩

/-- The actual packet fragment reads every compact edge ordinal and writes its width to
the corresponding candidate total. It leaves every other address intact. -/
theorem packetLoop_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (base dim src count width : ℕ)
    (rb : (r 45).val = base) (rd : (r 46).val = dim) (rs : (r 47).val = src)
    (rc : (r 48).val = count) (rwth : (r 49).val = width)
    (hd : 0 < dim) (room : base+dim ≤ 2^w) (inputs : src+count ≤ 2^w)
    (disjoint : src+count ≤ base ∨ base+dim ≤ src)
    (fit : ∀ j < dim, readings m (base+j) + count*width < 2^w) :
    BoundedRun pub macros packetLoop r m (9*count+3) (fun z =>
      z.mem = packetImage (readings m) base width (fun k => (m (src+k)).val % dim) count) := by
  let old := readings m
  let dir k := (m (src+k)).val % dim
  let image := packetImage old base width dir
  let P i z := packetReady base dim src count width z ∧ z.reg 50 = i ∧ z.reg 55 = 1 ∧ z.mem = image i
  have dlt (i) : dir i < dim := Nat.mod_lt _ hd
  have oneFit : 1 < 2^w := (Nat.succ_le_of_lt hd).trans_lt (rd ▸ (r 46).isLt)
  have regs i z (hz : P i z) : z.reg 50 = i ∧ z.reg 48 = count := ⟨hz.2.1,hz.1.2.2.2.1⟩
  have step (i : ℕ) (hi : i < count) (t : Bank w) (mt : Memory w) (hp : P i (.ofWords t mt)) :
      BoundedRun pub macros packetStep t mt 8 (P (i+1)) := by
    let z := NatState.ofWords t mt
    have hz : packetReady base dim src count width z := hp.1
    obtain ⟨b,d,s,_,v⟩ := hz
    have idx : z.reg 50 = i := hp.2.1
    have one : z.reg 55 = 1 := hp.2.2.1
    have mem : z.mem = image i := hp.2.2.2
    have no (k : ℕ) : src+i ≠ base+dir k := by have := dlt k; omega
    have input : z.mem (src+i) = (m (src+i)).val := by simp [mem,image,packetImage,no,old,readings]
    have da : z.mem (src+i) % dim = dir i := congrArg (· % dim) input
    have acc : z.mem (base+dir i) + width < 2^w := by
      have le : ∑ k ∈ Finset.range i, (if base+dir i = base+dir k then width else 0) ≤ i*width := by
        simpa using Finset.sum_le_sum (s := Finset.range i)
          (g := fun _ => width) (f := fun k => if base+dir i = base+dir k then width else 0)
          (fun _ _ => by split <;> omega)
      have mul := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at mul
      have cap := fit _ (dlt i)
      change readings m _ + _ < _ at cap
      rw [mem]
      change readings m _ + _ + width < _
      omega
    have aFit : src+i < 2^w := by omega
    have bFit : base+dir i < 2^w := by have := dlt i; omega
    have iFit : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt (rc ▸ (r 48).isLt)
    have safe : packetStep.fixedSafe w (readings pub) z := by
      simp (config := {decide := true}) [packetStep, RoutingISA.Code.block,RoutingISA.Code.fixedSafe,
        RoutingISA.Code.fixedEval,RoutingISA.Code.safeReadOnly,RoutingISA.Code.evalNat,
        addressOpFits,addressOp,b,d,s,v,idx,one,da,hd,aFit,bFit,acc,iFit]
    apply (packetStep.runFixed pub macros t mt safe).mono (by decide)
    rintro y rfl
    change P (i+1) (packetStep.fixedEval (readings pub) z)
    refine ⟨packetReady_keep hp.1 (by decide) _,?_,?_,?_⟩
    · simp (config := {decide := true}) [packetStep, RoutingISA.Code.block, RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,idx,one]
    · simp (config := {decide := true}) [packetStep, RoutingISA.Code.block, RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,one]
    · simp (config := {decide := true}) [packetStep, RoutingISA.Code.block, RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,b,d,s,v,idx,da]
      rw [mem]
      exact packetImage_succ ..
  let init := RoutingISA.Code.block [.constant 50 0,.constant 55 1]
  have ready : packetReady base dim src count width (.ofWords r m) := ⟨rb,rd,rs,rc,rwth⟩
  have run := (init.runFixed pub macros r m (by
    simp [init, RoutingISA.Code.block, RoutingISA.Code.fixedSafe, RoutingISA.Code.safeReadOnly,oneFit])).seq
    (b := .whileLt 50 48 packetStep) (t := (count-0)*(8+1)+1) (Q := P count)
    (fun t mt eq => run_counted_loop pub macros 50 48 packetStep count 8 P regs step 0 (by omega) t mt (by
      rw [eq]
      refine ⟨packetReady_keep ready (by decide) _,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
          RoutingISA.Code.evalNat,image,old,NatState.ofWords]
      funext a
      simp [packetImage]))
  exact run.mono (by change 2+(count-0)*(8+1)+1 ≤ _; omega) fun _ hz => hz.2.2.2

end Cube.RowAccum

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderDecodeTotals
section
/-! # Native construction of the cube declaration's column totals

The two counted loops sum the actual claimed row words and store one total
per coordinate. A column accumulator occupies one register; the claimed
row array is preserved. These totals subsequently undergo the least-minimum
check and are derived entirely from the decoded common declaration.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderTotals

open VPVNP.BurstRAM Finset

/-- Prefix of the `j`-th column in the row-major claimed table. -/
def sumAt (mem : ℕ → ℕ) (base dim j k : ℕ) : ℕ :=
  ∑ l ∈ range k, mem (base+l*dim+j)

/-- Shared memory after storing the first `columns` totals. -/
def image (mem : ℕ → ℕ) (base target dim rows columns : ℕ) (x : ℕ) :=
  if target ≤ x ∧ x < target+columns then sumAt mem base dim (x-target) rows else mem x

private theorem store_image (mem : ℕ → ℕ) (base target dim rows j : ℕ) :
    Function.update (image mem base target dim rows j) (target+j) (sumAt mem base dim j rows) =
      image mem base target dim rows (j+1) := by
  funext x
  by_cases he : x = target+j
  · subst x
    simp [image]
  · rw [Function.update_of_ne he]
    have same : (target ≤ x ∧ x < target+j) ↔ (target ≤ x ∧ x < target+(j+1)) := by omega
    simp only [image, same]

/-- Setup for scanning the dense table in column order. -/
def init : Code := .block [.constant 36 1, .constant 37 0]

/-- Reset the row cursor and the column accumulator. -/
def beginColumn : Code := .block [.constant 38 0, .constant 39 0]

/-- Read a single claimed row word and add it to the running column sum. -/
def entry : Code := .block [.binary .mul 40 38 32, .binary .add 40 30 40,
  .binary .add 40 40 37, .load 41 40, .binary .add 39 39 41, .binary .add 38 38 36]

/-- Write a completed column and advance the coordinate cursor. -/
def endColumn : Code := .block [.binary .add 40 31 37, .store 40 39, .binary .add 37 37 36]

/-- One column visits exactly the row count stored in register 33. -/
def column : Code := .seq beginColumn (.seq (.whileLt 38 33 entry) endColumn)

/-- Native table pass, given claimed and total bases in 30 and 31, dimension in
32, and row count in 33. -/
def program : Code := .seq init (.whileLt 37 32 column)

/-- The exact upper bound from the loop guards, arithmetic, probes, and stores. -/
def cost (dim rows : ℕ) : ℕ := 3+dim*(7*rows+7)

private def ready (base target dim rows : ℕ) (z : NatState) :=
  z.reg 30 = base ∧ z.reg 31 = target ∧ z.reg 32 = dim ∧ z.reg 33 = rows ∧ z.reg 36 = 1

private theorem ready_keep {base target dim rows : ℕ} {z : NatState} {c : Code} (env : Arg → ℕ)
    (h : ready base target dim rows z) (pr : c.protects 37 = true) :
    ready base target dim rows (c.fixedEval env z) :=
  ⟨(c.fixedEval_protected _ z pr 30 (by decide)).trans h.1,
    (c.fixedEval_protected _ z pr 31 (by decide)).trans h.2.1,
    (c.fixedEval_protected _ z pr 32 (by decide)).trans h.2.2.1,
    (c.fixedEval_protected _ z pr 33 (by decide)).trans h.2.2.2.1,
    (c.fixedEval_protected _ z pr 36 (by decide)).trans h.2.2.2.2⟩

/-- Execute the complete sparse public header pass. Every claimed word is
read exactly once and each returned total is the corresponding mathematical
column sum, including when the column or row count is zero. -/
theorem run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (base target dim rows cap : ℕ)
    (rb : (r 30).val = base) (rt : (r 31).val = target) (rd : (r 32).val = dim)
    (rr : (r 33).val = rows) (one : 1 < 2^w)
    (srcRoom : base+rows*dim ≤ 2^w) (dstRoom : target+dim ≤ 2^w)
    (sep : base+rows*dim ≤ target ∨ target+dim ≤ base)
    (wordRoom : rows*cap < 2^w)
    (bounded : ∀ j < dim, ∀ k < rows, readings m (base+k*dim+j) ≤ cap) :
    BoundedRun pub mac program r m (cost dim rows) fun z =>
      z.mem = image (readings m) base target dim rows dim := by
  let sums := sumAt (readings m) base dim
  let img := image (readings m) base target dim rows
  let P j z := ready base target dim rows z ∧ z.reg 37 = j ∧ z.mem = img j
  have preg j z (h : P j z) : z.reg 37 = j ∧ z.reg 32 = dim := ⟨h.2.1,h.1.2.2.1⟩
  have pstep j (hj : j < dim) (u : Bank w) (mm : Memory w) (hz : P j (.ofWords u mm)) :
      BoundedRun pub mac column u mm (7*rows+6) (P (j+1)) := by
    let Q k z := P j z ∧ z.reg 38 = k ∧ z.reg 39 = sums j k
    have qreg k z (h : Q k z) : z.reg 38 = k ∧ z.reg 33 = rows := ⟨h.2.1,h.1.1.2.2.2.1⟩
    have qstep k (hk : k < rows) (v : Bank w) (mv : Memory w) (hq : Q k (.ofWords v mv)) :
        BoundedRun pub mac entry v mv 6 (Q (k+1)) := by
      let z := NatState.ofWords v mv
      obtain ⟨⟨hr,h37,hm⟩,h38,h39⟩ := hq
      obtain ⟨h30,h31,h32,h33,h36⟩ := hr
      have stride : k*dim+j < rows*dim :=
        (Nat.add_lt_add_left hj _).trans_le (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right dim hk)
      have addr : base+k*dim+j < 2^w := by omega
      have keep : img j (base+k*dim+j) = readings m (base+k*dim+j) := by
        unfold img image
        rw [ite_eq_right (by omega)]
      have load : (NatState.ofWords v mv).mem (base+k*dim+j) = readings m (base+k*dim+j) := (congrFun hm _).trans keep
      have next : sums j (k+1) = sums j k + readings m (base+k*dim+j) := sum_range_succ ..
      have sumFit : sums j (k+1) < 2^w := by
        calc
          _ ≤ ∑ _ ∈ range (k+1), cap :=
            sum_le_sum fun l hl => bounded j hj l ((mem_range.mp hl).trans_le hk)
          _ = (k+1)*cap := by simp
          _ ≤ rows*cap := Nat.mul_le_mul_right cap hk
          _ < _ := wordRoom
      have safe : entry.fixedSafe w (readings pub) z := by
        have vfit : k+1 < 2^w := Nat.lt_of_le_of_lt hk (rr ▸ (r 33).isLt)
        simp (config := {decide := true}) [entry,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
          Code.safeReadOnly,addressOpFits,addressOp,z,h30,h32,h36,h37,h38,h39,load]
        omega
      apply (entry.runFixed pub mac v mv safe).mono le_rfl
      rintro y rfl
      refine ⟨⟨ready_keep _ (z := z) ⟨h30,h31,h32,h33,h36⟩ (by decide),
        (entry.fixedEval_protected _ z (by decide : entry.protects 38 = true) 37 (by decide)).trans h37,hm⟩,?_,?_⟩ <;>
        simp (config := {decide := true}) [entry,Code.block,Code.fixedEval,Code.evalNat,addressOp,
          h30,h32,h36,h37,h38,h39,load,next]
    have start := beginColumn.runFixed pub mac u mm (by
      simp [beginColumn,Code.block,Code.fixedSafe,Code.safeReadOnly])
    have initQ (v : Bank w) (mv : Memory w) (h : NatState.ofWords v mv =
        beginColumn.fixedEval (readings pub) (.ofWords u mm)) : Q 0 (.ofWords v mv) := by
      rw [h]
      refine ⟨⟨ready_keep _ hz.1 (by decide),
        (beginColumn.fixedEval_protected _ _ (by decide : beginColumn.protects 38 = true) 37 (by decide)).trans hz.2.1,
        hz.2.2⟩,?_,?_⟩ <;> simp (config := {decide := true}) [beginColumn,Code.block,Code.fixedEval,Code.evalNat,sums,sumAt]
    have finish (v : Bank w) (mv : Memory w) (hq : Q rows (.ofWords v mv)) :
        BoundedRun pub mac endColumn v mv 3 (P (j+1)) := by
      let z := NatState.ofWords v mv
      obtain ⟨⟨hr,h37,hm⟩,_,h39⟩ := hq
      obtain ⟨h30,h31,h32,h33,h36⟩ := hr
      have safe : endColumn.fixedSafe w (readings pub) z := by
        have inc : j+1 < 2^w := Nat.lt_of_le_of_lt hj (rd ▸ (r 32).isLt)
        simp (config := {decide := true}) [endColumn,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
          Code.safeReadOnly,addressOpFits,addressOp,z,h31,h36,h37]
        omega
      apply (endColumn.runFixed pub mac v mv safe).mono le_rfl
      rintro y rfl
      refine ⟨ready_keep _ (z := z) ⟨h30,h31,h32,h33,h36⟩ (by decide),?_,?_⟩
      · simp (config := {decide := true}) [endColumn,Code.block,Code.fixedEval,Code.evalNat,addressOp,h36,h37]
      · simp (config := {decide := true}) [endColumn,Code.block,Code.fixedEval,Code.evalNat,addressOp,h31,h37,h39,hm,
          img,sums,store_image]
    have stage := start.seq fun v mv hh => (run_counted_loop pub mac 38 33 entry rows 6 Q qreg qstep 0
      (Nat.zero_le _) v mv (initQ v mv hh)).seq finish
    exact stage.mono (by change 2+((rows-0)*(6+1)+1+3) ≤ _; omega) fun _ h => h
  have initial := init.runFixed pub mac r m (by
    change 1 < 2^w ∧ 0 < 2^w
    omega)
  have p0 (u : Bank w) (mm : Memory w) (he : NatState.ofWords u mm = init.fixedEval (readings pub) (.ofWords r m)) :
      P 0 (.ofWords u mm) := by
    rw [he]
    refine ⟨?_,?_,?_⟩
    · simp (config := {decide := true}) [ready,init,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings,rb,rt,rd,rr]
    · simp (config := {decide := true}) [init,Code.block,Code.fixedEval,Code.evalNat]
    · funext x
      simp [init,Code.block,Code.fixedEval,Code.evalNat,img,image,NatState.ofWords]
  have stage := initial.seq fun u mm he => run_counted_loop pub mac 37 32 column dim (7*rows+6) P
    preg pstep 0 (Nat.zero_le _) u mm (p0 u mm he)
  exact stage.mono (by unfold cost; change 2+((dim-0)*(7*rows+6+1)+1) ≤ _; rw [Nat.sub_zero]; exact le_of_eq (by ring)) fun _ h => h.2.2

end RoutingISA.HeaderTotals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedFilter
section
/-! # Native validity tests for packet and singleton row counters

The fixed dimension is unrolled in the instruction table. Packet trials check
that the two symbols in each remaining digit increase. Singleton trials first
compare the grouping symbols and then the remaining endpoint digits. Neither
scan allocates or touches shared memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Every pair digit in the remaining packet label has increasing symbols. -/
abbrev strictDigits (n d x : ℕ) : Prop :=
  ∀ j : Fin n, let v := x / (d*d)^j.val % (d*d)
               v / d < v % d

/-- The two remaining endpoint labels share a symbol. -/
abbrev commonDigits (n d x y : ℕ) : Prop :=
  ∃ j : Fin n, x / d^j.val % d = y / d^j.val % d

/-- The packet filter reads exactly the other-coordinate fields of the owned
mixed-radix counter. -/
theorem strictDigits_iff_trial {n d blocks : ℕ} (t : Fin (packetTrials n d blocks)) :
    strictDigits n d (t.val / blocks / 2) ↔ packetTrialValid t := by
  apply forall_congr' fun j => ?_
  change _ ↔ ((packetDigits n d blocks t).1.1 j).1.val < ((packetDigits n d blocks t).1.1 j).2.val
  rw [((packetDigits_values t).2.2 j).1, ((packetDigits_values t).2.2 j).2]

/-- The singleton test combines equality at the grouping coordinate with
agreement among the candidate's remaining source and destination digits. -/
theorem commonDigits_iff_trial {n d : ℕ} (i : Fin (n+1)) (a b : Fin d)
    (t : Fin (singlePairTrials n d)) :
    (a.val = b.val ∨ commonDigits n d (t.val / d^n) (t.val % d^n)) ↔
      singleTrialValid i a b t := by
  rw [singleTrialValid_iff, Fin.ext_iff]
  apply or_congr_right
  apply exists_congr fun j => ?_
  rw [Fin.ext_iff, (singleOtherLabels_values t j).1, (singleOtherLabels_values t j).2]

private theorem strict_succ (n d x : ℕ) :
    strictDigits (n+1) d x ↔ x % (d*d) / d < x % (d*d) % d ∧ strictDigits n d (x / (d*d)) := by
  unfold strictDigits
  rw [Fin.forall_fin_succ]
  simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]

private theorem common_succ (n d x y : ℕ) :
    commonDigits (n+1) d x y ↔ x%d = y%d ∨ commonDigits n d (x/d) (y/d) := by
  unfold commonDigits
  rw [Fin.exists_fin_succ]
  simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]

private def packetStep : Code := .block [
  .binary .mod 41 29 11, .binary .div 29 29 11, .binary .div 42 41 10, .binary .mod 43 41 10]

/-- Set register 40 to one iff every remaining packet symbol pair increases. -/
def packetFilter : ℕ → Code
  | 0 => .copy 40 1
  | n+1 => .seq packetStep (.ifLt 42 43 (packetFilter n) (.copy 40 0))

private def singleStep : Code := .block [
  .binary .mod 41 29 10, .binary .mod 42 30 10, .binary .div 29 29 10, .binary .div 30 30 10]

private def singleTail : ℕ → Code
  | 0 => .copy 40 0
  | n+1 => .seq singleStep (.ifEq 41 42 (.copy 40 1) (singleTail n))

/-- Set register 40 to one iff the endpoint labels share a coordinate. -/
def singleFilter (n : ℕ) : Code := .ifEq 14 15 (.copy 40 1) (singleTail n)

/-- The complete packet test has a linear opcode count. -/
theorem packetFilter_slots (n : ℕ) : (packetFilter n).slots = 6*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => change 4 + (1 + (packetFilter n).slots + 1) = _; omega

private theorem singleTail_slots (n : ℕ) : (singleTail n).slots = 6*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => change 4 + (1 + 1 + (singleTail n).slots) = _; omega

/-- The complete singleton test has a linear opcode count. -/
theorem singleFilter_slots (n : ℕ) : (singleFilter n).slots = 6*n+3 := by
  change 1+1+(singleTail n).slots = _
  rw [singleTail_slots]
  omega

/-- The packet filter preserves all low registers, including the packet base,
orientation, and global index returned by address preparation. -/
theorem packetFilter_protects (n : ℕ) {k : ℕ} (hk : k ≤ 29) : (packetFilter n).protects k = true := by
  induction n <;> simp [packetFilter, packetStep, Code.block, Code.protects, *] <;> omega

private theorem singleTail_protects (n : ℕ) {k : ℕ} (hk : k ≤ 29) : (singleTail n).protects k = true := by
  induction n <;> simp [singleTail, singleStep, Code.block, Code.protects, *] <;> omega

/-- Both prepared endpoint addresses survive the singleton test. -/
theorem singleFilter_protects (n : ℕ) {k : ℕ} (hk : k ≤ 29) : (singleFilter n).protects k = true := by
  simp [singleFilter, Code.protects, singleTail_protects n hk]
  omega

/-- The packet test has one deterministic control path on each register bank. -/
theorem packetFilter_deterministic (n : ℕ) : (packetFilter n).deterministic = true := by
  induction n <;> simp [packetFilter, packetStep, Code.block, Code.deterministic, *]

private theorem singleTail_deterministic (n : ℕ) : (singleTail n).deterministic = true := by
  induction n <;> simp [singleTail, singleStep, Code.block, Code.deterministic, *]

/-- The singleton test has one deterministic control path on each register bank. -/
theorem singleFilter_deterministic (n : ℕ) : (singleFilter n).deterministic = true := by
  simp [singleFilter, Code.deterministic, singleTail_deterministic]

private theorem packet_correct {w : ℕ} (env : Arg → ℕ) (n : ℕ) (z : NatState) {d x : ℕ}
    (h0 : z.reg 0 = 0) (h1 : z.reg 1 = 1) (h10 : z.reg 10 = d) (h11 : z.reg 11 = d*d)
    (hx : z.reg 29 = x) (hd : 0 < d) :
    (packetFilter n).fixedSafe w env z ∧
      ((packetFilter n).fixedEval env z).reg 40 = (if strictDigits n d x then 1 else 0) ∧
      ((packetFilter n).fixedEval env z).mem = z.mem := by
  induction n generalizing x z with
  | zero => simp [packetFilter, Code.fixedSafe, Code.safeReadOnly, Code.fixedEval, Code.evalNat, h1]
  | succ n ih =>
    let t := packetStep.fixedEval env z
    have keep (j : Reg) (hj : j.val < 29) : t.reg j = z.reg j :=
      packetStep.fixedEval_protected env z (by decide) j hj
    have safe : packetStep.fixedSafe w env z := by
      simp (config := {decide := true}) [packetStep, Code.block, Code.fixedSafe, Code.safeReadOnly,
        Code.fixedEval, Code.evalNat, addressOpFits, h10,h11, hd, Nat.mul_pos hd hd]
    have fields : t.reg 29 = x/(d*d) ∧ t.reg 42 = x%(d*d)/d ∧ t.reg 43 = x%(d*d)%d := by
      simp (config := {decide := true}) [t,packetStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,hx,h10,h11]
    have tail := ih t ((keep 0 (by decide)).trans h0) ((keep 1 (by decide)).trans h1)
      ((keep 10 (by decide)).trans h10) ((keep 11 (by decide)).trans h11) fields.1
    change (packetStep.fixedSafe w env z ∧
        (if t.reg 42 < t.reg 43 then (packetFilter n).fixedSafe w env t else True)) ∧
      (if t.reg 42 < t.reg 43 then (packetFilter n).fixedEval env t else
        (Code.copy 40 0).fixedEval env t).reg 40 = _ ∧
      (if t.reg 42 < t.reg 43 then (packetFilter n).fixedEval env t else
        (Code.copy 40 0).fixedEval env t).mem = _
    have hm : t.mem = z.mem := rfl
    rw [fields.2.1, fields.2.2]
    by_cases h : x%(d*d)/d < x%(d*d)%d
    · simpa only [strict_succ, h, ite_true, true_and] using And.intro (And.intro safe tail.1)
        (And.intro tail.2.1 (tail.2.2.trans hm))
    · simp only [strict_succ, h, ite_false, false_and, safe, and_true, Code.fixedEval,
        Code.evalNat, Function.update_self, (keep 0 (by decide)).trans h0, hm]

private theorem single_correct {w : ℕ} (env : Arg → ℕ) (n : ℕ) (z : NatState) {d x y : ℕ}
    (h0 : z.reg 0 = 0) (h1 : z.reg 1 = 1) (h10 : z.reg 10 = d)
    (hx : z.reg 29 = x) (hy : z.reg 30 = y) (hd : 0 < d) :
    (singleTail n).fixedSafe w env z ∧
      ((singleTail n).fixedEval env z).reg 40 = (if commonDigits n d x y then 1 else 0) ∧
      ((singleTail n).fixedEval env z).mem = z.mem := by
  induction n generalizing x y z with
  | zero => simp [singleTail, Code.fixedSafe, Code.safeReadOnly, Code.fixedEval, Code.evalNat, h0]
  | succ n ih =>
    let t := singleStep.fixedEval env z
    have keep (j : Reg) (hj : j.val < 29) : t.reg j = z.reg j :=
      singleStep.fixedEval_protected env z (by decide) j hj
    have safe : singleStep.fixedSafe w env z := by
      simp (config := {decide := true}) [singleStep, Code.block, Code.fixedSafe, Code.safeReadOnly,
        Code.fixedEval, Code.evalNat, addressOpFits, h10, hd]
    have fields : t.reg 29 = x/d ∧ t.reg 30 = y/d ∧ t.reg 41 = x%d ∧ t.reg 42 = y%d := by
      simp (config := {decide := true}) [t,singleStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,hx,hy,h10]
    have tail := ih t ((keep 0 (by decide)).trans h0) ((keep 1 (by decide)).trans h1)
      ((keep 10 (by decide)).trans h10) fields.1 fields.2.1
    change (singleStep.fixedSafe w env z ∧
        (if t.reg 41 = t.reg 42 then True else (singleTail n).fixedSafe w env t)) ∧
      (if t.reg 41 = t.reg 42 then (Code.copy 40 1).fixedEval env t else
        (singleTail n).fixedEval env t).reg 40 = _ ∧
      (if t.reg 41 = t.reg 42 then (Code.copy 40 1).fixedEval env t else
        (singleTail n).fixedEval env t).mem = _
    have hm : t.mem = z.mem := rfl
    rw [fields.2.2.1, fields.2.2.2]
    by_cases h : x%d = y%d
    · simp [h, safe, common_succ, Code.fixedEval, Code.evalNat, (keep 1 (by decide)).trans h1, hm]
    · simpa [h, common_succ, hm] using And.intro (And.intro safe tail.1)
        (And.intro tail.2.1 (tail.2.2.trans hm))

/-- Run the native packet filter at word width `w`. The divisor hypotheses
are the only arithmetic guards. All memory and all registers below 29 survive. -/
theorem packetFilter_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (n : ℕ) {d x : ℕ}
    (r0 : readings s 0 = 0) (r1 : readings s 1 = 1) (r10 : readings s 10 = d)
    (r11 : readings s 11 = d*d) (r29 : readings s 29 = x) (hd : 0 < d) :
    BoundedRun pub macros (packetFilter n) s m (6*n+1) (fun z =>
      z.reg 40 = (if strictDigits n d x then 1 else 0) ∧
      (∀ j : Reg, j.val < 29 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  let st := NatState.ofWords s m
  have hc := packet_correct (w := w) (readings pub) n st r0 r1 r10 r11 r29 hd
  apply ((packetFilter n).runFixed pub macros s m hc.1).mono (packetFilter_slots n).le
  rintro z rfl
  exact ⟨hc.2.1, (packetFilter n).fixedEval_protected _ st (packetFilter_protects n le_rfl), hc.2.2⟩

/-- Run the native singleton filter on the fixed ordered row and the two
remaining labels. The full prepared endpoints and memory survive. -/
theorem singleFilter_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (n : ℕ) {d a b x y : ℕ}
    (r0 : readings s 0 = 0) (r1 : readings s 1 = 1) (r10 : readings s 10 = d)
    (r14 : readings s 14 = a) (r15 : readings s 15 = b)
    (r29 : readings s 29 = x) (r30 : readings s 30 = y) (hd : 0 < d) :
    BoundedRun pub macros (singleFilter n) s m (6*n+3) (fun z =>
      z.reg 40 = (if a = b ∨ commonDigits n d x y then 1 else 0) ∧
      (∀ j : Reg, j.val < 29 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  let st := NatState.ofWords s m
  have hc := single_correct (w := w) (readings pub) n st r0 r1 r10 r29 r30 hd
  have rg14 : st.reg 14 = a := r14
  have rg15 : st.reg 15 = b := r15
  have safe : (singleFilter n).fixedSafe w (readings pub) st := by
    by_cases h : a = b <;> simp [singleFilter,Code.fixedSafe,Code.safeReadOnly,rg14,rg15,h,hc.1]
  apply ((singleFilter n).runFixed pub macros s m safe).mono (singleFilter_slots n).le
  rintro z rfl
  refine ⟨?_,(singleFilter n).fixedEval_protected _ st (singleFilter_protects n le_rfl),?_⟩
  · have rg1 : st.reg 1 = 1 := r1
    change (if st.reg 14 = st.reg 15 then (Code.copy 40 1).fixedEval _ st else
      (singleTail n).fixedEval _ st).reg 40 = _
    by_cases h : a = b <;> simp [rg14,rg15,h,hc.2.1, Code.fixedEval, Code.evalNat,rg1]
  · change (if st.reg 14 = st.reg 15 then (Code.copy 40 1).fixedEval _ st else
      (singleTail n).fixedEval _ st).mem = _
    rw [rg14,rg15]
    split
    · rfl
    · exact hc.2.2

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedAddress
section
/-! # Native address preparation on one local packet trial

The unmodified low registers carry the alphabet, grouping-coordinate power,
block count, two ordered symbols, bank stride, base, and local cursor. The
fragment returns the packet base in register 24, its orientation in 25,
its stable index in 26 and its other-coordinate digit string in 29.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Prepare the packet index and bank address from the current owned-row cursor. -/
def preparePacket : Code := .block [
  .binary .mod 28 18 13, .binary .div 29 18 13,
  .binary .mod 25 29 2, .binary .div 29 29 2,
  .binary .mul 30 14 10, .binary .add 30 30 15,
  .binary .mod 31 29 12, .binary .div 32 29 12,
  .binary .mul 32 11 32, .binary .add 32 30 32, .binary .mul 32 12 32,
  .binary .add 26 31 32, .binary .mul 26 26 2, .binary .add 26 26 25,
  .binary .mul 26 26 13, .binary .add 26 26 28, .binary .mul 24 26 16,
  .binary .add 24 17 24]

private theorem partsFit {w d place blocks lo hi t stride base : ℕ}
    (hp : 0 < place) (hb : 0 < blocks) (hs : 0 < stride)
    (bound : base + trialPacketIndex d place blocks lo hi t * stride < 2^w) :
    let x := t / blocks / 2
    let v := lo*d+hi
    let y := d*d*(x/place)
    let z := place*(v+y)
    let a := x%place+z
    let o := a*2+t/blocks%2
    let k := o*blocks+t%blocks
    lo*d < 2^w ∧ v < 2^w ∧ y < 2^w ∧ v+y < 2^w ∧ z < 2^w ∧
      a < 2^w ∧ a*2 < 2^w ∧ o < 2^w ∧ o*blocks < 2^w ∧ k < 2^w ∧ k*stride < 2^w := by
  dsimp only
  unfold trialPacketIndex insertDigit at bound
  have left (x y : ℕ) (hy : 0 < y) : x ≤ x*y := Nat.le_mul_of_pos_right _ hy
  have right (x y : ℕ) (hy : 0 < y) : x ≤ y*x := Nat.le_mul_of_pos_left _ hy
  generalize hx : t / blocks / 2 = x at *
  generalize hq : d*d*(x/place) = y at *
  generalize ho : t/blocks%2 = o at *
  generalize hr : t%blocks = r at *
  have h₁ := left (((x%place+place*(lo*d+hi+y))*2+o)*blocks+r) stride hs
  have h₂ := left ((x%place+place*(lo*d+hi+y))*2+o) blocks hb
  have h₃ := right (lo*d+hi+y) place hp
  omega

/-- The eighteen native operations return the global packet address and retain
the registers below 24 and the entire memory. The single allocation bound covers
all products and sums in the calculation. -/
theorem preparePacket_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {d place blocks lo hi trial stride base : ℕ}
    (r2 : readings s 2 = 2) (r10 : readings s 10 = d) (r11 : readings s 11 = d*d)
    (r12 : readings s 12 = place) (r13 : readings s 13 = blocks)
    (r14 : readings s 14 = lo) (r15 : readings s 15 = hi)
    (r16 : readings s 16 = stride) (r17 : readings s 17 = base) (r18 : readings s 18 = trial)
    (hp : 0 < place) (hb : 0 < blocks) (hs : 0 < stride)
    (bound : base + trialPacketIndex d place blocks lo hi trial * stride < 2^w) :
    BoundedRun pub macros preparePacket s m 18 (fun z =>
      let k := trialPacketIndex d place blocks lo hi trial
      z.reg 24 = base+k*stride ∧ z.reg 25 = trial/blocks%2 ∧ z.reg 26 = k ∧
      z.reg 29 = trial/blocks/2 ∧ (∀ j : Reg, j.val < 24 → z.reg j = readings s j) ∧
      z.mem = readings m) := by
  let st := NatState.ofWords s m
  have fit := partsFit hp hb hs bound
  dsimp only at fit
  have safe : preparePacket.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [preparePacket, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, addressOp, addressOpFits, st, NatState.ofWords,
      r2,r10,r11,r12,r13,r14,r15,r16,r17,r18, hp, hb]
    unfold trialPacketIndex insertDigit at bound
    tauto
  apply (preparePacket.runFixed pub macros s m safe).mono (by decide)
  intro z hz
  subst z
  refine ⟨?_,?_,?_,?_,fun j hj => preparePacket.fixedEval_protected _ st (by decide) j hj, rfl⟩ <;>
    simp (config := {decide := true}) [preparePacket, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, r2,r10,r11,r12,r13,r14,r15,r16,r17,r18,
      trialPacketIndex, insertDigit]

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedEndpoints
section
/-! # Native endpoint addresses of a singleton trial

The ordered row symbols are inserted into the two tail addresses before the
singleton filter tests the pair. These are exactly the public base-`d` codes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

/-- Both native endpoint addresses coincide with the full public product labels
of the trial, including labels on a diagonal row. -/
theorem singleEndpointCodes {n d : ℕ} (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d)) :
    let u := (singleOrderedPairs i a b t).val
    (finFunctionFinEquiv u.1).val = insertDigit d (d^i.val) a.val (t.val / d^n) ∧
      (finFunctionFinEquiv u.2).val = insertDigit d (d^i.val) b.val (t.val % d^n) := by
  change (finFunctionFinEquiv (i.insertNth (α := fun _ => Fin d) a
    (finFunctionFinEquiv.symm (finProdFinEquiv.symm t).1))).val = _ ∧
    (finFunctionFinEquiv (i.insertNth (α := fun _ => Fin d) b
    (finFunctionFinEquiv.symm (finProdFinEquiv.symm t).2))).val = _
  rw [rank_insertNth, rank_insertNth, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

end Cube.Physical.Owned

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Insert each fixed grouping symbol into the corresponding quotient or remainder
tail. Outputs 24 and 25 are the public labels, 29 and 30 their unmodified tails. -/
def prepareSingle : Code := .block [
  .binary .div 29 18 11, .binary .mod 30 18 11,
  .binary .mod 31 29 12, .binary .div 32 29 12, .binary .mul 32 10 32,
  .binary .add 32 14 32, .binary .mul 32 12 32, .binary .add 24 31 32,
  .binary .mod 31 30 12, .binary .div 32 30 12, .binary .mul 32 10 32,
  .binary .add 32 15 32, .binary .mul 32 12 32, .binary .add 25 31 32]

private theorem digitFits {d p a t limit : ℕ} (hp : 0 < p)
    (hf : insertDigit d p a t < limit) :
    d*(t/p) < limit ∧ a+d*(t/p) < limit ∧ p*(a+d*(t/p)) < limit := by
  have := Nat.le_mul_of_pos_left (a+d*(t/p)) hp
  unfold insertDigit at hf
  omega

/-- Exact fourteen-tick preparation. Only the actual endpoint codes have to
fit; all intermediate natural products and sums then fit as well. -/
theorem prepareSingle_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {d place tails a b trial : ℕ}
    (r10 : readings s 10 = d) (r11 : readings s 11 = tails) (r12 : readings s 12 = place)
    (r14 : readings s 14 = a) (r15 : readings s 15 = b) (r18 : readings s 18 = trial)
    (hp : 0 < place) (ht : 0 < tails)
    (srcFit : insertDigit d place a (trial/tails) < 2^w)
    (dstFit : insertDigit d place b (trial%tails) < 2^w) :
    BoundedRun pub macros prepareSingle s m 14 (fun z =>
      z.reg 24 = insertDigit d place a (trial/tails) ∧
      z.reg 25 = insertDigit d place b (trial%tails) ∧ z.reg 29 = trial/tails ∧
      z.reg 30 = trial%tails ∧ (∀ j : Reg, j.val < 24 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  let st := NatState.ofWords s m
  have hs := digitFits hp srcFit
  have hd := digitFits hp dstFit
  have safe : prepareSingle.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [prepareSingle, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, addressOp, addressOpFits, st, NatState.ofWords,
      r10,r11,r12,r14,r15,r18,hp,ht]
    unfold insertDigit at srcFit dstFit
    tauto
  apply (prepareSingle.runFixed pub macros s m safe).mono (by decide)
  intro z hz
  subst z
  refine ⟨?_,?_,?_,?_,fun j hj => prepareSingle.fixedEval_protected _ st (by decide) j hj, rfl⟩ <;>
    simp (config := {decide := true}) [prepareSingle, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, r10,r11,r12,r14,r15,r18,insertDigit]

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamNativeMinimum
section
/-! # Native first-minimum scan of the team load array

Register 3 holds the number of teams and register 6 the base address of
their loads. The scan compares in increasing team order and changes its
incumbent exactly on a strict improvement. Registers below 9 and all
shared-memory words survive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Initialize the incumbent at team zero. -/
def minimumStart : Code := .block [.copy 10 0, .load 11 6, .copy 9 1]

/-- Read one candidate, update the incumbent on a strict decrease and advance. -/
def minimumStep : Code := .block [
  .binary .add 12 6 9, .load 13 12,
  .ifLt 13 11 (.block [.copy 10 9, .copy 11 13]) .nop,
  .binary .add 9 9 1]

/-- Read the full team-load array, returning its first minimizer in 10
and the minimum itself in 11. -/
def teamMinimum : Code := minimumStart.seq (.whileLt 9 3 minimumStep)

private def PrefixBest {r : ℕ} (f : Fin (r+1) → ℕ) (i : ℕ) (b : Fin (r+1)) : Prop :=
  b.val < i ∧ ∀ j : Fin (r+1), j.val < i → f b ≤ f j ∧ (f j ≤ f b → b ≤ j)

private theorem prefix_step {r i : ℕ} (f : Fin (r+1) → ℕ) {b : Fin (r+1)}
    (hi : i < r+1) (h : PrefixBest f i b) :
    PrefixBest f (i+1) (if f ⟨i,hi⟩ < f b then ⟨i,hi⟩ else b) := by
  by_cases hc : f ⟨i,hi⟩ < f b
  · rw [ite_eq_left hc]
    refine ⟨Nat.lt_succ_self _, fun j hj => ?_⟩
    by_cases he : j.val = i
    · obtain rfl : j = ⟨i,hi⟩ := Fin.ext he
      exact ⟨le_rfl, fun _ => le_rfl⟩
    · have hj' := (h.2 j (by omega)).1
      exact ⟨hc.le.trans hj',fun hz => False.elim (hc.not_ge (hj'.trans hz))⟩
  · rw [ite_eq_right hc]
    refine ⟨h.1.trans (Nat.lt_succ_self _), fun j hj => ?_⟩
    by_cases he : j.val = i
    · obtain rfl : j = ⟨i,hi⟩ := Fin.ext he
      exact ⟨le_of_not_gt hc, fun _ => h.1.le⟩
    · exact h.2 j (by omega)

/-- Exact native cost and output of the team minimum search. -/
theorem run_teamMinimum {w r : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base : ℕ) (f : Fin (r+1) → ℕ)
    (h0 : readings s 0 = 0) (h1 : readings s 1 = 1) (h3 : readings s 3 = r+1)
    (h6 : readings s 6 = base) (hm : ∀ j, readings m (base+j.val) = f j)
    (hb : ∀ j : Fin (r+1), base+j.val < 2^w) :
    BoundedRun pub macros teamMinimum s m (12*(r+1)) (fun z =>
      (∀ j : Reg, j.val < 9 → z.reg j = readings s j) ∧ z.mem = readings m ∧
        z.reg 10 = (firstMinimum f).val ∧ z.reg 11 = f (firstMinimum f)) := by
  let P (i : ℕ) (z : NatState) := (∀ j : Reg, j.val < 9 → z.reg j = readings s j) ∧
    z.mem = readings m ∧ z.reg 9 = i ∧ ∃ b : Fin (r+1),
      z.reg 10 = b.val ∧ z.reg 11 = f b ∧ PrefixBest f i b
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 9 = i ∧ z.reg 3 = r+1 :=
    ⟨h.2.2.1, (h.1 3 (by decide)).trans h3⟩
  have step (i : ℕ) (hi : i < r+1) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros minimumStep u mu 9 (P (i+1)) := by
    let z := NatState.ofWords u mu
    obtain ⟨hs,hm',h9,b,h10,h11,hbest⟩ := h
    change z.reg 9 = i at h9
    change z.reg 10 = b.val at h10
    change z.reg 11 = f b at h11
    have h1' : z.reg 1 = 1 := (hs 1 (by decide)).trans h1
    have h6' : z.reg 6 = base := (hs 6 (by decide)).trans h6
    have hval : z.mem (base+i) = f ⟨i,hi⟩ := (congrFun hm' (base+i)).trans (hm ⟨i,hi⟩)
    have haddr : base+i < 2^w := hb ⟨i,hi⟩
    have hR : r+1 < 2^w := h3 ▸ (show readings s 3 < _ from (s 3).isLt)
    have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi hR
    have hsaf : minimumStep.fixedSafe w (readings pub) z := by
      by_cases hc : f ⟨i,hi⟩ < f b <;>
        simp (config := {decide := true}) [minimumStep, Code.block, Code.fixedSafe, Code.fixedEval,
          Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, h1', h6', h9,h11,
          haddr,hval,inc,hc]
    apply (minimumStep.runFixed pub macros u mu hsaf).mono (by decide)
    rintro y rfl
    refine ⟨fun j hj => (minimumStep.fixedEval_protected _ z (by decide) j hj).trans (hs j hj), ?_⟩
    refine ⟨?_,?_,(if f ⟨i,hi⟩ < f b then ⟨i,hi⟩ else b), ?_, ?_, prefix_step f hi hbest⟩ <;>
      by_cases hc : f ⟨i,hi⟩ < f b <;>
      simp (config := {decide := true}) [minimumStep, Code.block, Code.fixedEval, Code.evalNat,
        addressOp, ← show z = NatState.ofWords u mu from rfl, h9,h10,h11,h1',h6',hm ⟨i,hi⟩,hc,
        show z.mem = readings m from hm']
  have start := minimumStart.runFixed pub macros s m (by
    simp [minimumStart, Code.block, Code.fixedSafe, Code.safeReadOnly])
  have run := start.seq (b := .whileLt 9 3 minimumStep) (t := (r+1-1)*(9+1)+1)
    (Q := P (r+1)) (fun u mu hu => run_counted_loop pub macros 9 3 minimumStep (r+1) 9
      P regs step 1 (by omega) u mu (by
        rw [hu]
        refine ⟨fun j hj => minimumStart.fixedEval_protected _ _ (by decide) j hj, rfl, ?_, 0, ?_, ?_, ?_⟩
        · simp (config := {decide := true}) [minimumStart, Code.block, Code.fixedEval, Code.evalNat,
            NatState.ofWords, h1]
        · simp (config := {decide := true}) [minimumStart, Code.block, Code.fixedEval, Code.evalNat,
            NatState.ofWords, h0]
        · simpa (config := {decide := true}) [minimumStart, Code.block, Code.fixedEval, Code.evalNat,
            NatState.ofWords, h6] using hm 0
        · refine ⟨by simp, fun j hj => ?_⟩
          obtain rfl : j = 0 := Fin.ext (by simpa using hj)
          exact ⟨le_rfl,fun _ => le_rfl⟩))
  apply run.mono (by change 3+(r+1-1)*(9+1)+1 ≤ 12*(r+1); omega)
  rintro z ⟨hs,hm',_,b,h10,h11,hb'⟩
  have he := (firstMinimum_eq_iff f b).2
    ⟨fun j => (hb'.2 j j.isLt).1, fun j => (hb'.2 j j.isLt).2⟩
  exact ⟨hs,hm',he.symm ▸ h10, he.symm ▸ h11⟩

end Cube.TeamNative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISANodes
section
/-! # The label chooser's sparse incident-cable lists

The first word of a node is a one-based link (zero terminates a list). Its remaining
three words store the orientation relative to this cell, the other cell and the width.
Both incident lists may refer to one cable, but each fixing step scans only its own list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Oriented incident cable, viewed from the cell being fixed. -/
structure Incident where
  /-- Zero for an outgoing cable, one for an incoming cable. -/
  dir : ℕ
  /-- Ordinal of the opposite cell. -/
  other : ℕ
  /-- Number of bit wires carried by this cable. -/
  width : ℕ
deriving DecidableEq

/-- Offset of the first word at a one-based node pointer. -/
def nodeAddr (base ptr : ℕ) := base + 4 * (ptr-1)

/-- The actual links and three payload words encode this list in memory. -/
inductive Chain (m : ℕ → ℕ) (base : ℕ) : ℕ → List Incident → Prop where
  | nil : Chain m base 0 []
  | cons {ptr : ℕ} {e : Incident} {es : List Incident}
      (live : 0 < ptr) (dir : m (nodeAddr base ptr+1) = e.dir)
      (other : m (nodeAddr base ptr+2) = e.other)
      (width : m (nodeAddr base ptr+3) = e.width)
      (tail : Chain m base (m (nodeAddr base ptr)) es) : Chain m base ptr (e :: es)

/-- Registers 24 and 25 are the linked-list cursor and address scratch. Each row
loads its successor before fetching its orientation, opposite endpoint and width. -/
def readNode : Code := .block [
  .binary .sub 25 24 20, .binary .mul 25 30 25, .binary .add 25 29 25,
  .load 24 25, .binary .add 25 25 20, .load 5 25,
  .binary .add 25 25 20, .load 6 25, .binary .add 25 25 20, .load 8 25,
  .binary .add 25 21 6, .load 7 25]

/-- Registers whose contents can be replaced in a row load. -/
def rowScratch (r : Reg) : Bool := [5,6,7,8,24,25].contains r

/-- Preservation for unsigned straight-line computations, including writes to memory. -/
theorem keeps_eval {r : Reg} (c : Code) (pub : Arg → ℕ) (z : NatState) (h : c.keeps r = true) :
    (c.fixedEval pub z).reg r = z.reg r := by
  induction c generalizing z with
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact (ihb _ hb).trans (iha _ ha)
  | ifEq x y a b iha ihb | ifLt x y a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp only [Code.fixedEval]
    split <;> first | exact iha _ ha | exact ihb _ hb
  | constant | copy | binary | publicWord | load =>
    exact Function.update_of_ne (of_decide_eq_true h) ..
  | _ => rfl

/-- Reading one row returns its successor and all four cable inputs; the opposite
label is fetched at its public cell index. The row itself is read-only. -/
theorem readNode_eval (pub : Arg → ℕ) (z : NatState)
    (one : z.reg 20 = 1) (four : z.reg 30 = 4) :
    let a := nodeAddr (z.reg 29) (z.reg 24)
    let out := readNode.fixedEval pub z
    out.reg 24 = z.mem a ∧ out.reg 5 = z.mem (a+1) ∧ out.reg 6 = z.mem (a+2) ∧
      out.reg 8 = z.mem (a+3) ∧ out.reg 7 = z.mem (z.reg 21 + z.mem (a+2)) ∧
      out.mem = z.mem ∧ ∀ r, rowScratch r = false → out.reg r = z.reg r := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,rfl,?_⟩
  case refine_6 =>
    intro r hr
    exact keeps_eval _ _ _ ((show ∀ i, rowScratch i = false → readNode.keeps i = true by decide) r hr)
  all_goals try simp [readNode, Code.block, Code.fixedEval, Code.evalNat, addressOp, one, four,
    Function.update, nodeAddr, Nat.add_assoc]

/-- The link address, payload and label address suffice to prevent every overflow
and underflow in a physical row load. -/
theorem readNode_safe (w : ℕ) (pub : Arg → ℕ) (z : NatState)
    (one : z.reg 20 = 1) (four : z.reg 30 = 4) (live : 0 < z.reg 24)
    (row : nodeAddr (z.reg 29) (z.reg 24) + 3 < 2^w)
    (label : z.reg 21 + z.mem (nodeAddr (z.reg 29) (z.reg 24) + 2) < 2^w) :
    readNode.fixedSafe w pub z := by
  simp [readNode, Code.block, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly,
    Code.evalNat, addressOp, addressOpFits, one, four, Function.update, Nat.add_assoc]
  simp only [nodeAddr,Nat.add_assoc] at row label
  omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end
