-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0211
import OAI.Fused.B0282x1b
import OAI.Fused.B0222
import OAI.Fused.B0241
import OAI.Fused.B0254
import OAI.Fused.B0238
import OAI.Fused.B0266x0
import OAI.Fused.B0250
import OAI.Fused.B0261x6

-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedVertexWriter
section
/-! # Writing the local packet-vertex reference directory

Each incident group processes its own half of the packet vertices. The native
loop writes three words per vertex: the packet bit-bank base, the selected term
ordinal, and the canonical physical vertex ordinal. It visits each local rank
once and writes exactly three words without touching the packet bit bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.VertexIndex VPVNP.BurstRAM

/-- Initialize the local rank and the three small arithmetic constants. -/
def setup : Code := .block [.constant 53 0, .constant 54 1, .constant 55 2, .constant 56 3]

/-- Emit one owned vertex triple. Input registers 24, 43, 44, 45, 46, 47
hold the packet base, selector, binary place, fixed bit, local count, and
directory base. The running local rank is register 53. -/
def body : Code := .block [
  .binary .div 50 53 44, .binary .mul 50 55 50, .binary .add 50 50 45,
  .binary .mul 50 44 50, .binary .mod 51 53 44, .binary .add 50 50 51,
  .binary .mul 51 56 53, .binary .add 51 47 51, .store 51 24, .binary .add 51 51 54,
  .store 51 43, .binary .add 51 51 54, .store 51 50, .binary .add 53 53 54]

/-- Complete sparse directory pass for one packet incident at one local grouping symbol. -/
def pass : Code := .seq setup (.whileLt 53 46 body)

/-- Resulting shared memory after a prefix of the local ranks. -/
def image (base packet selector scale bit : ℕ) (before : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => before
  | k+1 => Function.update (Function.update (Function.update
      (image base packet selector scale bit before k) (base+3*k) packet) (base+3*k+1) selector)
      (base+3*k+2) (insertBit scale bit k)

/-- Every triple in a written prefix contains precisely its declared packet base,
selector ordinal, and the inserted physical vertex index. -/
theorem image_at {k j : ℕ} (hj : j < k) (base packet selector scale bit : ℕ) (before : ℕ → ℕ) :
    let m := image base packet selector scale bit before k
    m (base+3*j) = packet ∧ m (base+3*j+1) = selector ∧ m (base+3*j+2) = insertBit scale bit j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : j = k
    · subst j
      simp [image, Function.update_of_ne]
    · have hj' : j < k := by omega
      simpa only [image, Function.update_of_ne (show base+3*j ≠ base+3*k+2 by omega),
        Function.update_of_ne (show base+3*j ≠ base+3*k+1 by omega),
        Function.update_of_ne (show base+3*j ≠ base+3*k by omega),
        Function.update_of_ne (show base+3*j+1 ≠ base+3*k+2 by omega),
        Function.update_of_ne (show base+3*j+1 ≠ base+3*k+1 by omega),
        Function.update_of_ne (show base+3*j+1 ≠ base+3*k by omega),
        Function.update_of_ne (show base+3*j+2 ≠ base+3*k+2 by omega),
        Function.update_of_ne (show base+3*j+2 ≠ base+3*k+1 by omega),
        Function.update_of_ne (show base+3*j+2 ≠ base+3*k by omega)] using ih hj'

/-- Words outside the output triple array retain their initial contents. -/
theorem image_outside (base packet selector scale bit : ℕ) (before : ℕ → ℕ) (k x : ℕ)
    (hx : x < base ∨ base+3*k ≤ x) : image base packet selector scale bit before k x = before x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [image, Function.update_of_ne (show x ≠ base+3*k+2 by omega),
      Function.update_of_ne (show x ≠ base+3*k+1 by omega),
      Function.update_of_ne (show x ≠ base+3*k by omega)] using ih (by omega)

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- The native word loop computes the precise memory image in linear local
vertex time. The loop counter bound is half the cube, independent of how many
packets other groups own. -/
theorem pass_run {n : ℕ} (i : Fin (n+1)) (bit : Bool) (s : Bank w) (m : Memory w)
    (scale : (s 44).val = 2^i.val) (digit : (s 45).val = bit.toNat)
    (count : (s 46).val = 2^n) (capacity : (s 47).val + 3*2^n ≤ 2^w)
    (indices : 2^(n+1) ≤ 2^w) (small : 3 < 2^w) :
    BoundedRun pub macros pass s m (15*2^n+5) fun z =>
      z.mem = image (s 47).val (s 24).val (s 43).val (2^i.val) bit.toNat (readings m) (2^n) ∧
      ∀ r : Reg, r.val < 50 → z.reg r = (s r).val := by
  let pre (k : ℕ) (z : NatState) := (∀ r : Reg, r.val < 50 → z.reg r = (s r).val) ∧
    z.reg 53 = k ∧ z.reg 54 = 1 ∧ z.reg 55 = 2 ∧ z.reg 56 = 3 ∧
    z.mem = image (s 47).val (s 24).val (s 43).val (2^i.val) bit.toNat (readings m) k
  have regs (k : ℕ) (z : NatState) (hz : pre k z) : z.reg 53 = k ∧ z.reg 46 = 2^n :=
    ⟨hz.2.1, (hz.1 46 (by decide)).trans count⟩
  have step (k : ℕ) (hk : k < 2^n) (u : Bank w) (mm : Memory w) (hp : pre k (.ofWords u mm)) :
      BoundedRun pub macros body u mm 14 (pre (k+1)) := by
    let st := NatState.ofWords u mm
    rcases hp with ⟨hr,r53,r54,r55,r56,mem⟩
    have r24 := hr 24 (by decide); have r43 := hr 43 (by decide); have r47 := hr 47 (by decide)
    have r44 := (hr 44 (by decide)).trans scale; have r45 := (hr 45 (by decide)).trans digit
    have hscale : 0 < 2^i.val := pow_pos (by decide) _
    have hindex := (VertexIndex.insert_lt i bit ⟨k,hk⟩).trans_le indices
    change 2^i.val*(2*(k/2^i.val)+bit.toNat)+k%2^i.val < 2^w at hindex
    have hmul : 2*(k/2^i.val)+bit.toNat ≤ 2^i.val*(2*(k/2^i.val)+bit.toNat) :=
      Nat.le_mul_of_pos_left _ hscale
    have safe : body.fixedSafe w (readings pub) st := by
      simp (config := {decide := true}) [body, Code.block, Code.fixedSafe, Code.fixedEval,
        Code.evalNat, Code.safeReadOnly, addressOpFits, addressOp, st,
        r44,r45,r47,r53,r54,r55,r56, hscale]
      omega
    apply (body.runFixed pub macros u mm safe).mono (by decide)
    intro z he
    subst z
    refine ⟨fun r h => (body.fixedEval_protected _ st (by decide) r h).trans (hr r h), ?_⟩
    simp (config := {decide := true}) [body, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, r24,r43,r44,r45,r47,r53,r54,r55,r56, mem, image, insertBit]
  have hs : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    change 0 < 2^w ∧ 1 < 2^w ∧ 2 < 2^w ∧ 3 < 2^w
    omega
  have init := (setup.runFixed pub macros s m hs).mono (show setup.slots ≤ 4 by decide) (Q := pre 0) (by
    intro z hz
    subst z
    refine ⟨fun r hr => setup.fixedEval_protected _ _ (by decide) r hr, ?_⟩
    simp (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat, image, NatState.ofWords])
  exact (init.seq fun u mm hu => run_counted_loop pub macros 53 46 body (2^n) 14 pre regs step 0
    (Nat.zero_le _) u mm hu).mono (by simp; omega) fun _ hz => ⟨hz.2.2.2.2.2,hz.1⟩

/-- The triple ordinal is exactly the ordinal used by the selected local-table
reader for the owned vertex. -/
theorem image_vertex {n d blocks : ℕ} (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (j : Fin (2^n)) (base packet selector : ℕ) (before : ℕ → ℕ) :
    image base packet selector (2^i.val) (ownerBit i p.1.2 high).toNat before (2^n) (base+3*j.val+2) =
      (Tally.vertexOrder (n+1) (owned p i high j).val).val :=
  (image_at j.isLt base packet selector _ _ before).2.2.trans (number_owned p i high j).symm

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedVertexPrepare
section
/-! # Computing the grouping bit and loop scales at a packet

The endpoint symbols and the orientation are supplied by the physical packet
decoder. A team compares its own grouping symbol to the upper endpoint, flips
the first coordinate on reversed packets, and builds both powers of two by
a scan of the fixed number of cube coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.VertexIndex VPVNP.BurstRAM

/-- Group owner in 39, proposed grouping coordinate in 40, cube dimension
minus one in 48. The upper group and orientation come from packet registers
15 and 25. This initialization leaves the selector and packet base in place. -/
def shapeSetup : Code := .block [
  .constant 50 0, .constant 51 1, .constant 52 2, .copy 44 51, .copy 46 51,
  .ifEq 39 15 (.copy 45 51) (.copy 45 50),
  .ifEq 40 50 (.ifEq 25 51 (.binary .sub 45 51 45) .nop) .nop]

/-- Double the full half-cube count at each coordinate and the grouping place
only while below the declared grouping coordinate. -/
def shapeBody : Code := .block [
  .binary .mul 46 52 46, .ifLt 50 40 (.binary .mul 44 52 44) .nop, .binary .add 50 50 51]

/-- Prepare the inserted-bit arithmetic from the group and packet words. -/
def prepareShape : Code := .seq shapeSetup (.whileLt 50 48 shapeBody)

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- The actual native computation of the owner bit, half-cube count, and
grouping place, with a fixed number of instructions per coordinate. -/
theorem prepareShape_run {n d blocks : ℕ} (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (s : Bank w) (m : Memory w)
    (upper : (s 15).val = (p.1.1 i).val.2.val) (ori : (s 25).val = p.1.2.toNat)
    (group : (s 39).val = (groupSymbol p i high).val) (coord : (s 40).val = i.val)
    (dim : (s 48).val = n) (capacity : 2^n < 2^w) (two : 2 < 2^w) :
    BoundedRun pub macros prepareShape s m (shapeSetup.slots+n*(shapeBody.slots+1)+1) fun z =>
      z.reg 44 = 2^i.val ∧ z.reg 45 = (ownerBit i p.1.2 high).toNat ∧ z.reg 46 = 2^n ∧
      z.mem = readings m ∧ (∀ r : Reg, r.val < 44 → z.reg r = (s r).val) ∧ z.reg 47 = (s 47).val := by
  let inv (k : ℕ) (z : NatState) := z.reg 50 = k ∧ z.reg 48 = n ∧ z.reg 51 = 1 ∧ z.reg 52 = 2 ∧
    z.reg 44 = 2^(min k i.val) ∧ z.reg 45 = (ownerBit i p.1.2 high).toNat ∧ z.reg 46 = 2^k ∧
    z.mem = readings m ∧ (∀ r : Reg, r.val < 44 → z.reg r = (s r).val) ∧ z.reg 47 = (s 47).val
  have cond : ((s 39).val = (s 15).val) ↔ high = true := by
    rw [upper, group]
    cases high with
    | false => exact iff_of_false (Nat.ne_of_lt (p.1.1 i).property) (by decide)
    | true => simp [groupSymbol]
  have hi : i.val = 0 ↔ i = 0 := Fin.val_eq_zero_iff
  have init : BoundedRun pub macros shapeSetup s m shapeSetup.slots (inv 0) := by
    let st := NatState.ofWords s m
    have hw : w ≠ 0 := by rintro rfl; norm_num at two
    have safe : shapeSetup.fixedSafe w (readings pub) st := by
      cases high <;> cases hh : p.1.2 <;> by_cases h : i.val = 0 <;>
        simp (config := {decide := true}) [shapeSetup, Code.block, Code.fixedSafe, Code.fixedEval,
          Code.evalNat, Code.safeReadOnly, addressOpFits, st, NatState.ofWords, readings, cond, coord, ori, hh, h, hw, two]
    apply (shapeSetup.runFixed pub macros s m safe).mono le_rfl
    intro z he
    subst z
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun r hr => shapeSetup.fixedEval_protected _ _ (by decide) r hr, ?_⟩ <;>
      cases high <;> cases hh : p.1.2 <;> by_cases h : i.val = 0 <;>
      simp (config := {decide := true}) [shapeSetup, Code.block, Code.fixedEval, Code.evalNat, addressOp,
        dim, ownerBit, ← hi, hh, h, NatState.ofWords, readings, cond, coord, ori]
  have step (k : ℕ) (hk : k < n) (u : Bank w) (mm : Memory w) (hp : inv k (.ofWords u mm)) :
      BoundedRun pub macros shapeBody u mm shapeBody.slots (inv (k+1)) := by
    let st := NatState.ofWords u mm
    rcases hp with ⟨h50,h48,h51,h52,h44,h45,h46,hmem,hrest,h47⟩
    have h40 := (hrest 40 (by decide)).trans coord
    have fit : 2^(k+1) < 2^w := (Nat.pow_le_pow_right (by decide) hk).trans_lt capacity
    have inc : k+1 < 2^w := (show k+1 ≤ n from hk).trans_lt (Nat.lt_two_pow_self.trans capacity)
    have fd : 2 * 2^(min k i.val) < 2^w := by
      rw [← pow_succ']; exact (Nat.pow_le_pow_right (by decide) (by omega : min k i.val+1 ≤ k+1)).trans_lt fit
    rw [pow_succ'] at fit
    have safe : shapeBody.fixedSafe w (readings pub) st := by
      by_cases hl : k < i.val <;>
        simp (config := {decide := true}) [shapeBody, Code.block, Code.fixedSafe, Code.fixedEval,
          Code.evalNat, Code.safeReadOnly, addressOp, addressOpFits, st, h50,h51,h52,h40,h44,h46,hl,fit,fd,inc]
    apply (shapeBody.runFixed pub macros u mm safe).mono le_rfl
    intro z he
    subst z
    have hnext : 2^min (k+1) i.val = if k < i.val then 2*2^min k i.val else 2^min k i.val := by
      by_cases hl : k < i.val
      · simp [hl, Nat.min_eq_left hl.le, pow_succ']
      · simp [hl, Nat.min_eq_right (by omega : i.val ≤ k+1), Nat.min_eq_right (by omega : i.val ≤ k)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun r hr => (shapeBody.fixedEval_protected _ st (by decide) r hr).trans (hrest r hr), ?_⟩ <;>
      by_cases hl : k < i.val <;>
      simp (config := {decide := true}) [shapeBody, Code.block, Code.fixedEval, Code.evalNat,
        addressOp, h50,h48,h51,h52,h40,h44,h45,h46,hmem,h47,hnext,hl,pow_succ']; omega
  exact (init.seq fun u mm hu => run_counted_loop pub macros 50 48 shapeBody n shapeBody.slots inv
    (fun _ _ hp => ⟨hp.1,hp.2.1⟩) step 0 (Nat.zero_le _) u mm hu).mono (by simp; omega)
    fun _ hp => by
      rcases hp with ⟨_,_,_,_,h44,h45,h46,mem,rest,h47⟩
      exact ⟨(by simpa [Nat.min_eq_right (by omega : i.val ≤ n)] using h44), h45,h46,mem,rest,h47⟩

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISARowAccumDecoder
section
/-! # Native radix decoding of the physical selector word

The selector numbering puts its copy number above all the directed-edge
digits. Starting with the whole encoded selector, one quotient and remainder
per slot recover the canonical edge ordinal while leaving the copy number
in the final quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open RoutingISA VPVNP.BurstRAM Physical Tally

/-- The edge ordinal in the physical packet bank gives the direction as its low digit. -/
theorem edgeOrder_mod {a : ℕ} (e : Edge a) : (edgeOrder a e).val % a = e.2.val := by
  rw [edgeOrder_val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e.2.isLt]

/-- Every low-order radix digit of the full canonical selector is its indicated edge. -/
theorem selectorOrder_digit {n h K : ℕ} (u : Selector n K h) (i : Fin h) :
    (selectorOrder n K h u).val / Fintype.card (Edge (n+1))^i.val % Fintype.card (Edge (n+1)) =
      (edgeOrder (n+1) (u.2 i)).val := by
  let E := Fintype.card (Edge (n+1))
  let f : Fin h → Fin E := fun k => edgeOrder (n+1) (u.2 k)
  have hE : 0 < E := Fintype.card_pos
  have digit : (finFunctionFinEquiv f).val / E^i.val % E = (f i).val :=
    congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply f) i)
  change ((finFunctionFinEquiv f).val + E^h*u.1.val) / E^i.val % E = (f i).val
  have exp : h = i.val+(1+(h-i.val-1)) := by have := i.isLt; omega
  have factor : E^h*u.1.val = E^i.val*(E*(E^(h-i.val-1)*u.1.val)) := by
    have he := congrArg (E ^ ·) exp
    rw [pow_add, pow_add, pow_one] at he
    rw [he]
    ac_rfl
  rw [factor,Nat.add_mul_div_left _ _ (pow_pos hE _),Nat.add_mul_mod_self_left,digit]

/-- Decoded digit array after the first `i` stores. -/
def digitImage (old : ℕ → ℕ) (dst radix code i a : ℕ) : ℕ :=
  if dst ≤ a ∧ a < dst+i then code / radix^(a-dst) % radix else old a

private theorem digitImage_succ (old : ℕ → ℕ) (dst radix code i : ℕ) :
    Function.update (digitImage old dst radix code i) (dst+i) (code / radix^i % radix) =
      digitImage old dst radix code (i+1) := by
  funext a
  by_cases eq : a = dst+i
  · subst a
    simp [digitImage]
  · rw [Function.update_of_ne eq]
    have same : (dst ≤ a ∧ a < dst+i) ↔ (dst ≤ a ∧ a < dst+(i+1)) := by omega
    simp only [digitImage,same]

/-- Fixed quotient, remainder and store sequence for the next edge ordinal. -/
def decodeStep : RoutingISA.Code := .block [
  .binary .mod 52 51 44, .binary .add 53 47 50, .store 53 52,
  .binary .div 51 51 44, .binary .add 50 50 55]

/-- Decode the word in register 43 in radix 44 into `r48` words at address `r47`. -/
def decodeLoop : RoutingISA.Code := .seq (.block [.constant 50 0,.constant 55 1,.copy 51 43])
  (.whileLt 50 48 decodeStep)

private def decodeReady (dst radix count : ℕ) (z : NatState) : Prop :=
  z.reg 44 = radix ∧ z.reg 47 = dst ∧ z.reg 48 = count

private theorem decodeReady_keep {dst radix count : ℕ} {z : NatState} {c : RoutingISA.Code}
    (hz : decodeReady dst radix count z) (hc : c.protects 50 = true) (env : Arg → ℕ) :
    decodeReady dst radix count (c.fixedEval env z) :=
  ⟨(c.fixedEval_protected env z hc 44 (by decide)).trans hz.1,
    (c.fixedEval_protected env z hc 47 (by decide)).trans hz.2.1,
    (c.fixedEval_protected env z hc 48 (by decide)).trans hz.2.2⟩

/-- Execute the actual selector decoder. The complete selector word is preserved in
register 43 and the scratch array contains all of its indicated low-order edge ordinals. -/
theorem decodeLoop_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (dst radix count code : ℕ)
    (rc : (r 43).val = code) (rd : (r 44).val = radix)
    (rb : (r 47).val = dst) (rh : (r 48).val = count)
    (pos : 0 < radix) (room : dst+count ≤ 2^w) :
    BoundedRun pub macros decodeLoop r m (6*count+4) (fun z =>
      z.mem = digitImage (readings m) dst radix code count ∧
      ∀ k : Reg, k.val < 50 → z.reg k = (r k).val) := by
  let image := digitImage (readings m) dst radix code
  let P i z := decodeReady dst radix count z ∧ z.reg 50 = i ∧ z.reg 55 = 1 ∧
    z.reg 51 = code / radix^i ∧ z.mem = image i ∧ ∀ k : Reg, k.val < 50 → z.reg k = (r k).val
  have oneFit : 1 < 2^w := (Nat.succ_le_of_lt pos).trans_lt (rd ▸ (r 44).isLt)
  have regs i z (hz : P i z) : z.reg 50 = i ∧ z.reg 48 = count := ⟨hz.2.1,hz.1.2.2⟩
  have step (i : ℕ) (hi : i < count) (t : Bank w) (mt : Memory w) (hp : P i (.ofWords t mt)) :
      BoundedRun pub macros decodeStep t mt 5 (P (i+1)) := by
    let z := NatState.ofWords t mt
    have hz : decodeReady dst radix count z := hp.1
    obtain ⟨d,b,_⟩ := hz
    have idx : z.reg 50 = i := hp.2.1
    have one : z.reg 55 = 1 := hp.2.2.1
    have q : z.reg 51 = code / radix^i := hp.2.2.2.1
    have mem : z.mem = image i := hp.2.2.2.2.1
    have rfit : dst+i < 2^w := by omega
    have inc : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt (rh ▸ (r 48).isLt)
    have safe : decodeStep.fixedSafe w (readings pub) z := by
      simp (config := {decide := true}) [decodeStep,RoutingISA.Code.block,RoutingISA.Code.fixedSafe,
        RoutingISA.Code.fixedEval,RoutingISA.Code.safeReadOnly,RoutingISA.Code.evalNat,addressOpFits,
        d,b,idx,one,pos,rfit,inc]
    apply (decodeStep.runFixed pub macros t mt safe).mono (by decide)
    rintro y rfl
    change P (i+1) (decodeStep.fixedEval (readings pub) z)
    refine ⟨decodeReady_keep hp.1 (by decide) _,?_,?_,?_,?_,?_⟩
    · simp (config := {decide := true}) [decodeStep,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,idx,one]
    · simp (config := {decide := true}) [decodeStep,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,one]
    · simp (config := {decide := true}) [decodeStep,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,q,d,Nat.div_div_eq_div_mul,pow_succ]
    · simp (config := {decide := true}) [decodeStep,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,idx,q,d,b,mem,image,digitImage_succ]
    · intro k hk
      exact (decodeStep.fixedEval_protected _ z (lo := 50) (by decide) k hk).trans (hp.2.2.2.2.2 k hk)
  let init := RoutingISA.Code.block [.constant 50 0,.constant 55 1,.copy 51 43]
  have ready : decodeReady dst radix count (.ofWords r m) := ⟨rd,rb,rh⟩
  have run := (init.runFixed pub macros r m (by
    simp [init,RoutingISA.Code.block,RoutingISA.Code.fixedSafe,RoutingISA.Code.safeReadOnly,oneFit])).seq
    (b := .whileLt 50 48 decodeStep) (t := (count-0)*(5+1)+1) (Q := P count)
    (fun t mt eq => run_counted_loop pub macros 50 48 decodeStep count 5 P regs step 0 (by omega) t mt (by
      rw [eq]
      refine ⟨decodeReady_keep ready (by decide) _,?_,?_,?_,?_,?_⟩
      · simp (config := {decide := true}) [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,RoutingISA.Code.evalNat]
      · simp (config := {decide := true}) [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,RoutingISA.Code.evalNat]
      · simp (config := {decide := true}) [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,RoutingISA.Code.evalNat,
          NatState.ofWords,readings,rc]
      · funext a
        simp [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,NatState.ofWords,image,digitImage]
      · intro k hk
        exact init.fixedEval_protected _ _ (lo := 50) (by decide) k hk))
  exact run.mono (by change 3+(count-0)*(5+1)+1 ≤ _; omega) fun _ hz => hz.2.2.2.2

end Cube.RowAccum

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISARowAccumPhysical
section
/-! # Native row totals for the actual selected packet and singleton

A packet decodes its selector into scratch words and tallies their directions.
The row postcondition gives the genuine physical crossing count, while the
decoded edge ordinals remain available for subsequent local vertex processing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open RoutingISA VPVNP.BurstRAM Physical Tally

/-- Decode the whole physical selector, then accumulate the actual local crossing widths. -/
def packetFromSelector : RoutingISA.Code := .seq decodeLoop packetLoop

/-- A packet contributes its precise physical counts to the contiguous array and
leaves the canonical edge ordinals in scratch. All other memory words are preserved. -/
theorem packetFromSelector_run {w n d blocks K h : ℕ} (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w) (base src b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (p : Packet n d blocks)
    (rsel : (r 43).val = (selectorOrder n K h (select p)).val)
    (radix : (r 44).val = Fintype.card (Edge (n+1)))
    (rb : (r 45).val = base) (rd : (r 46).val = n+1) (rs : (r 47).val = src)
    (rh : (r 48).val = h) (rwth : (r 49).val = s)
    (room : base+(n+1) ≤ 2^w) (scratch : src+h ≤ 2^w)
    (separate : src+h ≤ base ∨ base+(n+1) ≤ src)
    (fit : ∀ j < n+1, readings m (base+j) + h*s < 2^w) :
    BoundedRun pub macros packetFromSelector r m (15*h+7) (fun z =>
      (∀ j : Fin (n+1), z.mem (base+j) = readings m (base+j) + crossCount b s select (.inl p) j) ∧
      (∀ i : Fin h, z.mem (src+i) = (edgeOrder (n+1) ((select p).2 i)).val) ∧
      ∀ a, (a < base ∨ base+(n+1) ≤ a) → (a < src ∨ src+h ≤ a) → z.mem a = readings m a) := by
  let u := select p
  let E := Fintype.card (Edge (n+1))
  let raw := (selectorOrder n K h u).val
  have decode := decodeLoop_run pub macros r m src E h raw rsel radix rs rh Fintype.card_pos scratch
  rw [show 15*h+7 = (6*h+4)+(9*h+3) by omega]
  apply decode.seq
  intro t mt hd
  obtain ⟨hmem,keep⟩ := hd
  change readings mt = digitImage (readings m) src E raw h at hmem
  have decoded (k : Fin h) : readings mt (src+k) = (edgeOrder (n+1) (u.2 k)).val := by
    rw [hmem,digitImage,ite_eq_left (by have := k.isLt; omega),Nat.add_sub_cancel_left]
    exact selectorOrder_digit u k
  have untouched (a : ℕ) (ha : a < src ∨ src+h ≤ a) : readings mt a = readings m a := by
    rw [hmem,digitImage,ite_eq_right (by omega)]
  have rowOld (j : ℕ) (hj : j < n+1) : readings mt (base+j) = readings m (base+j) :=
    untouched _ (by omega)
  let dir k := (mt (src+k)).val % (n+1)
  have count := packetLoop_run pub macros t mt base (n+1) src h s
    ((keep 45 (by decide)).trans rb) ((keep 46 (by decide)).trans rd)
    ((keep 47 (by decide)).trans rs) ((keep 48 (by decide)).trans rh)
    ((keep 49 (by decide)).trans rwth) (Nat.succ_pos n) room scratch separate
    (fun j hj => (rowOld j hj).symm ▸ fit j hj)
  apply count.mono le_rfl
  intro z hz
  change z.mem = packetImage (readings mt) base s dir h at hz
  have directions (i : Fin h) : dir i = ((select p).2 i).2.val := by
    change readings mt (src+i) % (n+1) = _
    rw [decoded,edgeOrder_mod]
  have outside (a : ℕ) (ha : a < base ∨ base+(n+1) ≤ a) : z.mem a = readings mt a := by
    have no (k : ℕ) : a ≠ base+dir k := by have : dir k < n+1 := Nat.mod_lt _ (Nat.succ_pos n); omega
    simp [hz,packetImage,no]
  refine ⟨fun j => ?_, fun i => (outside (src+i) (by have := i.isLt; omega)).trans (decoded i),
    fun a ha hb => (outside a ha).trans (untouched a hb)⟩
  rw [hz,packetImage_crossCount b s base select p _ _ directions,rowOld _ j.isLt]

/-- The row update for a physical singleton reads its original ordered endpoints
and preserves the complement of the row array, including other singleton slots. -/
theorem singlePhysical_run {w n d blocks K h : ℕ} (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w) (base b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (slot : SingleSlot n d blocks (h*b))
    (rb : (r 45).val = base) (rdim : (r 46).val = n+1) (rd : (r 47).val = d)
    (rx : (r 24).val = (finFunctionFinEquiv slot.1.val.1).val)
    (ry : (r 25).val = (finFunctionFinEquiv slot.1.val.2).val)
    (room : base+(n+1) ≤ 2^w)
    (fit : ∀ j : Fin (n+1), readings m (base+j) + crossCount b s select (.inr slot) j < 2^w) :
    BoundedRun pub macros singleLoop r m (13*(n+1)+5) (fun z =>
      (∀ j : Fin (n+1), z.mem (base+j) = readings m (base+j) + crossCount b s select (.inr slot) j) ∧
      ∀ a, a < base ∨ base+(n+1) ≤ a → z.mem a = readings m a) := by
  have pos : 0 < d := Nat.zero_lt_of_lt (slot.1.val.1 0).isLt
  have safe (j : ℕ) (hj : j < n+1) :
      readings m (base+j) + unequalDigit d (finFunctionFinEquiv slot.1.val.1)
        (finFunctionFinEquiv slot.1.val.2) j < 2^w := by
    have he := unequalDigit_crossCount b s select slot (⟨j,hj⟩ : Fin (n+1))
    rw [show j = (⟨j,hj⟩ : Fin (n+1)).val from rfl,he]
    exact fit ⟨j,hj⟩
  apply (singleLoop_run pub macros r m base (n+1) d _ _ rb rdim rd rx ry pos room safe).mono le_rfl
  intro z hz
  refine ⟨fun j => ?_,fun a ha => ?_⟩
  · rw [hz,singleImage_crossCount]
  · rw [hz,singleImage,ite_eq_right (by omega),Nat.add_zero]

end Cube.RowAccum

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISARowAccumSubtotals
section
/-! # The local mixed-radix tallies equal the physical declaration row

A strict row runs the packet counter and both singleton orientations.
A diagonal row has only one singleton orientation. The sums below are over
exactly the accepted positions of those counters and their physical bit slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open Physical Owned
open scoped Classical BigOperators

variable {n d blocks h K : ℕ}

private theorem fiberSum {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] (f : X → ℕ) :
    (∑ x : {x // P x}, f x.val) = ∑ x : X, if P x then f x else 0 := by
  exact (Finset.sum_subtype (Finset.univ.filter P) (fun _ => by simp) f).symm.trans (Finset.sum_filter ..)

private theorem rowSum {width : ℕ} (i j : Fin (n+1)) (r : Sym2 (Fin d))
    (f : Item n d blocks width → Fin (n+1) → ℕ) :
    (∑ p : {p : Packet n d blocks // itemRow i (.inl p : Item n d blocks width) = r}, f (.inl p.val) j) +
    (∑ z : {z : SingleSlot n d blocks width // itemRow i (.inr z : Item n d blocks width) = r},
      f (.inr z.val) j) = subtotals itemRow f i r j := by
  rw [fiberSum (fun p : Packet n d blocks => itemRow i (.inl p : Item n d blocks width) = r)
    (fun p => f (.inl p) j), fiberSum (fun z : SingleSlot n d blocks width =>
      itemRow i (.inr z : Item n d blocks width) = r) (fun z => f (.inr z) j),
    subtotals, Fintype.sum_sum_type]

/-- For unequal row symbols the packet slots and the two disjoint singleton scans
give the actual declared count at every candidate coordinate. -/
theorem strictRow_subtotal (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (sym : Symbols d) :
    (∑ t : {t : Fin (packetTrials n d blocks) // packetTrialValid t},
        crossCount b s select (.inl (packetRowEquiv i sym t).val) j) +
    (∑ k : SingleScan blocks (h*b) i sym.val.1 sym.val.2 ⊕ SingleScan blocks (h*b) i sym.val.2 sym.val.1,
        crossCount b s select (.inr (singleStrictRowEquiv blocks (h*b) i _ _ sym.property.ne k).val) j) =
      subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) j := by
  let e := (packetRowEquiv (blocks := blocks) i sym).trans
    (Equiv.subtypeEquivRight fun p => (packet_itemRow_eq_iff (width := h*b) i sym p).symm)
  let g := singleStrictRowEquiv blocks (h*b) i sym.val.1 sym.val.2 sym.property.ne
  exact (congrArg₂ (· + ·)
    (Equiv.sum_comp e (fun p => crossCount b s select (.inl p.val) j))
    (Equiv.sum_comp g (fun z => crossCount b s select (.inr z.val) j))).trans (rowSum ..)

/-- For a diagonal row there are no packet contributions and one ordered singleton
scan gives the entire row. In particular the selected cut itself has zero width. -/
theorem diagonalRow_subtotal (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (a : Fin d) :
    (∑ k : SingleScan blocks (h*b) i a a,
        crossCount b s select (.inr (singleDiagRowEquiv blocks (h*b) i a k).val) j) =
      subtotals itemRow (crossCount b s select) i (Sym2.mk a a) j := by
  let g := singleDiagRowEquiv blocks (h*b) i a
  rw [Equiv.sum_comp g (fun z => crossCount b s select (.inr z.val) j)]
  have empty (p : Packet n d blocks) : itemRow i (.inl p : Item n d blocks (h*b)) ≠ Sym2.mk a a :=
    fun eq => packet_row_not_diag i p (eq ▸ Sym2.mk_isDiag_iff.mpr rfl)
  rw [← rowSum i j (Sym2.mk a a) (crossCount b s select),
    fiberSum (fun p : Packet n d blocks => itemRow i (.inl p : Item n d blocks (h*b)) = Sym2.mk a a)
      (fun p => crossCount b s select (.inl p) j)]
  simp [empty]

end Cube.RowAccum

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISASingleTallyImage
section
/-! # Exact memory image of a row's accepted singleton intervals

The prefix sum ranges over the numeric trials of one ordered row. A failed
trial contributes zero; an accepted pair contributes all scalar offsets in
its padded interval. These are exactly the physical singleton slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SingleTally

open Cube Cube.Physical Cube.RowAccum Cube.Physical.Owned Finset

variable {n d : ℕ} (i : Fin (n+1)) (a b : Fin d)

/-- The two full packed labels decoded at this ordered row trial. -/
def labels (t : Fin (singlePairTrials n d)) : ℕ × ℕ :=
  let u := (singleOrderedPairs i a b t).val
  ((finFunctionFinEquiv u.1).val, (finFunctionFinEquiv u.2).val)

/-- Contribution of one accepted trial to an individual addressed memory word. -/
def contribution (base bits : ℕ) (t : Fin (singlePairTrials n d)) (addr : ℕ) : ℕ :=
  if singleTrialValid i a b t then
    familyImage (fun _ => 0) base (n+1) d (labels i a b t).1 (labels i a b t).2 bits addr
  else 0

/-- Memory after processing the first `k` numeric trials. -/
def prefixImage (base bits : ℕ) (before : ℕ → ℕ) (k x : ℕ) : ℕ :=
  before x + ∑ t ∈ range k, if ht : t < singlePairTrials n d then
    contribution i a b base bits ⟨t,ht⟩ x else 0

/-- Every earlier memory subtotal is bounded by every later one. -/
theorem prefix_le (base bits : ℕ) (before : ℕ → ℕ) {k l : ℕ} (h : k ≤ l) (x : ℕ) :
    prefixImage i a b base bits before k x ≤ prefixImage i a b base bits before l x :=
  Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono h)) _

/-- A valid trial applies exactly the aggregate native family update. -/
theorem prefix_visit (base bits : ℕ) (before : ℕ → ℕ) (t : Fin (singlePairTrials n d))
    (hv : singleTrialValid i a b t) :
    prefixImage i a b base bits before (t.val+1) =
      familyImage (prefixImage i a b base bits before t.val) base (n+1) d (labels i a b t).1
        (labels i a b t).2 bits := by
  funext x
  simp [prefixImage, sum_range_succ, t.isLt, contribution, hv, familyImage, Nat.add_assoc]

/-- Failed label pairs consume no scalar-interval work and make no memory change. -/
theorem prefix_skip (base bits : ℕ) (before : ℕ → ℕ) (t : Fin (singlePairTrials n d))
    (hv : ¬singleTrialValid i a b t) :
    prefixImage i a b base bits before (t.val+1) = prefixImage i a b base bits before t.val := by
  funext x
  simp [prefixImage, sum_range_succ, t.isLt, contribution, hv]

/-- At a row word, the last prefix is the starting word plus the sum of
the actual physical crossing counts in this orientation. -/
theorem final_cut {blocks h K : ℕ} (base B s : ℕ) (before : ℕ → ℕ)
    (select : Packet n d blocks → Selector n K h) (j : Fin (n+1)) :
    prefixImage i a b base (blocks*(h*B)) before (singlePairTrials n d) (base+j) =
      before (base+j) + ∑ k : SingleScan blocks (h*B) i a b,
        crossCount B s select (.inr (singleOrderedEquiv blocks (h*B) i a b k).val) j := by
  classical
  rw [prefixImage, ← Fin.sum_univ_eq_sum_range, Fintype.sum_prod_type]
  congr 1
  simp only [Fin.is_lt, dite_true, Fin.eta, contribution, ← Finset.sum_filter]
  rw [Finset.sum_subtype (p := singleTrialValid i a b) (Finset.univ.filter (singleTrialValid i a b)) (fun _ => by simp)]
  apply Finset.sum_congr rfl
  intro t _
  simp only [familyImage, zero_add, Nat.le_add_right, Nat.add_lt_add_iff_left,j.isLt,and_self,
    ite_true, Nat.add_sub_cancel_left]
  let f := fun k : Fin (blocks*(h*B)) => crossCount B s select (.inr (singleOrderedEquiv blocks (h*B)
    i a b (t,k)).val) j
  have he (k : Fin (blocks*(h*B))) : f k = unequalDigit d (labels i a b t.val).1 (labels i a b t.val).2 j :=
    (unequalDigit_crossCount B s select (singleOrderedEquiv blocks (h*B) i a b (t,k)).val j).symm
  change _ = ∑ k, f k
  simp [he]

/-- Memory words outside the declared row are invariant under the whole ordered pass. -/
theorem final_outside (base bits : ℕ) (before : ℕ → ℕ) (k x : ℕ) (hx : x < base ∨ base+(n+1) ≤ x) :
    prefixImage i a b base bits before k x = before x := by
  apply Nat.add_eq_left.mpr
  apply sum_eq_zero
  intro t _
  split
  · simp [contribution, familyImage, show ¬(base ≤ x ∧ x < base+(n+1)) by omega]
  · rfl

end RoutingISA.SingleTally

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterVisits
section
/-! # The ordered packet and singleton streams of a declaration row

Packets appear in the order of the native mixed-radix trial counter. Each
accepted singleton pair contributes its bit offsets in increasing order
before the next pair starts. The two orientations of a strict row have
disjoint singleton streams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Owned
open scoped BigOperators

variable {n d : ℕ}

/-- The packet stream emitted by the ascending counter for this strict row. -/
def packetVisits (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d) : List (Packet n d blocks) :=
  (List.finRange (packetTrials n d blocks)).filterMap (packetTrial i s)

/-- The two nested ascending native loops for one orientation of a singleton row. -/
def singleVisits (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) : List (SingleSlot n d blocks width) :=
  (List.finRange (singlePairTrials n d)).flatMap fun t =>
    (List.finRange (blocks*width)).filterMap (singleTrial i a b t)

/-- The counter obtained from the packet's remaining symbol pairs, orientation and block. -/
def packetOrdinal {blocks : ℕ} (i : Fin (n+1)) (p : Packet n d blocks) : Fin (packetTrials n d blocks) :=
  (packetDigits n d blocks).symm (((fun j => (p.1.1 (i.succAbove j)).val),p.1.2),p.2)

/-- The pair counter reconstructed by removing the grouping coordinate from the two labels. -/
def singleCounter {blocks width : ℕ} (i : Fin (n+1)) (z : SingleSlot n d blocks width) : Fin (singlePairTrials n d) :=
  (singleOtherLabels n d).symm (i.removeNth z.1.val.1,i.removeNth z.1.val.2)

/-- The linear ordinal of the singleton in its two nested loops, with the bit offset varying fastest. -/
def singleOrdinal {blocks width : ℕ} (i : Fin (n+1)) (z : SingleSlot n d blocks width) : ℕ :=
  (singleCounter i z).val*(blocks*width)+z.2.val

private theorem packet_hit {blocks : ℕ} (i : Fin (n+1)) (s : Symbols d) (t : Fin (packetTrials n d blocks))
    (p : Packet n d blocks) (h : packetTrial i s t = some p) : p.1.1 i = s ∧ packetOrdinal i p = t := by
  unfold packetTrial at h
  split at h
  · rename_i ht
    cases Option.some.inj h
    exact ⟨(packetRowEquiv i s ⟨t,ht⟩).property,congrArg Subtype.val ((packetRowEquiv i s).symm_apply_apply ⟨t,ht⟩)⟩
  · contradiction

private theorem single_hit {blocks width : ℕ} (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d))
    (j : Fin (blocks*width)) (z : SingleSlot n d blocks width) (h : singleTrial i a b t j = some z) :
    (z.1.val.1 i = a ∧ z.1.val.2 i = b) ∧ singleCounter i z = t ∧ z.2 = j := by
  obtain ⟨hx,hj⟩ := (singleTrial_some_iff i a b t j z).mp h
  have hs := (singleOrderedPairs i a b t).property
  rw [hx] at hs
  refine ⟨hs,?_,hj.symm⟩
  change (singleOrderedPairs i a b).symm ⟨z.1.val,hs⟩ = t
  rw [← (show singleOrderedPairs i a b t = ⟨z.1.val,hs⟩ from Subtype.ext hx), Equiv.symm_apply_apply]

/-- A packet is emitted exactly on the strict row of its grouping symbols. -/
theorem mem_packetVisits (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d) (p : Packet n d blocks) :
    p ∈ packetVisits blocks i s ↔ p.1.1 i = s := by
  simp only [packetVisits,List.mem_filterMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨t,ht⟩; exact (packet_hit i s t p ht).1
  · intro hp
    exact ((packetTrial_exactly_once (width := 0) i s p).mpr ((packet_itemRow_eq_iff i s p).mpr hp)).exists

/-- The ordered singleton scan emits precisely the slots with its designated source and destination symbols. -/
theorem mem_singleVisits (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) (z : SingleSlot n d blocks width) :
    z ∈ singleVisits blocks width i a b ↔ z.1.val.1 i = a ∧ z.1.val.2 i = b := by
  simp only [singleVisits,List.mem_flatMap,List.mem_filterMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨t,j,h⟩; exact (single_hit i a b t j z h).1
  · intro hz
    let x := (singleOrderedEquiv blocks width i a b).symm ⟨z,hz⟩
    have hx : singleOrderedEquiv blocks width i a b x = ⟨z,hz⟩ := Equiv.apply_symm_apply ..
    exact ⟨x.1.val,x.2,by simp only [singleTrial,dite_eq_left x.1.property,hx]⟩

/-- Every successive packet in the emitted list has a strictly larger actual trial ordinal. -/
theorem packetVisits_sorted (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d) :
    (packetVisits blocks i s).Pairwise (fun p q => packetOrdinal i p < packetOrdinal i q) := by
  apply (List.pairwise_lt_finRange _).filterMap
  intro t u h p hp q hq
  rw [(packet_hit i s t p hp).2,(packet_hit i s u q hq).2]; exact h

/-- Both the outer pair counter and the inner bit scan preserve strict linear order. -/
theorem singleVisits_sorted (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) :
    (singleVisits blocks width i a b).Pairwise (fun z y => singleOrdinal i z < singleOrdinal i y) := by
  unfold singleVisits
  rw [List.pairwise_flatMap]
  constructor
  · intro t _
    apply (List.pairwise_lt_finRange _).filterMap
    intro j k hj z hz y hy
    obtain ⟨_,ht,hj'⟩ := single_hit i a b t j z hz
    obtain ⟨_,hu,hk'⟩ := single_hit i a b t k y hy
    simp only [singleOrdinal,ht,hu,hj',hk',Nat.add_lt_add_iff_left]
    exact hj
  · apply (List.pairwise_lt_finRange _).imp
    intro t u htu z hz y hy
    obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hz
    obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp hy
    obtain ⟨_,ht,hj'⟩ := single_hit i a b t j z hj
    obtain ⟨_,hu,hk'⟩ := single_hit i a b u k y hk
    simp only [singleOrdinal,ht,hu,hj',hk']
    have hm := Nat.mul_le_mul_right (blocks*width) (show t.val+1 ≤ u.val from htu)
    rw [Nat.succ_mul] at hm
    exact (Nat.add_lt_add_left j.isLt _).trans_le (hm.trans (Nat.le_add_right ..))

/-- No packet can be emitted twice. -/
theorem packetVisits_nodup (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d) : (packetVisits blocks i s).Nodup :=
  (packetVisits_sorted blocks i s).imp fun h e => (ne_of_lt h) (congrArg (packetOrdinal i) e)

/-- No physical singleton bit can be emitted twice. -/
theorem singleVisits_nodup (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) : (singleVisits blocks width i a b).Nodup :=
  (singleVisits_sorted blocks width i a b).imp fun h e => (ne_of_lt h) (congrArg (singleOrdinal i) e)

/-- The two orientations taken together emit exactly the singletons of the unordered row. -/
theorem mem_singleVisits_append (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) (z : SingleSlot n d blocks width) :
    z ∈ singleVisits blocks width i a b ++ singleVisits blocks width i b a ↔
      itemRow i (.inr z : Item n d blocks width) = Sym2.mk a b := by
  rw [List.mem_append,mem_singleVisits,mem_singleVisits]
  exact Sym2.eq_iff.symm

/-- On a strict row the two orientations visit disjoint slots, so concatenating
both lists retains uniqueness. -/
theorem singleVisits_append_nodup (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) (hab : a ≠ b) :
    (singleVisits blocks width i a b ++ singleVisits blocks width i b a).Nodup := by
  refine List.nodup_append.mpr ⟨singleVisits_nodup ..,singleVisits_nodup ..,?_⟩
  intro z hz y hy e
  subst y
  exact hab (((mem_singleVisits ..).mp hz).1.symm.trans ((mem_singleVisits ..).mp hy).1)

private theorem visitSum {X R : Type*} [Fintype X] [DecidableEq X] [AddCommMonoid R]
    (xs : List X) (row : X → Prop) [DecidablePred row] (nd : xs.Nodup) (mem : ∀ x, x ∈ xs ↔ row x) (f : X → R) :
    (xs.map f).sum = ∑ x : {x // row x}, f x.val := by
  have hs : xs.toFinset = Finset.univ.filter row := by ext x; simp [mem x]
  rw [← List.sum_toFinset f nd,hs,Finset.sum_subtype (p := row) _ (fun _ => by simp) f]

/-- An additive observable on the emitted packet list equals its sum on the physical row subtype. -/
theorem packetVisits_sum {R : Type*} [AddCommMonoid R] (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d)
    (f : Packet n d blocks → R) :
    ((packetVisits blocks i s).map f).sum = ∑ p : {p : Packet n d blocks // p.1.1 i = s}, f p.val :=
  visitSum _ _ (packetVisits_nodup blocks i s) (mem_packetVisits blocks i s) f

/-- An additive observable on the emitted singleton list equals its sum on the ordered physical row subtype. -/
theorem singleVisits_sum {R : Type*} [AddCommMonoid R] (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d)
    (f : SingleSlot n d blocks width → R) :
    ((singleVisits blocks width i a b).map f).sum =
      ∑ z : {z : SingleSlot n d blocks width // z.1.val.1 i = a ∧ z.1.val.2 i = b}, f z.val :=
  visitSum _ _ (singleVisits_nodup blocks width i a b) (mem_singleVisits blocks width i a b) f

/-- The three consecutive strict-row streams contribute precisely the physical
row subtotal at every proposed cut coordinate. -/
theorem strictVisits_subtotal {blocks h K : ℕ} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (sym : Symbols d) :
    ((packetVisits blocks i sym).map fun p => crossCount b s select (.inl p) j).sum +
      ((singleVisits blocks (h*b) i sym.val.1 sym.val.2).map fun z => crossCount b s select (.inr z) j).sum +
      ((singleVisits blocks (h*b) i sym.val.2 sym.val.1).map fun z => crossCount b s select (.inr z) j).sum =
      subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) j := by
  rw [← RowAccum.strictRow_subtotal b s select i j sym,packetVisits_sum,singleVisits_sum,singleVisits_sum,
    Nat.add_assoc,Fintype.sum_sum_type]
  congr 1
  · exact (Equiv.sum_comp (packetRowEquiv (blocks := blocks) i sym)
      (fun p => crossCount b s select (.inl p.val) j)).symm
  · exact congrArg₂ (· + ·)
      (Equiv.sum_comp (singleOrderedEquiv blocks (h*b) i sym.val.1 sym.val.2)
        (fun z => crossCount b s select (.inr z.val) j)).symm
      (Equiv.sum_comp (singleOrderedEquiv blocks (h*b) i sym.val.2 sym.val.1)
        (fun z => crossCount b s select (.inr z.val) j)).symm

/-- One ordered singleton stream gives the entire diagonal-row subtotal. -/
theorem diagonalVisits_subtotal {blocks h K : ℕ} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (a : Fin d) :
    ((singleVisits blocks (h*b) i a a).map fun z => crossCount b s select (.inr z) j).sum =
      subtotals itemRow (crossCount b s select) i (Sym2.mk a a) j := by
  rw [← RowAccum.diagonalRow_subtotal b s select i j a,singleVisits_sum]
  exact (Equiv.sum_comp (singleOrderedEquiv blocks (h*b) i a a)
    (fun z => crossCount b s select (.inr z.val) j)).symm

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISASingleTallyRow
section
/-! # Computing a complete ordered singleton row on the native team machine

The public row trial loop hands only accepted ordered pairs to the scalar
interval scanner. Its loop invariant gives the exact accumulated memory
image after every numeric trial, including empty intervals and skipped pairs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SingleTally

open Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM Finset

/-- Complete native cut tally for one orientation of a singleton symbol pair. -/
def row (n : ℕ) : Code := Owned.rowLoop (Owned.singleCandidate n) family

/-- The candidate overhead is paid once per compressed label pair, while the
bit loop is entered only for singleton pairs at the specified orientation. -/
def rowCost {n d : ℕ} (i : Fin (n+1)) (a b : Fin d) (bits : ℕ) : ℕ :=
  (∑ t : Fin (singlePairTrials n d), (6*n+20 +
    if singleTrialValid i a b t then 5+bits*(13*(n+1)+7) else 1)) + 1

/-- All memory words after the actual native ordered row pass, starting
from any row subtotals. Only the numeric bound on final sums is needed. -/
theorem row_run {n d w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (a b : Fin d) (base bits : ℕ)
    (start : Owned.singleReady i a b 0 (.ofWords r m))
    (r5 : (r 5).val = n) (r9 : (r 9).val = base) (r21 : (r 21).val = bits)
    (fit : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w) (dim : n+1 < 2^w)
    (room : base+(n+1) ≤ 2^w) (cap : ∀ j < n+1,
      prefixImage i a b base bits (readings m) (singlePairTrials n d) (base+j) < 2^w) :
    TestRun pub macros (row n) r m (rowCost i a b bits) True fun z =>
      z.mem = prefixImage i a b base bits (readings m) (singlePairTrials n d) ∧
      ∀ j : Reg, j.val < 24 → j ≠ 18 → j ≠ 20 → z.reg j = (r j).val := by
  let img := prefixImage i a b base bits (readings m)
  let I (k : ℕ) (z : NatState) : Prop := z.reg 18 = k ∧ z.mem = img k ∧
    ∀ j : Reg, j.val < 24 → j ≠ 18 → j ≠ 20 → z.reg j = (r j).val
  have stable : Owned.stableLow I := by
    intro k z y hz lo mem
    exact ⟨(lo 18 (by decide)).trans hz.1, mem.trans hz.2.1,
      fun j hj h18 h20 => (lo j hj).trans (hz.2.2 j hj h18 h20)⟩
  obtain ⟨sr0,sr1,sr10,sr11,sr12,sr14,sr15,sr18,sr19⟩ := start
  have regs (k : ℕ) (z : NatState) (hz : I k z) : Owned.singleReady i a b k z :=
    ⟨(hz.2.2 0 (by decide) (by decide) (by decide)).trans sr0,
     (hz.2.2 1 (by decide) (by decide) (by decide)).trans sr1,
     (hz.2.2 10 (by decide) (by decide) (by decide)).trans sr10,
     (hz.2.2 11 (by decide) (by decide) (by decide)).trans sr11,
     (hz.2.2 12 (by decide) (by decide) (by decide)).trans sr12,
     (hz.2.2 14 (by decide) (by decide) (by decide)).trans sr14,
     (hz.2.2 15 (by decide) (by decide) (by decide)).trans sr15,
     hz.1,(hz.2.2 19 (by decide) (by decide) (by decide)).trans sr19⟩
  have next (t : Fin (singlePairTrials n d)) (z : NatState) (cursor : z.reg 18 = t.val)
      (mem : z.mem = img (t.val+1))
      (low : ∀ j : Reg, j.val < 24 → j ≠ 18 → j ≠ 20 → z.reg j = (r j).val) :
      I (t.val+1) (Owned.increment 18 z) :=
    ⟨by simp [Owned.increment,cursor], mem,
      fun j hj h18 h20 => (Function.update_of_ne h18 ..).trans (low j hj h18 h20)⟩
  have visit (t : Fin (singlePairTrials n d)) (hv : singleTrialValid i a b t) (u : Bank w) (mm : Memory w)
      (ht : I t.val (.ofWords u mm)) (ha : Owned.singleAt i a b t (.ofWords u mm)) :
      TestRun pub macros family u mm (5+bits*(13*(n+1)+7)) True (Owned.nextAt I 18 t.val) := by
    have eqn := prefix_visit i a b base bits (readings m) t hv
    have hmem : readings mm = img t.val := ht.2.1
    let x := (labels i a b t).1
    let y := (labels i a b t).2
    have good (j : ℕ) (hj : j < n+1) : readings mm (base+j) + bits*Cube.RowAccum.unequalDigit d x y j < 2^w := by
      have hm := (prefix_le i a b base bits (readings m) t.isLt (base+j)).trans_lt (cap j hj)
      rw [eqn] at hm
      simpa only [hmem, img, familyImage,Nat.le_add_right,Nat.add_lt_add_iff_left,hj,and_self,ite_true,
        Nat.add_sub_cancel_left] using hm
    have h := family_run pub macros u mm base n d x y bits
      ((ht.2.2 0 (by decide) (by decide) (by decide)).trans sr0)
      ((ht.2.2 1 (by decide) (by decide) (by decide)).trans sr1)
      ((ht.2.2 9 (by decide) (by decide) (by decide)).trans r9)
      ((ht.2.2 5 (by decide) (by decide) (by decide)).trans r5)
      ((ht.2.2 10 (by decide) (by decide) (by decide)).trans sr10) ha.1 ha.2
      ((ht.2.2 21 (by decide) (by decide) (by decide)).trans r21) (Nat.zero_lt_of_lt a.isLt) dim room good
    exact h.mono le_rfl Iff.rfl fun z hz => by
      have h18 := (hz.2 18 (by decide) (by decide)).trans ht.1
      refine ⟨(hz.2 1 (by decide) (by decide)).trans ((ht.2.2 1 (by decide) (by decide) (by decide)).trans sr1),
        h18, next t z h18 ?_ fun j hj h18 h20 => (hz.2 j hj h20).trans (ht.2.2 j hj h18 h20)⟩
      rw [hz.1,hmem]
      exact eqn.symm
  have skip (t : Fin (singlePairTrials n d)) (hv : ¬singleTrialValid i a b t) (z : NatState) (hz : I t.val z) :=
    next t z hz.1 (hz.2.1.trans (prefix_skip i a b base bits (readings m) t hv).symm) hz.2.2
  have zero : I 0 (.ofWords r m) := ⟨sr18,by ext k; simp [img,prefixImage,NatState.ofWords],
    fun _ _ _ _ => rfl⟩
  exact (Owned.singleRow_run pub macros i a b family (fun _ => 5+bits*(13*(n+1)+7))
    (fun _ => True) I stable regs fit labelFit visit skip r m zero).mono le_rfl (by simp) fun _ h => h.2

end RoutingISA.SingleTally

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISASingleTallyPhysical
section
/-! # Preparing one physical orientation and computing its subtotal

The ordered row traversal starts from two specified grouping symbols. Before
a scan the native code loads its radix powers and resets its candidate cursor.
The opposite orientation uses the same row array and swaps the two symbols.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SingleTally

open Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM

variable {n d : ℕ}

/-- Persistent row metadata shared by the scans of both orientations. -/
structure Config (i : Fin (n+1)) (a b : Fin d) (rowBase bits : ℕ) (z : NatState) : Prop where
  zero : z.reg 0 = 0
  one : z.reg 1 = 1
  dim : z.reg 5 = n
  tail : z.reg 6 = d^n
  place : z.reg 7 = d^i.val
  row : z.reg 9 = rowBase
  radix : z.reg 10 = d
  left : z.reg 14 = a.val
  right : z.reg 15 = b.val
  count : z.reg 21 = bits

/-- Carry the configuration across a fragment preserving its registers. -/
theorem Config.transfer {i : Fin (n+1)} {a b : Fin d} {base bits : ℕ} {x y : NatState}
    (hx : Config i a b base bits x) (keep : ∀ r : Reg, r.val < 24 → r ≠ 18 → r ≠ 20 → y.reg r = x.reg r) :
    Config i a b base bits y :=
  ⟨(keep 0 (by decide) (by decide) (by decide)).trans hx.zero,
   (keep 1 (by decide) (by decide) (by decide)).trans hx.one,
   (keep 5 (by decide) (by decide) (by decide)).trans hx.dim,
   (keep 6 (by decide) (by decide) (by decide)).trans hx.tail,
   (keep 7 (by decide) (by decide) (by decide)).trans hx.place,
   (keep 9 (by decide) (by decide) (by decide)).trans hx.row,
   (keep 10 (by decide) (by decide) (by decide)).trans hx.radix,
   (keep 14 (by decide) (by decide) (by decide)).trans hx.left,
   (keep 15 (by decide) (by decide) (by decide)).trans hx.right,
   (keep 21 (by decide) (by decide) (by decide)).trans hx.count⟩

/-- Restore the ordered label loop's radix and dimensions and reset its cursor. -/
def reset : Code := .block [.copy 11 6,.copy 12 7,.copy 18 0,.binary .mul 19 11 11]

/-- Swap the endpoint groups before running the second orientation of a strict row. -/
def swap : Code := .block [.copy 50 14,.copy 14 15,.copy 15 50]

/-- The complete ordered orientation starting with the common metadata. -/
def oriented (n : ℕ) : Code := .seq reset (row n)

/-- Mathematical width contributed at a cut by the physical slots in this orientation. -/
def countAt {blocks K h : ℕ} (B s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (a b : Fin d) (j : Fin (n+1)) : ℕ :=
  ∑ k : SingleScan blocks (h*B) i a b, crossCount B s select (.inr (singleOrderedEquiv blocks (h*B) i a b k).val) j

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- The actual orientation computes precisely the physical singleton subtotal. -/
theorem oriented_run {blocks K h : ℕ} (i : Fin (n+1)) (a b : Fin d) (base B s : ℕ)
    (select : Packet n d blocks → Selector n K h) (r : Bank w) (m : Memory w)
    (cfg : Config i a b base (blocks*(h*B)) (.ofWords r m))
    (ctr : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w)
    (dim : n+1 < 2^w) (room : base+(n+1) ≤ 2^w)
    (cap : ∀ j : Fin (n+1), readings m (base+j.val)+countAt B s select i a b j < 2^w) :
    BoundedRun pub mac (oriented n) r m (4+rowCost i a b (blocks*(h*B))) fun z =>
      Config i a b base (blocks*(h*B)) z ∧
      (∀ j : Fin (n+1), z.mem (base+j.val) = readings m (base+j.val)+countAt B s select i a b j) ∧
      ∀ x, x < base ∨ base+(n+1) ≤ x → z.mem x = readings m x := by
  let st := NatState.ofWords r m
  have safe : reset.fixedSafe w (readings pub) st := by
    simpa (config := {decide := true}) [reset,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,Code.evalNat,addressOpFits,st,cfg.tail,singlePairTrials] using ctr
  apply (reset.runFixed pub mac r m safe).seq
  intro u mm hu
  have hu' : NatState.ofWords u mm = reset.fixedEval (readings pub) st := hu
  have hm : readings mm = readings m := congrArg NatState.mem hu'
  have c : Config i a b base (blocks*(h*B)) (.ofWords u mm) := by
    rw [hu']
    rcases cfg with ⟨h0,h1,h5,h6,h7,h9,h10,h14,h15,h21⟩
    constructor <;> simp (config := {decide := true}) [reset,Code.block,Code.fixedEval,Code.evalNat,st, h0,h1,h5,h6,h7,h9,h10,h14,h15,h21]
  have ready : Owned.singleReady i a b 0 (.ofWords u mm) := by
    rw [hu']
    rcases cfg with ⟨h0,h1,h5,h6,h7,h9,h10,h14,h15,h21⟩
    simp (config := {decide := true}) [Owned.singleReady,reset,Code.block,Code.fixedEval,Code.evalNat,
      st,addressOp,singlePairTrials, h0,h1,h6,h7,h10,h14,h15]
  have wordfit (j : ℕ) (hj : j < n+1) :
      prefixImage i a b base (blocks*(h*B)) (readings mm) (singlePairTrials n d) (base+j) < 2^w := by
    exact (final_cut i a b base B s (readings mm) select ⟨j,hj⟩).trans_lt (hm ▸ cap ⟨j,hj⟩)
  apply ((row_run pub mac u mm i a b base (blocks*(h*B)) ready c.dim c.row c.count
    ctr labelFit dim room wordfit).complete trivial).mono le_rfl
  intro z hz
  refine ⟨c.transfer hz.2, fun j => ?_, fun x hx => ?_⟩
  · rw [hz.1,hm]
    exact final_cut i a b base B s (readings m) select j
  · rw [hz.1,hm]
    exact final_outside i a b base (blocks*(h*B)) (readings m) (singlePairTrials n d) x hx

/-- The reverse orientation reuses the same subtotal array and all numeric metadata. -/
theorem swap_run (i : Fin (n+1)) (a b : Fin d) (base bits : ℕ) (r : Bank w) (m : Memory w)
    (cfg : Config i a b base bits (.ofWords r m)) :
    BoundedRun pub mac swap r m 3 fun z => Config i b a base bits z ∧ z.mem = readings m := by
  apply (swap.runFixed pub mac r m (by simp [swap,Code.block,Code.fixedSafe,Code.safeReadOnly])).mono le_rfl
  rintro z rfl
  refine ⟨?_,rfl⟩
  rcases cfg with ⟨h0,h1,h5,h6,h7,h9,h10,h14,h15,h21⟩
  constructor <;> simp (config := {decide := true}) [swap,Code.block,Code.fixedEval,Code.evalNat, h0,h1,h5,h6,h7,h9,h10,h14,h15,h21]

end RoutingISA.SingleTally

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterCableAddress
section
/-! # The native ordered label-pair address recovers the actual packet end

The kind bit distinguishes singletons. For a full pair, dividing the cable
ordinal by the block width selects the packet's block, and the remaining
ordinal selects its demand bit. The first label comparison gives the orientation
and the remaining comparisons give the actual antipodal vertex.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostAddress

open PairDirectory Physical Tally VPVNP.MotifBase

variable {n d blocks width : ℕ}

/-- Little-endian code of a product-alphabet label. -/
def code {a : ℕ} (x : Label a d) : ℕ := (finFunctionFinEquiv x).val

/-- The native digit used at each coordinate is the corresponding label symbol. -/
theorem code_digit {a : ℕ} (x : Label a d) (j : Fin a) : digit d (code x) j.val = (x j).val :=
  VertexIndex.digit_number x j

/-- The kind flag of the native pair directory detects exactly the physical full pairs. -/
theorem code_kind (u v : Label (n+1) d) : kind d (code u) (code v) (n+1) = 1 ↔ ∀ j, u j ≠ v j := by
  rw [kind_one_iff]
  constructor
  · intro h j he
    exact h j j.isLt (by rw [code_digit,code_digit,he])
  · intro h j hj he
    let k : Fin (n+1) := ⟨j,hj⟩
    exact h k (Fin.ext ((code_digit u k).symm.trans (he.trans (code_digit v k))))

private theorem flip_code (u v : Label (n+1) d) (j : Fin (n+1)) :
    flip d (code u) (code v) j.val = (decide (v j < u j)).toNat := by
  rw [PairDirectory.flip,code_digit,code_digit]
  rfl

private theorem boxDigit (u v : Label (n+1) d) (full : ∀ j, u j ≠ v j) (j : Fin (n+1)) :
    (finProdFinEquiv (((fullPairEquiv _ _) ⟨(u,v),full⟩).1 j).val).val =
      pairDigit d (code u) (code v) j.val := by
  rw [pairDigit,code_digit,code_digit]
  rcases lt_or_gt_of_ne (full j) with lt | gt
  · change ((if h : u j < v j then _ else _) : Symbols d).val.2.val +
        d*((if h : u j < v j then _ else _) : Symbols d).val.1.val = _
    rw [dite_eq_left lt,min_eq_left (show (u j).val ≤ (v j).val from lt.le),max_eq_right (show (u j).val ≤ (v j).val from lt.le)]
    ring
  · change ((if h : u j < v j then _ else _) : Symbols d).val.2.val +
        d*((if h : u j < v j then _ else _) : Symbols d).val.1.val = _
    rw [dite_eq_right gt.not_gt,min_eq_right (show (v j).val ≤ (u j).val from gt.le),max_eq_left (show (v j).val ≤ (u j).val from gt.le)]
    ring

/-- The block-zero field of a directory row plus the block number is the
stable global packet ordinal used by the team ownership scan. -/
theorem packet_rank (u v : Label (n+1) d) (full : ∀ j, u j ≠ v j) (block : Fin blocks) :
    let parts := fullPairEquiv _ _ ⟨(u,v),full⟩
    Physical.Owned.packetIndex ((parts.1,parts.2 0),block) =
      firstPacketIndex d (code u) (code v) (n+1) blocks + block.val := by
  intro parts
  unfold Physical.Owned.packetIndex firstPacketIndex
  have rank : (finFunctionFinEquiv (fun j => finProdFinEquiv (parts.1 j).val)).val =
      cubeRank d (code u) (code v) (n+1) := by
    rw [finFunctionFinEquiv_apply,cubeRank,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (· * (d*d)^j.val) (boxDigit u v full j)
  have orient : (parts.2 0).toNat = orientation d (code u) (code v) (n+1) := by
    simp only [orientation,Nat.succ_ne_zero,ite_false]
    exact (flip_code u v 0).symm
  change (_*2 + (parts.2 0).toNat)*blocks+block.val = _
  rw [rank,orient]

/-- The numeric vertex field is the corner supplied to the concrete antipodal table. -/
theorem vertex_rank (u v : Label (n+1) d) :
    (vertexOrder n (fun j => finTwoEquiv.symm (decide (v j.succ < u j.succ)))).val =
      vertexNo d (code u) (code v) (n+1) := by
  change (finFunctionFinEquiv (fun j : Fin n => finTwoEquiv.symm (decide (v j.succ < u j.succ)))).val = _
  rw [finFunctionFinEquiv_apply,vertexNo,← Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ]
  simp only [Fin.val_zero,ite_eq_left,zero_add,Fin.val_succ,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Fin.val_succ,flip_code]
  have hb (b : Bool) : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> rfl
  rw [hb]

/-- Exact split at a full pair, including source orientation, the ordinal quotient,
the corner, and the within-block bit. -/
theorem split_full (u v : Label (n+1) d) (j : Fin (blocks*width)) (full : ∀ k, u k ≠ v k) :
    let parts := fullPairEquiv _ _ ⟨(u,v),full⟩
    splitSlot n d blocks width ((u,v),j) =
      .inl (((parts.1,parts.2 0),(finProdFinEquiv.symm j).1),
        (fun i => finTwoEquiv.symm (parts.2 i.succ)),(finProdFinEquiv.symm j).2) := by
  intro parts
  simp only [splitSlot,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,
    Equiv.sumCompl_symm_apply_of_pos (a := (u,v)) (p := fun q : Label (n+1) d × Label (n+1) d => ∀ k, q.1 k ≠ q.2 k) full]
  rfl

/-- At a repeated symbol the native slot is the same singleton bit at both ends. -/
theorem split_single (u v : Label (n+1) d) (j : Fin (blocks*width)) (single : ¬∀ k, u k ≠ v k) :
    splitSlot n d blocks width ((u,v),j) = .inr (⟨(u,v),single⟩,j) := by
  simp only [splitSlot,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,
    Equiv.sumCompl_symm_apply_of_neg (a := (u,v)) (p := fun q : Label (n+1) d × Label (n+1) d => ∀ k, q.1 k ≠ q.2 k) single]
  rfl

/-- Address read by a native cell-copy instruction or a padding-bit guard. -/
def address (d axes blocks width packetBank bankWidth selectors singleBank u v ordinal : ℕ) (dst : Bool) : ℕ :=
  if kind d u v axes = 1 then
    packetBank+(firstPacketIndex d u v axes blocks + ordinal/width)*bankWidth+
      (selectors+(2*vertexNo d u v axes + dst.toNat)*width+ordinal%width)
  else singleBank+(u*d^axes+v)*(blocks*width)+ordinal

/-- The emitted arithmetic address equals the reservation of the genuine singleton or packet demand end. -/
theorem address_eq_split {h b K s : ℕ} (packetBank singleBank : ℕ) (dst : Bool)
    (u v : Label (n+1) d) (j : Fin (blocks*(h*b))) :
    address d (n+1) blocks (h*b) packetBank (bankWidth n b h K s) (selectorWidth n K h)
      singleBank (code u) (code v) j.val dst =
      match splitSlot n d blocks (h*b) ((u,v),j) with
      | .inl (p,a,k) => packetBank+Physical.Owned.packetIndex p*bankWidth n b h K s+
          demandOffset n b h K (a,dst) k
      | .inr single => singleBank+(code single.1.val.1*d^(n+1)+code single.1.val.2)*(blocks*(h*b))+single.2.val := by
  by_cases full : ∀ k, u k ≠ v k
  · rw [split_full u v j full,address,ite_eq_left ((code_kind u v).mpr full)]
    simp only [packet_rank,demandOffset,endOrder_val]
    change _ = packetBank+(firstPacketIndex d (code u) (code v) (n+1) blocks+j.val/(h*b))*_+
      (selectorWidth n K h+(dst.toNat+2*(vertexOrder n (fun i => finTwoEquiv.symm (decide (v i.succ < u i.succ)))).val)*(h*b)+j.val%(h*b))
    rw [vertex_rank]
    ring
  · rw [split_single u v j full,address,ite_eq_right (fun e => full ((code_kind u v).mp e))]

end Cube.HostAddress

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterHostPins
section
/-! # Owned packet banks and the original padded host ends

A team needs only the bits at its own endpoint labels. The directed interval
table marks the beginning of the unused suffix of each ordered label pair.
Consequently checking those suffix words in the actual owner banks gives the
two zero factors of the physical host contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostAddress

open Crossing Physical NativeIntervals Tally VPVNP.MotifBase

variable {n d blocks b h K s : ℕ} {Team : Type*}

/-- Physical owner of the original endpoint, at the chosen grouping coordinate. -/
def endOwner (i : Fin (n+1)) (team : Fin d → Team) (dst : Bool)
    (u : Label (n+1) d × Label (n+1) d) : Team := team (if dst then u.2 i else u.1 i)

/-- The actual words supplied by the singleton and owned packet scatters at both endpoint labels. -/
structure EndBanks (i : Fin (n+1)) (team : Fin d → Team) (pack singles : Team → ℕ)
    (mem : Team → ℕ → ℕ) (single : SingleSlot n d blocks (h*b) → Bool)
    (ends : Packet n d blocks → Ends n → Fin (h*b) → Bool) (K s : ℕ) : Prop where
  /-- A retained singleton is available to each of its endpoint owners. -/
  singleton : ∀ (q : SingleSlot n d blocks (h*b)) (side : Bool),
    let t := endOwner i team side q.1.val
    mem t (singles t + (code q.1.val.1*d^(n+1)+code q.1.val.2)*(blocks*(h*b))+q.2.val) = (single q).toNat
  /-- A packet's demand bit is available in the group owning its attached cube vertex. -/
  demand : ∀ (p : Packet n d blocks) (v : Vertex n) (side : Bool) (j : Fin (h*b)),
    let t := team (vertexLabel p (if side then stop v else start v) i)
    mem t (pack t + Owned.packetIndex p*bankWidth n b h K s + demandOffset n b h K (v,side) j) =
      (ends p (v,side) j).toNat

/-- The public three-field directory and native arithmetic access the actual source bit of an original endpoint. -/
theorem EndBanks.read {i : Fin (n+1)} {team : Fin d → Team} {pack singles : Team → ℕ}
    {mem : Team → ℕ → ℕ} {single : SingleSlot n d blocks (h*b) → Bool}
    {ends : Packet n d blocks → Ends n → Fin (h*b) → Bool}
    (banks : EndBanks i team pack singles mem single ends K s)
    (u v : Label (n+1) d) (ord : Fin (blocks*(h*b))) (side : Bool) :
    let t := endOwner i team side (u,v)
    mem t (address d (n+1) blocks (h*b) (pack t) (bankWidth n b h K s) (selectorWidth n K h)
      (singles t) (code u) (code v) ord.val side) =
      (readEnd single ends side ((u,v),ord)).toNat := by
  intro t
  rw [address_eq_split,readEnd]
  cases hs : splitSlot n d blocks (h*b) ((u,v),ord) with
  | inr q =>
    have back := congrArg (splitSlot n d blocks (h*b)).symm hs
    rw [Equiv.symm_apply_apply] at back
    have hp : (u,v) = q.1.val := congrArg Prod.fst back
    simpa only [t,hp] using banks.singleton q side
  | inl z =>
    obtain ⟨p,v',j⟩ := z
    have back := congrArg (splitSlot n d blocks (h*b)).symm hs
    rw [Equiv.symm_apply_apply] at back
    have labels := (congrArg Prod.fst back).trans (inverseSlot_labels p v' j)
    change (u,v) = _ at labels
    have own : t = team (vertexLabel p (if side then stop v' else start v') i) := by
      change endOwner i team side (u,v) = _
      rw [labels]
      cases side <;> rfl
    rw [own]
    exact banks.demand p v' side j

/-- The native zero tests for all teams, on the actual shared-memory table of directed live widths. -/
def TailTests (i : Fin (n+1)) (team : Fin d → Team) (pack singles : Team → ℕ) (K s h b blocks : ℕ)
    (mem : Team → ℕ → ℕ) (used : ℕ → ℕ) : Prop :=
  ∀ t (u v : Label (n+1) d) (side : Bool), endOwner i team side (u,v) = t →
    ∀ j : Fin (blocks*(h*b)), used (code u*d^(n+1)+code v) ≤ j.val →
      mem t (address d (n+1) blocks (h*b) (pack t) (bankWidth n b h K s) (selectorWidth n K h)
        (singles t) (code u) (code v) j.val side) = 0

/-- Physical zero tests are exactly the host's two pins for every unoccupied padded slot.
The width readout is the result of the verified native interval pass. -/
theorem tailTests_iff {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    {N : Network D P bits} {cell : N.Site → Cell} {l : NativeIntervals.Layout}
    {before dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin l.count}
    {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1) = l.alphabet}
    (rows : PhysicalRows N cell l before ord row cells label (productCode n d l.alphabet hz))
    (image : l.Image before l.count dir) (cap)
    {i : Fin (n+1)} {team : Fin d → Team} {pack singles : Team → ℕ}
    {mem : Team → ℕ → ℕ} {single : SingleSlot n d blocks (h*b) → Bool}
    {ends : Packet n d blocks → Ends n → Fin (h*b) → Bool} (banks : EndBanks i team pack singles mem single ends K s) :
    TailTests i team pack singles K s h b blocks mem (fun k => dir (l.widths+k)) ↔
      ∀ q ∉ Set.range (packedSlotEmbedding N cell ord label blocks (h*b) cap),
        readEnd single ends false q = false ∧ readEnd single ends true q = false := by
  have missing (u v : Label (n+1) d) (j : Fin (blocks*(h*b))) :
      ((u,v),j) ∉ Set.range (packedSlotEmbedding N cell ord label blocks (h*b) cap) ↔
        dir (l.widths + (code u*d^(n+1)+code v)) ≤ j.val := by
    rw [mem_range_packedSlot_iff,not_lt,← rows.image_load image (u,v)]
    have he : pairCode (productCode n d l.alphabet hz) (u,v) = code u*d^(n+1)+code v := by
      change (finFunctionFinEquiv u).val*l.alphabet+(finFunctionFinEquiv v).val = _
      rw [← hz]
      rfl
    rw [he]
  constructor
  · intro tests q hq
    obtain ⟨⟨u,v⟩,j⟩ := q
    have both (side : Bool) : readEnd single ends side ((u,v),j) = false := by
      have hz := (banks.read u v j side).symm.trans (tests _ u v side rfl j ((missing u v j).mp hq))
      simpa using hz
    exact ⟨both false,both true⟩
  · intro pins t u v side own j hj
    subst t
    rw [banks.read]
    obtain ⟨src,dst⟩ := pins ((u,v),j) ((missing u v j).mpr hj)
    cases side <;> simp [src,dst]

end Cube.HostAddress

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingLayout
section
/-! # Runtime header and arithmetic layout for the physical padding check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM HostScatter

/-- Public quantities cached once, prior to traversing the directed label pairs. -/
structure Layout where
  /-- Address of the public RAM frame. -/
  frame : ℕ
  /-- Number of symbols at the selected product axis. -/
  groups : ℕ
  /-- Number of whole product labels. -/
  labels : ℕ
  /-- Positional radix power at the selected axis. -/
  place : ℕ
  /-- Base of the symbol-to-team owner table. -/
  owners : ℕ
  /-- Base of the actual occupied-width table for directed bins. -/
  widths : ℕ
  /-- Base of the three-word kind, packet and vertex directory. -/
  triples : ℕ
  /-- Base of the resident singleton bit bank. -/
  singles : ℕ
  /-- Base of the resident packet bit banks. -/
  packets : ℕ
  /-- Number of packet-sized blocks allocated per bin. -/
  blocks : ℕ
  /-- Width of one reserved block. -/
  bc : ℕ
  /-- Distance between successive packet banks. -/
  bankWidth : ℕ
  /-- Selector prefix before the first demand lane. -/
  selectorWidth : ℕ
  /-- Numeric identifier of the executing team. -/
  team : ℕ

/-- Cache contents decoded from the published frame and declaration. -/
def Layout.fromFrame (frame : ℕ) (m : ℕ → ℕ) : Layout :=
  let H := m (frame+63)
  ⟨frame,m (frame+59),m (frame+56),m (m (frame+62)+m (H+5)),m (frame+77),m (frame+57),m (frame+91),
    m (frame+88),m (H+8),m (H+7),m (frame+61),m (frame+93),m (frame+94),m frame⟩

/-- Number of ordered label pairs. -/
def Layout.count (l : Layout) := l.labels*l.labels

/-- Size of the reserved directed bin. -/
def Layout.stride (l : Layout) := l.blocks*l.bc

/-- Input and output owner read the source and target digits respectively. -/
def Layout.label (l : Layout) (key : ℕ) (side : Bool) := if side then key%l.labels else key/l.labels

/-- Physical address of the group-owner lookup. -/
def Layout.ownerAt (l : Layout) (key : ℕ) (side : Bool) := l.owners+(l.label key side/l.place)%l.groups

/-- Physical group assignment of the selected endpoint. -/
def Layout.owner (l : Layout) (m : ℕ → ℕ) (key : ℕ) (side : Bool) := m (l.ownerAt key side)

/-- The cached physical host address routine is applied from the occupied width to
the end of this bin. Its destination is unused by this read-only verification. -/
def Layout.fields (l : Layout) (m : ℕ → ℕ) (key : ℕ) (side : Bool) : BitFields :=
  let used := m (l.widths+key)
  let metadata := l.triples+3*key
  ⟨l.stride-used,key,used,m metadata,m (metadata+1),m (metadata+2),side.toNat,0,
    l.singles,l.packets,l.blocks,l.bc,l.bankWidth,l.selectorWidth⟩

/-- Shared native register cache that survives both endpoint checks and cursor updates. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  z.reg 0=0 ∧ z.reg 1=1 ∧ z.reg 2=2 ∧ z.reg 3=3 ∧ z.reg 4=l.groups ∧ z.reg 5=l.count ∧
  z.reg 6=l.place ∧ z.reg 7=l.labels ∧ z.reg 8=l.owners ∧ z.reg 9=l.widths ∧ z.reg 11=l.triples ∧
  z.reg 12=l.singles ∧ z.reg 24=l.packets ∧ z.reg 25=l.blocks ∧ z.reg 26=l.bc ∧ z.reg 27=l.bankWidth ∧
  z.reg 28=l.selectorWidth ∧ z.reg 29=l.team

/-- Word bounds on the genuinely executed directory arithmetic and physical bit reads. -/
structure Layout.Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  groups : 0 < l.groups
  place : 0 < l.place
  labels : 0 < l.labels
  count : l.count < 2^w
  stride : l.stride < 2^w
  owner : ∀ key < l.count, ∀ side, l.ownerAt key side < 2^w
  widthAddress : ∀ key < l.count, l.widths+key < 2^w
  tripleAddress : ∀ key < l.count, l.triples+3*key+2 < 2^w
  used : ∀ key < l.count, m (l.widths+key) ≤ l.stride
  bits : ∀ key < l.count, ∀ side, l.owner m key side = l.team → (l.fields m key side).Fits w

/-- All owned endpoints pass the actual zero tests on every unused physical slot. -/
def Layout.Valid (l : Layout) (m : ℕ → ℕ) : Prop :=
  ∀ key < l.count, ∀ side, l.owner m key side = l.team →
    ∀ j < (l.fields m key side).width, m ((l.fields m key side).source j) = 0

/-- Number of physical padding slots actually assigned to this team and endpoint. -/
def Layout.assigned (l : Layout) (m : ℕ → ℕ) (key : ℕ) (side : Bool) :=
  if l.owner m key side = l.team then (l.fields m key side).width else 0

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingTail
section
/-! # The native suffix checks test every physical padding pin

The runtime cursor enumerates all pairs of product labels. Its two owner lookups
recover the two endpoints' group owners. At each owner the resident kind, first
packet, and vertex fields give the same singleton or demand-bit address as the
physical host contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open HostAddress VPVNP.MotifBase Tally

variable {Team : Type*} {n d blocks b h K s : ℕ}

/-- Three actual directory words used at every product-label pair. -/
def TripleWords (n d blocks table : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ u v : Label (n+1) d,
    let a := table+3*(code u*d^(n+1)+code v)
    mem a = PairDirectory.kind d (code u) (code v) (n+1) ∧
      mem (a+1) = PairDirectory.firstPacketIndex d (code u) (code v) (n+1) blocks ∧
      mem (a+2) = PairDirectory.vertexNo d (code u) (code v) (n+1)

/-- Read the three fields directly from the verified image of the native directory pass. -/
theorem tripleWords_of_image {dir : PairDirectory.Layout} {orig mem : ℕ → ℕ}
    (image : PairDirectory.Image dir orig dir.count mem) (axes : dir.axes = n+1) :
    TripleWords n dir.d dir.blocks dir.table mem := by
  intro u v
  have z : dir.Z = dir.d^(n+1) := by simp [PairDirectory.Layout.Z,axes]
  have lt (x : Label (n+1) dir.d) : code x < dir.Z := z ▸ (finFunctionFinEquiv x).isLt
  simpa only [z,axes] using image.lookup (code u) (code v) (lt u) (lt v)

/-- Identification of a team's actual padding cache and memory tables with the
physical grouping, banks and occupied-width array. -/
structure TailHeader (i : Fin (n+1)) (group : Fin d → Team) (number : Team ↪ ℕ)
    (t : Team) (l : Layout) (mem used : ℕ → ℕ) (blocks b h K s : ℕ) : Prop where
  /-- Product alphabet size, radix, and selected coordinate place. -/
  alphabet : l.labels = d^(n+1) ∧ l.groups = d ∧ l.place = d^i.val
  /-- Native bin and packet bank shape. -/
  banks : l.blocks = blocks ∧ l.bc = h*b ∧ l.bankWidth = bankWidth n b h K s ∧
    l.selectorWidth = selectorWidth n K h
  /-- The physical site number stored in the public cache. -/
  site : l.team = number t
  /-- The owner table stores the physical team for every symbol of this coordinate. -/
  owners : ∀ g : Fin d, mem (l.owners+g.val) = number (group g)
  /-- The occupied-width words are those of the actual directed interval table. -/
  widths : ∀ key < l.count, mem (l.widths+key) = used key
  /-- Kind, first packet and vertex read from the actual native pair directory. -/
  triples : TripleWords n d blocks l.triples mem

private theorem key_lt (u v : Label (n+1) d) :
    code u*d^(n+1)+code v < d^(n+1)*d^(n+1) := by
  have hu := Nat.mul_le_mul_right (d^(n+1)) (finFunctionFinEquiv u).isLt
  rw [Nat.succ_mul] at hu
  exact (Nat.add_lt_add_left (finFunctionFinEquiv v).isLt _).trans_le hu

private theorem key_parts (u v : Label (n+1) d) :
    (code u*d^(n+1)+code v)/d^(n+1) = code u ∧ (code u*d^(n+1)+code v)%d^(n+1) = code v := by
  have hv : code v < d^(n+1) := (finFunctionFinEquiv v).isLt
  rw [Nat.mul_comm (code u),Nat.mul_add_div (Nat.zero_lt_of_lt hv),Nat.div_eq_of_lt hv,
    Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hv]
  exact ⟨rfl,rfl⟩

private theorem key_surj {k : ℕ} (hk : k < d^(n+1)*d^(n+1)) :
    ∃ u v : Label (n+1) d, code u*d^(n+1)+code v = k := by
  have pos : 0 < d^(n+1) := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp [this] at hk
  let u : Fin (d^(n+1)) := ⟨k/d^(n+1),(Nat.div_lt_iff_lt_mul pos).2 hk⟩
  let v : Fin (d^(n+1)) := ⟨k%d^(n+1),Nat.mod_lt _ pos⟩
  refine ⟨finFunctionFinEquiv.symm u,finFunctionFinEquiv.symm v,?_⟩
  simp only [code,Equiv.apply_symm_apply,u,v]
  exact Nat.div_add_mod' ..

private theorem kind_cases (d u v axes : ℕ) :
    PairDirectory.kind d u v axes = 0 ∨ PairDirectory.kind d u v axes = 1 := by
  induction axes with
  | zero => exact Or.inr rfl
  | succ a ih => rw [PairDirectory.kind]; split <;> simp_all

variable {i : Fin (n+1)} {group : Fin d → Team} {number : Team ↪ ℕ}
  {t : Team} {l : Layout} {mem used : ℕ → ℕ}

/-- The integer digit read in register 33 belongs to the same owner as the native
endpoint of the original label pair. -/
theorem TailHeader.owner_eq (header : TailHeader i group number t l mem used blocks b h K s)
    (u v : Label (n+1) d) (side : Bool) :
    l.owner mem (code u*d^(n+1)+code v) side = number (endOwner i group side (u,v)) := by
  obtain ⟨hd,hg,hp⟩ := header.alphabet
  obtain ⟨hu,hv⟩ := key_parts u v
  cases side <;> simp only [Layout.owner,Layout.ownerAt,Layout.label,endOwner,Bool.false_eq_true,
    ↓reduceIte,hd,hg,hp,hu,hv]
  · exact (congrArg (fun k => mem (l.owners+k)) (code_digit u i)).trans (header.owners (u i))
  · exact (congrArg (fun k => mem (l.owners+k)) (code_digit v i)).trans (header.owners (v i))

/-- At the computed suffix index, the native cache reads the same bit address as the
singleton or antipodal packet of the physical host. -/
theorem TailHeader.source_eq (header : TailHeader i group number t l mem used blocks b h K s)
    (u v : Label (n+1) d) (side : Bool) (j : ℕ) :
    (l.fields mem (code u*d^(n+1)+code v) side).source j =
      address d (n+1) blocks (h*b) l.packets (bankWidth n b h K s) (selectorWidth n K h)
        l.singles (code u) (code v) (used (code u*d^(n+1)+code v)+j) side := by
  obtain ⟨hk,hf,hv⟩ := header.triples u v
  have lt := key_lt u v
  have hw := header.widths _ (show _ < l.count by simpa [Layout.count,header.alphabet.1] using lt)
  obtain ⟨hb,hbc,hbw,hs⟩ := header.banks
  rcases kind_cases d (code u) (code v) (n+1) with kind | kind <;>
    simp [Layout.fields,HostScatter.BitFields.source,address,hw,hk,hf,hv,hb,hbc,hbw,hs,kind]
  simp only [Nat.add_assoc]

/-- Across every actual team, passing the numeric directory scans is equivalent to
checking both owners of every unoccupied ordinal in the original product-label bins. -/
theorem valid_iff_tailTests {layout : Team → Layout} {memory : Team → ℕ → ℕ}
    (headers : ∀ t, TailHeader i group number t (layout t) (memory t) used blocks b h K s) :
    (∀ t, (layout t).Valid (memory t)) ↔ TailTests i group (fun t => (layout t).packets)
      (fun t => (layout t).singles) K s h b blocks memory used := by
  have width (t : Team) (k : ℕ) (hk : k < (layout t).count) (side : Bool) :
      ((layout t).fields (memory t) k side).width = blocks*(h*b)-used k := by
    simp [Layout.fields,Layout.stride,(headers t).banks.1,(headers t).banks.2.1,(headers t).widths k hk]
  constructor
  · intro tests t u v side own j hj
    let k := code u*d^(n+1)+code v
    change used k ≤ j.val at hj
    have hk : k < (layout t).count := by simpa [k,Layout.count,(headers t).alphabet.1] using key_lt u v
    have owner := ((headers t).owner_eq u v side).trans ((congrArg number own).trans (headers t).site.symm)
    have run := tests t k hk side owner (j.val-used k) (by rw [width t k hk side]; have := j.isLt; omega)
    rw [(headers t).source_eq u v side] at run
    simpa only [← show k = code u*d^(n+1)+code v from rfl,Nat.add_sub_of_le hj] using run
  · intro tests t k hk side owner j hj
    have bound : k < d^(n+1)*d^(n+1) := by simpa [Layout.count,(headers t).alphabet.1] using hk
    obtain ⟨u,v,rfl⟩ := key_surj bound
    rw [(headers t).source_eq u v side]
    refine tests t u v side ?_ ⟨_,?_⟩ ?_
    · apply number.injective
      exact ((headers t).owner_eq u v side).symm.trans (owner.trans (headers t).site)
    · rw [width _ _ hk side] at hj
      omega
    · exact Nat.le_add_right ..

open Crossing Physical NativeIntervals

/-- With the true directed interval image and scattered endpoint banks, the native
checks are precisely both zero pins outside the embedded live cable intervals. -/
theorem valid_iff_pins {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    {N : Network D P bits} {cell : N.Site → Cell} {interval : NativeIntervals.Layout}
    {before dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin interval.count}
    {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1) = interval.alphabet}
    (rows : PhysicalRows N cell interval before ord row cells label (productCode n d interval.alphabet hz))
    (image : interval.Image before interval.count dir) (cap)
    {layout : Team → Padding.Layout} {memory : Team → ℕ → ℕ}
    {single : SingleSlot n d blocks (h*b) → Bool} {ends : Packet n d blocks → Ends n → Fin (h*b) → Bool}
    (banks : EndBanks i group (fun t => (layout t).packets) (fun t => (layout t).singles) memory single ends K s)
    (headers : ∀ t, TailHeader i group number t (layout t) (memory t)
      (fun k => dir (interval.widths+k)) blocks b h K s) :
    (∀ t, (layout t).Valid (memory t)) ↔
      ∀ q ∉ Set.range (packedSlotEmbedding N cell ord label blocks (h*b) cap),
        readEnd single ends false q = false ∧ readEnd single ends true q = false :=
  (valid_iff_tailTests headers).trans (tailTests_iff rows image cap banks)

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingStage
section
/-! # Loading the endpoint owner and the directed-bin padding interval

The lookup decodes the source or target digit of the ordered-pair index. The cache
then loads the width and three consecutive metadata words and uses the occupied
width as the first padding ordinal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM HostScatter

/-- Select the label of this end and look up the group owner for the native axis. -/
def ownerStep (side : Bool) : Code := .block [
  .binary (if side then .mod else .div) 33 13 7, .binary .div 33 33 6,
  .binary .mod 33 33 4, .binary .add 33 8 33, .load 33 33]

/-- Fill the native bit-checker registers with the unused suffix of one bin. -/
def cacheStep (side : Bool) : Code := .block [
  .binary .add 34 9 13, .load 17 34, .binary .mul 15 25 26, .binary .sub 15 15 17, .copy 16 13,
  .binary .mul 34 3 13, .binary .add 34 11 34, .load 18 34, .binary .add 34 34 1, .load 19 34,
  .binary .add 34 34 1, .load 20 34, .copy 21 (if side then 1 else 0), .copy 22 0]

/-- Actual owner lookup from the chosen axis digit, preserving the public cache, directory
index and all memory words. -/
theorem run_ownerStep {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) {key : ℕ} (hk : key < l.count) (side : Bool) (s : Bank w) (m : Memory w)
    (fit : l.Fits w (readings m)) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = key) :
    BoundedRun pub mac (ownerStep side) s m (ownerStep side).slots
      (fun z => l.Ready z ∧ z.reg 13 = key ∧ z.reg 33 = l.owner (readings m) key side ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  change l.Ready z at ready
  change z.reg 13 = key at idx
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r11,r12,r24,r25,r26,r27,r28,r29⟩ := ready
  have ha := fit.owner key hk side
  have safe : (ownerStep side).fixedSafe w (readings pub) z := by
    cases side <;> simpa (config := {decide := true})
      [ownerStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
        addressOpFits,addressOp,idx,r4,r6,r7,r8,fit.groups,fit.labels,fit.place,Layout.ownerAt,Layout.label] using ha
  apply ((ownerStep side).runFixed pub mac s m safe).mono le_rfl
  rintro _ rfl
  change l.Ready ((ownerStep side).fixedEval (readings pub) z) ∧ _
  cases side <;> simp (config := {decide := true})
    [ownerStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,Layout.Ready,Layout.owner,Layout.ownerAt,
      Layout.label,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r11,r12,r24,r25,r26,r27,r28,r29,idx,z] <;> simp [NatState.ofWords]

set_option maxHeartbeats 1200000 in
/-- Actual register contents for the entire directed-bin suffix. Its width is the
bin capacity minus the occupied width read from the live width array. -/
theorem run_cacheStep {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) {key : ℕ} (hk : key < l.count) (side : Bool) (s : Bank w) (m : Memory w)
    (fit : l.Fits w (readings m)) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = key) :
    BoundedRun pub mac (cacheStep side) s m (cacheStep side).slots
      (fun z => l.Ready z ∧ z.reg 13 = key ∧ (l.fields (readings m) key side).Ready z ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  change l.Ready z at ready
  change z.reg 13 = key at idx
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r11,r12,r24,r25,r26,r27,r28,r29⟩ := ready
  have triple := fit.tripleAddress key hk
  have used : z.mem (l.widths+key) ≤ l.blocks*l.bc := fit.used key hk
  have stride : l.blocks*l.bc < 2^w := fit.stride
  have safe : (cacheStep side).fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [cacheStep,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,idx,r1,r3,r9,r11,r25,r26,
      fit.widthAddress key hk,stride,used]
    omega
  apply ((cacheStep side).runFixed pub mac s m safe).mono le_rfl
  rintro _ rfl
  change l.Ready ((cacheStep side).fixedEval (readings pub) z) ∧ _
  cases side <;> simp (config := {decide := true})
    [cacheStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,Layout.Ready,Layout.fields,Layout.stride,
      BitFields.Ready,BitFields.read,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r11,r12,r24,r25,r26,r27,r28,r29,
      idx,z] <;> simp [NatState.ofWords]

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingSetup
section
/-! # Loading the padding verifier from the genuine RAM frame and powers table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open private indirect_eval from OAI.Fused.B0261x6

/-- Load all fixed bases, the exponent at the selected axis, and the number of
ordered label pairs. The caller supplies only the original shared frame address. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 2, .constant 3 3,
  readFrame 4 62 63 59, readFrame 7 62 63 56, .binary .mul 5 7 7,
  readFrame 8 62 63 77, readFrame 9 62 63 57, readFrame 11 62 63 91,
  readFrame 12 62 63 88, readFrame 6 62 63 62, readFrame 27 62 63 63,
  SharedRows.indirect 34 5, .binary .add 6 6 34, .load 6 6,
  SharedRows.indirect 24 8, SharedRows.indirect 25 7,
  readFrame 26 62 63 61, readFrame 27 62 63 93, readFrame 28 62 63 94, readFrame 29 62 63 0]

/-- Actual frame, declaration and selected powers-table addresses are representable. -/
structure HeaderFits (w frame : ℕ) (mem : ℕ → ℕ) : Prop where
  frameEnd : frame+94 < 2^w
  declarationEnd : mem (frame+63)+8 < 2^w
  selectedPower : mem (frame+62)+mem (mem (frame+63)+5) < 2^w
  pairs : mem (frame+56)*mem (frame+56) < 2^w

set_option maxHeartbeats 800000 in
/-- The genuine startup instructions populate the register cache from the supplied
memory image, leaving all its words intact. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame : ℕ) (atFrame : readings pub 0=frame)
    (room : HeaderFits w frame (readings m)) :
    BoundedRun pub macros setup s m setup.slots (fun z =>
      (Layout.fromFrame frame (readings m)).Ready z ∧ z.mem=readings m) := by
  obtain ⟨endFrame,header,power,pairs⟩ := room
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 94) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by rw [atFrame]; omega)
  have hw : w ≠ 0 := by rintro rfl; norm_num at endFrame
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
      Code.evalNat,readFrame_fixedEval,SharedRows.indirect,NatState.ofWords,atFrame,addressOpFits,addressOp,hw,fs]
    omega
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [Layout.Ready,Layout.fromFrame,Layout.count,setup,Code.block,Code.fixedEval,
    Code.evalNat,readFrame_fixedEval,indirect_eval,NatState.ofWords,atFrame,addressOp]

end Cube.Padding

end BorderVNP
end Computability
end OAI
end
