-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0261x6
import OAI.Fused.B0251x1
import OAI.Fused.B0221
import OAI.Fused.B0197x1

-- SOURCE OAI.Computability.BorderVNP.CubeTeamRowPrepare
section
/-! # Preparing an ordered pair for the native team traversal

The outer cursor already encodes both symbols in base `d`. Its linear index
also addresses the endpoint view emitted by the shared-row pass. The second
stream starts after the selector prefix in a strict row. A diagonal row has
an empty prefix and starts both cursors at the same address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowPrepare

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Public frame and secondary declaration fields needed by the team traversal. -/
structure Layout where
  /-- Base address of the public team frame. -/
  frame : ℕ
  /-- Base address of the declaration header, from frame field 63. -/
  header : ℕ
  /-- Alphabet size used to encode ordered symbol pairs. -/
  d : ℕ
  /-- Chosen coordinate of the cube. -/
  axis : ℕ
  /-- Number of selector bits preceding the crossing bits of a strict row. -/
  selectors : ℕ
  /-- Base address of the group-to-team owner table. -/
  ownerBase : ℕ
  /-- Base address of the ordered endpoint views. -/
  viewBase : ℕ
  /-- Spacing in words between consecutive endpoint views. -/
  stride : ℕ
  /-- Identifier of the team executing this traversal. -/
  teamID : ℕ

/-- The endpoint-view layout of the actual shared-row pass, for a given physical team. -/
def Layout.ofShared (l : SharedRows.Layout) (team : ℕ) : Layout :=
  ⟨l.frame,l.header,l.groups,l.axis,l.selectors,l.owners,l.banks,l.stride,team⟩

/-- The view addressed by a linear outer-loop cursor. -/
def Layout.view (l : Layout) (q : ℕ) := l.viewBase + l.stride*q

/-- The start of the crossing suffix, allowing the empty diagonal prefix. -/
def Layout.crossing (l : Layout) (q : ℕ) :=
  l.view q + if q/l.d = q%l.d then 0 else l.selectors

/-- The linear cursor addresses the same ordered buffer as the emitted descriptor. -/
theorem Layout.ofShared_view (l : SharedRows.Layout) (team q : ℕ) :
    (ofShared l team).view q = l.view (q/l.groups) (q%l.groups) := by
  simp [ofShared,view,SharedRows.Layout.view,Nat.div_add_mod']

/-- Actual memory values in the public and secondary frames. -/
structure Layout.Fields (l : Layout) (m : ℕ → ℕ) : Prop where
  team : m (l.frame+0) = l.teamID
  symbols : m (l.frame+59) = l.d
  declaration : m (l.frame+63) = l.header
  owners : m (l.frame+77) = l.ownerBase
  views : m (l.frame+85) = l.viewBase
  spacing : m (l.frame+86) = l.stride
  axis : m (l.header+5) = l.axis
  selectors : m (l.header+6) = l.selectors

/-- Recover the row-prepare frame from the descriptor frame and the public team word. -/
theorem Layout.Fields.ofShared {l : SharedRows.Layout} {team : ℕ} {m : ℕ → ℕ}
    (h : l.Fields m) (ht : m l.frame = team) : (Layout.ofShared l team).Fields m :=
  ⟨ht,h.shape.1,h.declaration,h.owners,h.views.1,h.views.2,h.header.2.1,h.header.2.2⟩

/-- Word bounds for the linear cursor, owner lookup, and the two stream cursors. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  frameFit : l.frame+86 < 2^w
  headerFit : l.header+6 < 2^w
  square : l.d*l.d < 2^w
  owners : l.ownerBase+l.d ≤ 2^w
  endFit : ∀ q < l.d*l.d, l.crossing q < 2^w

/-- The public descriptor allocation supplies the frame, owner, and square bounds.
The suffix cursor itself has to be representable as a word. -/
theorem Layout.Fits.ofShared {l : SharedRows.Layout} {w team : ℕ} {m : ℕ → ℕ}
    (h : l.Fits w m) (hend : ∀ q < l.groups*l.groups,
      (Layout.ofShared l team).crossing q < 2^w) : (Layout.ofShared l team).Fits w :=
  ⟨h.headers.1,h.headers.2,by simpa only [Layout.ofShared,pow_two] using h.square,h.ownersFit,hend⟩

/-- The descriptor allocation suffices even if the end of the bank is exactly
the word modulus. A strict row occurs before the last ordered pair, whose two
symbols coincide. For a zero stride the actual frame word represents the base. -/
theorem Layout.Fits.ofSharedFrame {l : SharedRows.Layout} {team w : ℕ} (m : Memory w)
    (h : l.Fits w (readings m)) (fields : l.Fields (readings m)) :
    (Layout.ofShared l team).Fits w := by
  apply Layout.Fits.ofShared h
  intro q hq
  have positive : 0 < l.groups := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at hq
    simp at hq
  have a : q/l.groups < l.groups := (Nat.div_lt_iff_lt_mul positive).2 hq
  have b : q%l.groups < l.groups := Nat.mod_lt _ positive
  have bounds := h.viewsFit
  rw [pow_two] at bounds
  have baseFit : l.banks < 2^w := fields.views.1 ▸ (m (l.frame+85)).isLt
  change l.banks+l.stride*q+(if q/l.groups = q%l.groups then 0 else l.selectors) < 2^w
  by_cases eqn : q/l.groups = q%l.groups
  · simp only [eqn,ite_true,Nat.add_zero]
    by_cases zero : l.stride = 0
    · simpa [zero] using baseFit
    · exact (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hq (Nat.pos_of_ne_zero zero)) _).trans_le bounds
  · simp only [eqn,ite_false]
    have recode : q/l.groups*l.groups+q%l.groups = q := Nat.div_add_mod' q l.groups
    have spare : q+1 < l.groups*l.groups ∧ l.selectors ≤ l.stride := by
      rcases lt_or_gt_of_ne eqn with lt | gt
      · have below : q/l.groups+2 ≤ l.groups := by omega
        have pm := Nat.mul_le_mul_right l.groups below
        rw [Nat.add_mul,two_mul] at pm
        have width := h.widthFit _ b _ lt
        omega
      · have pm := Nat.mul_le_mul_right l.groups a
        change (q/l.groups+1)*l.groups ≤ l.groups*l.groups at pm
        rw [Nat.succ_mul] at pm
        have width := h.widthFit _ a _ gt
        omega
    by_cases zero : l.stride = 0
    · have noPrefix : l.selectors = 0 := by omega
      simpa [zero,noPrefix] using baseFit
    · have room := Nat.mul_lt_mul_of_pos_left spare.1 (Nat.pos_of_ne_zero zero)
      rw [Nat.mul_succ] at room
      omega

/-- Start the outer loop at zero and read the alphabet size before forming its square. -/
def setup : Code := .block [.constant 22 0, readFrame 23 62 63 59, .binary .mul 23 23 23]

private def loadFields : Code := .block [
  .constant 0 0,.constant 1 1,readFrame 47 62 63 0,readFrame 10 62 63 59,
  readFrame 27 62 63 63,readFrame 50 62 63 77,readFrame 31 62 63 85,readFrame 32 62 63 86,
  SharedRows.indirect 4 5,SharedRows.indirect 34 6]

private def decode : Code := .block [
  .binary .div 48 22 10,.binary .mod 49 22 10,.copy 3 48,.binary .add 46 50 48,.load 46 46,
  .binary .mul 36 32 22,.binary .add 36 31 36]

private def orderAndShift : Code := .block [
  .ifLt 48 49 (.block [.copy 14 48,.copy 15 49]) (.block [.copy 14 49,.copy 15 48]),
  .ifEq 48 49 (.copy 37 36) (.binary .add 37 36 34)]

/-- Load public fields, decode the owned endpoint first, and open its two streams. -/
def prepare : Code := .seq loadFields (.seq decode orderAndShift)

/-- Setup preserves the vertex table cursor. -/
theorem setup_keeps : setup.keeps 7 = true := by decide

/-- Preparing any ordered pair preserves the vertex table cursor. -/
theorem prepare_keeps : prepare.keeps 7 = true := by decide

/-- Complete register image needed to dispatch and process this ordered pair. -/
structure ReadyRow (l : Layout) (m : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop where
  zero : z.reg 0 = 0
  one : z.reg 1 = 1
  localGroup : z.reg 3 = q/l.d
  axis : z.reg 4 = l.axis
  smaller : z.reg 14 = min (q/l.d) (q%l.d)
  larger : z.reg 15 = max (q/l.d) (q%l.d)
  selectorCursor : z.reg 36 = l.view q
  crossingCursor : z.reg 37 = l.crossing q
  owner : z.reg 46 = m (l.ownerBase+q/l.d)
  team : z.reg 47 = l.teamID
  left : z.reg 48 = q/l.d
  right : z.reg 49 = q%l.d
  cursor : z.reg 22 = q
  bound : z.reg 23 = l.d*l.d
  mem : z.mem = m

private structure Loaded (l : Layout) (m : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop where
  zero : z.reg 0 = 0
  one : z.reg 1 = 1
  axis : z.reg 4 = l.axis
  symbols : z.reg 10 = l.d
  views : z.reg 31 = l.viewBase
  stride : z.reg 32 = l.stride
  selectors : z.reg 34 = l.selectors
  team : z.reg 47 = l.teamID
  owners : z.reg 50 = l.ownerBase
  cursor : z.reg 22 = q
  bound : z.reg 23 = l.d*l.d
  mem : z.mem = m

private structure Decoded (l : Layout) (m : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop
    extends Loaded l m q z where
  localGroup : z.reg 3 = q/l.d
  left : z.reg 48 = q/l.d
  right : z.reg 49 = q%l.d
  owner : z.reg 46 = m (l.ownerBase+q/l.d)
  selectorCursor : z.reg 36 = l.view q

private theorem frame_safe {l : Layout} {w : ℕ} {pub : Arg → Word w} (fit : l.Fits w)
    (hf : readings pub 0 = l.frame) (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 86) :
    (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
  readFrame_fixedSafe d f _ _ _ (by rw [hf]; have := fit.frameFit; omega)

/-- The square loop bound is calculated from the public alphabet field. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w)
    (hf : readings pub 0 = l.frame) (h : l.Fields (readings m)) :
    BoundedRun pub macros setup s m setup.slots
      (fun z => z.reg 22 = 0 ∧ z.reg 23 = l.d*l.d ∧ z.mem = readings m) := by
  apply (setup.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,readFrame_fixedEval,
      Code.evalNat,addressOp,NatState.ofWords,hf,h.symbols]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,readFrame_fixedEval,addressOpFits,NatState.ofWords,hf,h.symbols,
      frame_safe fit hf _ _ _ (by decide : (59 : Word 8).val ≤ 86), fit.square]

private theorem indirect_eval (dst : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (SharedRows.indirect dst f).fixedEval pub z =
      ⟨Function.update (Function.update (Function.update z.reg 63 f.val) 62 (z.reg 27+f.val))
        dst (z.mem (z.reg 27+f.val)),z.mem⟩ := by
  simp (config := {decide := true}) [SharedRows.indirect,Code.block,Code.fixedEval,Code.evalNat,addressOp]

private theorem indirect_safe {l : Layout} {w : ℕ} (fit : l.Fits w) (dst : Reg) (f : Word 8)
    (p : Arg → ℕ) (z : NatState) (h : f.val ≤ 6) (hz : z.reg 27 = l.header) :
    (SharedRows.indirect dst f).fixedSafe w p z := by
  have room := fit.headerFit
  simp (config := {decide := true}) [SharedRows.indirect,Code.block,Code.fixedSafe,Code.fixedEval,
    Code.safeReadOnly,Code.evalNat,addressOpFits,hz]
  omega

set_option maxHeartbeats 1600000 in
private theorem run_load {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w)
    (hf : readings pub 0 = l.frame) (h : l.Fields (readings m))
    (cur : readings s 22 = q) (bound : readings s 23 = l.d*l.d) :
    BoundedRun pub macros loadFields s m loadFields.slots (Loaded l (readings m) q) := by
  have ht : readings m l.frame = l.teamID := h.team
  have fs := frame_safe fit hf
  have is5 := fun z => indirect_safe fit 4 5 (readings pub) z (by decide)
  have is6 := fun z => indirect_safe fit 34 6 (readings pub) z (by decide)
  apply (loadFields.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    constructor <;>
      simp (config := {decide := true}) [loadFields,Code.block,Code.fixedEval,readFrame_fixedEval,
        indirect_eval,Code.evalNat,NatState.ofWords,hf,ht,h.symbols,h.declaration,h.owners,h.views,
        h.spacing,h.axis,h.selectors,cur,bound]
  · simp (config := {decide := true}) [loadFields,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,readFrame_fixedEval,indirect_eval,NatState.ofWords,hf,h.declaration,
      fs _ _ _ (by decide : (0 : Word 8).val ≤ 86),fs _ _ _ (by decide : (59 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (63 : Word 8).val ≤ 86),fs _ _ _ (by decide : (77 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (85 : Word 8).val ≤ 86),fs _ _ _ (by decide : (86 : Word 8).val ≤ 86),is5,is6]
    have := fit.frameFit
    by_contra he
    subst w
    simp at this

private theorem run_decode {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w) (hq : q < l.d*l.d)
    (m₀ : ℕ → ℕ) (h : Loaded l m₀ q (.ofWords s m)) :
    BoundedRun pub macros decode s m decode.slots (Decoded l m₀ q) := by
  have hd : 0 < l.d := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero] at hq
    simp at hq
  have small : q/l.d < l.d := (Nat.div_lt_iff_lt_mul hd).2 hq
  have ha : l.ownerBase+q/l.d < 2^w := (Nat.add_lt_add_left small _).trans_le fit.owners
  have hb : l.view q < 2^w := (Nat.le_add_right ..).trans_lt (fit.endFit q hq)
  have hc : l.stride*q < 2^w := (Nat.le_add_left ..).trans_lt hb
  change l.viewBase + l.stride*q < 2^w at hb
  let z := NatState.ofWords s m
  have safe : decode.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [decode,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,h.symbols,h.cursor,h.owners,
      h.stride,h.views,hd,ha,hb,hc,z]
  apply (decode.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  constructor
  · constructor <;> simp (config := {decide := true}) [decode,Code.block,Code.fixedEval,Code.evalNat,
      h.zero,h.one,h.axis,h.symbols,h.views,h.stride,h.selectors,h.team,h.owners,h.cursor,h.bound,h.mem]
  all_goals simp (config := {decide := true}) [decode,Code.block,Code.fixedEval,Code.evalNat,
    addressOp,Layout.view,h.symbols,h.cursor,h.stride,h.views,h.owners,h.mem]

private theorem run_order {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w) (hq : q < l.d*l.d)
    (m₀ : ℕ → ℕ) (h : Decoded l m₀ q (.ofWords s m)) :
    BoundedRun pub macros orderAndShift s m orderAndShift.slots (ReadyRow l m₀ q) := by
  have endFit := fit.endFit q hq
  change l.view q + (if q/l.d = q%l.d then 0 else l.selectors) < 2^w at endFit
  by_cases hs : q/l.d < q%l.d <;> by_cases he : q/l.d = q%l.d
  all_goals
    have safe : orderAndShift.fixedSafe w (readings pub) (.ofWords s m) := by
      simp (config := {decide := true}) [orderAndShift,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOpFits,h.left,h.right,h.selectorCursor,h.selectors,hs,he] at endFit ⊢
      all_goals assumption
    apply (orderAndShift.runFixed pub macros s m safe).mono le_rfl
    rintro _ rfl
    constructor <;>
      simp (config := {decide := true}) [orderAndShift,Code.block,Code.fixedEval,Code.evalNat,addressOp,
        Layout.crossing,h.left,h.right,h.zero,h.one,h.localGroup,h.axis,h.selectorCursor,h.selectors,
        h.owner,h.team,h.cursor,h.bound,h.mem,hs,he,min_def,max_def] <;> omega

/-- The fixed native prepare program computes the ordered role, owner,
canonical row and both stream cursors from this physical frame. -/
theorem run_prepare {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w)
    (hf : readings pub 0 = l.frame) (h : l.Fields (readings m)) (hq : q < l.d*l.d)
    (cur : readings s 22 = q) (bound : readings s 23 = l.d*l.d) :
    BoundedRun pub macros prepare s m prepare.slots (ReadyRow l (readings m) q) :=
  (run_load pub macros l s m q fit hf h cur bound).seq fun t mt hload =>
    (run_decode pub macros l t mt q fit hq (readings m) hload).seq fun u mu hdecode =>
      run_order pub macros l u mu q fit hq (readings m) hdecode

end Cube.TeamRowPrepare

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRowDispatch
section
/-! # Dispatch of the two physical row programs on one team

Each ordered pair (s,t) addresses the endpoint view at group s. The first guard
reads the actual group-owner table. The second chooses the repeated-symbol or
strict-pair program. Both owned sides of a co-located strict pair are visited,
with their own directed input views and their respective local vertices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Enter only this team's endpoint, with the diagonal case selected by its two symbols. -/
def select (strict diagonal : Code) : Code :=
  .ifEq 46 47 (.ifEq 48 49 diagonal strict) .nop

/-- Advance the reserved row ordinal without depending on any callback scratch value. -/
def advance : Code := .seq (.constant 59 1) (.binary .add 22 22 59)

/-- Physical row preparation, owner selection and the cursor advance. -/
def body (strict diagonal : Code) : Code :=
  TeamRowPrepare.prepare.seq ((select strict diagonal).seq advance)

/-- Complete ordered-symbol scan at one team. -/
def scan (strict diagonal : Code) : Code :=
  TeamRowPrepare.setup.seq (.whileLt 22 23 (body strict diagonal))

/-- Chronological private bits from this team's roles alone. -/
def choices (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ) (bits : ℕ → List Bool) :=
  (List.range (l.d*l.d)).flatMap fun q => if owner (q/l.d) = l.teamID then bits q else []

/-- Constant classification work at every ordered pair, with local work charged only
to the group that the physical owner table assigns to this team. -/
def ticks (l : TeamRowPrepare.Layout) (owner cost : ℕ → ℕ) :=
  TeamRowPrepare.setup.slots + (∑ q ∈ Finset.range (l.d*l.d),
    (TeamRowPrepare.prepare.slots+5 + if owner (q/l.d) = l.teamID then cost q else 0)) + 1

/-- An unsigned setup or preparation also preserves the vertex-directory cursor
whenever the assembled code never assigns register 7. -/
private theorem prepare_trace {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m : Memory w} {n : ℕ} {P : NatState → Prop}
    (run : BoundedRun pub mac c s m n P) (unsigned : c.unsigned = true) (h7 : c.keeps 7 = true) :
    TraceRun pub mac c s m [] n (fun t mt => P (.ofWords t mt) ∧ t 7 = s 7) := by
  obtain ⟨es,t,mt,r,tr,cap,h⟩ := traceRun_unsigned run unsigned
  exact ⟨_,_,_,r,tr,cap,h,r.keepsReg h7⟩

private theorem run_advance {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (i N : ℕ) (hi : i < N) (hc : readings s 22 = i)
    (hN : readings s 23 = N) :
    TraceRun pub mac advance s m [] 2 (fun t mt =>
      readings t 22 = i+1 ∧ readings t 23 = N ∧ t 7 = s 7 ∧ mt = m) := by
  have fit : i+1 < 2^w := Nat.lt_of_le_of_lt hi (hN ▸ (show readings s 23 < _ from (s 23).isLt))
  have one : 1 < 2^w := by omega
  have saf : advance.fixedSafe w (readings pub) (.ofWords s m) := by
    simp [advance,Code.fixedSafe,Code.fixedEval,Code.evalNat,Code.safeReadOnly,addressOpFits,NatState.ofWords,hc]
    exact ⟨fun he => by subst w; simp at one,fit⟩
  obtain ⟨es,t,mt,r,tr,cap,eqn,h7⟩ := prepare_trace (advance.runFixed pub mac s m saf) (by decide) (by decide)
  have rg := congrArg NatState.reg eqn
  refine ⟨_,_,_,r,tr,cap,?_,?_,h7,?_⟩
  · have e := congrFun rg 22
    simpa (config := {decide := true}) [advance,Code.fixedEval,Code.evalNat,NatState.ofWords,addressOp,hc] using e
  · exact (congrArg Fin.val (r.keepsReg (k := 23) (by decide))).trans hN
  · funext a
    exact Fin.ext (congrFun (congrArg NatState.mem eqn) a)

/-- A returning role body has advanced the semantic row prefix and retained the
two outer loop registers. The vertex cursor and all memory words are part of
the semantic prefix state. -/
def Next {w : ℕ} (l : TeamRowPrepare.Layout) (I : ℕ → Word w → Memory w → Prop)
    (q : ℕ) (t : Bank w) (mt : Memory w) :=
  I (q+1) (t 7) mt ∧ readings t 22 = q ∧ readings t 23 = l.d*l.d

private theorem select_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (strict diagonal : Code) (l : TeamRowPrepare.Layout) (owner cost : ℕ → ℕ) (bits : ℕ → List Bool)
    (I : ℕ → Word w → Memory w → Prop) (q : ℕ) (s : Bank w) (m : Memory w)
    (ready : TeamRowPrepare.ReadyRow l (readings m) q (.ofWords s m))
    (own : readings m (l.ownerBase+q/l.d) = owner (q/l.d))
    (skip : owner (q/l.d) ≠ l.teamID → I (q+1) (s 7) m)
    (diag : owner (q/l.d) = l.teamID → q/l.d = q%l.d →
      TraceRun pub mac diagonal s m (bits q) (cost q) (Next l I q))
    (both : owner (q/l.d) = l.teamID → q/l.d ≠ q%l.d →
      TraceRun pub mac strict s m (bits q) (cost q) (Next l I q)) :
    TraceRun pub mac (select strict diagonal) s m
      (if owner (q/l.d) = l.teamID then bits q else [])
      (2 + if owner (q/l.d) = l.teamID then cost q else 0) (Next l I q) := by
  have hteam : s 46 = s 47 ↔ owner (q/l.d) = l.teamID := by
    rw [← Fin.val_inj,show (s 46).val = _ from ready.owner,own,show (s 47).val = _ from ready.team]
  have hpair : s 48 = s 49 ↔ q/l.d = q%l.d := by
    rw [← Fin.val_inj,show (s 48).val = _ from ready.left,show (s 49).val = _ from ready.right]
  by_cases ho : owner (q/l.d) = l.teamID
  · rw [ite_eq_left ho,ite_eq_left ho]
    have chosen : TraceRun pub mac (if s 48 = s 49 then diagonal else strict)
        s m (bits q) (cost q) (Next l I q) := by
      by_cases he : q/l.d = q%l.d
      · rw [ite_eq_left (hpair.mpr he)]
        exact diag ho he
      · rw [ite_eq_right (hpair.not.mpr he)]
        exact both ho he
    have inner := TraceRun.branch chosen
    have outer : TraceRun pub mac (if s 46 = s 47 then Code.ifEq 48 49 diagonal strict else .nop)
        s m (bits q) (1+cost q) (Next l I q) := by simpa [hteam.mpr ho] using inner
    exact outer.branch.mono (by omega) (fun _ _ h => h)
  · rw [ite_eq_right ho,ite_eq_right ho]
    have r : Runs pub mac .nop s m [RoutingISA.tick w] s m := Runs.localStep m rfl rfl
    have outer : TraceRun pub mac (if s 46 = s 47 then Code.ifEq 48 49 diagonal strict else .nop)
        s m [] 1 (Next l I q) := by
      rw [ite_eq_right (hteam.not.mpr ho)]
      exact ⟨_,_,_,r,by simp [DiagonalResidueRAM.TraceOK,RoutingISA.tick],le_rfl,
        skip ho,ready.cursor,ready.bound⟩
    exact outer.branch

/-- The full ordered physical scan concatenates the private bits of exactly the
team's owned row roles. Its final memory and vertex cursor satisfy the last
prefix of the supplied row invariant. -/
theorem scan_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (strict diagonal : Code) (l : TeamRowPrepare.Layout) (owner cost : ℕ → ℕ) (bits : ℕ → List Bool)
    (I : ℕ → Word w → Memory w → Prop) (s : Bank w) (m : Memory w)
    (fit : l.Fits w) (hf : readings pub 0 = l.frame) (start : I 0 (s 7) m)
    (inventory : ∀ q u mu, I q u mu → l.Fields (readings mu) ∧
      ∀ g < l.d, readings mu (l.ownerBase+g) = owner g)
    (skip : ∀ q < l.d*l.d, owner (q/l.d) ≠ l.teamID → ∀ u mu, I q u mu → I (q+1) u mu)
    (visit : ∀ q < l.d*l.d, owner (q/l.d) = l.teamID → ∀ u mu, I q (u 7) mu →
      TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu) →
      TraceRun pub mac (if q/l.d = q%l.d then diagonal else strict) u mu (bits q) (cost q) (Next l I q)) :
    TraceRun pub mac (scan strict diagonal) s m (choices l owner bits) (ticks l owner cost)
      (fun t mt => I (l.d*l.d) (t 7) mt ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d) := by
  let N := l.d*l.d
  let B q := if owner (q/l.d) = l.teamID then bits q else []
  let C q := if owner (q/l.d) = l.teamID then cost q else 0
  let J (q : ℕ) (t : Bank w) (mt : Memory w) :=
    I q (t 7) mt ∧ readings t 22 = q ∧ readings t 23 = N
  have regs (q : ℕ) (t : Bank w) (mt : Memory w) (h : J q t mt) :
      readings t 22 = q ∧ readings t 23 = N := h.2
  have step (q : ℕ) (hq : q < N) (t : Bank w) (mt : Memory w) (h : J q t mt) :
      TraceRun pub mac (body strict diagonal) t mt (B q)
        (TeamRowPrepare.prepare.slots + (2+C q+2)) (J (q+1)) := by
    obtain ⟨fields,owners⟩ := inventory q (t 7) mt h.1
    have hd : 0 < l.d := by
      change q < l.d*l.d at hq
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he] at hq
      omega
    have gfit : q/l.d < l.d := (Nat.div_lt_iff_lt_mul hd).2 hq
    have prep := prepare_trace
      (TeamRowPrepare.run_prepare pub mac l t mt q fit hf fields hq h.2.1 h.2.2)
      (by decide) TeamRowPrepare.prepare_keeps
    have next (u : Bank w) (mu : Memory w) (rd : TeamRowPrepare.ReadyRow l (readings mt) q (.ofWords u mu))
        (r7 : u 7 = t 7) :
        TraceRun pub mac ((select strict diagonal).seq advance) u mu ((B q)++[])
          (2+C q+2) (J (q+1)) := by
      obtain rfl : mu = mt := funext fun a => Fin.ext (congrFun rd.mem a)
      have inv : I q (u 7) mu := r7 ▸ h.1
      have sel := select_run pub mac strict diagonal l owner cost bits I q u mu rd
        (owners _ gfit) (fun ho => skip q hq ho (u 7) mu inv)
        (fun ho he => by simpa [he] using visit q hq ho u mu inv rd)
        (fun ho he => by simpa [he] using visit q hq ho u mu inv rd)
      apply sel.seq
      intro v mv hv
      apply (run_advance pub mac v mv q N hq hv.2.1 hv.2.2).mono le_rfl
      rintro a ma ⟨ha,hb,h7,rfl⟩
      exact ⟨h7 ▸ hv.1,ha,hb⟩
    have run := prep.seq (fun u mu hpre => next u mu hpre.1 hpre.2)
    simpa only [body,List.nil_append,List.append_nil] using run
  have init := prepare_trace (TeamRowPrepare.run_setup pub mac l s m fit hf (inventory _ _ _ start).1)
    (by decide) TeamRowPrepare.setup_keeps
  have tail (u : Bank w) (mu : Memory w) (h22 : readings u 22 = 0) (h23 : readings u 23 = N)
      (hm : readings mu = readings m) (h7 : u 7 = s 7) :=
    trace_counted 22 23 (body strict diagonal) N (fun q => TeamRowPrepare.prepare.slots+(2+C q+2))
      B J regs step 0 (Nat.zero_le _) u mu (show J 0 u mu by
        have he : mu = m := funext fun a => Fin.ext (congrFun hm a)
        exact ⟨he ▸ h7 ▸ start,h22,h23⟩)
  have run := init.seq (fun u mu h => tail u mu h.1.1 h.1.2.1 h.1.2.2 h.2)
  have tickEq : ∀ q, TeamRowPrepare.prepare.slots+(2+C q+2)+1 =
      TeamRowPrepare.prepare.slots+5+C q := by intro q; omega
  simp only [tickEq] at run
  simpa only [choices,ticks,scan,N,J,List.nil_append,Nat.sub_zero,← List.range_eq_range',
    Nat.Ico_zero_eq_range,C,B,Nat.add_assoc] using run

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRowFold
section
/-! # Chronological memory and vertex-directory image of the owned row scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM

/-- The two mutable outputs threaded through the group roles. -/
structure ViewState (w : ℕ) where
  /-- Word address of the next free vertex triple. -/
  out : ℕ
  /-- The entire physical RAM image, including shared views, private stores and declarations. -/
  mem : Memory w

/-- The public symbols corresponding to a native square-table ordinal. -/
def pairAt (d : ℕ) (q : Fin (d*d)) : Fin d × Fin d := finProdFinEquiv.symm q

/-- The successive physical row images in the exact order used by the native loop. -/
def fold {w : ℕ} (l : TeamRowPrepare.Layout) (owner : Fin l.d → ℕ)
    (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (start : ViewState w) :
    ℕ → ViewState w
  | 0 => start
  | q+1 =>
    let before := fold l owner step start q
    if h : q < l.d*l.d then
      let p := pairAt l.d ⟨q,h⟩
      if owner p.1 = l.teamID then step p.1 p.2 before else before
    else before

/-- One in-range row either updates the two outputs by its actual role or
retains them at the next ordinal. -/
theorem fold_succ {w : ℕ} (l : TeamRowPrepare.Layout) (owner : Fin l.d → ℕ)
    (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (start : ViewState w)
    (q : ℕ) (hq : q < l.d*l.d) :
    fold l owner step start (q+1) =
      let p := pairAt l.d ⟨q,hq⟩
      let prev := fold l owner step start q
      if owner p.1 = l.teamID then step p.1 p.2 prev else prev := by
  simp only [fold,hq,dite_true]

/-- At an owned endpoint the role's exact memory transformer is applied once. -/
theorem fold_role {w : ℕ} (l : TeamRowPrepare.Layout) (owner : Fin l.d → ℕ)
    (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (start : ViewState w)
    (q : ℕ) (hq : q < l.d*l.d) (own : owner (pairAt l.d ⟨q,hq⟩).1 = l.teamID) :
    fold l owner step start (q+1) =
      step (pairAt l.d ⟨q,hq⟩).1 (pairAt l.d ⟨q,hq⟩).2 (fold l owner step start q) := by
  rw [fold_succ _ _ _ _ _ hq, ite_eq_left own]

/-- A row whose first group belongs to another team leaves both outputs in place. -/
theorem fold_skip {w : ℕ} (l : TeamRowPrepare.Layout) (owner : Fin l.d → ℕ)
    (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (start : ViewState w)
    (q : ℕ) (hq : q < l.d*l.d) (own : owner (pairAt l.d ⟨q,hq⟩).1 ≠ l.teamID) :
    fold l owner step start (q+1) = fold l owner step start q := by
  rw [fold_succ _ _ _ _ _ hq, ite_eq_right own]

/-- Numeric array lookup on in-range group indices; the default is never read
by the physical iterator. -/
def wordOwner {d : ℕ} (owner : Fin d → ℕ) (i : ℕ) := if h : i < d then owner ⟨i,h⟩ else 0

/-- Instantiate the native scan with the chronological row transformers. Each
owned row supplies its concrete emitted trace and resulting memory and pointer.
The final native state is the full ordered fold, including its unchanged input
words and all earlier row stores. -/
theorem scan_fold {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (strict diagonal : Code) (l : TeamRowPrepare.Layout) (owner : Fin l.d → ℕ)
    (cost : ℕ → ℕ) (bits : ℕ → List Bool) (step : Fin l.d → Fin l.d → ViewState w → ViewState w)
    (s : Bank w) (m : Memory w) (fit : l.Fits w) (hf : readings pub 0 = l.frame)
    (inventory : ∀ q, let z := fold l owner step ⟨readings s 7,m⟩ q
      l.Fields (readings z.mem) ∧ ∀ g : Fin l.d, readings z.mem (l.ownerBase+g.val) = owner g)
    (role : ∀ q : Fin (l.d*l.d), let p := pairAt l.d q
      let prev := fold l owner step ⟨readings s 7,m⟩ q.val
      let next := step p.1 p.2 prev
      owner p.1 = l.teamID → ∀ u : Bank w, readings u 7 = prev.out →
        TeamRowPrepare.ReadyRow l (readings prev.mem) q.val (.ofWords u prev.mem) →
        TraceRun pub mac (if p.1 = p.2 then diagonal else strict) u prev.mem (bits q.val) (cost q.val)
          (fun t mt => readings t 7 = next.out ∧ mt = next.mem ∧
            readings t 22 = q.val ∧ readings t 23 = l.d*l.d)) :
    let last := fold l owner step ⟨readings s 7,m⟩ (l.d*l.d)
    TraceRun pub mac (scan strict diagonal) s m (choices l (wordOwner owner) bits)
      (ticks l (wordOwner owner) cost) (fun t mt =>
        readings t 7 = last.out ∧ mt = last.mem ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d) := by
  let initial : ViewState w := ⟨readings s 7,m⟩
  let I (q : ℕ) (u : Word w) (mu : Memory w) :=
    u.val = (fold l owner step initial q).out ∧ mu = (fold l owner step initial q).mem
  have pubWords (q : ℕ) (u : Word w) (mu : Memory w) (ih : I q u mu) :
      l.Fields (readings mu) ∧ ∀ g < l.d, readings mu (l.ownerBase+g) = wordOwner owner g := by
    rw [ih.2]
    refine ⟨(inventory q).1,fun g hg => ?_⟩
    simpa only [wordOwner,hg,dite_true] using (inventory q).2 ⟨g,hg⟩
  have ownAt (q : ℕ) (hq : q < l.d*l.d) :
      wordOwner owner (q/l.d) = owner (pairAt l.d ⟨q,hq⟩).1 := by
    have hd : q/l.d < l.d := (pairAt l.d ⟨q,hq⟩).1.isLt
    simp only [wordOwner,hd,dite_true]
    rfl
  have skip (q : ℕ) (hq : q < l.d*l.d) (ho : wordOwner owner (q/l.d) ≠ l.teamID)
      (u : Word w) (mu : Memory w) (ih : I q u mu) : I (q+1) u mu := by
    change _ = (fold l owner step initial (q+1)).out ∧ _ = (fold l owner step initial (q+1)).mem
    rw [fold_skip _ _ _ _ _ hq (ownAt q hq ▸ ho)]
    exact ih
  have visit (q : ℕ) (hq : q < l.d*l.d) (ho : wordOwner owner (q/l.d) = l.teamID)
      (u : Bank w) (mu : Memory w) (ih : I q (u 7) mu)
      (ready : TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu)) :
      TraceRun pub mac (if q/l.d = q%l.d then diagonal else strict) u mu (bits q) (cost q) (Next l I q) := by
    let p := pairAt l.d ⟨q,hq⟩
    have owned : owner p.1 = l.teamID := ownAt q hq ▸ ho
    have eqn : (q/l.d = q%l.d) ↔ p.1 = p.2 := by
      change p.1.val = p.2.val ↔ p.1 = p.2
      exact Fin.val_inj
    have hm := ih.2
    subst mu
    have hcode : (if q/l.d = q%l.d then diagonal else strict) =
        (if p.1 = p.2 then diagonal else strict) := by
      by_cases he : p.1 = p.2
      · simp [he,eqn.mpr he]
      · simp [he,eqn.not.mpr he]
    rw [hcode]
    apply (role ⟨q,hq⟩ owned u ih.1 ready).mono le_rfl
    rintro t mt ⟨ptr,mem,cur,bound⟩
    refine ⟨?_,cur,bound⟩
    change _ = (fold l owner step initial (q+1)).out ∧ _ = (fold l owner step initial (q+1)).mem
    rw [fold_role _ _ _ _ _ hq owned]
    exact ⟨ptr,mem⟩
  have run := scan_run pub mac strict diagonal l (wordOwner owner) cost bits I s m fit hf
    ⟨rfl,rfl⟩ pubWords skip visit
  exact run.mono le_rfl fun _ _ h => ⟨h.1.1,h.1.2,h.2⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRowInverse
section
/-! # Inverting the ordered symbol-row dispatch

A returned execution gives one inner history per ordered pair, in increasing
cursor order. An unowned pair has empty inner history. Every entry records the
prepared state, the branch that ran, and the state passed to the next row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CellDispatch VPVNP.BurstRAM DiagonalResidueRAM TeamRowPrepare

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Inner execution selected by the owner table and the two decoded symbols. -/
inductive Visit (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (strict diagonal : Code) (q : ℕ) (s : Bank w) (m : Memory w) :
    List (TeamRAM.Event w) → Bank w → Memory w → Prop where
  | skip (miss : readings m (l.ownerBase+q/l.d) ≠ l.teamID) : Visit pub mac l strict diagonal q s m [] s m
  | offDiagonal {es t mt} (owned : readings m (l.ownerBase+q/l.d) = l.teamID)
      (different : q/l.d ≠ q%l.d) (run : Runs pub mac strict s m es t mt) :
      Visit pub mac l strict diagonal q s m es t mt
  | onDiagonal {es t mt} (owned : readings m (l.ownerBase+q/l.d) = l.teamID)
      (equal : q/l.d = q%l.d) (run : Runs pub mac diagonal s m es t mt) :
      Visit pub mac l strict diagonal q s m es t mt

/-- Exact sequence of physical rows, indexed by its intermediate states and trace.
The two dispatch ticks are the owner and diagonal tests for an owned row, or
the owner test and fall-through instruction for an unowned row. -/
inductive ReturnedRows (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) (strict diagonal : Code) :
    ℕ → Bank w → Memory w → List (List (TeamRAM.Event w)) → List (TeamRAM.Event w) →
    Bank w → Memory w → Prop where
  | done {s m} (cursor : readings s 22 = l.d*l.d) (bound : readings s 23 = l.d*l.d) :
      ReturnedRows pub mac l strict diagonal (l.d*l.d) s m [] [tick w] s m
  | row {q s m ps ys a bs b mt c rs gs t mz}
      (inRange : q < l.d*l.d) (prep : Runs pub mac prepare s m ps a m)
      (ready : ReadyRow l (readings m) q (.ofWords a m))
      (visit : Visit pub mac l strict diagonal q a m ys b mt)
      (bump : Runs pub mac advance b mt bs c mt)
      (tail : ReturnedRows pub mac l strict diagonal (q+1) c mt rs gs t mz) :
      ReturnedRows pub mac l strict diagonal q s m (ys::rs)
        (tick w :: ((ps ++ ((tick w :: tick w :: ys) ++ bs)) ++ gs)) t mz

/-- Number of rows remaining in the chronological history. -/
theorem ReturnedRows.length {l : Layout} {strict diagonal : Code} {q s m rows es t mt}
    (h : ReturnedRows pub mac l strict diagonal q s m rows es t mt) :
    q + rows.length = l.d*l.d := by
  induction h with
  | done => simp
  | row _ _ _ _ _ _ ih => simp only [List.length_cons]; omega

private theorem unsignedTrace {c : Code} {s m es t mt}
    (run : Runs pub mac c s m es t mt) (hu : c.unsigned = true) : TraceOK es [] es.length := by
  have p := run.unsigned_events hu
  exact ⟨rfl,List.flatMap_eq_nil_iff.mpr (fun e he => (p e he).1),fun e he => (p e he).2⟩

/-- Administrative instructions consume no private words. Only the recovered
inner executions contribute to the chronological choice tape. -/
theorem ReturnedRows.choices {l : Layout} {strict diagonal : Code} {q s m rows es t mt}
    (h : ReturnedRows pub mac l strict diagonal q s m rows es t mt) :
    es.flatMap TeamRAM.Event.choices = rows.flatMap (List.flatMap TeamRAM.Event.choices) := by
  induction h with
  | done => simp [tick]
  | row _ prep _ _ bump _ ih =>
    simp [tick,(unsignedTrace prep (by decide)).2.1,(unsignedTrace bump (by decide)).2.1,ih]

/-- All signs are positive exactly when they are positive on every recovered
inner execution. -/
theorem ReturnedRows.signs_iff {l : Layout} {strict diagonal : Code} {q s m rows es t mt}
    (h : ReturnedRows pub mac l strict diagonal q s m rows es t mt) :
    (∀ e ∈ es, e.sign = .plus) ↔ ∀ ys ∈ rows, ∀ e ∈ ys, e.sign = .plus := by
  induction h with
  | done => simp [tick]
  | row _ prep _ _ bump _ ih =>
    simp only [List.mem_cons,List.mem_append,or_imp,forall_and,tick] at *
    grind [unsignedTrace prep (by decide),unsignedTrace bump (by decide),TraceOK]

private theorem ofBounded {c : Code} {s m es t mt budget P} (det : c.deterministic = true)
    (good : BoundedRun pub mac c s m budget P) (run : Runs pub mac c s m es t mt) :
    P (.ofWords t mt) := by
  obtain ⟨_,_,_,first,_,post⟩ := good
  obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic det run
  exact post

private theorem prepare_decode {l : Layout} {s m es t mt q}
    (fit : l.Fits w) (frame : readings pub 0 = l.frame) (fields : l.Fields (readings m))
    (more : q < l.d*l.d) (cur : readings s 22 = q) (bound : readings s 23 = l.d*l.d)
    (run : Runs pub mac prepare s m es t mt) :
    mt = m ∧ ReadyRow l (readings m) q (.ofWords t mt) := by
  have ready := ofBounded (by decide) (run_prepare pub mac l s m q fit frame fields more cur bound) run
  exact ⟨funext fun j => Fin.ext (congrFun ready.mem j),ready⟩

private theorem owner_guard {l : Layout} {s : Bank w} {m : Memory w} {q}
    (ready : ReadyRow l (readings m) q (.ofWords s m)) :
    s 46 = s 47 ↔ readings m (l.ownerBase+q/l.d) = l.teamID := by
  rw [Fin.ext_iff,show (s 46).val = _ from ready.owner,show (s 47).val = _ from ready.team]

private theorem symbols_guard {l : Layout} {s : Bank w} {m : Memory w} {q}
    (ready : ReadyRow l (readings m) q (.ofWords s m)) : s 48 = s 49 ↔ q/l.d = q%l.d := by
  rw [Fin.ext_iff,show (s 48).val = _ from ready.left,show (s 49).val = _ from ready.right]

private theorem select_decode {l : Layout} {strict diagonal : Code} {s m q es t mt}
    (ready : ReadyRow l (readings m) q (.ofWords s m))
    (run : Runs pub mac (select strict diagonal) s m es t mt) :
    ∃ ys, es = tick w :: tick w :: ys ∧ Visit pub mac l strict diagonal q s m ys t mt := by
  obtain ⟨fs,rfl,h⟩ := eq_split run
  have owner := owner_guard ready
  have symbols := symbols_guard ready
  by_cases owned : readings m (l.ownerBase+q/l.d) = l.teamID
  · rw [ite_eq_left (owner.mpr owned)] at h
    obtain ⟨ys,rfl,hr⟩ := eq_split h
    by_cases same : q/l.d = q%l.d
    · rw [ite_eq_left (symbols.mpr same)] at hr
      exact ⟨ys,rfl,.onDiagonal owned same hr⟩
    · rw [ite_eq_right (symbols.not.mpr same)] at hr
      exact ⟨ys,rfl,.offDiagonal owned same hr⟩
  · rw [ite_eq_right (owner.not.mpr owned)] at h
    have nop : Runs pub mac .nop s m [tick w] s m := Runs.localStep m rfl rfl
    obtain ⟨rfl,rfl,rfl⟩ := nop.unique_of_deterministic rfl h
    exact ⟨[],rfl,.skip owned⟩

private theorem advance_decode {q : ℕ} {s m es t mt} (cur : readings s 22 = q)
    (fit : q+1 < 2^w) (run : Runs pub mac advance s m es t mt) :
    readings t 22 = q+1 ∧ t 23 = s 23 ∧ mt = m := by
  let a : Bank w := Function.update s 59 1
  let b : Bank w := Function.update a 22 (a 22 + a 59)
  have r : Runs pub mac advance s m ([tick w] ++ [tick w]) b m :=
    (Runs.localStep (c := .constant 59 1) m rfl rfl).seq (Runs.localStep (c := .binary .add 22 22 59) m rfl rfl)
  obtain ⟨rfl,rfl,rfl⟩ := r.unique_of_deterministic (by decide) run
  have one : (1 : Word w).val = 1 := word_val w 1 (by omega)
  have cap : (s 22).val + (1 : Word w).val < 2^w := by simpa only [← cur,one,readings] using fit
  have hw : 0 < w := by by_contra! he; have hw := Nat.eq_zero_of_le_zero he; subst w; simp at fit
  simp (config := {decide := true}) [b,a,readings,Fin.val_add_eq_of_add_lt cap,hw,←cur]

/-- A reachable input memory supplies the public frame, and a row's actual
branch preserves reachability. The two protected outer registers are checked
directly on each inserted program. -/
structure ScanFrame (l : Layout) (strict diagonal : Code) (reachable : Memory w → Prop)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) : Prop where
  fields : ∀ m, reachable m → l.Fields (readings m)
  strictCursor : strict.keeps 22 = true
  strictBound : strict.keeps 23 = true
  diagonalCursor : diagonal.keeps 22 = true
  diagonalBound : diagonal.keeps 23 = true
  visit : ∀ {q s m es t mt}, q < l.d*l.d → reachable m →
    ReadyRow l (readings m) q (.ofWords s m) → Visit pub mac l strict diagonal q s m es t mt → reachable mt

private theorem visit_regs {l : Layout} {strict diagonal : Code} {reachable : Memory w → Prop}
    (F : ScanFrame l strict diagonal reachable pub mac) {s m q es t mt}
    (ready : ReadyRow l (readings m) q (.ofWords s m)) (visit : Visit pub mac l strict diagonal q s m es t mt) :
    readings t 22 = q ∧ readings t 23 = l.d*l.d := by
  cases visit with
  | skip => exact ⟨ready.cursor,ready.bound⟩
  | offDiagonal _ _ run =>
    exact ⟨(congrArg Fin.val (run.keepsReg F.strictCursor)).trans ready.cursor,
      (congrArg Fin.val (run.keepsReg F.strictBound)).trans ready.bound⟩
  | onDiagonal _ _ run =>
    exact ⟨(congrArg Fin.val (run.keepsReg F.diagonalCursor)).trans ready.cursor,
      (congrArg Fin.val (run.keepsReg F.diagonalBound)).trans ready.bound⟩

private theorem loop_decode_indexed {l : Layout} {strict diagonal : Code}
    (I : ℕ → Word w → Memory w → Prop) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    (fields : ∀ {q v m}, I q v m → l.Fields (readings m))
    (step : ∀ {q a ma ys b mb}, q < l.d*l.d → I q (a 7) ma →
      ReadyRow l (readings ma) q (.ofWords a ma) → Visit pub mac l strict diagonal q a ma ys b mb → Next l I q b mb)
    {k q : ℕ} {s m es t mt} (hlen : q+k = l.d*l.d) (hm : I q (s 7) m)
    (cur : readings s 22 = q) (bound : readings s 23 = l.d*l.d)
    (run : Runs pub mac (.whileLt 22 23 (body strict diagonal)) s m es t mt) :
    ∃ rows, ReturnedRows pub mac l strict diagonal q s m rows es t mt ∧
      I (l.d*l.d) (t 7) mt ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d := by
  induction k generalizing q s m es with
  | zero =>
    simp only [Nat.add_zero] at hlen
    obtain ⟨rfl,rfl,rfl⟩ := while_last run (by change ¬readings s 22 < readings s 23; omega)
    subst q
    exact ⟨[],.done cur bound,hm,cur,bound⟩
  | succ k ih =>
    have more : q < l.d*l.d := by omega
    obtain ⟨gs,u,mu,fs,rfl,row,tail⟩ := while_next run (by change readings s 22 < readings s 23; omega)
    obtain ⟨ps,a,ma,ys,rfl,prep,finish⟩ := seq_split row
    obtain ⟨rfl,ready⟩ := prepare_decode fit frame (fields hm) more cur bound prep
    obtain ⟨ys,b,mb,bs,rfl,dispatch,bump⟩ := seq_split finish
    obtain ⟨inner,rfl,visit⟩ := select_decode ready dispatch
    obtain ⟨next,cursor,limit⟩ := step more (prep.keepsReg prepare_keeps ▸ hm) ready visit
    obtain ⟨inc,stable,rfl⟩ := advance_decode cursor ((Nat.succ_le_of_lt more).trans_lt fit.square) bump
    obtain ⟨rs,ht,hm',hc,hb⟩ := ih (by omega) (bump.keepsReg (k := 7) (by decide) ▸ next) inc
      ((congrArg Fin.val stable).trans limit) tail
    exact ⟨inner::rs,.row more prep ready visit bump ht,hm',hc,hb⟩

/-- Invert the complete scan while following a prefix invariant on the actual
row ordinal, vertex cursor, and memory. Only the currently visited row needs
to preserve the invariant, and its two outer register values are verified on
that return. -/
theorem scan_decode_indexed {l : Layout} {strict diagonal : Code}
    (I : ℕ → Word w → Memory w → Prop) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    (fields : ∀ {q v m}, I q v m → l.Fields (readings m))
    (step : ∀ {q a ma ys b mb}, q < l.d*l.d → I q (a 7) ma →
      ReadyRow l (readings ma) q (.ofWords a ma) → Visit pub mac l strict diagonal q a ma ys b mb → Next l I q b mb)
    {s m es t mt} (hm : I 0 (s 7) m) (run : Runs pub mac (scan strict diagonal) s m es t mt) :
    ∃ init a rows rest, es = init ++ rest ∧ Runs pub mac TeamRowPrepare.setup s m init a m ∧
      ReturnedRows pub mac l strict diagonal 0 a m rows rest t mt ∧
      I (l.d*l.d) (t 7) mt ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d := by
  obtain ⟨init,a,ma,rest,rfl,start,loop⟩ := seq_split run
  obtain ⟨cur,bound,mem⟩ := ofBounded (by decide) (run_setup pub mac l s m fit frame (fields hm)) start
  have same : ma = m := funext fun j => Fin.ext (congrFun mem j)
  subst ma
  obtain ⟨rows,hr,hf,hc,hb⟩ := loop_decode_indexed I fit frame fields step (Nat.zero_add _)
    (start.keepsReg setup_keeps ▸ hm) cur bound loop
  exact ⟨init,a,rows,rest,rfl,start,hr,hf,hc,hb⟩

/-- Inversion with a memory-only invariant and protected outer registers. -/
theorem scan_decode {l : Layout} {strict diagonal : Code} {reachable : Memory w → Prop}
    (F : ScanFrame l strict diagonal reachable pub mac) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    {s m es t mt} (hm : reachable m) (run : Runs pub mac (scan strict diagonal) s m es t mt) :
    ∃ init a rows rest, es = init ++ rest ∧ Runs pub mac TeamRowPrepare.setup s m init a m ∧
      ReturnedRows pub mac l strict diagonal 0 a m rows rest t mt ∧
      reachable mt ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d :=
  scan_decode_indexed (fun _ _ m => reachable m) fit frame (fun h => F.fields _ h)
    (fun hq h ready visit => ⟨F.visit hq h ready visit,visit_regs F ready visit⟩) hm run

private theorem Visit.run {l : Layout} {strict diagonal : Code} {q s m es t mt}
    (h : Visit pub mac l strict diagonal q s m es t mt) (ready : ReadyRow l (readings m) q (.ofWords s m)) :
    Runs pub mac (select strict diagonal) s m (tick w :: tick w :: es) t mt := by
  apply Runs.ifEq
  cases h with
  | skip miss =>
    rw [ite_eq_right ((owner_guard ready).not.mpr miss)]
    exact Runs.localStep _ rfl rfl
  | offDiagonal owned different run =>
    rw [ite_eq_left ((owner_guard ready).mpr owned)]
    apply Runs.ifEq
    simpa only [ite_eq_right ((symbols_guard ready).not.mpr different)] using run
  | onDiagonal owned equal run =>
    rw [ite_eq_left ((owner_guard ready).mpr owned)]
    apply Runs.ifEq
    simpa only [ite_eq_left ((symbols_guard ready).mpr equal)] using run

/-- Replay the recovered history, with its exact native events and return state. -/
theorem ReturnedRows.runs {l : Layout} {strict diagonal : Code} {q s m rows es t mt}
    (h : ReturnedRows pub mac l strict diagonal q s m rows es t mt) :
    Runs pub mac (.whileLt 22 23 (body strict diagonal)) s m es t mt := by
  induction h with
  | done cur bound =>
    apply Runs.whileDone
    change ¬ readings _ 22 < readings _ 23
    rw [cur,bound]
    exact Nat.lt_irrefl _
  | row inRange prep ready visit bump _ ih =>
    have cur := (congrArg Fin.val (prep.keepsReg (k := 22) (by decide))).symm.trans ready.cursor
    have bound := (congrArg Fin.val (prep.keepsReg (k := 23) (by decide))).symm.trans ready.bound
    refine Runs.whileStep ?_ (prep.seq ((visit.run ready).seq bump)) ih
    change readings _ 22 < readings _ 23
    simpa only [readings,cur,bound] using inRange

/-- Exact event histories of the native team scan are exactly the histories
formed by its fixed setup and the ordered, owner-checked row executions. -/
theorem scan_iff_returnedRows {l : Layout} {strict diagonal : Code} {reachable : Memory w → Prop}
    (F : ScanFrame l strict diagonal reachable pub mac) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    {s m es t mt} (hm : reachable m) :
    Runs pub mac (scan strict diagonal) s m es t mt ↔
      ∃ init a rows rest, es = init ++ rest ∧ Runs pub mac TeamRowPrepare.setup s m init a m ∧
        ReturnedRows pub mac l strict diagonal 0 a m rows rest t mt := by
  constructor
  · intro run
    obtain ⟨init,a,rows,rest,eqn,start,hr,_,_,_⟩ := scan_decode F fit frame hm run
    exact ⟨init,a,rows,rest,eqn,start,hr⟩
  · rintro ⟨_,_,_,_,rfl,start,hr⟩
    exact start.seq hr.runs

/-- A semantic history obtained from the returning roles. Its state boundaries
are the vertex-directory cursor and the entire shared memory, including every
scatter image. -/
inductive DecodedRows (step : ℕ → Word w → Memory w → List Bool → Word w → Memory w → Prop)
    (count : ℕ) : ℕ → Word w → Memory w → List (List Bool) → Word w → Memory w → Prop where
  | done {v m} : DecodedRows step count count v m [] v m
  | row {q v m bs u mu rows z mz} (decoded : step q v m bs u mu)
      (tail : DecodedRows step count (q+1) u mu rows z mz) :
      DecodedRows step count q v m (bs::rows) z mz

private theorem decode_history {l : Layout} {strict diagonal : Code} {q s m rows es t mt}
    (h : ReturnedRows pub mac l strict diagonal q s m rows es t mt)
    (I : ℕ → Word w → Memory w → Prop)
    (step : ℕ → Word w → Memory w → List Bool → Word w → Memory w → Prop)
    (decode : ∀ {k a ma ys b mb}, k < l.d*l.d → I k (a 7) ma →
      ReadyRow l (readings ma) k (.ofWords a ma) →
      Visit pub mac l strict diagonal k a ma ys b mb →
      step k (a 7) ma (ys.flatMap TeamRAM.Event.choices) (b 7) mb ∧ I (k+1) (b 7) mb ∧
        ∀ e ∈ ys, e.sign = .plus)
    (start : I q (s 7) m) :
    DecodedRows step (l.d*l.d) q (s 7) m (rows.map (List.flatMap TeamRAM.Event.choices)) (t 7) mt ∧
      I (l.d*l.d) (t 7) mt ∧ ∀ ys ∈ rows, ∀ e ∈ ys, e.sign = .plus := by
  induction h with
  | done => exact ⟨.done,start,by simp⟩
  | row inRange prep ready visit bump _ ih =>
    have prepared := prep.keepsReg prepare_keeps
    have advanced := bump.keepsReg (k := 7) (by decide)
    obtain ⟨sem,post,sgn⟩ := decode inRange (prepared ▸ start) ready visit
    obtain ⟨rest,done,sgns⟩ := ih (advanced ▸ post)
    refine ⟨.row (prepared ▸ sem) (advanced ▸ rest),done,?_⟩
    simpa only [List.forall_mem_cons] using And.intro sgn sgns

/-- Branch-specific semantic inversions compose along an actual returned scan.
Its recovered private words concatenate in order, all signs are positive, and
the semantic final state retains the returned vertex cursor and complete memory. -/
theorem scan_interpret {l : Layout} {strict diagonal : Code} {reachable : Memory w → Prop}
    (F : ScanFrame l strict diagonal reachable pub mac) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    (I : ℕ → Word w → Memory w → Prop)
    (step : ℕ → Word w → Memory w → List Bool → Word w → Memory w → Prop)
    (decode : ∀ {q a ma ys b mb}, q < l.d*l.d → I q (a 7) ma →
      ReadyRow l (readings ma) q (.ofWords a ma) →
      Visit pub mac l strict diagonal q a ma ys b mb →
      step q (a 7) ma (ys.flatMap TeamRAM.Event.choices) (b 7) mb ∧ I (q+1) (b 7) mb ∧
        ∀ e ∈ ys, e.sign = .plus)
    {s m es t mt} (hm : reachable m) (hi : I 0 (s 7) m)
    (run : Runs pub mac (scan strict diagonal) s m es t mt) :
    ∃ words : List (List Bool), words.length = l.d*l.d ∧
      DecodedRows step (l.d*l.d) 0 (s 7) m words (t 7) mt ∧
      TraceOK es words.flatten es.length ∧ I (l.d*l.d) (t 7) mt := by
  obtain ⟨init,a,rows,rest,rfl,first,hr,_,_,_⟩ := scan_decode F fit frame hm run
  have keep := first.keepsReg setup_keeps
  obtain ⟨sem,done,sgns⟩ := decode_history hr I step decode (keep ▸ hi)
  have startTrace := unsignedTrace first (by decide)
  have restTrace : TraceOK rest (rows.flatMap (List.flatMap TeamRAM.Event.choices)) rest.length :=
    ⟨rfl,hr.choices,hr.signs_iff.mpr sgns⟩
  refine ⟨_,by simpa using hr.length,keep ▸ sem,?_,done⟩
  simpa only [List.nil_append,List.length_append,← List.flatMap_def] using startTrace.append restTrace

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRowCoverage
section
/-! # Coverage of the actual endpoint roles by the distributed row traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical

/-- Every ordered view occurs at exactly its actual owner team and ordinal. -/
def visitEquiv {d : ℕ} {Team : Type*} (owner : Fin d → Team) :
    (Σ team : Team, {q : Fin (d*d) // owner (pairAt d q).1 = team}) ≃ Fin d × Fin d where
  toFun a := pairAt d a.2.val
  invFun p := ⟨owner p.1,finProdFinEquiv p,by simp [pairAt]⟩
  left_inv a := by
    obtain ⟨t,⟨q,hq⟩⟩ := a
    subst t
    simp [pairAt]
    exact Subtype.ext (finProdFinEquiv.apply_symm_apply q)
  right_inv p := by simp [pairAt]

/-- A co-owned strict pair still has two different physical endpoint visits. -/
theorem swapped_ordinals_ne {d : ℕ} {u v : Fin d} (huv : u ≠ v) :
    finProdFinEquiv (u,v) ≠ finProdFinEquiv (v,u) := by
  intro eqn
  exact huv (congrArg Prod.fst (finProdFinEquiv.injective eqn))

/-- Acceptance of every incident row at every physical team checks all unordered
rows, including repeated symbols. The global minimum check then forces the
unique declaration. -/
theorem rows_and_minimum_iff {n d blocks K h : ℕ} {Team : Type*} (owner : Fin d → Team)
    (b s : ℕ) (select : Packet n d blocks → Selector n K h) (D : LengthDeclaration n d) :
    ((∀ team (q : Fin (d*d)), owner (pairAt d q).1 = team →
        ∀ j, D.2 (Sym2.mk (pairAt d q).1 (pairAt d q).2) j =
          subtotals itemRow (crossCount b s select) D.1 (Sym2.mk (pairAt d q).1 (pairAt d q).2) j) ∧
      D.1 = firstMinimum (fun j => ∑ r, D.2 r j)) ↔ passesLengths b s select D := by
  change (_ ∧ _) ↔ (∀ r j, D.2 r j = subtotals _ _ D.1 r j) ∧ _
  apply and_congr_left
  intro _
  constructor
  · intro checks row
    induction row using Sym2.inductionOn with
    | _ u v =>
      have check := checks (owner u) (finProdFinEquiv (u,v)) (by simp [pairAt])
      simpa [pairAt] using check
  · exact fun all _ q _ => all _

/-- The checked rows and the native minimum pin both the cut index and every
length entry to the values obtained from the recovered packet selectors. -/
theorem rows_force_declaration {n d blocks K h : ℕ} {Team : Type*} (owner : Fin d → Team)
    (b s : ℕ) (select : Packet n d blocks → Selector n K h) (D : LengthDeclaration n d)
    (rows : ∀ team (q : Fin (d*d)), owner (pairAt d q).1 = team →
      ∀ j, D.2 (Sym2.mk (pairAt d q).1 (pairAt d q).2) j =
        subtotals itemRow (crossCount b s select) D.1 (Sym2.mk (pairAt d q).1 (pairAt d q).2) j)
    (least : D.1 = firstMinimum (fun j => ∑ r, D.2 r j)) :
    D = (chosen b s select,subtotals itemRow (crossCount b s select) (chosen b s select)) :=
  (passesLengths_iff b s select D).mp ((rows_and_minimum_iff owner b s select D).mp ⟨rows,least⟩)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRowVisitAt
section
/-! # Locating an actual ordered-pair visit in a returned team traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA VPVNP.BurstRAM TeamRowPrepare

/-- At each ordinal in the remaining interval there is an actual visit, with its
prepared control bank and input memory. A memory property propagated by the genuine
visits still holds at the chosen ordinal. -/
theorem ReturnedRows.visit_at {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {l : Layout} {strict diagonal : Code} {k r m rows es t mt}
    (returned : ReturnedRows pub mac l strict diagonal k r m rows es t mt)
    (resident : ℕ → Word w → Memory w → Prop) (start : resident k (r 7) m)
    (step : ∀ {q a ma gs u mu}, q < l.d*l.d → resident q (a 7) ma → ReadyRow l (readings ma) q (.ofWords a ma) →
      Visit pub mac l strict diagonal q a ma gs u mu → resident (q+1) (u 7) mu)
    (j : ℕ) (lo : k ≤ j) (hi : j < l.d*l.d) :
    ∃ a ma gs u mu, resident j (a 7) ma ∧ ReadyRow l (readings ma) j (.ofWords a ma) ∧
      Visit pub mac l strict diagonal j a ma gs u mu := by
  induction returned with
  | done => omega
  | @row q _ _ _ _ a _ b _ _ _ _ _ _ inRange prep ready visit bump _ ih =>
    have prep7 := prep.keepsReg prepare_keeps
    have bumped := bump.keepsReg (k := 7) (by decide)
    by_cases atHead : j = q
    · subst j
      exact ⟨a,_,_,b,_,prep7 ▸ start,ready,visit⟩
    · exact ih (bumped ▸ step inRange (prep7 ▸ start) ready visit) (by omega)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end
