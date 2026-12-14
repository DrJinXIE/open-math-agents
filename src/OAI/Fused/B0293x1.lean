-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0293x0
import OAI.Fused.B0278x1

-- SOURCE OAI.Computability.BorderVNP.RoutingISACellControlSetup
section
/-! # Load the length-only cell control allocation header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open VPVNP.BurstRAM
open private indirect from OAI.Fused.B0293x0

private theorem indirectEval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (indirect d f).fixedEval pub z = ⟨Function.update
      (Function.update (Function.update z.reg 63 f.val) 62 (z.reg 61+f.val)) d
      (z.mem (z.reg 61+f.val)),z.mem⟩ := by
  simp (config := {decide:=true}) [indirect,Code.block,Code.fixedEval,Code.evalNat,addressOp]

set_option maxHeartbeats 2200000 in
/-- The fixed setup recovers all registers directly from the extended shared frame. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (hp : (pub 0).val=l.frame) (f : l.Fields (readings m)) (fit : l.Room w) :
    BoundedRun pub mac setup s m setup.slots (fun z => l.Ready 0 0 z ∧ z.mem=readings m) := by
  have hf : readings pub 0=l.frame := hp
  obtain ⟨⟨t,c,b,o,eb,lp,mul,ctl⟩,⟨o4,ss,sd,cnt,mg,rp,o6,rg⟩⟩ := f
  have fs (d : Reg) (a : Word 8) (z : NatState) (ha : a.val ≤ 92) :
      (readFrame d 62 63 a).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe _ _ _ _ _ (by rw [hf]; have := fit.frame.1; omega)
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide:=true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      readFrame_fixedEval,indirect,addressOpFits,addressOp,NatState.ofWords,hf,o,eb,lp,mul,ctl,
      fs _ _ _ (by decide : (0 : Word 8).val ≤ 92),fs _ _ _ (by decide : (15 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (72 : Word 8).val ≤ 92),fs _ _ _ (by decide : (87 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (7 : Word 8).val ≤ 92),fs _ _ _ (by decide : (65 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (1 : Word 8).val ≤ 92),fs _ _ _ (by decide : (67 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (92 : Word 8).val ≤ 92)]
    have := fit.frame; have := fit.input
    have hw : 0 < w := by by_contra! h; have := Nat.eq_zero_of_le_zero h; subst w; norm_num at *
    have := Nat.one_lt_pow (by omega : w ≠ 0) (by decide : 1 < 2)
    omega
  apply (setup.runFixed pub mac s m safe).mono le_rfl
  rintro z rfl
  constructor
  · intro r h
    rcases r with ⟨r,hr⟩; change r < 20 at h
    interval_cases r <;> simp (config := {decide:=true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
      readFrame_fixedEval,indirectEval,NatState.ofWords,addressOp,Layout.regValue,hf,t,c,b,o,eb,lp,mul,ctl,o4,ss,sd,cnt,mg,rp,o6,rg]
  · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,indirectEval,NatState.ofWords]

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACellControlEmit
section
/-! # Emitting both sparse control tables in one ownership branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open VPVNP.BurstRAM Packing.Directory.ISA TypedTaskBuilder
open private pushEval pushSafe from OAI.Fused.B0278x1

private def written (z : NatState) (a : ℕ) (rs : List Reg) : NatState :=
  ⟨Function.update z.reg 20 (a+rs.length),putNat z.mem a (rs.map z.reg)⟩

private theorem pushAt_run (pub : Arg → ℕ) (z : NatState) (w : ℕ) (stride base : Reg) (rs : List Reg)
    (one : z.reg 1=1) (hb : base ≠ 20) (hr : ∀ r ∈ rs, r ≠ 20)
    (fit : z.reg base+z.reg stride*z.reg 19+rs.length < 2^w) :
    let a := z.reg base+z.reg stride*z.reg 19
    (pushAt stride base rs).fixedSafe w pub z ∧ (pushAt stride base rs).fixedEval pub z=written z a rs := by
  intro a
  let g : Code := .block [.binary .mul 20 stride 19,.binary .add 20 base 20]
  let u : NatState := ⟨Function.update z.reg 20 a,z.mem⟩
  have first : g.fixedEval pub z=u := by
    simp (config := {decide:=true}) [g,Code.block,Code.fixedEval,Code.evalNat,addressOp,hb,u,a]
  have safe : g.fixedSafe w pub z := by
    simp (config := {decide:=true}) [g,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,hb]
    omega
  change (g.fixedSafe w pub z ∧ (pushWords rs).fixedSafe w pub (g.fixedEval pub z)) ∧
    (pushWords rs).fixedEval pub (g.fixedEval pub z)=_
  rw [first]
  have h1 : u.reg 1=1 := by simp [u,one]
  have ptr : u.reg 20=a := by simp [u]
  have map : rs.map u.reg=rs.map z.reg := by apply List.map_congr_left; intro r h; exact Function.update_of_ne (hr r h) ..
  refine ⟨⟨safe,pushSafe rs pub u w h1 (by rwa [ptr])⟩,?_⟩
  rw [pushEval rs pub u a h1 ptr hr,map]
  simp only [written,u,Function.update_idem]

private abbrev rs6 : List Reg := [22,23,24,25,26,27]
private abbrev rs4 : List Reg := [28,29,30,31]

private def both (l : Layout) (mem : ℕ → ℕ) (i j : ℕ) (z : NatState) : NatState :=
  let a := l.six+6*j
  let b := l.four+4*j
  ⟨Function.update (Function.update z.reg 20 (b+4)) 19 (j+1),
    putNat (putNat z.mem a (l.rowSix mem i)) b (l.rowFour i)⟩

/-- The native branch writes exactly the six and four public fields in their designated spans. -/
private theorem emit_exact (l : Layout) (mem : ℕ → ℕ) (pub : Arg → ℕ) (w i j : ℕ)
    (z : NatState) (h : l.Gathered mem i j z) (hj : j < l.cells) (fit : l.Room w) :
    emit.fixedSafe w pub z ∧ emit.fixedEval pub z=both l mem i j z := by
  let u := written z (l.six+6*j) rs6
  have one : z.reg 1=1 := h.ready 1 (by decide)
  have jj : z.reg 19=j := h.ready 19 (by decide)
  have six : z.reg 17=l.six := h.ready 17 (by decide)
  have k6 : z.reg 4=6 := h.ready 4 (by decide)
  have x := pushAt_run pub z w 4 17 rs6 one (by decide) (by decide) (by
    rw [six,k6,jj]; change l.six+6*j+6 < 2^w; have := fit.result.2; omega)
  rw [six,k6,jj] at x
  have y4 : u.reg 3=4 := by simpa (config := {decide:=true}) [u,written,Layout.regValue] using h.ready 3 (by decide)
  have yb : u.reg 11=l.four := by simpa (config := {decide:=true}) [u,written,Layout.regValue] using h.ready 11 (by decide)
  have yj : u.reg 19=j := by simpa [u,written] using jj
  have y1 : u.reg 1=1 := by simpa [u,written] using one
  have y := pushAt_run pub u w 3 11 rs4 y1 (by decide) (by decide) (by
    rw [yb,y4,yj]; change l.four+4*j+4 < 2^w; have := fit.result.1; omega)
  rw [yb,y4,yj] at y
  let v := written u (l.four+4*j) rs4
  have finalJ : v.reg 19=j := by simpa [v,written] using yj
  have final1 : v.reg 1=1 := by simpa [v,written] using y1
  have map4 : rs4.map u.reg=l.rowFour i := by simpa (config := {decide:=true}) [rs4,u,written] using h.four
  let a := pushAt 4 17 rs6
  let b := pushAt 3 11 rs4
  change (a.fixedSafe w pub z ∧ b.fixedSafe w pub (a.fixedEval pub z) ∧
    (Code.binary .add 19 19 1).fixedSafe w pub (b.fixedEval pub (a.fixedEval pub z))) ∧
    (Code.binary .add 19 19 1).fixedEval pub (b.fixedEval pub (a.fixedEval pub z))=_
  have ax : a.fixedEval pub z=u := x.2
  have by' : b.fixedEval pub u=v := y.2
  rw [ax,by']
  refine ⟨⟨x.1,y.1,?_⟩,?_⟩
  · change v.reg 19+v.reg 1 < 2^w
    rw [finalJ,final1]; have := fit.result.1; omega
  · simp only [Code.fixedEval,Code.evalNat,addressOp,finalJ,final1]
    change NatState.mk (Function.update (Function.update u.reg 20 (l.four+4*j+rs4.length)) 19 (j+1))
      (putNat u.mem (l.four+4*j) (rs4.map u.reg)) = _
    rw [map4]
    simp only [both,u,written,h.six,Function.update_idem,rs4,List.length_cons,List.length_nil]

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI
end
