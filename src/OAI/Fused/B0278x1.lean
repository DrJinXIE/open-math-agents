-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0278x0

-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskSetup
section
/-! # Native setup for the owned cell-task table scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM
open private controlWord from OAI.Fused.B0278x0

private theorem controlEval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (controlWord d f).fixedEval pub z = ⟨Function.update
      (Function.update (Function.update z.reg 63 f.val) 62 (z.reg 61+f.val)) d
        (z.mem (z.reg 61+f.val)),z.mem⟩ := by
  simp (config := {decide:=true}) [controlWord,Code.block,Code.fixedEval,Code.evalNat,addressOp]

set_option maxHeartbeats 2000000 in
/-- Load the public directory and allocation headers without writing any shared word. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (hp : (pub 0).val = l.frame) (fields : l.Fields (readings m)) (room : l.Room (readings m) w) :
    BoundedRun pub mac setup s m setup.slots (fun z => l.Ready 0 0 z ∧ z.mem=readings m) := by
  have hpub : readings pub 0 = l.frame := hp
  obtain ⟨⟨ft,fm,fc,fn,fb,fo,fr,fh⟩,⟨h0,h1,h2,h3,h4,h5,h6,h7⟩⟩ := fields
  have fs (d : Reg) (f : Word 8) (z : NatState) (hf : f.val ≤ 92) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe _ _ _ _ _ (by rw [hpub]; have := room.frame; omega)
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide:=true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,readFrame_fixedEval,addressOpFits,addressOp,NatState.ofWords,hpub,ft,fm,fc,fn,fb,fo,fr,fh,
      h0,h1,h2,h3,h4,h5,h6,
      fs _ _ _ (by decide : (0 : Word 8).val ≤ 92),fs _ _ _ (by decide : (15 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (14 : Word 8).val ≤ 92),fs _ _ _ (by decide : (72 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (87 : Word 8).val ≤ 92),fs _ _ _ (by decide : (7 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (92 : Word 8).val ≤ 92),fs _ _ _ (by decide : (89 : Word 8).val ≤ 92),controlWord]
    have := room.frame
    have := room.control
    have := room.sorted
    have := room.offsets
    have hw : 0 < w := by by_contra! z; have := Nat.eq_zero_of_le_zero z; subst w; norm_num at *
    have hpow := Nat.one_lt_pow (by omega : w ≠ 0) (by decide : 1 < 2)
    omega
  apply (setup.runFixed pub mac s m safe).mono le_rfl
  rintro z rfl
  constructor
  · intro r hr
    rcases r with ⟨r,hr'⟩
    change r < 20 at hr
    interval_cases r <;> simp (config := {decide:=true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
      readFrame_fixedEval,controlEval,NatState.ofWords,addressOp,Layout.regValue,hpub,ft,fm,fc,fn,fb,fo,fr,fh,h0,h1,h2,h3,h4,h5,h6,h7]
  · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,controlEval,NatState.ofWords]

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskOwnership
section
/-! # Compact local task ordinals and the full set of owned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open scoped Classical

variable (l : Layout) (mem : ℕ → ℕ)

/-- Global cells owned by the executing team. -/
abbrev Owned := {c : Fin l.cells // l.owner mem c.val=l.team}

/-- Map a global owned cell to its native local task-table position. -/
noncomputable def ownedOrder : Owned l mem ≃ Fin (l.before mem l.cells) :=
  let f (c : Owned l mem) : Fin (l.before mem l.cells) :=
    ⟨l.before mem c.val.val,l.before_strict mem c.val.isLt c.property⟩
  Equiv.ofBijective f ⟨by
    intro a b h
    have he : l.before mem a.val.val = l.before mem b.val.val := congrArg Fin.val h
    apply Subtype.ext; apply Fin.ext
    rcases lt_trichotomy a.val.val b.val.val with h|h|h
    · have := l.before_strict mem h a.property; omega
    · exact h
    · have := l.before_strict mem h b.property; omega,
    by intro j; obtain ⟨c,hc,ho,hj⟩ := l.before_surjective mem j.isLt; exact ⟨⟨⟨c,hc⟩,ho⟩,Fin.ext hj⟩⟩

/-- The global cell referred to by a task of the compact local scan. -/
noncomputable def globalCell (j : ℕ) : ℕ :=
  if h : j < l.before mem l.cells then ((ownedOrder l mem).symm ⟨j,h⟩).val.val else 0

/-- Within the true table each decoded cell is owned and has precisely the requested local ordinal. -/
theorem global_spec {j : ℕ} (hj : j < l.before mem l.cells) :
    globalCell l mem j < l.cells ∧ l.owner mem (globalCell l mem j)=l.team ∧
      l.before mem (globalCell l mem j)=j := by
  rw [globalCell,dite_eq_left hj]
  let u := (ownedOrder l mem).symm ⟨j,hj⟩
  exact ⟨u.val.isLt,u.property,congrArg Fin.val ((ownedOrder l mem).apply_symm_apply ⟨j,hj⟩)⟩

/-- Every owned global cell points back to its unique emitted task row. -/
theorem global_at {c : ℕ} (hc : c < l.cells) (ho : l.owner mem c=l.team) :
    globalCell l mem (l.before mem c)=c := by
  let u : Owned l mem := ⟨⟨c,hc⟩,ho⟩
  rw [globalCell,dite_eq_left (l.before_strict mem hc ho)]
  exact congrArg (fun v : Owned l mem => v.val.val) ((ownedOrder l mem).symm_apply_apply u)

/-- Exact per-team work, data lengths, or other additive charges reindexed by global owner. -/
theorem sum_owned {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    (∑ j : Fin (l.before mem l.cells), f (globalCell l mem j.val)) =
      ∑ c : Fin l.cells, if l.owner mem c.val=l.team then f c.val else 0 := by
  rw [← (ownedOrder l mem).sum_comp]
  have he (u : Owned l mem) : globalCell l mem ((ownedOrder l mem) u).val = u.val.val :=
    global_at l mem u.val.isLt u.property
  simp only [he]
  rw [← Finset.sum_filter,Finset.sum_subtype (p := fun c : Fin l.cells => l.owner mem c.val=l.team) _
    (fun _ => by simp) (fun c => f c.val)]

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskStep
section
/-! # Native memory stores and the ownership branch of one cell task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM Packing.Directory.ISA

private theorem pushEval (rs : List Reg) (pub : Arg → ℕ) (z : NatState) (a : ℕ)
    (one : z.reg 1=1) (ptr : z.reg 20=a) (apart : ∀ r ∈ rs, r ≠ 20) :
    (pushWords rs).fixedEval pub z =
      ⟨Function.update z.reg 20 (a+rs.length),putNat z.mem a (rs.map z.reg)⟩ := by
  induction rs generalizing a z with
  | nil =>
    simp only [pushWords,Code.fixedEval,Code.evalNat,List.length_nil,Nat.add_zero,List.map_nil,putNat,← ptr,
      Function.update_eq_self]
  | cons r rs ih =>
    let z' : NatState := ⟨Function.update z.reg 20 (a+1),Function.update z.mem a (z.reg r)⟩
    have hmap : rs.map z'.reg = rs.map z.reg := by
      apply List.map_congr_left
      intro v hv
      exact Function.update_of_ne (apart v (List.mem_cons_of_mem r hv)) ..
    have h := ih z' (a+1) (by simp [z',one]) (by simp [z'])
      (fun v hv => apart v (List.mem_cons_of_mem _ hv))
    rw [hmap] at h
    simp only [pushWords,Code.fixedEval,Code.evalNat,addressOp,one,ptr,List.length_cons,List.map_cons,putNat]
    simpa only [z',Function.update_idem,Nat.add_right_comm a 1 rs.length,Nat.add_assoc] using h

private theorem pushSafe (rs : List Reg) (pub : Arg → ℕ) (z : NatState) (w : ℕ)
    (one : z.reg 1=1) (room : z.reg 20+rs.length < 2^w) : (pushWords rs).fixedSafe w pub z := by
  induction rs generalizing z with
  | nil => trivial
  | cons r rs ih =>
    let z' : NatState := ⟨Function.update z.reg 20 (z.reg 20+1),Function.update z.mem (z.reg 20) (z.reg r)⟩
    have h := ih z' (by simp [z',one]) (by simpa [z',Nat.add_assoc,Nat.add_comm 1] using room)
    simp only [pushWords,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,Code.evalNat,addressOp,addressOpFits,one,true_and]
    exact ⟨by simp only [List.length_cons] at room; omega,h⟩

private theorem ready_update (l : Layout) (i j k : ℕ) (z : NatState) (hr : l.Ready i j z)
    (out : NatState) (ht : ∀ r : Reg, r.val < 20 → r ≠ 18 → r ≠ 19 → out.reg r=z.reg r)
    (hi : out.reg 18=i+1) (hj : out.reg 19=k) : l.Ready (i+1) k out := by
  intro r hh
  by_cases a : r=18
  · subst r
    exact hi
  by_cases b : r=19
  · subst r
    exact hj
  rw [ht r hh a b,hr r hh]
  rcases r with ⟨r,rr⟩
  change r < 20 at hh
  interval_cases r <;> first | rfl | contradiction

private abbrev seven : List Reg := [24,25,26,27,28,29,30]

private def writeOwner (l : Layout) (original : ℕ → ℕ) (i : ℕ) (z : NatState) : NatState :=
  ⟨z.reg,Function.update z.mem (l.call i) (l.owner original i)⟩

private def afterEmit (l : Layout) (original : ℕ → ℕ) (i j : ℕ) (z : NatState) : NatState :=
  let a := l.tasks+7*j
  ⟨Function.update (Function.update z.reg 20 (a+7)) 19 (j+1),putNat z.mem a (l.row original i)⟩

private theorem emit_eval (l : Layout) (original : ℕ → ℕ) (pub : Arg → ℕ)
    (i j : ℕ) (z : NatState) (h : l.Gathered original i j z) (own : l.owner original i=l.team) :
    emit.fixedEval pub z = afterEmit l original i j z := by
  have one : z.reg 1=1 := h.ready 1 (by decide)
  have cursor : z.reg 19=j := h.ready 19 (by decide)
  have push := pushEval seven pub z (l.tasks+7*j) one h.next (by decide)
  rw [show seven.map z.reg = l.row original i from h.fields own] at push
  change (Code.binary .add 19 19 1).fixedEval pub ((pushWords seven).fixedEval pub z) = _
  rw [push]
  simp (config := {decide:=true}) [Code.fixedEval,Code.evalNat,addressOp,afterEmit,seven,one,cursor]

private theorem emit_safe {w : ℕ} (l : Layout) (original : ℕ → ℕ) (pub : Arg → ℕ)
    (i j : ℕ) (z : NatState) (h : l.Gathered original i j z) (fit : l.tasks+7*j+7 < 2^w) :
    emit.fixedSafe w pub z := by
  have one : z.reg 1=1 := h.ready 1 (by decide)
  have cursor : z.reg 19=j := h.ready 19 (by decide)
  have push := pushEval seven pub z (l.tasks+7*j) one h.next (by decide)
  change (pushWords seven).fixedSafe w pub z ∧
    (Code.binary .add 19 19 1).fixedSafe w pub ((pushWords seven).fixedEval pub z)
  refine ⟨pushSafe seven pub z w one (by change z.reg 20+7 < _; rwa [h.next]),?_⟩
  rw [push]
  simp (config := {decide:=true}) [Code.fixedSafe,Code.safeReadOnly,addressOpFits,one,cursor]
  omega

private theorem commit_effect {w : ℕ} (l : Layout) (original : ℕ → ℕ) (room : l.Room original w)
    (pub : Arg → ℕ) (i : ℕ) (hi : i < l.cells) (z : NatState)
    (hg : l.Gathered original i (l.before original i) z) (hm : z.mem=l.image original i) :
    commitRow.fixedSafe w pub z ∧
    l.Ready (i+1) (l.before original (i+1)) (commitRow.fixedEval pub z) ∧
    (commitRow.fixedEval pub z).mem=l.image original (i+1) := by
  let j := l.before original i
  let u := writeOwner l original i z
  have hu : (Code.store 30 21).fixedEval pub z = u := by simp only [Code.fixedEval,hg.call,hg.owner,u,writeOwner]
  have gu : l.Gathered original i j u := ⟨hg.ready,hg.next,hg.owner,hg.fields,hg.call⟩
  let branch : Code := .ifEq 21 4 emit .nop
  let v := branch.fixedEval pub u
  have own : u.reg 21=l.owner original i := hg.owner
  have team : u.reg 4=l.team := hg.ready 4 (by decide)
  have idx : u.reg 18=i := hg.ready 18 (by decide)
  have cur : u.reg 19=j := hg.ready 19 (by decide)
  have one : u.reg 1=1 := hg.ready 1 (by decide)
  have ev : v = if l.owner original i=l.team then afterEmit l original i j u else u := by
    change (if u.reg 21=u.reg 4 then emit.fixedEval pub u else (Code.nop.fixedEval pub u)) = _
    rw [own,team]
    split
    · exact emit_eval l original pub i j u gu (by assumption)
    · rfl
  have hj := l.before_le original i
  have fits : l.tasks+7*j+7 < 2^w := by change l.tasks+7*l.before original i+7 < _; have := room.tasks; omega
  have sb : branch.fixedSafe w pub u := by
    change (if u.reg 21=u.reg 4 then emit.fixedSafe w pub u else Code.nop.fixedSafe w pub u)
    rw [own,team]; split
    · exact emit_safe l original pub i j u gu fits
    · trivial
  have keep (r : Reg) (h19 : r ≠ 19) (h20 : r ≠ 20) : v.reg r=u.reg r := by
    rw [ev]
    split <;> simp [afterEmit,h19,h20]
  have idx' := (keep 18 (by decide) (by decide)).trans idx
  have one' := (keep 1 (by decide) (by decide)).trans one
  have last : v.reg 19=l.before original (i+1) := by
    rw [ev,Layout.before]
    split <;> simp [afterEmit,cur,j]
  have mv : v.mem=l.image original (i+1) := by
    rw [ev,Layout.image]
    split <;> simp [afterEmit,u,writeOwner,hm,j]
  have fin : commitRow.fixedEval pub z = ⟨Function.update v.reg 18 (i+1),v.mem⟩ := by
    change (Code.binary .add 18 18 1).fixedEval pub
      (branch.fixedEval pub ((Code.store 30 21).fixedEval pub z)) = _
    rw [hu]
    change (Code.binary .add 18 18 1).fixedEval pub v = _
    simp only [Code.fixedEval,Code.evalNat,addressOp,idx',one']
  have safe : commitRow.fixedSafe w pub z := by
    change True ∧ branch.fixedSafe w pub ((Code.store 30 21).fixedEval pub z) ∧
      (Code.binary .add 18 18 1).fixedSafe w pub (branch.fixedEval pub ((Code.store 30 21).fixedEval pub z))
    rw [hu]
    refine ⟨trivial,sb,?_⟩
    change v.reg 18 + v.reg 1 < 2^w
    rw [idx',one']; have := room.calls; omega
  rw [fin]
  refine ⟨safe,ready_update l i j _ u gu.ready _ ?_ ?_ ?_,mv⟩
  · intro r rr h18 h19
    have h20 : r ≠ 20 := fun e => by subst r; exact (by decide : ¬ (20 : Reg).val < 20) rr
    exact (Function.update_of_ne h18 ..).trans (keep r h19 h20)
  · change Function.update v.reg (18 : Reg) (i+1) 18 = i+1
    simp
  · change Function.update v.reg (18 : Reg) (i+1) 19 = l.before original (i+1)
    rw [Function.update_of_ne (by decide : (19 : Reg) ≠ 18)]
    exact last

/-- One actual iteration writes the public owner and conditionally adds one typed task.
Only source addresses of the current cell need to agree with the original memory. -/
theorem body_step {w : ℕ} (l : Layout) (original : ℕ → ℕ) (room : l.Room original w)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (i : ℕ) (hi : i < l.cells) (s : Bank w) (m : Memory w)
    (hr : l.Ready i (l.before original i) (.ofWords s m)) (hm : readings m = l.image original i) :
    BoundedRun pub mac body s m body.slots (fun z =>
      l.Ready (i+1) (l.before original (i+1)) z ∧ z.mem=l.image original (i+1)) := by
  let j := l.before original i
  let z := NatState.ofWords s m
  have hs : l.Reads original z.mem i := by
    intro a ha; change readings m a=original a
    rw [hm]; exact l.image_input original room hi.le hi ha
  have safe := gather_safe l original room (readings pub) i j z hi (l.before_le original i) hr hs
  have first := (gather.runFixed pub mac s m safe).mono le_rfl (fun out eqn => eqn ▸
    gather_eval l original (readings pub) i j z hr hs)
  apply first.seq
  rintro t mt ⟨hg,hmem⟩
  have h := commit_effect l original room (readings pub) i hi (.ofWords t mt) hg (hmem.trans hm)
  exact (commitRow.runFixed pub mac t mt h.1).mono le_rfl (fun out eqn => eqn ▸ h.2)

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportOrder
section
/-! # The native report row order is the filtered list of global cell numbers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

variable (l : Layout) (mem : ℕ → ℕ)

/-- At each global cursor the compact rows already filled are exactly the
owned cells below that cursor, in increasing order. -/
theorem globalCell_prefix (c : ℕ) (hc : c ≤ l.cells) :
    (List.ofFn fun i : Fin (l.before mem c) => globalCell l mem i.val) =
      (List.range c).filter fun a => decide (l.owner mem a=l.team) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have before := ih (Nat.le_of_succ_le hc)
    rw [List.range_succ,List.filter_append]
    by_cases owned : l.owner mem c=l.team
    · have extend : l.before mem (c+1)=l.before mem c+1 := by simp only [Layout.before,ite_eq_left owned]
      simp only [extend,List.ofFn_succ',Fin.val_cast,Fin.val_castSucc,Fin.val_last,List.concat_eq_append]
      rw [before,global_at l mem hc owned]
      simp [owned]
    · simp [Layout.before,owned,before]

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end
