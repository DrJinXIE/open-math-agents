-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0266x0
import OAI.Fused.B0241

-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterCache
section
/-! # Resolving physical label, ordinal, metadata and endpoint pointers on an owned live row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Native cache fill after the owner check. Registers 15 through 22 are the exact
per-cable ABI for the inner bit copy. -/
def cache (side : Bool) : Code := .block [
  .constant 21 (if side then 1 else 0),
  .binary .add 36 6 31,.load 36 36,.binary .add 37 6 32,.load 37 37,
  .binary .mul 16 36 7,.binary .add 16 16 37,.binary .add 37 8 13,.load 17 37,
  .binary .mul 37 3 16,.binary .add 37 11 37,.load 18 37,.binary .add 37 37 1,.load 19 37,
  .binary .add 37 37 1,.load 20 37,.binary .add 34 34 1,.load 22 34,
  .binary .mul 37 2 13,.binary .add 37 10 37,.binary .add 37 37 21,.load 37 37,.binary .add 22 22 37]

set_option maxHeartbeats 2000000 in
/-- Execute all address calculations and reads of the native scatter ABI on the actual input rows. -/
theorem run_cache {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count) (side : Bool)
    (s : Bank w) (m : Memory w) (h : Owner l before i side (.ofWords s m))
    (frozen : l.Frozen before (readings m)) (owned : l.Owned before i side) :
    BoundedRun pub macros (cache side) s m (cache side).slots (fun z => l.Ready z ∧ z.reg 13 = i ∧
      (l.cached before i side).Ready z ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  have r0 : z.reg 0 = 0 := h.ready 0 (by decide)
  have r1 : z.reg 1 = 1 := h.ready 1 (by decide)
  have r2 : z.reg 2 = 2 := h.ready 2 (by decide)
  have r3 : z.reg 3 = 3 := h.ready 3 (by decide)
  have r6 : z.reg 6 = l.labels := h.ready 6 (by decide)
  have r7 : z.reg 7 = l.alphabet := h.ready 7 (by decide)
  have r8 : z.reg 8 = l.ordinals := h.ready 8 (by decide)
  have r10 : z.reg 10 = l.relative := h.ready 10 (by decide)
  have r11 : z.reg 11 = l.pairs := h.ready 11 (by decide)
  have r12 : z.reg 12 = l.singles := h.ready 12 (by decide)
  have r13 : z.reg 13 = i := h.index
  have r15 : z.reg 15 = l.width before i := h.fields.1
  have r24 : z.reg 24 = l.packets := h.ready 24 (by decide)
  have r25 : z.reg 25 = l.blocks := h.ready 25 (by decide)
  have r26 : z.reg 26 = l.bc := h.ready 26 (by decide)
  have r27 : z.reg 27 = l.bankWidth := h.ready 27 (by decide)
  have r28 : z.reg 28 = l.selectorWidth := h.ready 28 (by decide)
  have r31 : z.reg 31 = l.cell before i false := h.fields.2.1
  have r32 : z.reg 32 = l.cell before i true := h.fields.2.2
  have r34 : z.reg 34 = l.cells+2*l.cell before i side := h.pointer
  have rd (a : ℕ) (ha : a ∈ l.rowReads before i side) : z.mem a = before a := frozen.read hi side a ha
  have ha := fit.rowFit i hi side owned
  let a := l.pairs + 3*l.key before i
  let s0 := l.labels+l.cell before i false
  let s1 := l.labels+l.cell before i true
  let e0 := l.cells+2*l.cell before i side+1
  let e1 := l.relative+2*i+side.toNat
  have rs0 := rd s0 (by simp [Layout.rowReads,s0])
  have rs1 := rd s1 (by simp [Layout.rowReads,s1])
  have rord := rd (l.ordinals+i) (by simp [Layout.rowReads])
  have ra := rd a (by simp [Layout.rowReads,a])
  have rb := rd (a+1) (by simp [Layout.rowReads,a])
  have rc := rd (a+1+1) (by simp [Layout.rowReads,a,Nat.add_assoc])
  have re0 := rd e0 (by simp [Layout.rowReads,e0])
  have re1 := rd e1 (by simp [Layout.rowReads,e1])
  have ka : before s0*l.alphabet+before s1 = l.key before i := rfl
  have a0 := ha s0 (by simp [Layout.rowReads,s0])
  have a1 := ha s1 (by simp [Layout.rowReads,s1])
  have ao := ha (l.ordinals+i) (by simp [Layout.rowReads])
  have ab := ha (a+2) (by simp [Layout.rowReads,a])
  have ae0 := ha e0 (by simp [Layout.rowReads,e0])
  have ae1 := ha e1 (by simp [Layout.rowReads,e1])
  have adest : before e0 + before e1 < 2^w := by
    have hh := fit.destFit i hi side owned
    change before e0 + before e1 + _ ≤ 2^w at hh
    have hpos := owned.1
    omega
  have sf : (if side then (1 : Word 8) else 0).val = side.toNat := by cases side <;> rfl
  have spos : side.toNat < 2^w := (Bool.toNat_le side).trans_lt (by have := (s 3).isLt; change (s 3).val = 3 at r3; omega)
  dsimp only [s0,s1,a,e0,e1] at rs0 rs1 re0 re1 ka ra rb rc adest
  have safe : (cache side).fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [cache,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,r1,r2,r3,r6,r7,r8,r10,r11,r13,r31,r32,r34,sf,spos,
      rs0,rs1,ka,re0,re1,adest]
    dsimp only [s0,s1,a,e0,e1] at *
    omega
  have run := keep_directory ((cache side).runFixed pub macros s m safe) (by cases side <;> decide) h.ready h.index
  apply run.mono le_rfl
  rintro _ ⟨hr,hi',rfl⟩
  refine ⟨hr,hi',?_,?_⟩
  · change BitFields.Ready (l.cached before i side) ((cache side).fixedEval (readings pub) z)
    simp (config := {decide := true}) [cache,Code.block,Code.fixedEval,Code.evalNat,addressOp,BitFields.Ready,
      BitFields.read,Layout.cached,Layout.dest,r0,r1,r2,r3,r6,r7,r8,r10,r11,r12,r13,r15,r24,r25,r26,r27,r28,
      r31,r32,r34,sf,rs0,rs1,ka,rord,ra,rb,rc,re0,re1]
  · simp [cache,Code.block,Code.fixedEval,NatState.ofWords]

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterEnd
section
/-! # Skipping empty, internal and nonowned cable intervals before the bit traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The two directory comparisons and the owner test precede the physical bit loop. -/
def visit (side : Bool) : Code := .seq readRow (.ifEq 15 0 .nop (.ifEq 31 32 .nop
  (.seq (readOwner side) (.ifEq 35 29 (.seq (cache side) scatterBits) .nop))))

/-- Constant upper bound for reading one endpoint, with no contribution from its bit span. -/
def visitOverhead (side : Bool) := readRow.slots+(readOwner side).slots+(cache side).slots+6

private theorem branch {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {a b : Code} {s : Bank w} {m : Memory w} {ticks : ℕ} {P : NatState → Prop} (x y : Reg)
    (h : BoundedRun pub macros (if s x = s y then a else b) s m ticks P) :
    BoundedRun pub macros (.ifEq x y a b) s m (1+ticks) P := by
  obtain ⟨es,t,mt,r,hc,hp⟩ := h
  exact ⟨_,t,mt,Runs.ifEq r, (show 1+traceCost es ≤ 1+ticks from Nat.add_le_add_left hc 1),hp⟩

private def Restored (l : Layout) (before mem : ℕ → ℕ) (i : ℕ) (side : Bool) (z : NatState) : Prop :=
  l.Ready z ∧ z.reg 13 = i ∧ z.mem = l.copyEnd before mem i side

private theorem inactive {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before mem : ℕ → ℕ) (i : ℕ) (side : Bool) (s : Bank w) (m : Memory w)
    (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i) (hm : readings m = mem)
    (hn : ¬l.Owned before i side) {ticks : ℕ} (room : 1 ≤ ticks) :
    BoundedRun pub macros .nop s m ticks (Restored l before mem i side) := by
  apply ((Code.nop).runFixed pub macros s m trivial).mono room
  rintro _ rfl
  refine ⟨ready,idx,?_⟩
  change readings m = _
  funext a
  simp [Layout.copyEnd,hn,hm]

private theorem owned_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before mem : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count) (side : Bool)
    (s : Bank w) (m : Memory w) (owner : Owner l before i side (.ofWords s m))
    (hm : readings m = mem) (frozen : l.Frozen before mem) (yes : l.Owned before i side) :
    BoundedRun pub macros (.seq (cache side) scatterBits) s m
      ((cache side).slots+(2+l.bits before i side*(scatterStep.slots+1))) (Restored l before mem i side) := by
  have fr : l.Frozen before (readings m) := hm.symm ▸ frozen
  have c := run_cache pub macros l before fit hi side s m owner fr yes
  apply c.seq
  intro u mu hu
  let f := l.cached before i side
  have sep (j : ℕ) (hj : j < f.width) := fit.source_outside hi yes j hj
  have inner := run_scatterBits pub macros f (fit.cached hi yes) sep u mu hu.2.2.1
  apply inner.mono (by simp [Layout.bits,yes,f,Layout.cached])
  rintro z ⟨kept,_,hz⟩
  refine ⟨fun j hj => (kept j (by omega) (by intro e; subst j; norm_num at hj)).trans (hu.1 j hj),
    (kept 13 (by decide) (by decide)).trans hu.2.1,?_⟩
  have he : readings mu = mem := (show readings mu = readings m from hu.2.2.2).trans hm
  exact hz.trans ((congrArg (fun m' => f.image m' f.width) he).trans (frozen.image_eq hi yes))

/-- One physical endpoint requires bounded metadata time and one constant-cost bit copy per
owned bit. Internal cables, padding rows and foreign cells incur only metadata time. -/
theorem run_visit {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count) (side : Bool)
    (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i)
    (frozen : l.Frozen before (readings m)) :
    BoundedRun pub macros (visit side) s m (visitOverhead side+l.bits before i side*(scatterStep.slots+1))
      (fun z => l.Ready z ∧ z.reg 13 = i ∧ z.mem = l.copyEnd before (readings m) i side) := by
  let P := Restored l before (readings m) i side
  let ticks := (cache side).slots+(2+l.bits before i side*(scatterStep.slots+1))
  let go := Code.seq (readOwner side) (.ifEq 35 29 (.seq (cache side) scatterBits) .nop)
  let live := Code.ifEq 31 32 .nop go
  let tail := Code.ifEq 15 0 .nop live
  have run := (run_readRow pub macros l before fit hi s m ready idx frozen).seq
    (b := tail) (t := 1+(1+((readOwner side).slots+(1+ticks)))) (Q := P) (fun u mu hh => by
      have h0 : (u 0).val = 0 := hh.1.ready 0 (by decide)
      have hmem : readings mu = readings m := hh.2
      have fr : l.Frozen before (readings mu) := hmem.symm ▸ frozen
      have width : (u 15).val = l.width before i := hh.1.fields.1
      have src : (u 31).val = l.cell before i false := hh.1.fields.2.1
      have dst : (u 32).val = l.cell before i true := hh.1.fields.2.2
      apply branch 15 0
      by_cases empty : l.width before i = 0
      · rw [ite_eq_left (Fin.ext (width.trans (empty.trans h0.symm)))]
        exact inactive pub macros l before (readings m) i side u mu hh.1.ready hh.1.index hmem
          (fun ho => ho.1 empty) (by omega)
      · rw [ite_eq_right (fun e => empty (width.symm.trans ((congrArg Fin.val e).trans h0)))]
        apply branch 31 32
        by_cases coloc : l.cell before i false = l.cell before i true
        · rw [ite_eq_left (Fin.ext (src.trans (coloc.trans dst.symm)))]
          exact inactive pub macros l before (readings m) i side u mu hh.1.ready hh.1.index hmem
            (fun ho => ho.2.1 coloc) (by omega)
        · rw [ite_eq_right (fun e => coloc (src.symm.trans ((congrArg Fin.val e).trans dst)))]
          apply (run_readOwner pub macros l before fit hi side u mu hh.1 fr empty coloc).seq
          intro v mv hv
          have hmem' : readings mv = readings m := (show readings mv = readings mu from hv.2).trans hmem
          have howner : (v 35).val = l.owner before i side := hv.1.owner
          have hteam : (v 29).val = l.team := hv.1.ready 29 (by decide)
          apply branch 35 29
          by_cases owner : l.owner before i side = l.team
          · rw [ite_eq_left (Fin.ext (howner.trans (owner.trans hteam.symm)))]
            exact owned_run pub macros l before (readings m) fit hi side v mv hv.1 hmem' frozen ⟨empty,coloc,owner⟩
          · rw [ite_eq_right (fun e => owner (howner.symm.trans ((congrArg Fin.val e).trans hteam)))]
            exact inactive pub macros l before (readings m) i side v mv hv.1.ready hv.1.index hmem'
              (fun h => owner h.2.2) (by dsimp [ticks]; omega))
  apply run.mono _ fun _ => id
  dsimp [ticks,visitOverhead]
  omega

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterVisit
section
/-! # Visiting both physical endpoints of one crossing cable in public row order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Both physical endpoint visits, followed by advancing the public cable cursor. -/
def rowStep : Code := .seq (visit false) (.seq (visit true) (.binary .add 13 13 1))

/-- Fixed metadata budget of a two-sided row visit. -/
def rowOverhead := visitOverhead false + visitOverhead true + 1

/-- Upper clock for a single cable, charging a bit copy only at its owned live endpoints. -/
def rowTicks (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  rowOverhead + (l.bits m i false + l.bits m i true)*(scatterStep.slots+1)

/-- Execute both ends of one real cable. All setup registers and future input words survive;
only the cable's actual external intervals on this team receive their decoded source bits. -/
theorem run_rowStep {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count)
    (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i)
    (frozen : l.Frozen before (readings m)) :
    BoundedRun pub macros rowStep s m (rowTicks l before i) (fun z => l.Ready z ∧ z.reg 13 = i+1 ∧
      z.mem = l.copyEnd before (l.copyEnd before (readings m) i false) i true) := by
  let result := l.copyEnd before (l.copyEnd before (readings m) i false) i true
  have end1 := run_visit pub macros l before fit hi false s m ready idx frozen
  have both := end1.seq (b := .seq (visit true) (.binary .add 13 13 1))
    (t := visitOverhead true+l.bits before i true*(scatterStep.slots+1)+1)
    (Q := fun z => l.Ready z ∧ z.reg 13 = i+1 ∧ z.mem = result) (fun u mu h1 => by
      have hm : readings mu = l.copyEnd before (readings m) i false := h1.2.2
      have fr := frozen.copyEnd fit hi false
      apply (run_visit pub macros l before fit hi true u mu h1.1 h1.2.1 (hm.symm ▸ fr)).seq
      intro v mv h2
      have r1 : (v 1).val = 1 := h2.1 1 (by decide)
      have r13 : (v 13).val = i := h2.2.1
      have inc : i+1 < 2^w := by have := fit.countFit; omega
      have c := (Code.binary .add 13 13 1).runFixed pub macros v mv (by
        simpa only [Code.fixedSafe,Code.safeReadOnly,NatState.ofWords,readings,r1,r13,addressOpFits] using inc)
      apply c.mono le_rfl
      rintro _ rfl
      refine ⟨?_,?_,?_⟩
      · intro j hj
        have hj' : j ≠ 13 := by intro he; subst j; norm_num at hj
        simpa only [Code.fixedEval,Code.evalNat,Function.update_of_ne hj'] using h2.1 j hj
      · simp (config := {decide := true}) [Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,readings,r13,r1]
      · exact h2.2.2.trans (congrArg (fun mem => l.copyEnd before mem i true) hm))
  apply both.mono _ fun _ => id
  dsimp [rowTicks,rowOverhead]
  rw [Nat.add_mul]
  omega

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end
