-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0297x0
import OAI.Fused.B0296
import OAI.Fused.B0211
import OAI.Fused.B0309x0
import OAI.Fused.B0222
import OAI.Fused.B0254
import OAI.Fused.B0261x0

-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedVertexEmit
section
/-! # Validating and emitting one team-owned packet's vertex references

The callback reads the selected term from the packet bank, inserts the
group bit in every local vertex rank, writes three-word references, and
advances the output cursor by the exact number of words written.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.VertexIndex VPVNP.BurstRAM

/-- Copy the persistent group, coordinate, dimension and output cursor to
the scratch inputs of the half-cube writer. -/
def moveShape : Code := .block [.copy 39 3,.copy 40 4,.copy 48 5,.copy 47 7]

/-- Advance the directory cursor by three words for each vertex just written. -/
def advanceDirectory : Code := .block [
  .constant 50 3, .binary .mul 50 50 46, .binary .add 7 7 50]

/-- Prepare and write the half-cube once its selector has passed validation. -/
def emitDecoded : Code := .seq moveShape (.seq prepareShape (.seq pass advanceDirectory))

/-- Full native callback for an owned packet, beginning with its actual bit prefix. -/
def emitPacket : Code := .seq SelectorRead.reader emitDecoded

/-- Tick allowance including selector validation, shape, all three stores per
vertex, and the final cursor advance. -/
def emitPacketCost (n width : ℕ) : ℕ :=
  SelectorRead.init.slots+width*(SelectorRead.step.slots+1)+1+(requireLt 43 42).slots +
    (4+(shapeSetup.slots+n*(shapeBody.slots+1)+1+(15*2^n+5+3)))

variable {w n d blocks : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem advance_run (s : Bank w) (m : Memory w) {out count : ℕ}
    (cursor : readings s 7 = out) (len : readings s 46 = count) (small : 3 < 2^w)
    (fit : out+3*count < 2^w) :
    BoundedRun pub macros advanceDirectory s m 3 (fun z => z.reg 7 = out+3*count ∧ z.mem = readings m) := by
  have prod : 3*count < 2^w := by omega
  have safe : advanceDirectory.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [advanceDirectory,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,Code.evalNat,addressOp,addressOpFits,NatState.ofWords,small,len,cursor,prod,fit]
  apply (advanceDirectory.runFixed pub macros s m safe).mono (by decide)
  intro z hz
  subst z
  simp (config := {decide := true}) [advanceDirectory,Code.block,Code.fixedEval,Code.evalNat,addressOp,
    NatState.ofWords,len,cursor]

private theorem decoded_run (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (s : Bank w) (m : Memory w) {bank out sel : ℕ}
    (upper : readings s 15 = (p.1.1 i).val.2.val) (ori : readings s 25 = p.1.2.toNat)
    (group : readings s 3 = (groupSymbol p i high).val) (coord : readings s 4 = i.val)
    (dim : readings s 5 = n) (base : readings s 24 = bank) (cursor : readings s 7 = out)
    (term : readings s 43 = sel) (fit : out+3*2^n < 2^w)
    (indices : 2^(n+1) ≤ 2^w) (small : 3 < 2^w) :
    BoundedRun pub macros emitDecoded s m
      (4+(shapeSetup.slots+n*(shapeBody.slots+1)+1+(15*2^n+5+3))) fun z =>
      z.reg 7 = out+3*2^n ∧
      z.mem = image out bank sel (2^i.val) (ownerBit i p.1.2 high).toNat (readings m) (2^n) := by
  have safe : moveShape.fixedSafe w (readings pub) (.ofWords s m) := by simp [moveShape,Code.block,Code.fixedSafe,Code.safeReadOnly]
  apply (moveShape.runFixed pub macros s m safe).seq
  intro u mu hu
  have hl (r : Reg) (hr : r.val < 39) : readings u r = readings s r := by
    exact (congrArg (fun z : NatState => z.reg r) hu).trans
      (moveShape.fixedEval_protected _ _ (by decide) _ hr)
  have data : readings u 39 = readings s 3 ∧ readings u 40 = readings s 4 ∧
      readings u 48 = readings s 5 ∧ readings u 47 = readings s 7 ∧
      readings u 43 = readings s 43 ∧ readings mu = readings m := by
    change (NatState.ofWords u mu).reg 39 = _ ∧ (NatState.ofWords u mu).reg 40 = _ ∧
      (NatState.ofWords u mu).reg 48 = _ ∧ (NatState.ofWords u mu).reg 47 = _ ∧
      (NatState.ofWords u mu).reg 43 = _ ∧ (NatState.ofWords u mu).mem = _
    rw [hu]
    simp (config := {decide := true}) [moveShape,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords]
  obtain ⟨g,c,e,o,tr,mem⟩ := data
  have cap : 2^n < 2^w := by omega
  have shape := prepareShape_run pub macros p i high u mu ((hl 15 (by decide)).trans upper)
    ((hl 25 (by decide)).trans ori) (g.trans group) (c.trans coord) (e.trans dim) cap (by omega)
  apply shape.seq
  rintro v mv ⟨scale,digit,count,hm,keep,output⟩
  have bank' : (v 24).val = bank := (keep 24 (by decide)).trans ((hl 24 (by decide)).trans base)
  have sel' : (v 43).val = sel := (keep 43 (by decide)).trans (tr.trans term)
  have out' : (v 47).val = out := output.trans (o.trans cursor)
  change readings mv = readings mu at hm
  have run := pass_run pub macros i (ownerBit i p.1.2 high) v mv scale digit count
    (by rw [out']; exact fit.le) indices small
  apply run.seq
  rintro t mt ⟨img,low⟩
  have pointer := (low 7 (by decide)).trans ((keep 7 (by decide)).trans ((hl 7 (by decide)).trans cursor))
  have length := (low 46 (by decide)).trans count
  apply (advance_run t mt pointer length small fit).mono le_rfl
  intro z hz
  rw [bank',sel',out',hm,mem] at img
  exact ⟨hz.1,hz.2.trans img⟩

/-- A genuine returning packet callback exists precisely for a valid selector
prefix. Its memory image records that exact selected term and every vertex
of the incident group, and its output cursor advances by `3 * 2^n`. -/
theorem emitPacket_run (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (s : Bank w) (m : Memory w) {bank out width count : ℕ}
    (upper : readings s 15 = (p.1.1 i).val.2.val) (ori : readings s 25 = p.1.2.toNat)
    (group : readings s 3 = (groupSymbol p i high).val) (coord : readings s 4 = i.val)
    (dim : readings s 5 = n) (base : readings s 24 = bank) (cursor : readings s 7 = out)
    (bits : readings s 41 = width) (choices : readings s 42 = count)
    (word : width ≤ w) (input : bank+width ≤ 2^w) (fit : out+3*2^n < 2^w)
    (indices : 2^(n+1) ≤ 2^w) (small : 3 < 2^w) :
    TestRun pub macros emitPacket s m (emitPacketCost n width)
      (SelectorRead.Valid (readings m) bank width count) fun z =>
        z.reg 7 = out+3*2^n ∧
        z.mem = image out bank (SelectorRead.decoded (readings m) bank width).val
          (2^i.val) (ownerBit i p.1.2 high).toNat (readings m) (2^n) ∧
        (∀ j : Reg, j.val < 24 → j ≠ 7 → z.reg j = readings s j) ∧
        z.reg 41 = width ∧ z.reg 42 = count := by
  let sel := (SelectorRead.decoded (readings m) bank width).val
  let Q (z : NatState) := z.reg 7 = out+3*2^n ∧ z.mem =
    image out bank sel (2^i.val) (ownerBit i p.1.2 high).toNat (readings m) (2^n)
  have r := SelectorRead.reader_run (pub := pub) (mac := macros) s m bank width count base bits choices
    (by omega) word input
  have tail u mu (h : (NatState.ofWords u mu).mem = readings m ∧ readings u 43 = sel ∧
      ∀ j, ¬ SelectorRead.Scratch j → readings u j = readings s j) :
      TestRun pub macros emitDecoded u mu
        (4+(shapeSetup.slots+n*(shapeBody.slots+1)+1+(15*2^n+5+3))) True Q := by
    obtain ⟨mem,rank,keep⟩ := h
    apply ((decoded_run p i high u mu ((keep 15 (by unfold SelectorRead.Scratch; decide)).trans upper)
      ((keep 25 (by unfold SelectorRead.Scratch; decide)).trans ori) ((keep 3 (by unfold SelectorRead.Scratch; decide)).trans group)
      ((keep 4 (by unfold SelectorRead.Scratch; decide)).trans coord) ((keep 5 (by unfold SelectorRead.Scratch; decide)).trans dim)
      ((keep 24 (by unfold SelectorRead.Scratch; decide)).trans base) ((keep 7 (by unfold SelectorRead.Scratch; decide)).trans cursor)
      rank fit indices small).mono le_rfl ?_).asTest (by decide)
    rintro z ⟨hz,himg⟩
    exact ⟨hz,himg.trans (congrArg (fun mm => image out bank sel (2^i.val)
      (ownerBit i p.1.2 high).toNat mm (2^n)) mem)⟩
  have checked := (r.seq tail).mono (Nat.le_refl _)
    (show SelectorRead.Valid (readings m) bank width count ∧ True ↔ SelectorRead.Valid (readings m) bank width count by simp)
    (fun _ (hq : Q _) => hq)
  have preserved : ∀ j : Reg, (j.val < 24 ∧ j ≠ 7 ∨ j = 41 ∨ j = 42) →
      emitPacket.keeps j = true := by decide
  have post {es t mt} (run : Runs pub macros emitPacket s m es t mt) (hq : Q (.ofWords t mt)) :=
    And.intro hq.1 (And.intro hq.2 (And.intro (fun j hj hne =>
      congrArg Fin.val (run.keepsReg (preserved j (.inl ⟨hj,hne⟩)))) (And.intro
      ((congrArg Fin.val (run.keepsReg (preserved 41 (.inr (.inl rfl))))).trans bits)
      ((congrArg Fin.val (run.keepsReg (preserved 42 (.inr (.inr rfl))))).trans choices))))
  constructor
  · intro valid
    obtain ⟨es,t,mt,run,cap,hq⟩ := checked.complete valid
    exact ⟨es,t,mt,run,cap,post run hq⟩
  · intro es t mt run
    obtain ⟨valid,hq⟩ := checked.sound run
    exact ⟨valid,post run hq⟩

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedVertexCallback
section
/-! # Restoring static selector widths inside the owned packet scan

The persistent loop bank carries the selector width and range in registers
8 and 9. Two copies install them for the checked reader before the callback.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.VertexIndex VPVNP.BurstRAM

/-- Copy the preserved selector dimensions to the selector reader's registers. -/
def selectorShape : Code := .seq (.copy 41 8) (.copy 42 9)

/-- Full owned-row callback with the static width and count restored. -/
def vertexCallback : Code := .seq selectorShape emitPacket

/-- Reading, validating and emitting the selected vertices costs two width
copies in addition to the selector-and-writer cost. The output bank starts at
the old cursor, and all persistent words other than the new cursor survive. -/
theorem vertexCallback_run {w n d blocks : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool) (s : Bank w) (m : Memory w)
    {bank out width count : ℕ}
    (upper : readings s 15 = (p.1.1 i).val.2.val) (ori : readings s 25 = p.1.2.toNat)
    (group : readings s 3 = (groupSymbol p i high).val) (coord : readings s 4 = i.val)
    (dim : readings s 5 = n) (base : readings s 24 = bank) (cursor : readings s 7 = out)
    (bits : readings s 8 = width) (choices : readings s 9 = count)
    (word : width ≤ w) (input : bank+width ≤ 2^w) (fit : out+3*2^n < 2^w)
    (indices : 2^(n+1) ≤ 2^w) (small : 3 < 2^w) :
    TestRun pub macros vertexCallback s m (2+emitPacketCost n width)
      (SelectorRead.Valid (readings m) bank width count) fun z =>
        z.reg 7 = out+3*2^n ∧
        z.mem = image out bank (SelectorRead.decoded (readings m) bank width).val
          (2^i.val) (ownerBit i p.1.2 high).toNat (readings m) (2^n) ∧
        ∀ j : Reg, j.val < 24 → j ≠ 7 → z.reg j = readings s j := by
  have init := (selectorShape.runFixed pub macros s m ⟨trivial,trivial⟩).asTest (by decide)
  have tail u mu (h : NatState.ofWords u mu = selectorShape.fixedEval (readings pub) (.ofWords s m)) :
      TestRun pub macros emitPacket u mu (emitPacketCost n width)
        (SelectorRead.Valid (readings m) bank width count) fun z =>
        z.reg 7 = out+3*2^n ∧
        z.mem = image out bank (SelectorRead.decoded (readings m) bank width).val
          (2^i.val) (ownerBit i p.1.2 high).toNat (readings m) (2^n) ∧
        ∀ j : Reg, j.val < 24 → j ≠ 7 → z.reg j = readings s j := by
    have keep j (hj : j.val < 41) : readings u j = readings s j :=
      (congrArg (fun z : NatState => z.reg j) h).trans (selectorShape.fixedEval_protected _ _ (by decide) j hj)
    have data : (NatState.ofWords u mu).reg 41 = width ∧ (NatState.ofWords u mu).reg 42 = count ∧
        (NatState.ofWords u mu).mem = readings m := by
      rw [h]
      simp (config := {decide := true}) [selectorShape,Code.fixedEval,Code.evalNat,NatState.ofWords,bits,choices]
    have hm : readings mu = readings m := data.2.2
    have run := emitPacket_run (pub := pub) (macros := macros) p i high u mu ((keep 15 (by decide)).trans upper)
      ((keep 25 (by decide)).trans ori) ((keep 3 (by decide)).trans group)
      ((keep 4 (by decide)).trans coord) ((keep 5 (by decide)).trans dim)
      ((keep 24 (by decide)).trans base) ((keep 7 (by decide)).trans cursor)
      data.1 data.2.1 word input fit indices small
    apply run.mono le_rfl (by rw [hm])
    rintro z ⟨hz,img,stable,_,_⟩
    exact ⟨hz,hm ▸ img,fun j hj hne => (stable j hj hne).trans (keep j (by omega))⟩
  exact (init.seq tail).mono le_rfl (by simp) (fun _ h => h)

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedVertexFold
section
/-! # The packed directory after each owned packet trial

A successful row trial appends exactly one half-cube at the current cursor.
Failed digit trials leave both the cursor and the directory alone. The
resulting initial segment preserves every word below the output bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.Owned Cube.Physical.VertexIndex

variable {n d blocks : ℕ}

/-- Bank address of the actual packet at its globally stable ordinal. -/
def bankAt (base stride : ℕ) (p : Packet n d blocks) := base + packetIndex p * stride

/-- Optional local trial, also defined past the end of the finite counter for
the natural prefix recursion. -/
def packetAtNat (i : Fin (n+1)) (pair : Symbols d) (k : ℕ) : Option (Packet n d blocks) :=
  if hk : k < packetTrials n d blocks then packetTrial i pair ⟨k,hk⟩ else none

/-- Append one packet using the original selector bank and the directory
memory accumulated from earlier packets. -/
def appendPacket (i : Fin (n+1)) (high : Bool) (base stride width : ℕ) (initial : ℕ → ℕ)
    (p : Packet n d blocks) (z : ℕ × (ℕ → ℕ)) : ℕ × (ℕ → ℕ) :=
  let bank := bankAt base stride p
  let selector := (SelectorRead.decoded initial bank width).val
  (z.1+3*2^n, image z.1 bank selector (2^i.val) (ownerBit i p.1.2 high).toNat z.2 (2^n))

/-- Cursor and physical shared memory after the first `k` local row trials. -/
def rowImage (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) : ℕ → ℕ × (ℕ → ℕ)
  | 0 => (out,initial)
  | k+1 =>
    let z := rowImage i pair high base stride width out initial k
    match packetAtNat (blocks := blocks) i pair k with
    | some p => appendPacket i high base stride width initial p z
    | none => z

/-- An owned row's cursor advances monotonically, and the input bank below
the output interval retains all its words. -/
theorem rowImage_frame (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) (k : ℕ) :
    let z := rowImage (blocks := blocks) i pair high base stride width out initial k
    out ≤ z.1 ∧ ∀ addr < out, z.2 addr = initial addr := by
  induction k with
  | zero => exact ⟨le_rfl,fun _ _ => rfl⟩
  | succ k ih =>
    dsimp only at ih ⊢
    rw [rowImage]
    cases h : packetAtNat (blocks := blocks) i pair k with
    | none => exact ih
    | some p =>
      refine ⟨Nat.le_add_right_of_le ih.1, fun a ha => ?_⟩
      exact (image_outside _ _ _ _ _ _ _ a (.inl (ha.trans_le ih.1))).trans (ih.2 a ha)

/-- Addresses past the current append cursor retain the original word. -/
theorem rowImage_above (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) (k : ℕ) :
    let z := rowImage (blocks := blocks) i pair high base stride width out initial k
    ∀ addr, z.1 ≤ addr → z.2 addr = initial addr := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    dsimp only at ih ⊢
    rw [rowImage]
    cases h : packetAtNat (blocks := blocks) i pair k with
    | none => exact ih
    | some p =>
      intro a ha
      exact (image_outside _ _ _ _ _ _ _ a (.inr ha)).trans (ih a ((Nat.le_add_right ..).trans ha))

/-- Once a packet is selected its row order, orientation and global bank address
agree with the arithmetic callback inputs at that counter. -/
theorem selected_fields (i : Fin (n+1)) (pair : Symbols d)
    (t : Fin (packetTrials n d blocks)) (h : packetTrialValid t) :
    let p := (packetRowEquiv i pair ⟨t,h⟩).val
    packetAtNat i pair t.val = some p ∧ p.1.1 i = pair ∧
    p.1.2.toNat = t.val/blocks%2 ∧
    trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val = packetIndex p := by
  refine ⟨by simp [packetAtNat,packetTrial,t.isLt,h],(packetRowEquiv i pair ⟨t,h⟩).property,?_,
    trialPacketIndex_eq i pair ⟨t,h⟩⟩
  change (packetDigits n d blocks t).1.2.toNat = _
  rw [(packetDigits_values t).2.1]
  have hr := Nat.mod_lt (t.val / blocks) (by decide : 0 < 2)
  by_cases he : t.val/blocks%2 = 1
  · simp [he]
  · simp [he]; omega

/-- Selectors in any unchanged prefix have the same validity test and decoded rank. -/
theorem selector_read_congr {x y : ℕ → ℕ} {base width count : ℕ}
    (agree : ∀ j < width, x (base+j) = y (base+j)) :
    SelectorRead.decoded x base width = SelectorRead.decoded y base width ∧
    (SelectorRead.Valid x base width count ↔ SelectorRead.Valid y base width count) := by
  have val : SelectorRead.decoded x base width = SelectorRead.decoded y base width := by
    unfold SelectorRead.decoded
    apply congrArg
    funext j
    rw [agree j.val j.isLt]
  refine ⟨val,?_⟩
  unfold SelectorRead.Valid
  rw [val]
  exact and_congr_left' (forall_congr' fun j => imp_congr_right fun hj => by rw [agree j hj])

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedScatterShape
section
/-! # Reading the selected cube packet and its owner before scattering -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA RoutingISA.OwnedVertex Physical Physical.VertexIndex
open VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

/-- Install the grouping symbol, its coordinate and the half-cube dimension. -/
def loadOwner : Code := .block [.copy 39 3, .copy 40 4, .copy 48 5]

/-- Decode the copied selector and compute the axis and owner keys of the body dispatcher. -/
def decodeOwner : Code := .seq OwnedVertex.selectorShape
  (.seq SelectorRead.reader (.seq loadOwner OwnedVertex.prepareShape))

/-- Cost of reading the selector and preparing the two group keys. -/
def decodeOwnerCost (n width : ℕ) : ℕ :=
  2 + (SelectorRead.init.slots + width * (SelectorRead.step.slots + 1) + 1 + (requireLt 43 42).slots) +
  3 + (shapeSetup.slots + n * (shapeBody.slots + 1) + 1)

/-- Entry words retained by the enclosing owned-row traversal. -/
structure OwnerInput {w n d blocks K h : ℕ} (p : Packet n d blocks) (i : Fin (n+1))
    (high : Bool) (r : Bank w) : Prop where
  /-- Upper endpoint symbol of this strict pair. -/
  upper : readings r 15 = (p.1.1 i).val.2.val
  /-- Orientation of this packet. -/
  orientation : readings r 25 = p.1.2.toNat
  /-- Grouping symbol of the local team. -/
  group : readings r 3 = (groupSymbol p i high).val
  /-- Grouping coordinate. -/
  axis : readings r 4 = i.val
  /-- Number of coordinates other than the grouping coordinate. -/
  dim : readings r 5 = n
  /-- Width in bits of the common selector. -/
  bits : readings r 8 = selectorWidth n K h
  /-- Number of valid common selectors. -/
  count : readings r 9 = Fintype.card (Selector n K h)

/-- The registers written by the key-decoding prefix. -/
def decodeScratch : List Reg := [39,40,41,42,43,44,45,46,48,50,51,52,53,54]

variable {w n d blocks K h : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The selector reader and the owner calculation run without altering memory or input cursors.
The three keys are the exact ordinal, coordinate place, and local ownership bit. -/
theorem decodeOwner_run (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (u : Selector n K h) (r : Bank w) (m : Memory w) (base : ℕ)
    (entry : OwnerInput (K := K) (h := h) p i high r) (addr : readings r 24 = base)
    (stored : SelectorRead.Stored (readings m) base u)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : base + selectorWidth n K h ≤ 2^w) :
    ∃ t es, Runs pub mac decodeOwner r m es t m ∧ TraceOK es [] es.length ∧
      traceCost es ≤ decodeOwnerCost n (selectorWidth n K h) ∧
      t 43 = word w (selectorOrder n K h u).val ∧ t 44 = word w (2^i.val) ∧
      t 45 = wordBit w (ownerBit i p.1.2 high) ∧
      ∀ j : Reg, j ∉ decodeScratch → t j = r j := by
  have cube : 2^(n+1) < 2^w := (le_max_right ..).trans_lt fit
  have two : 2 < 2^w := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ n+1)).trans_lt cube
  have half : 2^n < 2^w := (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)).trans_lt cube
  let first := effect false r m OwnedVertex.selectorShape
  have start := effect_runs pub mac false r m OwnedVertex.selectorShape (by decide)
  have hbase : readings first.bank 24 = base := addr
  have hwidth : readings first.bank 41 = selectorWidth n K h := entry.bits
  have hcount : readings first.bank 42 = Fintype.card (Selector n K h) := entry.count
  obtain ⟨es,a,ma,read,costRead,mem,rank,_⟩ := SelectorRead.physical_run
    (pub := pub) (mac := mac) first.bank m base u stored hbase hwidth hcount two room
  have eqMem : ma = m := funext fun j => Fin.ext (congrFun mem j)
  subst ma
  have firstKeep (j : Reg) (hj : j.val < 39) : a j = r j := by
    have k : ∀ j : Reg, j.val < 39 → SelectorRead.reader.keeps j = true ∧
        OwnedVertex.selectorShape.keeps j = true := by decide
    exact (read.keepsReg (k j hj).1).trans (start.keepsReg (k j hj).2)
  let move := effect false a m loadOwner
  have setup := effect_runs pub mac false a m loadOwner (by decide)
  have mu : readings move.bank 15 = (p.1.1 i).val.2.val :=
    (congrArg Fin.val (firstKeep 15 (by decide))).trans entry.upper
  have mo : readings move.bank 25 = p.1.2.toNat :=
    (congrArg Fin.val (firstKeep 25 (by decide))).trans entry.orientation
  have mg : readings move.bank 39 = (groupSymbol p i high).val :=
    (congrArg Fin.val (firstKeep 3 (by decide))).trans entry.group
  have mc : readings move.bank 40 = i.val :=
    (congrArg Fin.val (firstKeep 4 (by decide))).trans entry.axis
  have md : readings move.bank 48 = n :=
    (congrArg Fin.val (firstKeep 5 (by decide))).trans entry.dim
  obtain ⟨fs,t,mt,shape,costShape,place,side,_,mem',_,_⟩ :=
    OwnedVertex.prepareShape_run pub mac p i high move.bank m mu mo mg mc md half two
  have eqMem' : mt = m := funext fun j => Fin.ext (congrFun mem' j)
  subst mt
  let tr := first.trace ++ (es ++ (move.trace ++ fs))
  have run : Runs pub mac decodeOwner r m tr t m := start.seq (read.seq (setup.seq shape))
  have all := run.unsigned_events (by decide)
  have fitWord {v : Word w} {k : ℕ} (eqn : v.val = k) : v = word w k :=
    Fin.ext (eqn.trans (word_val w k (eqn ▸ v.isLt)).symm)
  have rank' : (t 43).val = (selectorOrder n K h u).val :=
    (congrArg Fin.val ((shape.keepsReg (k := 43) (by decide)).trans
      (setup.keepsReg (k := 43) (by decide)))).trans rank
  refine ⟨t,tr,run,⟨rfl,List.flatMap_eq_nil_iff.mpr (fun e he => (all e he).1),fun e he => (all e he).2⟩,
    ?_,fitWord rank',fitWord place,fitWord side,?_⟩
  · have hc₁ : traceCost first.trace = 2 := rfl
    have hc₂ : traceCost move.trace = 3 := rfl
    simp only [tr,traceCost,VPVNP.RAMBuckets.cost_append] at *
    unfold decodeOwnerCost
    omega
  · intro j hj
    exact run.keepsReg ((by decide : ∀ j : Reg, j ∉ decodeScratch → decodeOwner.keeps j = true) j hj)

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedScatterPacket
section
/-! # Native callback scattering one selected packet in the owned-row traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.VertexIndex VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Common, choice-free part of every path through an owned packet. -/
def ownedPrefix (n K h : ℕ) : Code := .seq (copySelectors n K h) decodeOwner

/-- Full native callback at a valid packet trial. -/
def ownedPacket (n b h K s : ℕ) : Code := .seq (ownedPrefix n K h) (scatterPacket n b h K s)

/-- Tick allowance for a packet callback with its actual radix table and reserved rectangle. -/
def ownedPacketCost (n b h K s : ℕ) : ℕ :=
  4 * selectorWidth n K h + 3 + decodeOwnerCost n (selectorWidth n K h) +
  (2 * (Fintype.card (Selector n K h) + (n+1)) + 4 * bodyWidth n b h s + 4)

/-- The physical copy of a selector stores the bits expected by the ordinary reader. -/
theorem selectorImage_stored (m : Memory w) (base : ℕ) (u : Selector n K h) (one : 1 < 2^w) :
    SelectorRead.Stored (readings (image (selectorPositions u) base m)) base u := by
  intro j
  let bit := VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
    (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j
  have hit := image_at (selectorPositions u) base m
    ⟨j.val, by simpa only [selectorPositions,List.length_ofFn] using j.isLt⟩ (b := bit)
    (by simp [bit,selectorPositions,Position.value])
  exact (congrArg Fin.val hit).trans (word_val _ _ (bit.toNat_le.trans_lt one))

/-- The prefix contains neither nondeterministic bits nor private calls. -/
theorem ownedPrefix_deterministic : (ownedPrefix n K h).deterministic = true := by
  have prog (k : ℕ) : (program (List.replicate k .selector)).deterministic = true := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ,program,Code.deterministic,ih,Bool.and_true]
      decide
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide,prog _⟩,by decide⟩

/-- Every valid prefix returns the real selector and owner keys, leaving the two routed
cursors at the end of the selector copy and the beginning of the crossing stream. -/
theorem ownedPrefix_run (src : Set ℕ) (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (u : Selector n K h) (c : Cursor) (r : Bank w) (m : Memory w)
    (entry : OwnerInput (K := K) (h := h) p i high r) (sel : r 36 = word w c.selector)
    (cross : r 37 = word w c.crossing) (addr : readings r 24 = c.dest)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : c.dest + selectorWidth n K h ≤ 2^w)
    (input : Prepared src (selectorPositions u) c m) :
    ∃ t es, Runs pub mac (ownedPrefix n K h) r m es t (image (selectorPositions u) c.dest m) ∧
      TraceOK es [] es.length ∧ traceCost es ≤ 4*selectorWidth n K h+3+decodeOwnerCost n (selectorWidth n K h) ∧
      (advance (selectorPositions u) c).loaded t ∧ t 43 = word w (selectorOrder n K h u).val ∧
      t 44 = word w (2^i.val) ∧ t 45 = wordBit w (ownerBit i p.1.2 high) ∧
      ∀ j : Reg, j.val < 36 → t j = r j := by
  have base : r 24 = word w c.dest :=
    Fin.ext (addr.trans (word_val _ _ (addr ▸ (r 24).isLt)).symm)
  obtain ⟨a,es,copy,copied,cost,loaded,keep⟩ := copySelectors_run pub mac src u c r m sel cross base input
  let bank := image (selectorPositions u) c.dest m
  have one : 1 < 2^w := (Nat.one_le_pow (n+1) 2 (by decide)).trans_lt ((le_max_right ..).trans_lt fit)
  have safe (j : Reg) (hj : j.val < 36) : a j = r j :=
    keep j ((by decide : ∀ j : Reg, j.val < 36 → j ∉ ([36,37,38,59,60] : List Reg)) j hj)
  have owner : OwnerInput (K := K) (h := h) p i high a := by
    rcases entry with ⟨hu,ho,hg,ha,hn,hw,hk⟩
    exact ⟨(congrArg Fin.val (safe 15 (by decide))).trans hu,(congrArg Fin.val (safe 25 (by decide))).trans ho,
      (congrArg Fin.val (safe 3 (by decide))).trans hg,(congrArg Fin.val (safe 4 (by decide))).trans ha,
      (congrArg Fin.val (safe 5 (by decide))).trans hn,(congrArg Fin.val (safe 8 (by decide))).trans hw,
      (congrArg Fin.val (safe 9 (by decide))).trans hk⟩
  obtain ⟨t,fs,decode,clear,budget,key,place,side,frame⟩ := decodeOwner_run
    (pub := pub) (mac := mac) p i high u a bank c.dest owner
    ((congrArg Fin.val (safe 24 (by decide))).trans addr) (selectorImage_stored m c.dest u one) fit room
  have untouched (j : Reg) (hj : j.val < 39 ∨ j = 59) : t j = a j :=
    frame j ((by decide : ∀ j : Reg, j.val < 39 ∨ j = 59 → j ∉ decodeScratch) j hj)
  refine ⟨t,es++fs,copy.seq decode,by simpa using copied.append clear,
    (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost budget),?_,key,place,side,
    fun j hj => (untouched j (.inl (by omega))).trans (safe j hj)⟩
  exact ⟨(untouched 36 (by decide)).trans loaded.1,(untouched 37 (by decide)).trans loaded.2.1,
    (untouched 38 (by decide)).trans loaded.2.2.1,(untouched 59 (by decide)).trans loaded.2.2.2⟩

/-- A complete selected-packet execution produces the prescribed two-stage bank image.
Only locally owned positions consume choices; every other event has positive sign as well.
All low registers survive for the enclosing trial and symbol-row loops. -/
theorem ownedPacket_run (src : Set ℕ) (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (u : Selector n K h) (c : Cursor) (r : Bank w) (m : Memory w)
    (entry : OwnerInput (K := K) (h := h) p i high r) (sel : r 36 = word w c.selector)
    (cross : r 37 = word w c.crossing) (addr : readings r 24 = c.dest)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : c.dest + selectorWidth n K h ≤ 2^w)
    (input : Prepared src (selectorPositions u) c m)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool)
    (body : Prepared src (bodyPositions u i (ownerBit i p.1.2 high) x z) (advance (selectorPositions u) c)
      (image (selectorPositions u) c.dest m)) :
    let ps := bodyPositions u i (ownerBit i p.1.2 high) x z
    let mid := advance (selectorPositions u) c
    ∃ t es, Runs pub mac (ownedPacket n b h K s) r m es t (image ps mid.dest (image (selectorPositions u) c.dest m)) ∧
      TraceOK es ((ps.map Position.digit).flatMap Digit.choices) es.length ∧
      traceCost es ≤ ownedPacketCost n b h K s ∧ (advance ps mid).loaded t ∧
      ∀ j : Reg, j.val < 36 → t j = r j := by
  intro ps mid
  obtain ⟨a,es,pre,clear,hcost,loaded,key,place,side,keep⟩ :=
    ownedPrefix_run (pub := pub) (mac := mac) src p i high u c r m entry sel cross addr fit room input
  obtain ⟨t,fs,run,trace,budget,hfinal,frame⟩ := scatterPacket_run pub mac src u i (ownerBit i p.1.2 high) a
    (image (selectorPositions u) c.dest m) mid loaded key place side fit x z body
  refine ⟨t,es++fs,pre.seq run,by simpa using clear.append trace,
    (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hcost budget),hfinal,?_⟩
  intro j hj
  exact (frame j ((by decide : ∀ j : Reg, j.val < 36 → j ∉ ([36,37,38,58,60] : List Reg)) j hj)).trans (keep j hj)

/-- Given its deterministic prefix, every native return has precisely the digit realization
of the dispatched owner, including the exact chronology of the prefix and the digit actions. -/
theorem ownedPacket_iff {u : Selector n K h} {i : Fin (n+1)} {owner : Bool} {r a : Bank w}
    {m ma : Memory w} {pre} (preRun : Runs pub mac (ownedPrefix n K h) r m pre a ma)
    (one : a 59 = 1) (key : a 43 = word w (selectorOrder n K h u).val)
    (place : a 44 = word w (2^i.val)) (side : a 45 = wordBit w owner)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w) {es t mt} :
    Runs pub mac (ownedPacket n b h K s) r m es t mt ↔
      ∃ ds : List Digit, ds.map Digit.mode = bodyModes b s u i owner ∧
        let e := result ds (Function.update a (58 : Reg) 0) ma
        es = pre ++ (List.replicate (dispatchTicks (selectorOrder n K h u) i owner) (tick w) ++ e.trace) ∧
          t = e.bank ∧ mt = e.mem := by
  constructor
  · intro whole
    obtain ⟨ls,fs,y,my,htr,head,tail⟩ := Runs.seq_iff.mp whole
    obtain ⟨rfl,rfl,rfl⟩ := head.unique_of_deterministic ownedPrefix_deterministic preRun
    obtain ⟨ds,modes,ht,bank,mem⟩ := (scatterPacket_iff u i owner _ _ one key place side fit).mp tail
    exact ⟨ds,modes,htr.trans (congrArg (_ ++ ·) ht),bank,mem⟩
  · rintro ⟨ds,modes,rfl,rfl,rfl⟩
    exact preRun.seq ((scatterPacket_iff u i owner _ _ one key place side fit).mpr ⟨ds,modes,rfl,rfl,rfl⟩)

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedScatterRealization
section
/-! # Recovering demand and supply words from a native scatter realization -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.VertexIndex VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ}

/-- The body contains only private bits, crossing bits and unused reservations. -/
theorem body_selector_nil (u : Selector n K h) (i : Fin (n+1)) (owner : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    (bodyPositions u i owner x z).filterMap Position.selectorBit = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro p hp
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hp
  cases (bodyOrder n b h s).symm k with
  | inl e => simp only [ownedPosition]; split_ifs <;> rfl
  | inr e => simp only [ownedPosition]; split_ifs <;> rfl

/-- The packet consumes its fixed selector prefix and exactly the declared crossing payload.
The destination reaches the end of its full reservation. -/
theorem ownedPacket_advance (u : Selector n K h) (i : Fin (n+1)) (owner : Bool) (c : Cursor)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    advance (bodyPositions u i owner x z) (advance (selectorPositions u) c) =
      ⟨c.selector + selectorWidth n K h,c.crossing + ∑ v : Vertex (n+1), payload (onEdge s) u.2 (v,i),
        c.dest + bankWidth n b h K s⟩ := by
  rw [selectors_advance,advance_counts,body_selector_nil,body_cross_length]
  simp [bodyPositions,bankWidth,supplyBase,bodyWidth,Nat.add_assoc]

/-- Erase the value of a locally chosen bit, retaining precisely the routed source requirements. -/
def Position.routed : Position → Position
  | .localBit _ => .unused
  | p => p

private theorem ready_routed {src : Set ℕ} {p q : Position} {c : Cursor} {m : Memory w}
    (eqn : p.routed = q.routed) : p.ready src c m ↔ q.ready src c m := by
  cases p <;> cases q <;> simp_all [Position.routed,Position.ready]

private theorem next_routed {p q : Position} {c : Cursor}
    (eqn : p.routed = q.routed) : c.next p = c.next q := by
  cases p <;> cases q <;> simp_all [Position.routed,Cursor.next]

/-- Altering the private choices does not change any routed input or destination address check. -/
theorem Prepared.of_routed {src : Set ℕ} {ps qs : List Position} {c : Cursor} {m : Memory w}
    (hp : Prepared src ps c m) (eqn : ps.map Position.routed = qs.map Position.routed) : Prepared src qs c m := by
  induction ps generalizing qs c with
  | nil =>
    obtain rfl : qs = [] := by simpa using eqn.symm
    trivial
  | cons p ps ih =>
    cases qs with
    | nil => simp at eqn
    | cons q qs =>
      obtain ⟨head,tail⟩ := List.cons.inj eqn
      exact ⟨(ready_routed head).mp hp.1,next_routed (c := c) head ▸ ih hp.2 tail⟩

/-- Recover a private bit when present, using the prior field value at routed or unused slots. -/
def Digit.merge (prior : Bool) : Digit → Bool
  | .privateBit bit => bit
  | _ => prior

private theorem localDigit {d : Digit} (prior : Bool) (hm : d.mode = .privateBit) :
    Position.digit (.localBit (d.merge prior)) = d := by
  cases d <;> simp_all [Digit.mode,Digit.merge,Position.digit]

private theorem merge_keep {d : Digit} (prior : Bool) (hm : d.mode ≠ .privateBit) :
    d.merge prior = prior := by cases d <;> simp_all [Digit.mode,Digit.merge]

private theorem same_digit {p : Position} {d : Digit} (hm : d.mode = p.digit.mode) (hn : d.mode ≠ .privateBit) :
    p.digit = d := by cases p <;> cases d <;> simp_all [Digit.mode,Position.digit]

/-- Every realizable digit list specifies actual demand and supply functions, extending prior
values on all non-owned demands, crossing supplies and non-owned internal supplies. -/
theorem bodyDigits_recover (u : Selector n K h) (i : Fin (n+1)) (owner : Bool) (ds : List Digit)
    (modes : ds.map Digit.mode = bodyModes b s u i owner)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    ∃ x' z', (bodyPositions u i owner x' z').map Position.digit = ds ∧
      (∀ e j, finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) ≠ owner → x' e j = x e j) ∧
      (∀ e j, e.2 = i ∨ finTwoEquiv (e.1 i) ≠ owner → z' e j = z e j) ∧
      (bodyPositions u i owner x z).map Position.routed = (bodyPositions u i owner x' z').map Position.routed := by
  have known := bodyModes_eq u i owner x z
  have md := modes.trans known.symm
  have len : ds.length = bodyWidth n b h s := by simpa [bodyPositions] using congrArg List.length md
  let field (q : BodySlot n b h s) := ds[(bodyOrder n b h s q).val]'(by rw [len]; exact (bodyOrder n b h s q).isLt)
  have mode (q : BodySlot n b h s) : (field q).mode = (ownedPosition u i owner x z q).digit.mode := by
    have hit := List.ext_getElem_iff.mp md
    let k := bodyOrder n b h s q
    have h1 : k.val < (ds.map Digit.mode).length := by simpa only [List.length_map,len] using k.isLt
    have h2 : k.val < ((bodyPositions u i owner x z).map (fun p => p.digit.mode)).length := by
      simpa only [bodyPositions,List.length_map,List.length_ofFn] using k.isLt
    simpa [field,k,bodyPositions] using hit.2 k.val h1 h2
  let x' (e : Ends n) (j : Fin (h*b)) := (field (.inl (e,j))).merge (x e j)
  let pos (e : Edge (n+1)) (j : Fin (payload (onEdge s) u.2 e)) : Fin (h*s) :=
    ⟨j.val,j.isLt.trans_le (supplyWidth_le u e s)⟩
  let z' (e : Edge (n+1)) (j : Fin (payload (onEdge s) u.2 e)) := (field (.inr (e,pos e j))).merge (z e j)
  have xd (e : Ends n) (j : Fin (h*b)) (hn : finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) ≠ owner) :
      x' e j = x e j := by
    apply merge_keep
    rw [mode]
    simp [ownedPosition,hn,Position.digit,Digit.mode]
  have zd (e : Edge (n+1)) (j : Fin (payload (onEdge s) u.2 e))
      (hn : e.2 = i ∨ finTwoEquiv (e.1 i) ≠ owner) : z' e j = z e j := by
    apply merge_keep
    rw [mode]
    rcases hn with h | h
    · simp [ownedPosition,pos,j.isLt,h,Position.digit,Digit.mode]
    · by_cases eqn : e.2 = i <;> simp [ownedPosition,pos,j.isLt,eqn,h,Position.digit,Digit.mode]
  have digit (q : BodySlot n b h s) : (ownedPosition u i owner x' z' q).digit = field q := by
    have hm := mode q
    cases q with
    | inl a =>
      rcases a with ⟨e,j⟩
      by_cases side : finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) = owner
      · simp only [ownedPosition,side,ite_true,Position.digit,Digit.mode] at hm
        simpa only [ownedPosition,side,ite_true,x'] using localDigit (x e j) hm
      · simp only [ownedPosition,side,ite_false] at hm ⊢
        exact same_digit hm (by rw [hm]; decide)
    | inr a =>
      rcases a with ⟨e,j⟩
      by_cases hj : j.val < payload (onEdge s) u.2 e
      · simp only [ownedPosition,hj,dite_true] at hm ⊢
        by_cases hi : e.2 = i
        · simp only [hi,ite_true,zd e ⟨j.val,hj⟩ (Or.inl hi)] at hm ⊢
          exact same_digit hm (by rw [hm]; simp [Position.digit,Digit.mode])
        · simp only [hi,ite_false] at hm ⊢
          by_cases side : finTwoEquiv (e.1 i) = owner
          · simp only [side,ite_true,Position.digit,Digit.mode] at hm
            simpa only [side,ite_true,z',pos] using localDigit (z e ⟨j.val,hj⟩) hm
          · simp only [side,ite_false] at hm ⊢
            exact same_digit hm (by rw [hm]; decide)
      · simp only [ownedPosition,hj,dite_false] at hm ⊢
        exact same_digit hm (by rw [hm]; decide)
  refine ⟨x',z',?_,xd,zd,?_⟩
  · apply List.ext_getElem (by simp [bodyPositions,len])
    intro j hj _
    let k : Fin (bodyWidth n b h s) := ⟨j,by simpa [bodyPositions] using hj⟩
    simpa only [field,Equiv.apply_symm_apply,bodyPositions,List.getElem_map,List.getElem_ofFn] using
      digit ((bodyOrder n b h s).symm k)
  · simp only [bodyPositions,List.map_ofFn,Function.comp_def]
    congr 1
    funext k
    cases (bodyOrder n b h s).symm k with
    | inl q => simp only [ownedPosition]; split_ifs <;> rfl
    | inr q =>
      rcases q with ⟨e,j⟩
      by_cases hj : j.val < payload (onEdge s) u.2 e
      · by_cases hi : e.2 = i
        · simp [ownedPosition,hj,hi,zd e ⟨j.val,hj⟩ (.inl hi)]
        · simp only [ownedPosition,hj,dite_true,hi,ite_false]; split_ifs <;> rfl
      · simp [ownedPosition,hj]


variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- All returning packet traces from the same entry bank with the same local choices are identical. -/
theorem ownedPacket_unique {u : Selector n K h} {i : Fin (n+1)} {owner : Bool} {r a : Bank w}
    {m ma : Memory w} {pre} (preRun : Runs pub mac (ownedPrefix n K h) r m pre a ma)
    (one : a 59 = 1) (key : a 43 = word w (selectorOrder n K h u).val)
    (place : a 44 = word w (2^i.val)) (side : a 45 = wordBit w owner)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w) {es fs t t' mt mt'}
    (run : Runs pub mac (ownedPacket n b h K s) r m es t mt)
    (run' : Runs pub mac (ownedPacket n b h K s) r m fs t' mt')
    (eqn : es.flatMap TeamRAM.Event.choices = fs.flatMap TeamRAM.Event.choices) :
    es = fs ∧ t = t' ∧ mt = mt' := by
  obtain ⟨d₁,m₁,rfl,rfl,rfl⟩ := (ownedPacket_iff preRun one key place side fit).mp run
  obtain ⟨d₂,m₂,rfl,rfl,rfl⟩ := (ownedPacket_iff preRun one key place side fit).mp run'
  have h₁ := (result_trace d₁ (Function.update a (58 : Reg) 0) ma).1.2.1
  have h₂ := (result_trace d₂ (Function.update a (58 : Reg) 0) ma).1.2.1
  simp only [List.flatMap_append,List.append_cancel_left_eq,h₁,h₂] at eqn
  obtain rfl := choices_injective (m₁.trans m₂.symm) eqn
  exact ⟨rfl,rfl,rfl⟩

/-- Invert an arbitrary returning native packet into concrete physical demands and supplies.
The exact trace, memory, cursors, cost, positive signs and non-owned values are all retained. -/
theorem ownedPacket_recover (src : Set ℕ) (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (u : Selector n K h) (c : Cursor) (r : Bank w) (m : Memory w)
    (entry : OwnerInput (K := K) (h := h) p i high r) (sel : r 36 = word w c.selector)
    (cross : r 37 = word w c.crossing) (addr : readings r 24 = c.dest)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : c.dest + selectorWidth n K h ≤ 2^w)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool)
    (input : Prepared src (selectorPositions u ++ bodyPositions u i (ownerBit i p.1.2 high) x z) c m)
    {es t mt} (run : Runs pub mac (ownedPacket n b h K s) r m es t mt) :
    ∃ x' z', let owner := ownerBit i p.1.2 high
             let ps := bodyPositions u i owner x' z'
             let mid := advance (selectorPositions u) c
             (∀ e j, finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) ≠ owner → x' e j = x e j) ∧
             (∀ e j, e.2 = i ∨ finTwoEquiv (e.1 i) ≠ owner → z' e j = z e j) ∧
             TraceOK es ((ps.map Position.digit).flatMap Digit.choices) es.length ∧
             traceCost es ≤ ownedPacketCost n b h K s ∧ mt = image ps mid.dest (image (selectorPositions u) c.dest m) ∧
             (advance ps mid).loaded t ∧ ∀ j : Reg, j.val < 36 → t j = r j := by
  let owner := ownerBit i p.1.2 high
  obtain ⟨preIn,bodyIn⟩ := input.split
  obtain ⟨a,pre,preRun,preOK,_,loaded,key,place,side,_⟩ :=
    ownedPrefix_run (pub := pub) (mac := mac) src p i high u c r m entry sel cross addr fit room preIn
  obtain ⟨ds,modes,real,_,_⟩ := (ownedPacket_iff preRun loaded.2.2.2 key place side fit).mp run
  obtain ⟨x',z',digits,hx,hz,routed⟩ := bodyDigits_recover u i owner ds modes x z
  have bits : es.flatMap TeamRAM.Event.choices = ds.flatMap Digit.choices := by
    rw [real]
    simp only [List.flatMap_append,preOK.2.1,List.nil_append,(result_trace ds _ _).1.2.1]
    simp [tick]
  obtain ⟨t',fs,path,tr,cost,final,keep⟩ :=
    ownedPacket_run (pub := pub) (mac := mac) src p i high u c r m entry sel cross addr fit room preIn x' z'
      (bodyIn.of_routed routed)
  have eqn := ownedPacket_unique preRun loaded.2.2.2 key place side fit run path
    (bits.trans ((congrArg (List.flatMap Digit.choices) digits).symm.trans tr.2.1.symm))
  exact ⟨x',z',hx,hz,eqn.1 ▸ tr,eqn.1 ▸ cost,eqn.2.2,eqn.2.1 ▸ final,eqn.2.1 ▸ keep⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPacketRowModel
section
/-! # Exact images and routed streams of an owned cube-packet row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned Physical.VertexIndex VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

/-- Inputs of the native callback along one strict symbol row. All per-packet fields refer to
the globally indexed physical packet. -/
structure PacketRowData (n d blocks b h K s : ℕ) where
  /-- Grouping coordinate. -/
  axis : Fin (n+1)
  /-- Increasing symbol pair of this row. -/
  pair : Symbols d
  /-- Whether this team is at the upper group. -/
  high : Bool
  /-- Absolute packet-bank base. -/
  base : ℕ
  /-- Packet-bank stride. -/
  stride : ℕ
  /-- Next incoming selector bit address at row entry. -/
  selector : ℕ
  /-- Next incoming crossing bit address at row entry. -/
  crossing : ℕ
  /-- Common selection encoded in the public routed prefix. -/
  select : Packet n d blocks → Selector n K h
  /-- Assigned physical demand words. -/
  demand : Packet n d blocks → Ends n → Fin (h*b) → Bool
  /-- Assigned physical supply words at the selected edge widths. -/
  supply : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool

namespace PacketRowData

variable {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s)

/-- The physical packet produced at a selected finite trial. -/
abbrev packet (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t) :=
  (packetRowEquiv D.axis D.pair ⟨t,ok⟩).val

/-- The two source cursors and complete memory after any scan prefix. -/
structure State (w : ℕ) where
  /-- Next selector word. -/
  sel : ℕ
  /-- Next crossing word. -/
  cross : ℕ
  /-- Memory including all preceding packet writes. -/
  mem : Memory w

/-- The body rectangle prepared for the actual owned side of this packet. -/
def body (p : Packet n d blocks) :=
  bodyPositions (D.select p) D.axis (ownerBit D.axis p.1.2 D.high) (D.demand p) (D.supply p)

/-- Routed cursors and destination of the native callback at a selected packet. -/
def cursor (p : Packet n d blocks) (z : State w) : Cursor :=
  ⟨z.sel,z.cross,RoutingISA.OwnedVertex.bankAt D.base D.stride p⟩

/-- The actual crossing length of this selected packet in the chosen cut. -/
def crossLength (p : Packet n d blocks) :=
  ∑ v : Vertex (n+1), payload (onEdge s) (D.select p).2 (v,D.axis)

/-- Scatter both the selector prefix and its selected data rectangle, in their native order. -/
def visit (p : Packet n d blocks) (z : State w) : State w :=
  let c := D.cursor p z
  let prefixImage := image (selectorPositions (D.select p)) c.dest z.mem
  ⟨z.sel+selectorWidth n K h,z.cross+D.crossLength p,image (D.body p) (c.dest+selectorWidth n K h) prefixImage⟩

/-- The exact chronological packet image up to local trial index `k`. -/
def before (m : Memory w) : ℕ → State w
  | 0 => ⟨D.selector,D.crossing,m⟩
  | k+1 =>
    let z := before m k
    match RoutingISA.OwnedVertex.packetAtNat D.axis D.pair k with
    | none => z
    | some p => D.visit p z

/-- A valid trial applies the physical update of its unique packet. -/
theorem before_visit (m : Memory w) (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t) :
    D.before m (t.val+1) = D.visit (D.packet t ok) (D.before m t.val) := by
  rw [before,(RoutingISA.OwnedVertex.selected_fields D.axis D.pair t ok).1]

/-- Invalid other-coordinate digits change neither routed cursor nor memory. -/
theorem before_skip (m : Memory w) (t : Fin (packetTrials n d blocks)) (no : ¬packetTrialValid t) :
    D.before m (t.val+1) = D.before m t.val := by
  rw [before]
  simp only [RoutingISA.OwnedVertex.packetAtNat,t.isLt,dite_true,Fin.eta,packetTrial,no,dite_false]

/-- Prepared source bits and separated destinations at every selected trial, as a condition on the
original row memory. -/
def PreparedRow (src : Set ℕ) (m : Memory w) : Prop :=
  ∀ (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t),
    let p := D.packet t ok
    Prepared src (selectorPositions (D.select p) ++ D.body p) (D.cursor p (D.before m t.val)) m

/-- Initial routed input stays resident through every finite prefix. -/
theorem before_source {src : Set ℕ} (m : Memory w) (ready : D.PreparedRow src m) (k : ℕ) :
    ∀ j ∈ src, (D.before m k).mem j = m j := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro j hj
    by_cases hk : k < packetTrials n d blocks
    · let t : Fin (packetTrials n d blocks) := ⟨k,hk⟩
      by_cases ok : packetTrialValid t
      · let p := D.packet t ok
        rw [D.before_visit m t ok]
        obtain ⟨pre,suffix⟩ := (prepared_congr _ _ _ _ ih (ready t ok)).split
        rw [selectors_advance] at suffix
        exact (suffix.image_source hj).trans ((pre.image_source hj).trans (ih j hj))
      · rw [D.before_skip m t ok]
        exact ih j hj
    · rw [before]
      simpa only [RoutingISA.OwnedVertex.packetAtNat,hk,dite_false] using ih j hj

/-- Private choices at a candidate: the body word at a selected physical packet and the empty
sequence on an invalid trial. -/
def choices (t : Fin (packetTrials n d blocks)) :=
  if ok : packetTrialValid t then ((D.body (D.packet t ok)).map Position.digit).flatMap Digit.choices else []

end PacketRowData

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end
