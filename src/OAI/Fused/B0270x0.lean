-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0248x2
import OAI.Fused.B0107x0
import OAI.Fused.B0254
import OAI.Fused.B0232
import OAI.Fused.B0233x0
import OAI.Fused.B0248x0

-- SOURCE OAI.Computability.BorderVNP.TransmissionReadback
section
/-!
# What each substituted consumer reads

A received bit is the value from the endpoint's actual initialized link. A local
data bit comes directly from its source address and a local shared bit is the single
chosen value at that offset. The readback proof covers coincident destinations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM
open scoped Classical

variable {w : ℕ}

/-- The addresses written by one role at the current within-range offset. -/
def Role.writes (mode : Role) (s : Bank w) (a : ℕ) : Prop :=
  match mode with
  | .sharedHere => a = (s 13+s 16).val ∨ a = (s 14+s 16).val
  | .dataHere | .receiveB => a = (s 14+s 16).val
  | .receiveA => a = (s 13+s 16).val
  | .sendData => False

/-- Value delivered to a consumer. In the origin-only role the source is checked against
its physical link and there is no consumer in this row. -/
def Role.payload (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) (b : Bool) : Word w :=
  match mode with
  | .sharedHere => if b then s 1 else s 2
  | .dataHere | .sendData => m (s 12+s 16).val
  | .receiveA => m (endpointNat 10 pub s m)
  | .receiveB => m (endpointNat 9 pub s m)

/-- The complete addressed update, including every untouched memory word. -/
theorem Role.output_at (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (b : Bool) (a : ℕ) :
    mode.output pub s m b a = if mode.writes s a then mode.payload pub s m b else m a := by
  cases mode <;> simp only [Role.output,Role.writes,Role.payload,write,Function.update_apply]
  all_goals split_ifs <;> simp_all

/-- The addressed consumer receives the value computed at the nominated bit offset. Later
offsets preserve it whenever they do not write that same address. -/
theorem rangeMemory_readback (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (bits : ℕ → Bool) {a j k : ℕ} (hj : j < k)
    (hit : mode.writes (Function.update s 16 (Fin.ofNat _ j)) a)
    (later : ∀ i, j < i → i < k → ¬ mode.writes (Function.update s 16 (Fin.ofNat _ i)) a) :
    rangeMemory mode pub s m bits k a =
      mode.payload pub (Function.update s 16 (Fin.ofNat _ j)) (rangeMemory mode pub s m bits j) (bits j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [rangeMemory,Role.output_at]
    by_cases h : j=k
    · subst k; rw [ite_eq_left hit]
    · have hlt : j < k := by omega
      rw [ite_eq_right (later k hlt k.lt_succ_self)]
      exact ih hlt fun i hi hi' => later i hi (hi'.trans k.lt_succ_self)

/-- Readback from the canonical memory transform of a whole selected row. -/
theorem Range.readback (row : Range w) (self : Word w) (pub : Arg → Word w) (m : Memory w)
    (bits : ℕ → Bool) {mode : Role} (hs : row.selected self = some (some mode))
    {a j : ℕ} (hj : j < row.width.val)
    (hit : mode.writes (Function.update (row.bank self) 16 (Fin.ofNat _ j)) a)
    (later : ∀ i, j < i → i < row.width.val →
      ¬ mode.writes (Function.update (row.bank self) 16 (Fin.ofNat _ i)) a) :
    row.apply self pub m bits a =
      mode.payload pub (Function.update (row.bank self) 16 (Fin.ofNat _ j))
        (rangeMemory mode pub (row.bank self) m bits j) (bits j) := by
  rw [Range.apply,hs]
  exact rangeMemory_readback _ _ _ _ _ hj hit later

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionSources
section
/-!
# Literal and substituted-index sources in the seven-word delivery table

A literal row addresses the original processor input, including the program prefix and
private description suffix. A row for the extra field addresses the independently
prepared substitution array. Its source does not read the live matrix-column pin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open BorderVNP.RoutingISA VPVNP.BurstRAM

/-- Absolute source base of a data transmission obtained from a public delivery row. -/
def Row.sourceBase (r : Row) (L : Pins.Layout) : ℕ :=
  if r.field = 0 then r.processor*L.stride + r.offset
  else L.ibase + r.processor*L.literal + r.offset

private theorem literal_address_lt (L : Pins.Layout) {p off : ℕ} (hp : p < L.processors)
    (ho : off < L.literal) : p * L.stride + off < L.processors * L.stride := by
  have h : L.literal ≤ L.stride := by unfold Pins.Layout.stride Pins.Layout.offset; omega
  exact (Nat.add_lt_add_left (ho.trans_le h) _).trans_le
    ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right L.stride hp)

/-- After pin preparation, reading a literal-row source at offset `e` still returns
the actual programmed input bit. This applies equally to code, scalar advice and private
site strings placed in the literal suffix. -/
theorem Row.literal_source {w : ℕ} (r : Row) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (guess : ℕ → Bool) (m : Memory w) (hm : P.ContainsInput m) (e : ℕ)
    (hf : r.field = 0) (hp : r.processor < L.processors) (ho : r.offset+e < L.literal)
    (hi : L.processors * L.stride ≤ L.ibase) (hh : L.processors * L.stride ≤ L.hbase) :
    Pins.preparedMemory L guess m L.count (r.sourceBase L + e) =
      TeamTapeInputEmit.headerWord w (P.literal ⟨r.processor,hp⟩) (r.offset+e) := by
  have ha := literal_address_lt L hp ho
  simp only [Row.sourceBase,hf,ite_true,Nat.add_assoc]
  rw [Pins.preparedMemory_other]
  · exact hm.literal ⟨r.processor,hp⟩ ⟨r.offset+e,ho⟩
  · intro j _; omega
  · intro j _ _; omega

/-- An extra-field delivery returns the independently guessed substitution bit on the
index team, and returns zero for each padding position and each other team. -/
theorem Row.pin_source {w : ℕ} (r : Row) (L : Pins.Layout) (guess : ℕ → Bool) (m : Memory w)
    (sep : Pins.Separated L) (e : ℕ) (hf : r.field = 1) (hp : r.processor < L.processors)
    (ho : r.offset+e < L.literal) :
    let i := r.processor * L.literal + (r.offset+e)
    Pins.preparedMemory L guess m L.count (r.sourceBase L + e) =
      if L.active i then Fin.ofNat _ (guess i).toNat else 0 := by
  have hpos : r.processor * L.literal + (r.offset+e) < L.count :=
    (Nat.add_lt_add_left ho _).trans_le ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right L.literal hp)
  simp only [Row.sourceBase,hf,Nat.one_ne_zero,ite_false,Nat.add_assoc]
  exact Pins.preparedMemory_substitute L guess m sep le_rfl hpos

/-- A bit in the ordinary literal appears in an enumerated directory row and that row's
actual addressed source word equals the original bit. -/
theorem Layout.deliver_literal_source {w : ℕ} (d : Layout) (pp lp : ℕ → ℕ × ℕ) (t : Fin d.teams)
    (p : Fin d.processors) (b : Fin d.literal) (hb : 0 < d.block) (hf : 0 < d.fields)
    (L : Pins.Layout) (P : Pins.ProcessorFields L) (hl : d.literal = L.literal)
    (hproc : d.processors = L.processors) (guess : ℕ → Bool) (m : Memory w)
    (hm : P.ContainsInput m) (hi : L.processors*L.stride ≤ L.ibase) (hh : L.processors*L.stride ≤ L.hbase) :
    let pos := p.val * d.stride + b.val
    let dst := lp (t.val * d.sites + pos/d.block)
    ∃ r ∈ d.directory pp lp, ∃ e < r.width, r.team = t.val ∧ r.cell = dst.1 ∧
      r.slot+e = dst.2+pos%d.block ∧
      Pins.preparedMemory L guess m L.count (r.sourceBase L + e) =
        TeamTapeInputEmit.headerWord w (P.literal (p.cast hproc)) b.val := by
  obtain ⟨r,hr,e,he,ht,hp,field,hoff,hcell,hslot⟩ := d.live_delivered pp lp t p ⟨0,hf⟩ hb b
  have hproc' : r.processor < L.processors := hp ▸ (hproc ▸ p.isLt)
  have ho : r.offset+e < L.literal := hoff ▸ (hl ▸ b.isLt)
  refine ⟨r,hr,e,he,ht,by simpa using hcell,by simpa using hslot,?_⟩
  rw [r.literal_source L P guess m hm e field hproc' ho hi hh,hoff]
  congr 2
  exact Fin.ext hp

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionSiteStrings
section
/-!
# The private site-description suffix in the live literal

An original description bit is assigned a consecutive tail index. The packing
program's public range identifies the same team, processor and literal offset.
This establishes the actual RAM source for every bit of every site description.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open VPVNP.BurstRAM BorderVNP.RoutingISA

/-- All programmed bits preceding the reserved suffix can be selected independently.
Inside the suffix, concatenate the actual descriptions and zero the unused capacity. -/
def Layout.literalBit (d : Layout) (literalHead : ℕ → ℕ → ℕ → Bool)
    (strings : Fin d.entries → Fin d.description → Bool) (team processor offset : ℕ) : Bool :=
  let head := d.literal-d.literal/2
  let linear := (team*d.processors+processor)*(d.literal/2) + (offset-head)
  if offset < head then literalHead team processor offset
  else if h : linear / d.description < d.entries ∧ linear % d.description < d.description then
    strings ⟨linear/d.description,h.1⟩ ⟨linear%d.description,h.2⟩
  else false

/-- The first portion of the physical literal retains the supplied program and its public
parameters verbatim. -/
theorem Layout.literalBit_head (d : Layout) (literalHead : ℕ → ℕ → ℕ → Bool)
    (strings : Fin d.entries → Fin d.description → Bool) (team processor offset : ℕ)
    (h : offset < d.literal - d.literal/2) :
    d.literalBit literalHead strings team processor offset = literalHead team processor offset := by
  simp [literalBit,h]

private theorem tail_field_bounds (d : Layout) (pp : ℕ → ℕ × ℕ) (j k e : ℕ)
    (he : e < (d.privateRow pp j k).width) :
    d.literal - d.literal/2 ≤ (d.privateRow pp j k).offset+e ∧
      (d.privateRow pp j k).offset+e < d.literal := by
  let t := d.literal/2
  let pos := j*d.description
  let p := slice pos d.description t k
  let u := pos/t+k
  change e < p.2 at he
  have h := (mem_slice_iff pos d.description t k (p.1+e)).mp (show p.1 ≤ p.1+e ∧ p.1+e < p.1+p.2 from ⟨by omega,by omega⟩)
  change pos ≤ p.1+e ∧ _ ∧ u*t ≤ p.1+e ∧ p.1+e < u*t+t at h
  have hl : u*t ≤ p.1 := by simp [p,u,slice]
  change d.literal-t ≤ (d.literal-t+(p.1-u*t))+e ∧ _ < _
  change d.literal-t ≤ (d.literal-t+(p.1-u*t))+e ∧ (d.literal-t+(p.1-u*t))+e < d.literal
  have ht : t ≤ d.literal := Nat.div_le_self _ _
  omega

/-- Every original private bit has an actual delivery row with a valid processor source
field; the encoded live literal at that position is precisely the original string bit. -/
theorem Layout.private_literal_row (d : Layout) (pp lp : ℕ → ℕ × ℕ) (literalHead : ℕ → ℕ → ℕ → Bool)
    (strings : Fin d.entries → Fin d.description → Bool) (j : Fin d.entries) (b : Fin d.description)
    (hp : 0 < d.processors) (ht : 0 < d.literal/2) (short : d.description ≤ d.literal/2)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2)) :
    ∃ r ∈ d.directory pp lp, ∃ e < r.width, r.field = 0 ∧ r.team < d.teams ∧
      r.processor < d.processors ∧ r.offset+e < d.literal ∧
      r.cell = (pp j).1 ∧ r.slot+e = (pp j).2+b ∧
      d.literalBit literalHead strings r.team r.processor (r.offset+e) = strings j b := by
  obtain ⟨k,⟨e,he,hc,hslot,hsrc⟩,_⟩ := d.private_bit pp j ht short b
  let r := d.privateRow pp j k
  have hm : r ∈ d.directory pp lp := by
    obtain ⟨hindex,hrow⟩ := d.row_privateIndex pp lp j k
    exact (d.mem_directory_iff ..).mpr ⟨_,hindex,hrow,Nat.zero_lt_of_lt he⟩
  obtain ⟨hlo,hhi⟩ := tail_field_bounds d pp j k e he
  change d.literal-d.literal/2 ≤ r.offset+e at hlo
  change (r.team*d.processors+r.processor)*(d.literal/2)+(r.offset+e-(d.literal-d.literal/2)) = j.val*d.description+b.val at hsrc
  have hproc : r.processor < d.processors := Nat.mod_lt _ hp
  have hcap : j.val*d.description+b.val < d.teams*d.processors*(d.literal/2) :=
    ((Nat.add_lt_add_left b.isLt _).trans_le ((Nat.succ_mul _ _).symm ▸
      Nat.mul_le_mul_right d.description j.isLt)).trans_le fits
  have hteam : r.team < d.teams := by
    by_contra! no
    have h := (Nat.mul_le_mul_right d.processors no).trans (Nat.le_add_right _ r.processor)
    have hr := Nat.mul_le_mul_right (d.literal/2) h
    change (r.team*d.processors+r.processor)*(d.literal/2)+_ = j.val*d.description+b at hsrc
    omega
  refine ⟨r,hm,e,he,rfl,hteam,hproc,hhi,hc,hslot,?_⟩
  have hdiv : (j.val*d.description+b.val)/d.description = j.val := by
    rw [Nat.mul_comm j.val d.description, Nat.mul_add_div (Nat.zero_lt_of_lt b.isLt),Nat.div_eq_of_lt b.isLt,Nat.add_zero]
  have hmod : (j.val*d.description+b.val)%d.description = b.val := by
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt b.isLt]
  change d.literalBit literalHead strings r.team r.processor (r.offset+e) = _
  simp only [literalBit,ite_eq_right (Nat.not_lt_of_ge hlo),hsrc,hdiv,hmod,
    dite_eq_left (And.intro j.isLt b.isLt)]

/-- The real source word at each site-description delivery is the bit of the original
private network. The processor inputs may contain arbitrary code and public parameters
before the reserved tail. -/
theorem Layout.private_source_word {w : ℕ} (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (literalHead : ℕ → ℕ → ℕ → Bool) (strings : Fin d.entries → Fin d.description → Bool)
    (j : Fin d.entries) (b : Fin d.description) (hp : 0 < d.processors)
    (ht : 0 < d.literal/2) (short : d.description ≤ d.literal/2)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (L : ℕ → Pins.Layout) (P : ∀ t, Pins.ProcessorFields (L t))
    (hlit : ∀ t, d.literal = (L t).literal) (hproc : ∀ t, d.processors = (L t).processors)
    (guess : ℕ → ℕ → Bool) (mem : ℕ → Memory w) (loaded : ∀ t, (P t).ContainsInput (mem t))
    (scratchI : ∀ t, (L t).processors*(L t).stride ≤ (L t).ibase)
    (scratchH : ∀ t, (L t).processors*(L t).stride ≤ (L t).hbase)
    (literals : ∀ t p, (P t).literal p =
      List.ofFn (fun i : Fin d.literal => d.literalBit literalHead strings t p.val i.val)) :
    ∃ r ∈ d.directory pp lp, ∃ e < r.width, r.team < d.teams ∧ r.cell = (pp j).1 ∧
      r.slot+e = (pp j).2+b ∧
      Pins.preparedMemory (L r.team) (guess r.team) (mem r.team) (L r.team).count
        (r.sourceBase (L r.team)+e) = Fin.ofNat _ (strings j b).toNat := by
  obtain ⟨r,hm,e,he,hf,hteam,hp',ho,hc,hslot,hs⟩ :=
    d.private_literal_row pp lp literalHead strings j b hp ht short fits
  refine ⟨r,hm,e,he,hteam,hc,hslot,?_⟩
  have read := r.literal_source (L r.team) (P r.team) (guess r.team) (mem r.team)
    (loaded r.team) e hf (hproc r.team ▸ hp') (hlit r.team ▸ ho) (scratchI _) (scratchH _)
  rw [read,literals]
  simp [TeamTapeInputEmit.headerWord,ho,hs]

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDataWriter
section
/-! # Lowering a packed literal or pin demand to a physical transmission record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM Packing.Directory
open DiagonalResidueRAM (word)
open Packing.Directory.ISA (pushWords)

/-- Values loaded from the common public frame. -/
structure Layout where
  /-- Width and locations of the physical processor inputs. -/
  pins : Pins.Layout
  /-- Base of the seven-column delivery demands. -/
  input : ℕ
  /-- Number of populated demand rows. -/
  count : ℕ
  /-- First transmission descriptor address. -/
  output : ℕ
  /-- Two words per cell giving its owner and absolute input bank base. -/
  owners : ℕ

/-- Read the actual public dimensions and both table bases. -/
def layout (pub : Arg → ℕ) (mem : ℕ → ℕ) : Layout :=
  let f := frameField pub mem
  ⟨⟨f 0,f 1,f 2,f 3,f 4,f 23,f 21,f 22,f 24⟩,f 8,f 9,f 12,f 72⟩

/-- Read one populated raw delivery row from the demand writer. -/
def demandAt (mem : ℕ → ℕ) (a : ℕ) : Row :=
  ⟨mem a,mem (a+1),mem (a+2),mem (a+3),mem (a+4),mem (a+5),mem (a+6)⟩

/-- Resolve both cell directory words, preserving the natural source and within-cell
slot. In particular an extra-field source points to the prepared substitution array. -/
def record (d : Layout) (mem : ℕ → ℕ) (r : Row) : List ℕ :=
  let a := d.owners+r.cell*2
  [1,r.team,mem a,r.width,r.sourceBase d.pins,0,mem (a+1)+r.slot]

/-- Decode the frame and establish the immutable constants, source stride and cursors.
Register 10 counts rows; register 20 points to the next seven output words. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 7,
  readFrame 4 62 63 8, readFrame 5 62 63 9, readFrame 6 62 63 72, readFrame 7 62 63 3,
  readFrame 8 62 63 21, readFrame 9 62 63 1, readFrame 11 62 63 4,
  .binary .sub 9 9 1, .binary .mul 9 9 11, .binary .add 9 7 9, .binary .add 9 9 7,
  .copy 10 0, readFrame 20 62 63 12]

/-- Select the actual source address, then look up the receiver's team and bank. -/
def compute : Code := .block [
  .binary .mul 30 10 3, .binary .add 30 4 30,
  popWord 22 30, popWord 23 30, popWord 24 30, popWord 25 30, popWord 26 30,
  popWord 27 30, .load 28 30,
  .binary .mul 30 26 2, .binary .add 30 6 30, .load 29 30, .binary .add 30 30 1,
  .load 31 30, .binary .add 31 31 27,
  .ifEq 24 0 (.binary .mul 32 23 9)
    (.seq (.binary .mul 32 23 7) (.binary .add 32 8 32)),
  .binary .add 32 32 25]

/-- Emitted columns, in the physical scheduler's order. -/
def columns : List Reg := [1,22,29,28,32,0,31]

/-- Lower one descriptor and advance to the next raw row. -/
def step : Code := .block [compute,pushWords columns,.binary .add 10 10 1]

/-- Fill the initial data rows and publish their count before shared rows append. -/
def program : Code := .block [setup, .whileLt 10 5 step, writeFrame 5 62 63 13]

/-- The low registers of the data writer at the beginning of row `i`. -/
structure Prepared (d : Layout) (i : ℕ) (s : Reg → ℕ) : Prop where
  /-- The four physical literal constants. -/
  constants : s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 2 ∧ s 3 = 7
  /-- Input records, count and cell-owner directory. -/
  input : s 4 = d.input ∧ s 5 = d.count ∧ s 6 = d.owners
  /-- Literal, substitution base and complete processor stride. -/
  source : s 7 = d.pins.literal ∧ s 8 = d.pins.ibase ∧ s 9 = d.pins.stride
  /-- The current demand index. -/
  index : s 10 = i
  /-- The next emitted record begins at this word address. -/
  cursor : s 20 = d.output+i*7

/-- Unbounded arithmetic evaluation of initialization. -/
theorem setup_eval (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    Prepared (layout pub mem) 0 (setup.evalNat pub mem s) := by
  constructor <;> simp (config := {decide := true}) [setup,layout,Code.block,Code.evalNat,readFrameFixed,
    Pins.Layout.stride,Pins.Layout.offset,addressOp]

/-- Numeric word room for the setup's reached address and stride instructions. -/
theorem setup_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (fitted : pub 0+72 < 2^w) (teams : 0 < (layout pub mem).pins.teams)
    (stride : (layout pub mem).pins.stride < 2^w) :
    setup.safeReadOnly w pub mem s := by
  simp (config := {decide := true}) [setup,Code.block,Code.safeReadOnly,Code.evalNat,readFrame,
    addressOp,addressOpFits]
  simp only [layout, Pins.Layout.stride, Pins.Layout.offset, frameField] at stride teams
  have hw : w ≠ 0 := by rintro rfl; simp at fitted
  repeat' apply And.intro
  all_goals first | exact hw | omega

/-- The concrete registers contain exactly the seven mathematical transmission columns. -/
theorem compute_eval {d : Layout} {i : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (h : Prepared d i s) : columns.map (compute.evalNat pub mem s) =
      record d mem (demandAt mem (d.input+i*7)) := by
  obtain ⟨⟨z,u,two,seven⟩,⟨input,_,owners⟩,⟨lit,sub,stride⟩,idx,_⟩ := h
  by_cases literal : mem (d.input+i*7+2) = 0 <;>
    simp only [Nat.add_assoc] at literal <;>
    simp (config := {decide := true}) [columns,compute,popWord,Code.block,Code.evalNat,addressOp,
      z,u,two,seven,input,owners,lit,sub,stride,idx,demandAt,record,Row.sourceBase,
      Nat.add_assoc, literal]

/-- The four genuine scalar bounds for decoding one row. The input table and the
two owner words, the source sum and the destination sum all fit their words. -/
structure RowFits (w : ℕ) (d : Layout) (mem : ℕ → ℕ) (i : ℕ) : Prop where
  /-- The last of the seven input words is addressable. -/
  input : d.input+i*7+6 < 2^w
  /-- Both words of the owner directory entry fit. -/
  owner : d.owners+(demandAt mem (d.input+i*7)).cell*2+1 < 2^w
  /-- Adding the within-cell slot to the absolute bank base fits. -/
  destination : let r := demandAt mem (d.input+i*7)
                mem (d.owners+r.cell*2+1)+r.slot < 2^w
  /-- The literal or substituted-pin address fits. -/
  source : (demandAt mem (d.input+i*7)).sourceBase d.pins < 2^w

/-- The native read-only computation has no wrapped arithmetic on a fitted row. -/
theorem compute_safe {w : ℕ} {d : Layout} {i : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (h : Prepared d i s) (fit : RowFits w d mem i) : compute.safeReadOnly w pub mem s := by
  obtain ⟨⟨z,u,two,seven⟩,⟨input,_,owners⟩,⟨lit,sub,stride⟩,idx,_⟩ := h
  obtain ⟨raw,own,dst,src⟩ := fit
  by_cases literal : mem (d.input+i*7+2) = 0 <;>
    simp only [Nat.add_assoc] at literal <;>
    simp [demandAt, Row.sourceBase, Nat.add_assoc, literal] at own dst src <;>
    simp (config := {decide := true}) [compute,popWord,Code.block,Code.evalNat,Code.safeReadOnly,
      addressOp,addressOpFits,z,u,two,seven,input,owners,lit,sub,stride,idx,Nat.add_assoc,literal] <;> omega

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDataStep
section
/-! # A native delivery-record write -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open Packing.Directory.ISA (pushWords putWords pushWords_runs)
open DiagonalResidueRAM (word word_val)

variable {w : ℕ}

/-- The body performs the actual owner-directory lookup and seven stores. Only
the output region is changed. Its runtime is independent of the bit width of the row. -/
theorem step_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {d : Layout} {i : ℕ} (h : Prepared d i (readings s)) (fit : RowFits w d (readings m) i)
    (room : d.output+(i+1)*7 < 2^w) :
    let r := demandAt (readings m) (d.input+i*7)
    let mt := putWords m (d.output+i*7) ((record d (readings m) r).map (word w))
    ∃ es t, Runs pub macros step s m es t mt ∧ Prepared d (i+1) (readings t) ∧
      traceCost es ≤ step.slots := by
  intro r mt
  obtain ⟨es,a,calcRun,costA,ha⟩ := compute.runReadOnly pub macros m s (compute_safe _ _ _ h fit)
  have eq (j : Reg) (hj : j.val < 22) : a j = s j :=
    Fin.ext ((congrFun ha j).trans (compute.evalNat_protected _ _ _ (lo := 22) (by decide) j hj))
  have out : a 20 = word w (d.output+i*7) := by
    apply Fin.ext
    rw [eq 20 (by decide),word_val _ _ (by omega)]
    exact h.cursor
  have one : a 1 = 1 := by
    apply Fin.ext
    rw [eq 1 (by decide),Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2^w)]
    exact h.constants.2.1
  have regVals : columns.map a = (record d (readings m) r).map (word w) := by
    have hn : columns.map (readings a) = record d (readings m) r := ha ▸ compute_eval _ _ _ h
    rw [← hn,List.map_map]
    exact List.map_congr_left (fun i _ => (Fin.ofNat_val_eq_self (a i)).symm)
  let addr := d.output+i*7
  obtain ⟨fs,storeRun,costB⟩ := pushWords_runs pub macros columns a m addr out one
    (by change d.output+i*7+7 < 2^w; omega) (by decide)
  rw [regVals] at storeRun
  let b := Function.update a 20 (word w (addr+7))
  let t := Function.update b 10 (b 10 + b 1)
  have inc : Runs pub macros (.binary .add 10 10 1) b mt [tick w] t mt := Runs.localStep _ rfl rfl
  refine ⟨_,t,calcRun.seq (storeRun.seq inc),?_,?_⟩
  · have same (j : Reg) (hj : j.val < 10) : readings t j = readings s j := by
      simp only [readings,t,b,Function.update_of_ne (by intro e; subst j; omega : j ≠ 10),
        Function.update_of_ne (by intro e; subst j; omega : j ≠ 20), eq j (by omega)]
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [same 0 (by decide),same 1 (by decide),same 2 (by decide),same 3 (by decide)] using h.constants
    · simpa only [same 4 (by decide),same 5 (by decide),same 6 (by decide)] using h.input
    · simpa only [same 7 (by decide),same 8 (by decide),same 9 (by decide)] using h.source
    · have iv : (s 10).val = i := h.index
      have hw : 1 < 2^w := by omega
      simp [readings,t,b,eq 10 (by decide),one,Fin.val_add,iv,
        Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt (by omega : i+1 < 2^w)]
    · change (Function.update b 10 (b 10+b 1) (20 : Reg)).val = _
      rw [Function.update_of_ne (by decide : (20 : Reg) ≠ 10)]
      change (word w (addr+7)).val = _
      rw [word_val _ _ (by dsimp [addr]; omega)]
      dsimp [addr]; omega
  · rw [cost_append,cost_append,costB]
    change traceCost es + (15+1) ≤ compute.slots+(15+1)
    omega

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDataProgram
section
/-! # Native construction of the initial transmission table from all data demands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open Packing.Directory.ISA (putWords putWords_append putWords_outside putWords_read)
open DiagonalResidueRAM (word word_val)

variable {w : ℕ}

/-- Wire-format words of one lowered data row in the initial memory. -/
def encoded (d : Layout) (m : Memory w) (i : ℕ) : List (Word w) :=
  (record d (readings m) (demandAt (readings m) (d.input+i*7))).map (word w)

/-- The stream emitted through the first `i` demand rows. -/
def emittedPrefix (d : Layout) (m : Memory w) : ℕ → List (Word w)
  | 0 => []
  | i+1 => emittedPrefix d m i ++ encoded d m i

private theorem prefix_length (d : Layout) (m : Memory w) (i : ℕ) : (emittedPrefix d m i).length = i*7 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [emittedPrefix,List.length_append,ih]; change i*7+7 = (i+1)*7; omega

/-- All output words and the published physical count. -/
def publish (d : Layout) (pub : Arg → Word w) (m : Memory w) : Memory w :=
  Function.update (putWords m d.output (emittedPrefix d m d.count)) ((pub 0).val+13) (word w d.count)

/-- The complete output directory is separate from the raw demands and the two owner
words used by each demand. Either ordering of the allocated intervals is supported. -/
structure Separate (d : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Disjoint raw input and emitted record spans. -/
  raw : d.input+d.count*7 ≤ d.output ∨ d.output+d.count*7 ≤ d.input
  /-- Disjoint two-word owner entry for each active input record. -/
  owner : ∀ i < d.count, let atOwner := d.owners+(demandAt mem (d.input+i*7)).cell*2
    atOwner+2 ≤ d.output ∨ d.output+d.count*7 ≤ atOwner

private theorem prefix_input {d : Layout} {m : Memory w} {i : ℕ} (hi : i < d.count)
    (sep : Separate d (readings m)) :
    let m' := putWords m d.output (emittedPrefix d m i)
    demandAt (readings m') (d.input+i*7) = demandAt (readings m) (d.input+i*7) ∧
    let addr := d.owners+(demandAt (readings m) (d.input+i*7)).cell*2
    readings m' addr = readings m addr ∧ readings m' (addr+1) = readings m (addr+1) := by
  let m' := putWords m d.output (emittedPrefix d m i)
  have same (x : ℕ) (hx : x < d.output ∨ d.output+i*7 ≤ x) : readings m' x = readings m x :=
    congrArg Fin.val (putWords_outside m d.output x (emittedPrefix d m i) (by rwa [prefix_length]))
  have field (j : ℕ) (hj : j < 7) := same (d.input+i*7+j) (by rcases sep.raw with h | h <;> omega)
  have own := sep.owner i hi
  refine ⟨?_,same _ (by dsimp only at own; omega),same _ (by dsimp only at own; omega)⟩
  unfold demandAt
  congr 1
  all_goals first | exact field 0 (by decide) | exact field 1 (by decide) | exact field 2 (by decide) | exact field 3 (by decide) | exact field 4 (by decide) | exact field 5 (by decide) | exact field 6 (by decide)

private theorem finish_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (count : ℕ) (hc : (s 5).val = count) (frame : (pub 0).val+13 < 2^w) :
    ∃ es t, Runs pub macros (writeFrame 5 62 63 13) s m es t
      (Function.update m ((pub 0).val+13) (word w count)) ∧ traceCost es ≤ 4 := by
  let a := Function.update s 62 (pub 0)
  let b := Function.update a 63 (13 : Word w)
  let c := Function.update b 62 (pub 0 + 13)
  have ra : Runs pub macros (.publicWord 62 0) s m [tick w] a m := Runs.localStep _ rfl rfl
  have rb : Runs pub macros (.constant 63 13) a m [tick w] b m := Runs.localStep _ rfl rfl
  have rc : Runs pub macros (.binary .add 62 62 63) b m [tick w] c m :=
    Runs.localStep _ rfl (by simp [Code.atom,BinaryOp.eval,c,b,a])
  have st := Runs.store pub macros 62 5 c m
  have addr : (c 62).val = (pub 0).val+13 := by
    change (pub 0 + Fin.ofNat _ 13).val = _
    rw [Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega : 13 < 2^w),Nat.mod_eq_of_lt frame]
  have val : c 5 = word w count := by
    have bound := (s 5).isLt
    apply Fin.ext
    rw [word_val _ _ (by omega)]
    simpa [c,b,a] using hc
  rw [addr, val] at st
  have run : Runs pub macros (writeFrame 5 62 63 13) s m _ _ _ := ra.seq (rb.seq (rc.seq st))
  exact ⟨_,_,run,run.cost_le_slots (by decide)⟩

/-- The fixed native compiler lowers every actual data demand, places its seven
addressed words at the start of the output directory, and publishes the number to
frame field 13. Its charge is linear in the number of demands. -/
theorem program_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let d := layout (readings pub) (readings m)
    (pub 0).val+72 < 2^w → 0 < d.pins.teams → d.pins.stride < 2^w →
    d.output+d.count*7 < 2^w → Separate d (readings m) →
    (∀ i < d.count, RowFits w d (readings m) i) →
    ∃ es t, Runs pub macros program s m es t (publish d pub m) ∧
      traceCost es ≤ setup.slots + d.count*(step.slots+1) + 5 := by
  intro d frame teams stride room sep fits
  obtain ⟨es,a,ra,ca,ha⟩ := setup.runReadOnly pub macros m s (setup_safe _ _ _ frame teams stride)
  let M (i : ℕ) := putWords m d.output (emittedPrefix d m i)
  let Inv (i : ℕ) (s : Bank w) (mt : Memory w) := Prepared d i (readings s) ∧ mt = M i
  have init : Inv 0 a m := ⟨ha ▸ setup_eval _ _ _, rfl⟩
  have next (i : ℕ) (hi : i < d.count) (v : Bank w) (mt : Memory w) (iv : Inv i v mt) :
      ∃ fs z mz, Runs pub macros step v mt fs z mz ∧ Inv (i+1) z mz ∧ traceCost fs ≤ step.slots := by
    obtain ⟨hv,rfl⟩ := iv
    obtain ⟨row,howner,hbank⟩ := prefix_input hi sep
    let r := demandAt (readings m) (d.input+i*7)
    have ok := fits i hi
    have fit' : RowFits w d (readings (M i)) i :=
      ⟨ok.input,by simpa only [M,row] using ok.owner,by simpa only [M,row,hbank] using ok.destination,
        by simpa only [M,row] using ok.source⟩
    have words : (record d (readings (M i)) (demandAt (readings (M i)) (d.input+i*7))).map (word w) = encoded d m i := by
      simp only [M, row, record, howner, hbank, encoded]
    obtain ⟨fs,z,rz,hz,cost⟩ := step_runs pub macros v (M i) hv fit' (by omega)
    rw [words] at rz
    refine ⟨fs,z,_,rz,⟨hz,?_⟩,cost⟩
    simp only [M,emittedPrefix,putWords_append,prefix_length]
  obtain ⟨fs,z,mz,loop,ih,cl⟩ := loop_runs 10 5 step d.count (fun _ => step.slots) Inv
    (fun _ _ _ iv => ⟨iv.1.index,iv.1.input.2.1⟩) next 0 (Nat.zero_le _) a m init
  obtain ⟨gs,t,finish,cf⟩ := finish_runs pub macros z mz d.count ih.1.input.2.1 (by omega)
  rw [ih.2] at loop finish
  refine ⟨_,t,ra.seq (loop.seq finish),?_⟩
  rw [cost_append,cost_append]
  simp only [Nat.Ico_zero_eq_range, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id] at cl
  omega

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI
end
