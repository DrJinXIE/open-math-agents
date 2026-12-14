-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0292x1
import OAI.Fused.B0293x0
import OAI.Fused.B0247
import OAI.Fused.B0234
import OAI.Fused.B0207x0
import OAI.Computability.BorderVNP.FiniteDiagonalCellTraceCompact
import OAI.Fused.B0267
import OAI.Fused.B0235x1
import OAI.Fused.B0258x11
import OAI.Fused.B0243x0

-- SOURCE OAI.Computability.BorderVNP.CellPrivateTranslate
section
/-! # Fixed private translation from sparse typed packets to the cell evaluator

The initial packet holds one copy of each original site table and contains
no generator program. The deterministic private machine resolves the public
box references, constructs the repeated-site and profile checks, and prints
the specialized compact validator. Its input and output registers are
separate from the external wire bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- The compiler bounds a profile's selector width by the number of stored
terms. Every profile generated from a crossing decomposition satisfies this bound. -/
def checkedProgram (D : Directory) (k : ℕ) : Stmt :=
  .seq (.loop (.lit k) (.fixed .guess))
    (.seq D.clipProfiles.recordGuards (.seq (sweep (factorBody 0) D.blocks 0) D.countGuards))

/-- On the paper's profile encodings, the checked program equals the full signed validator. -/
theorem checkedProgram_eq (D : Directory) (k : ℕ) (h : D.ProfileWidths) :
    checkedProgram D k = D.program k := by
  rw [checkedProgram,D.clipProfiles_eq h]
  rfl

/-- Real procedure constructing every signed site-box fragment in scan order. -/
noncomputable def factorSweep : Statement Typed.directory (fun D => sweep (factorBody 0) D.blocks 0) :=
  Local.sweepStmt .signed (Procedure.identity Typed.directory)
    (Procedure.constant Typed.directory Local.paramsCode (0,0,0))

/-- Real procedure that prints the gadget-identifier range check with the actual
number of reported positions. -/
noncomputable def rangeSweep : Statement Typed.directory Directory.rangeGuard := by
  let count := (Procedure.listLength Typed.naturals []).comp getReports
  exact Local.sweepStmt .range (Procedure.identity Typed.directory)
    (count.pair (Procedure.constant Typed.directory (prodCode Nat.bits Nat.bits) (0,0)))

/-- The private guessing prefix depends only on the binary wire-count field. -/
noncomputable def guessPrefix : Statement Nat.bits (fun k => .loop (.lit k) (.fixed .guess)) :=
  loopStmt (litAddr (Procedure.identity Nat.bits)) (constStmt Nat.bits (.fixed .guess))

/-- All physical validity and sign checks on the isolated typed directory. -/
noncomputable def checkStmt : Statement Typed.directory (fun D =>
    .seq D.clipProfiles.recordGuards (.seq (sweep (factorBody 0) D.blocks 0) D.countGuards)) :=
  seqStmt getRecordGuards (seqStmt factorSweep
    (seqStmt rangeSweep (subtotalGuardsStmt (Procedure.identity Typed.directory))))

/-- Native deterministic code constructs the complete compact validator on
the actual typed registers. All loop bounds and offsets depend on the data. -/
noncomputable def programStmt : Statement Typed.input (fun x => checkedProgram x.2 x.1) :=
  seqStmt (guessPrefix.comp (Procedure.first Nat.bits Typed.directory))
    (checkStmt.comp (Procedure.second Nat.bits Typed.directory))

/-- Full physical procedure, starting on the sparse wire packet itself. -/
noncomputable def compiler : Procedure (fun x : ℕ × Directory => bits x.2 x.1) id
    (fun x => CellMacro.Generator.serialized 8 (checkedProgram x.2 x.1)) :=
  programStmt.comp Native.decoder

end CellSparse.Packet.Emit

namespace CellPrivate

open CellSparse CellMacro.Generator ExactQuantumFactoring.BitStackProgram
open VPVNP.RAMTape

/-- One fixed finite stack procedure consumes the packet and returns the
chronological serialized program on the output register. -/
noncomputable def translate : Fragment IO :=
  (PrivateProcedure.call Packet.Emit.compiler IO.row).seq (Fragment.moveWord .row .out)

/-- Actual per-input private time, including both moves between clean stack banks. -/
noncomputable def translateClock (D : Directory) (k : ℕ) : ℕ :=
  Packet.Emit.compiler.cost (k,D) + 8*(Packet.bits D k).length +
    16*(serialized 8 (Packet.Emit.checkedProgram D k)).length + 18

/-- Starting from a well-formed sparse cell packet, the actual finite translator
returns the complete requested program and retains all external wire values. -/
theorem translate_run (D : Directory) (k : ℕ) (ext : List Bool) (widths : D.ProfileWidths) :
    ∃ t ≤ translateClock D k, translate.Runs t (io (Packet.bits D k) ext [])
      (io [] ext (serialized 8 (D.program k))) := by
  let out := serialized 8 (Packet.Emit.checkedProgram D k)
  let s := io (Packet.bits D k) ext []
  have hc := Packet.Emit.compiler.ticks_cost (k,D)
  obtain ⟨t,ht,hr⟩ := PrivateProcedure.call_runs Packet.Emit.compiler IO.row hc s rfl
  have hrow : Function.update s IO.row out = io out ext [] := by
    funext p
    cases p <;> rfl
  change (PrivateProcedure.call Packet.Emit.compiler IO.row).Runs t s (Function.update s IO.row out) at hr
  rw [hrow] at hr
  obtain ⟨u,hu,hm⟩ := Fragment.moveWord_run (src:=IO.row) (dst:=IO.out) (by decide) (io out ext []) rfl
  have hout : Function.update (Function.update (io out ext []) IO.row []) IO.out out = io [] ext out := by
    funext p
    cases p <;> rfl
  change (Fragment.moveWord IO.row IO.out).Runs u (io out ext [])
    (Function.update (Function.update (io out ext []) IO.row []) IO.out out) at hm
  rw [hout] at hm
  refine ⟨t+u, ?_, ?_⟩
  · change t ≤ Packet.Emit.compiler.cost (k,D) + 8*(Packet.bits D k).length+8*out.length+12 at ht
    change u ≤ 2*(4*out.length+3) at hu
    change t+u ≤ Packet.Emit.compiler.cost (k,D) + 8*(Packet.bits D k).length + 16*out.length + 18
    omega
  · have h := Fragment.runs_seq _ _ hr hm
    simpa only [translate,s,out,Packet.Emit.checkedProgram_eq D k widths] using h

end CellPrivate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCellTraceAssignment
section
/-! # Private assignments in the native cell-checker trace

Private wire guesses form a fixed-length prefix of the consumed choice tape.
External bits are deterministic and consume no choice. After fixing the prefix,
the signed sum of the remaining checker leaves is precisely the sparse
directory entry at that wire assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Compact

open VPVNP RAMTape BurstRAM RoutingISA RoutingISA.CompactMachine
open CellMacro CellMacro.Generator CellSparse
open private deterministic_run guess_decode setValues from OAI.Fused.B0178x2

/-- All successfully consumed bytecode tapes, with the Boolean terminal sign. -/
def instructionTraces (ops : List Op) (f : Flags) (v : List Bool) :=
  FieldReplay.leaves code CellMacro.negative (budget ops) (f,.fetch) (bank (stream ops) v [])

/-- A nonbranching opcode changes the flags and value stack without consuming a choice. -/
theorem deterministic (o : Op) (ho : o ≠ .guess) (ops : List Op) (f : Flags) (v : List Bool) :
    instructionTraces (o::ops) f v =
      instructionTraces ops (o.effect f v false).1 (o.effect f v false).2 := by
  obtain ⟨d,hd,run⟩ := deterministic_run o ho f (stream ops) v
  have h : budget ops ≤ budget (o::ops) - d := by simp [budget] at *; omega
  change FieldReplay.leaves code CellMacro.negative (budget (o::ops)) (f,.fetch)
    (bank (o.bits ++ stream ops) v []) = _
  rw [show budget (o::ops) = (budget (o::ops)-d)+d by simp [budget] at *; omega,FieldSelect.leaves_segment run]
  exact stableLeaves _ _ (CellMacro.execute ops _ _ _ le_rfl).1 h

private theorem literalPrefix (bits : List Bool) (ops : List Op) (f : Flags) (v : List Bool) :
    instructionTraces (bits.map Op.literal ++ ops) f v = instructionTraces ops f (bits.reverse ++ v) := by
  induction bits generalizing v with
  | nil => rfl
  | cons b bits ih =>
    rw [List.map_cons,List.cons_append,deterministic (.literal b) (by intro h; cases h)]
    simpa [Op.effect] using ih (b::v)

/-- A genuine guess consumes one leading bit and pushes precisely that bit. -/
theorem guess (ops : List Op) (f : Flags) (v : List Bool) (bs : List Bool) (sg : Bool) :
    (bs,sg) ∈ instructionTraces (.guess::ops) f v ↔
      ∃ b tail, bs = b::tail ∧ (tail,sg) ∈ instructionTraces ops f (b::v) := by
  let n := budget ops
  have h : budget (.guess::ops) = (n+1+1)+2 := by simp [n,budget,Op.ticks]; omega
  change (bs,sg) ∈ FieldReplay.leaves code CellMacro.negative _ (f,.fetch)
    (bank (Op.guess.bits ++ stream ops) v []) ↔ _
  rw [h,FieldSelect.leaves_segment (guess_decode f (stream ops) v)]
  rw [FieldReplay.mem_choose_iff _ _ _ _ _ _ _ (show code (f,.choose) = _ from rfl)]
  simp only [FieldReplay.leaves,code,setValues]
  cases bs with
  | nil => simp
  | cons b bs => cases b <;> simp [instructionTraces,n,bank]

/-- The first bits in chronological order are exactly the private wire bits in
reverse address order. Every remaining bit belongs to the sparse validator. -/
theorem guess_prefix (k : ℕ) (ops : List Op) (f : Flags) (v bs : List Bool) (sg : Bool) :
    (bs,sg) ∈ instructionTraces (List.replicate k .guess ++ ops) f v ↔
      k ≤ bs.length ∧ (bs.drop k,sg) ∈ instructionTraces ops f ((bs.take k).reverse ++ v) := by
  induction k generalizing v bs with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,guess]
    cases bs with
    | nil => simp
    | cons b bs => simp [ih,List.reverse_cons,List.append_assoc]

/-- The directory's traces conditioned on one particular wire assignment.
Its temporary guesses are still ordinary native choice tapes. -/
def assignmentTails (D : Directory) (e : List ℕ) (wires external : List Bool) :=
  instructionTraces (D.checkAssignment.expand e) ⟨true,false⟩ (wires ++ external)

private theorem program_eq (D : Directory) (k : ℕ) (e : List ℕ) :
    (D.program k).expand e = List.replicate k .guess ++ D.checkAssignment.expand e := by
  simp [Directory.program,Stmt.expand,NatExpr.eval,List.flatMap_def,List.map_const']

/-- Decode the true private-wire assignment and the exact remaining choice
tape from a successful trace of the fully seeded directory. -/
theorem directory_prefix (D : Directory) (k : ℕ) (external : List Bool) (e : List ℕ)
    (bs : List Bool) (sg : Bool) :
    (bs,sg) ∈ instructionTraces ((withExternal external (D.program k)).expand e) ⟨true,false⟩ [] ↔
      k ≤ bs.length ∧ (bs.drop k,sg) ∈ assignmentTails D e (bs.take k).reverse external := by
  rw [withExternal,expand_push,literalPrefix,List.reverse_reverse,List.append_nil,program_eq,guess_prefix]
  rfl

/-- Every returning native tape in the physical checker has the advertised
wire prefix and exactly one chronological residual tape. The converse
constructs a true private call trace for every such residual tape. -/
theorem native_assignment_iff {w : ℕ} (gen : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (D : Directory) (k : ℕ) (external : List Bool) (e : List ℕ) {genCost : ℕ}
    (compiled : gen.Runs genCost (io payload [] [])
      (io [] [] (stream ((withExternal external (D.program k)).expand e)).reverse))
    (time : let ops := (withExternal external (D.program k)).expand e
      2*(3*((CompactFrame.pack w payload).length*w)+genCost+(2*(stream ops).length+1)+budget ops) ≤ n^25)
    (bs : List Bool) (sg : Bool) :
    (bs,TeamPrivateCall.sign (some sg)) ∈ choices gen n (CompactFrame.pack w payload) ↔
      k ≤ bs.length ∧ (bs.drop k,sg) ∈ assignmentTails D e (bs.take k).reverse external := by
  rw [packed_choices_iff gen n hw payload _ compiled time]
  exact directory_prefix D k external e bs sg

/-- A prescribed assignment and residual checker tape encode a unique full
native tape, including the order in which guessed wires are pushed onto the stack. -/
theorem native_assignment_encode {w : ℕ} (gen : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (D : Directory) {k : ℕ} (external : List Bool) (e : List ℕ) {genCost : ℕ}
    (compiled : gen.Runs genCost (io payload [] [])
      (io [] [] (stream ((withExternal external (D.program k)).expand e)).reverse))
    (time : let ops := (withExternal external (D.program k)).expand e
      2*(3*((CompactFrame.pack w payload).length*w)+genCost+(2*(stream ops).length+1)+budget ops) ≤ n^25)
    (x : Fin k → Bool) (tail : List Bool) (sg : Bool) :
    ((List.ofFn x).reverse ++ tail,TeamPrivateCall.sign (some sg)) ∈ choices gen n (CompactFrame.pack w payload) ↔
      (tail,sg) ∈ assignmentTails D e (List.ofFn x) external := by
  rw [native_assignment_iff gen n hw payload D k external e compiled time]
  have hlen : (List.ofFn x).reverse.length = k := by simp
  have hd : ((List.ofFn x).reverse ++ tail).drop k = tail := by
    simpa only [hlen] using (List.drop_left (l₁ := (List.ofFn x).reverse) (l₂ := tail))
  have ht : ((List.ofFn x).reverse ++ tail).take k = (List.ofFn x).reverse := by
    simpa only [hlen] using (List.take_left (l₁ := (List.ofFn x).reverse) (l₂ := tail))
  simp [hd,ht]

/-- Native choices of the fixed typed directory translator and evaluator, with
the metadata parser, literal seeding and clock of the actual library slot. -/
theorem typed_native_assignment {w n : ℕ} (D : Directory) (k : ℕ) (external : List Bool)
    (width : 0 < w) (profile : D.ProfileWidths)
    (time : let payload := Packet.input D k external
      let ops := (withExternal external (D.program k)).expand []
      2*(3*((CompactFrame.pack w payload).length*w)+
        CompactPacket.generationCost 8 (Packet.bits D k) external (D.program k) (CellPrivate.translateClock D k)+
        (2*(stream ops).length+1)+budget ops) ≤ n^25)
    (x : Fin k → Bool) (tail : List Bool) (sg : Bool) :
    ((List.ofFn x).reverse ++ tail,TeamPrivateCall.sign (some sg)) ∈
      choices (CompactPacket.driver CellPrivate.translate 8 3) n (CompactFrame.pack w (Packet.input D k external)) ↔
      (tail,sg) ∈ assignmentTails D [] (List.ofFn x) external := by
  obtain ⟨t,ht,translation⟩ := CellPrivate.translate_run D k external profile
  obtain ⟨cost,hc,run⟩ := CompactPacket.driver_run CellPrivate.translate 8 3 (Packet.bits D k)
    external (D.program k) (D.program_fitsDepth k) translation
  apply native_assignment_encode _ n width _ D external [] run _ x tail sg
  dsimp only [Packet.input,CompactPacket.generationCost] at time hc ⊢
  omega

private theorem signedSum {K Q : Type} [DecidableEq K] (C : StackCode K Q) (neg : Q → Bool)
    (t : ℕ) (q : Q) (s : Stacks K) :
    (∑ p ∈ FieldReplay.leaves C neg t q s, TeamTape.haltWeight true p.2) = TeamStack.paths C neg t q s := by
  induction t generalizing q s with
  | zero => simp [TeamStack.paths,FieldReplay.leaves]
  | succ t ih =>
    cases h : C q with
    | choose l r =>
      simp only [TeamStack.paths,FieldReplay.leaves,h,Finset.sum_disjUnion,Finset.sum_map]
      exact congrArg₂ (·+·) (ih l s) (ih r s)
    | halt a => cases a <;> simp [TeamStack.paths,FieldReplay.leaves,h,TeamTape.haltWeight]
    | _ => simp [TeamStack.paths,FieldReplay.leaves,h,ih]

/-- Summing actual residual native paths for one fixed wire assignment gives
its signed directory weight. Distinct wire assignments are separated before
any sum over the auxiliary checker choices. -/
theorem assignmentTails_sum (D : Directory) (e : List ℕ) (wires external : List Bool) :
    (∑ p ∈ assignmentTails D e wires external, TeamTape.haltWeight true p.2) =
      D.weight (lookup (wires ++ external)) := by
  rw [assignmentTails,instructionTraces,signedSum,(CellMacro.execute _ _ _ _ le_rfl).2,D.value_checkAssignment]
  simp [TeamTape.haltWeight]

end FiniteDiagonal.CellTrace.Compact

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCellTraceCopied
section
/-! # Connecting repeated field boxes to one private wire-guess prefix

The repeated box addresses each copy's interior and exterior wires together.
The private interpreter instead guesses one contiguous prefix. Guess the entire
repeated wire interval and use one strided equality record to tie every exterior
position to its delivered literal. The actual bit-major joint report follows
the delivered exterior bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Copied

open Crossing CellSparse FieldDirectory VPVNP.RAMSerialization
open scoped Classical BigOperators

variable {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network d P bits)

/-- The private edge lanes of one copy. -/
abbrev Internal := Σ e : N.Edge, Fin (N.width e)
/-- The supplied port lanes of one copy. -/
abbrev Supplied (bits : P → ℕ) := Σ p : P, Fin (bits p)

private noncomputable def index {copies : ℕ} (i : Fin copies) (wire : Wire N) : Fin (Copies.width N copies) :=
  finProdFinEquiv (i,wireNumber N wire)

/-- Every initial guessed bit is an interior or exterior lane of exactly one copy. -/
noncomputable def guessedEquiv (copies : ℕ) :
    (Fin copies → N.Assignment) × (Fin copies → Ports bits) ≃ (Fin (Copies.width N copies) → Bool) where
  toFun pair j :=
    let i := finProdFinEquiv.symm j
    match (wireNumber N).symm i.2 with
    | .inl ⟨e,k⟩ => pair.1 i.1 e k
    | .inr ⟨p,k⟩ => pair.2 i.1 p k
  invFun f := (fun i e k => f (index N i (.inl ⟨e,k⟩)), fun i p k => f (index N i (.inr ⟨p,k⟩)))
  left_inv := by
    rintro ⟨a,y⟩
    apply Prod.ext <;> funext i v k <;> simp only [index,Equiv.symm_apply_apply]
  right_inv := by
    intro g
    funext j
    obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨u,rfl⟩ := (wireNumber N).surjective k
    cases u <;> simp [index]

/-- Supplied lanes arrive in copy order, then the directory's exterior-bit order. -/
noncomputable def publicBits {copies : ℕ} (x : Fin copies → Ports bits) : List Bool :=
  List.ofFn fun j : Fin (copies * Fintype.card (Supplied bits)) =>
    let i := finProdFinEquiv.symm j
    let p := (Fintype.equivFin (Supplied bits)).symm i.2
    x i.1 p.1 p.2

variable {F : Type*} [Fintype F]

/-- Same payload as the single-tape field scalar multiplier. -/
def reportBits {w : ℕ} (c : Fin (Fintype.card F) → Fin w → Bool) :=
  Burst.payload fun i j => c j i

private theorem reportBits_eq {w : ℕ} (c : Fin (Fintype.card F) → Fin w → Bool) :
    reportBits c = List.ofFn fun j : Fin (w*Fintype.card F) =>
      c (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1 := by
  rw [List.ofFn_mul]
  unfold reportBits Burst.payload
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  symm
  simpa only [finProdFinEquiv,Equiv.coe_fn_mk,Nat.add_comm,Nat.mul_comm] using
    congrArg (fun z : Fin w × Fin (Fintype.card F) => c z.2 z.1) (finProdFinEquiv.symm_apply_apply (i,j))

/-- The native external literal stack includes the delivered boundary and joint subtotal. -/
noncomputable def external {copies w : ℕ} (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :=
  publicBits x ++ reportBits c

/-- Source and destination of the repeated equality row tying each guessed exterior lane. -/
noncomputable def guessedPort : CellSparse.Port :=
  ⟨Fintype.card (Internal N),Fintype.card (Wire N),1⟩

/-- Beginning and stride of the corresponding delivered exterior lane. -/
noncomputable def deliveredPort (copies : ℕ) : CellSparse.Port :=
  ⟨Copies.width N copies,Fintype.card (Supplied bits),1⟩

/-- Both repetitions use a single stored table list and a single stored tie
record for all exterior lanes, independent of the multiplicity. -/
noncomputable def directory (sites : List N.Site) (table : N.Tables F) (copies w : ℕ) : Directory :=
  let original := Copies.directory N sites table copies w
  { original with
    records := .equal copies (Fintype.card (Supplied bits)) (guessedPort N) (deliveredPort N copies) :: original.records
    reportedCounts := original.reportedCounts.map (List.map (copies * Fintype.card (Supplied bits) + ·)) }

private theorem lookupPrefix {k : ℕ} (f : Fin k → Bool) (tail : List Bool) (i : Fin k) :
    CellSparse.lookup (List.ofFn f ++ tail) i.val = f i := by
  simp only [CellSparse.lookup,List.head?_drop,List.getElem?_append_left (by simp : i.val < (List.ofFn f).length),
    List.getElem?_ofFn,dite_eq_left i.isLt,Fin.eta,Option.getD_some]

private theorem lookupSuffix {k : ℕ} (f : Fin k → Bool) (tail : List Bool) (i : ℕ) :
    CellSparse.lookup (List.ofFn f ++ tail) (k+i) = CellSparse.lookup tail i := by
  simp only [CellSparse.lookup,List.head?_drop,List.getElem?_append_right (by simp : (List.ofFn f).length ≤ k+i),
    List.length_ofFn,Nat.add_sub_cancel_left]

/-- Every physical wire address in the interpreter's stack agrees with the
repeated field-box bank. The supplied suffix remains present verbatim. -/
theorem lookup_guessed {copies : ℕ} (a : Fin copies → N.Assignment) (y : Fin copies → Ports bits) (tail : List Bool) :
    CellSparse.lookup (List.ofFn (guessedEquiv N copies (a,y)) ++ tail) = Copies.bank N a y (CellSparse.lookup tail) := by
  funext j
  by_cases h : j < Copies.width N copies
  · let i : Fin (Copies.width N copies) := ⟨j,h⟩
    rw [lookupPrefix (guessedEquiv N copies (a,y)) tail i]
    simp only [Copies.bank,dite_eq_left h,FieldDirectory.bank,Fin.eta]
    rw [dite_eq_left ((finProdFinEquiv.symm (⟨j,h⟩ : Fin (copies*Fintype.card (Wire N)))).2.isLt)]
    rfl
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [lookupSuffix,Copies.bank,dite_eq_right (by omega),Nat.add_sub_cancel_left]

private theorem guessed_read {copies : ℕ} (a : Fin copies → N.Assignment) (y : Fin copies → Ports bits)
    (tail : List Bool) (i : Fin copies) (j : Fin (Fintype.card (Supplied bits))) :
    CellSparse.lookup (List.ofFn (guessedEquiv N copies (a,y)) ++ tail) ((guessedPort N).atBit i.val j.val) =
      let p := (Fintype.equivFin (Supplied bits)).symm j
      y i p.1 p.2 := by
  let p := (Fintype.equivFin (Supplied bits)).symm j
  have pos : (guessedPort N).atBit i.val j.val = (index N i (.inr p)).val := by
    simp [guessedPort,CellSparse.Port.atBit,index,number_external,p,Nat.add_comm,Nat.mul_comm]; omega
  rw [pos,lookupPrefix]
  simp [guessedEquiv,index,p]

private theorem delivered_read {copies w : ℕ} (g : Fin (Copies.width N copies) → Bool)
    (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool)
    (i : Fin copies) (j : Fin (Fintype.card (Supplied bits))) :
    CellSparse.lookup (List.ofFn g ++ external x c) ((deliveredPort N copies).atBit i.val j.val) =
      let p := (Fintype.equivFin (Supplied bits)).symm j
      x i p.1 p.2 := by
  have pos : (deliveredPort N copies).atBit i.val j.val = Copies.width N copies + (finProdFinEquiv (i,j)).val := by
    simp [deliveredPort,CellSparse.Port.atBit,Nat.add_comm,Nat.mul_comm]; omega
  rw [pos,lookupSuffix,external,publicBits,lookupPrefix]
  let read := fun (u : Fin copies × Fin (Fintype.card (Supplied bits))) =>
    let p := (Fintype.equivFin (Supplied bits)).symm u.2
    x u.1 p.1 p.2
  exact congrArg read (finProdFinEquiv.symm_apply_apply (i,j))

/-- The one repeated public record admits precisely the guessed exterior
bits supplied on this actual external literal stack. -/
theorem ties_iff {copies w : ℕ} (a : Fin copies → N.Assignment) (y x : Fin copies → Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) :
    equalValid (CellSparse.lookup (List.ofFn (guessedEquiv N copies (a,y)) ++ external x c))
      copies (Fintype.card (Supplied bits)) (guessedPort N) (deliveredPort N copies) ↔ y = x := by
  constructor
  · intro h
    funext i p k
    let j := Fintype.equivFin (Supplied bits) ⟨p,k⟩
    have hj := h i.val i.isLt j.val j.isLt
    rw [guessed_read N a y _ i j,delivered_read N _ x c i j] at hj
    let ly := fun s : Supplied bits => y i s.1 s.2
    let lx := fun s : Supplied bits => x i s.1 s.2
    have he := (Fintype.equivFin (Supplied bits)).symm_apply_apply ⟨p,k⟩
    exact (congrArg ly he).symm.trans (hj.trans (congrArg lx he))
  · rintro rfl i hi j hj
    exact (guessed_read N a y _ ⟨i,hi⟩ ⟨j,hj⟩).trans (delivered_read N _ y c ⟨i,hi⟩ ⟨j,hj⟩).symm

/-- For every interior assignment there is exactly one aligned full guess
prefix, and every aligned prefix decodes to exactly one interior assignment. -/
noncomputable def alignedEquiv {copies w : ℕ} (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    (Fin copies → N.Assignment) ≃ {g : Fin (Copies.width N copies) → Bool //
      equalValid (CellSparse.lookup (List.ofFn g ++ external x c)) copies (Fintype.card (Supplied bits))
        (guessedPort N) (deliveredPort N copies)} where
  toFun a := ⟨guessedEquiv N copies (a,x),(ties_iff N a x x c).mpr rfl⟩
  invFun g := ((guessedEquiv N copies).symm g.val).1
  left_inv := by intro a; simp
  right_inv := by
    rintro ⟨g,hg⟩
    obtain ⟨⟨a,y⟩,rfl⟩ := (guessedEquiv N copies).surjective g
    have hy := (ties_iff N a y x c).mp hg
    subst y
    apply Subtype.ext
    simp

/-- The shifted joint-report address reads exactly its bit in the suffix of the
actual interpreter stack and in the original repeated-box validator. -/
theorem report_read {copies w : ℕ} (g : Fin (Copies.width N copies) → Bool) (x : Fin copies → Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) (v : Fin (Fintype.card F)) (i : Fin w) :
    lookup (List.ofFn g ++ external x c) (copies*Fintype.card (Supplied bits)+Copies.claimAddress N copies w v i) =
      c v i := by
  have h : copies*Fintype.card (Supplied bits)+Copies.claimAddress N copies w v i =
    Copies.width N copies + (copies*Fintype.card (Supplied bits)+(finProdFinEquiv (i,v)).val) := by
    unfold Copies.claimAddress; omega
  rw [h,lookupSuffix,external,publicBits,lookupSuffix,reportBits_eq]
  simp only [lookup,List.head?_drop,List.getElem?_ofFn,dite_eq_left (finProdFinEquiv (i,v)).isLt,
    Fin.eta,Option.getD_some]
  exact congrArg (fun z : Fin w × Fin (Fintype.card F) => c z.2 z.1) (finProdFinEquiv.symm_apply_apply (i,v))

private theorem wordShift (b old : ℕ → Bool) (shift : ℕ) (as : List ℕ)
    (h : ∀ i ∈ as, b (shift+i) = old i) :
    word b (as.map (shift+·)) = word old as := by
  induction as with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,word,word,h i List.mem_cons_self,ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

open private bank_claim from OAI.Fused.B0243x0

/-- The literal field-directory entry of an aligned guessed prefix is exactly
the original repeated-box entry. Every prefix with a false exterior guess
contributes zero, even if its guessed field counts happen to pass. -/
theorem directory_weight {copies w : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (y x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    (directory N sites table copies w).weight
        (lookup (List.ofFn (guessedEquiv N copies (a,y)) ++ external x c)) =
      if y = x then (Copies.directory N sites table copies w).weight (Copies.bank N a x (Copies.claimBits w c)) else 0 := by
  let b := lookup (List.ofFn (guessedEquiv N copies (a,y)) ++ external x c)
  let old := Copies.bank N a y (Copies.claimBits w c)
  let B := Copies.directory N sites table copies w
  let D := directory N sites table copies w
  let obs := (Copies.ids N sites table a y).map fun j => (false,some j)
  have hd : D.observations b = some obs := by
    change B.observations b = some obs
    dsimp only [b]
    rw [lookup_guessed]
    apply Copies.observations
  have ho : B.observations old = some obs := Copies.observations N sites table w a y (Copies.claimBits w c)
  have hguard : ((∀ r ∈ D.records, r.Valid D.boxes b) ↔ y = x) := by
    simpa [D,directory,Copies.directory,Record.Valid] using (ties_iff N a y x c)
  have recOld : ∀ r ∈ B.records, r.Valid B.boxes old := by simp [B,Copies.directory,Record.Valid]
  have hw (row : List ℕ) (hr : row ∈ B.reportedCounts) :
      word b (row.map (copies*Fintype.card (Supplied bits)+·)) = word old row := by
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hr
    apply wordShift
    intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact (report_read N _ x c v i).trans (bank_claim N a y c v i).symm
  have counts : (countsValid b D.reportedCounts obs ↔ countsValid old B.reportedCounts obs) := by
    change countsValid b (B.reportedCounts.map (List.map (copies*Fintype.card (Supplied bits)+·))) obs ↔ _
    constructor
    · rintro ⟨hr,hc⟩
      refine ⟨by simpa using hr,fun i => ?_⟩
      have hi := hc ⟨i.val,by simp⟩
      simpa only [Fin.getElem_fin,List.getElem_map,hw _ (List.getElem_mem _)] using hi
    · rintro ⟨hr,hc⟩
      refine ⟨by simpa using hr,fun i => ?_⟩
      have hi := hc ⟨i.val,by simpa using i.isLt⟩
      simpa only [Fin.getElem_fin,List.getElem_map,hw _ (List.getElem_mem _)] using hi
  by_cases hy : y = x
  · subst y
    change D.weight b = if x = x then B.weight old else 0
    have hg : ((∀ r ∈ D.records, r.Valid D.boxes b) ∧ countsValid b D.reportedCounts obs) ↔
      ((∀ r ∈ B.records, r.Valid B.boxes old) ∧ countsValid old B.reportedCounts obs) :=
      ⟨fun h => ⟨recOld,counts.mp h.2⟩,fun h => ⟨hguard.mpr rfl,counts.mpr h.2⟩⟩
    simp only [ite_true,Directory.weight,hd,ho,hg]
  · change D.weight b = if y = x then _ else 0
    have bad : ¬((∀ r ∈ D.records, r.Valid D.boxes b) ∧ countsValid b D.reportedCounts obs) := fun h => hy (hguard.mp h.1)
    simp only [ite_eq_right hy,Directory.weight,hd,ite_eq_right bad]

/-- Conditioning on the true interior and guessed boundary before summing
residual native checker tapes gives the guarded repeated-box entry. -/
theorem residual_sum {copies w : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (y x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    (∑ p ∈ Compact.assignmentTails (directory N sites table copies w) [] (List.ofFn (guessedEquiv N copies (a,y)))
      (external x c), TeamTape.haltWeight true p.2) =
      if y = x then (Copies.directory N sites table copies w).weight (Copies.bank N a x (Copies.claimBits w c)) else 0 :=
  (Compact.assignmentTails_sum ..).trans (directory_weight ..)

end FiniteDiagonal.CellTrace.Copied

end BorderVNP
end Computability
end OAI
end
