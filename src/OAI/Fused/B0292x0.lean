-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0284x2
import OAI.Fused.B0096
import OAI.Fused.B0193x0
import OAI.Fused.B0234
import OAI.Fused.B0285x0
import OAI.Fused.B0247
import OAI.Computability.BorderVNP.CellPacketInputSize
import OAI.Fused.B0267

-- SOURCE OAI.Computability.BorderVNP.CellTableTermEmit
section
/-! # Printing Boolean lists and filtered one-copy tables

A table's selected row list carries the original binary row numbers. The
temporary depth in the Boolean disjunction instead counts already retained
operands. This distinction is observable in the exact descriptor bytes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure (boolCode)

variable {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}

/-- Supply a binary ordinal and fetch the named entry from its original typed list. -/
private noncomputable def withEntry (b : β) {items : α → List β}
    (hl : Procedure ea (listCode eb) items) :
    Procedure (prodCode ea Nat.bits) (prodCode ea eb)
      (fun x => (x.1, ((items x.1).drop x.2).headD b)) := by
  let env := Procedure.first ea Nat.bits
  let i := Procedure.second ea Nat.bits
  exact env.pair ((Procedure.listGet eb b).comp (i.pair (hl.comp env)))

/-- Emit a conjunction over the entries of an explicitly supplied typed list. -/
noncomputable def allList (b : β) {items : α → List β} {t : α → β → Term}
    (hl : Procedure ea (listCode eb) items)
    (ht : Boolean (prodCode ea eb) (fun z => t z.1 z.2)) :
    Boolean ea (fun x => Term.all ((items x).map (t x))) := by
  let q := allRange (t := fun x i => t x (((items x).drop i).headD b))
    ((NativeAIG.Emission.listUnaryLength eb b).comp hl) (preBool ht (withEntry b hl))
  exact q.congrFun (fun x => congrArg (fun l => CellMacro.Generator.serialized 8
    ((Term.all) l |>.emit x.2)) (map_range_getD (items x.1) b (t x.1)))

/-- Emit a disjunction over the entries of an explicitly supplied typed list. -/
noncomputable def anyList (b : β) {items : α → List β} {t : α → β → Term}
    (hl : Procedure ea (listCode eb) items)
    (ht : Boolean (prodCode ea eb) (fun z => t z.1 z.2)) :
    Boolean ea (fun x => Term.any ((items x).map (t x))) := by
  let q := anyRange (t := fun x i => t x (((items x).drop i).headD b))
    ((NativeAIG.Emission.listUnaryLength eb b).comp hl) (preBool ht (withEntry b hl))
  exact q.congrFun (fun x => congrArg (fun l => CellMacro.Generator.serialized 8
    ((Term.any) l |>.emit x.2)) (map_range_getD (items x.1) b (t x.1)))

/-- Emit a test of a little-endian word whose addresses are given by explicit
wire entries, in their actual list order. -/
noncomputable def wordIsList (b : β) {items : α → List β} {a : α → β → NatExpr} {j : α → ℕ}
    (hl : Procedure ea (listCode eb) items) (hj : Procedure ea Nat.bits j)
    (ha : Address (prodCode ea eb) (fun z => a z.1 z.2)) :
    Boolean ea (fun x => wordIs ((items x).map (a x)) (j x)) := by
  let q := wordIsRange (a := fun x i => a x (((items x).drop i).headD b))
    ((NativeAIG.Emission.listUnaryLength eb b).comp hl) hj (preAddr ha (withEntry b hl))
  exact q.congrFun (fun x => congrArg (fun l => CellMacro.Generator.serialized 8
    ((fun l => wordIs l (j x.1)) l |>.emit x.2)) (map_range_getD (items x.1) b (a x.1)))

private def selected {γ : Type} (test : γ → Bool) (rows : List γ) : List ℕ :=
  rows.zipIdx.filterMap fun r => if test r.1 then some r.2 else none

private theorem selected_eq (test : γ → Bool) (rows : List γ) :
    (rows.mapIdx (fun i v => if test v then [i] else [])).flatten = selected test rows := by
  rw [List.mapIdx_eq_zipIdx_map,selected,List.filterMap_eq_flatMap_toList,List.flatMap_def]
  congr 1
  apply List.map_congr_left
  rintro ⟨v,i⟩ _
  change (if test v then [i] else []) = (if test v then some i else none).toList
  cases test v <;> rfl

private noncomputable def selectedRows (c : γ) {rows : α → List γ} {test : α → γ → Bool}
    (hr : Procedure ea (listCode ec) rows)
    (ht : Procedure (prodCode ea ec) boolCode (fun z => test z.1 z.2)) :
    Procedure ea (listCode Nat.bits) (fun x => selected (test x) (rows x)) := by
  let context := prodCode ea (prodCode Nat.bits ec)
  let arg := Procedure.first ea (prodCode Nat.bits ec)
  let entry := Procedure.second ea (prodCode Nat.bits ec)
  let i := (Procedure.first Nat.bits ec).comp entry
  let v := (Procedure.second Nat.bits ec).comp entry
  let nil := Procedure.constant context (listCode Nat.bits) []
  let one := (Procedure.listCons Nat.bits).comp (i.pair nil)
  let item := Procedure.conditional (ht.comp (arg.pair v)) one nil
  let chunks := (Procedure.listMapIdxWith (f := fun x i v => if test x v then [i] else [])
    c [] item).comp ((Procedure.identity ea).pair hr)
  exact ((Procedure.listFlatten Nat.bits 0).comp chunks).congrFun
    (fun x => selected_eq (test x) (rows x))

/-- Print the source's complete row test, including its original row numbers,
filter predicate, binary word comparison, and left-to-right retained order. -/
noncomputable def rowTestList (defaultWire : β) (defaultRow : γ)
    {ws : α → List β} {rs : α → List γ} {addr : α → β → NatExpr} {test : α → γ → Bool}
    (hw : Procedure ea (listCode eb) ws) (hr : Procedure ea (listCode ec) rs)
    (ha : Address (prodCode ea eb) (fun z => addr z.1 z.2))
    (ht : Procedure (prodCode ea ec) boolCode (fun z => test z.1 z.2)) :
    Boolean ea (fun x => rowTest ((ws x).map (addr x)) (test x) (rs x)) := by
  let env := Procedure.first ea Nat.bits
  let j := Procedure.second ea Nat.bits
  let data := Procedure.first (prodCode ea Nat.bits) eb
  let wire := Procedure.second (prodCode ea Nat.bits) eb
  let lanes := preAddr ha ((env.comp data).pair wire)
  let testRow := wordIsList (a := fun (x : α × ℕ) b => addr x.1 b) defaultWire (hw.comp env) j lanes
  let code := anyList (t := fun (x : α) j => wordIs ((ws x).map (addr x)) j)
    0 (selectedRows defaultRow hr ht) testRow
  refine code.congrFun ?_
  intro x
  apply congrArg (fun ts => CellMacro.Generator.serialized 8 ((Term.any ts).emit x.2))
  rw [selected, List.map_filterMap]
  apply congrArg (fun f => (rs x.1).zipIdx.filterMap f)
  funext r
  cases test x.1 r.1 <;> rfl

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellFactorEmit
section
/-! # Native printing of private one-copy factor instructions

The typed constructor selects a concrete Boolean table, sign table, identifier table or unary
equality. Each emitted row is selected by its original index. The gadget count generator
retains its caller-supplied symbolic row and shifts the selector under the candidate loop.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α γ : Type} {ea : α → List Bool} {ec : γ → List Bool}

private noncomputable def ifBool {test : α → Bool} {yes no : α → Term}
    (ht : Procedure ea Procedure.boolCode test) (hy : Boolean ea yes) (hn : Boolean ea no) :
    Boolean ea (fun x => if test x then yes x else no x) := by
  let c := ht.comp (Procedure.first ea Nat.bits)
  exact (Procedure.conditional c hy hn).congrFun (fun x => by
    cases h : test x.1 <;> simp [h])

private noncomputable def rowsBool (d : γ) {off : α → NatExpr} {ws : α → List ℕ}
    {rs : α → List γ} {test : α → γ → Bool}
    (ho : Address ea off) (hw : Procedure ea Typed.naturals ws) (hr : Procedure ea (listCode ec) rs)
    (ht : Procedure (prodCode ea ec) Procedure.boolCode (fun z => test z.1 z.2)) :
    Boolean ea (fun x => rowTest (tableWires (off x) (ws x)) (test x) (rs x)) := by
  let a := addAddr (preAddr ho (Procedure.first ea Nat.bits)) (litAddr (Procedure.second ea Nat.bits))
  exact rowTestList 0 d hw hr a ht

private noncomputable def unaryPass {aux : α → ℕ} {f : α → Factor} {off copy : α → NatExpr}
    (ha : Procedure ea Nat.bits aux) (hf : Procedure ea Typed.factor f) (ho : Address ea off) (hc : Address ea copy) :
    Boolean ea (fun x =>
      (Term.wire (.add (off x) (.lit (FactorData.unaryFields (f x)).1))).equal
        (.wire (((FactorData.unaryFields (f x)).2.shift (aux x)).expr (copy x) (.lit 0)))) := by
  let u := FactorData.unaryP hf
  let n := (Procedure.first ..).comp u
  let p := FactorData.shiftPort ha ((Procedure.second ..).comp u)
  exact equalBool (wireBool (addAddr ho (litAddr n))) (wireBool (portAddr p hc (constAddr ea (.lit 0))))

/-- Print the presence/Boolean test of an actual table or shifted unary port. -/
noncomputable def factorPassBool {aux : α → ℕ} {f : α → Factor} {off copy : α → NatExpr}
    (ha : Procedure ea Nat.bits aux) (hf : Procedure ea Typed.factor f)
    (ho : Address ea off) (hc : Address ea copy) :
    Boolean ea (fun x => factorPass (off x) (copy x) ((f x).shift (aux x))) := by
  let ws := FactorData.wiresP hf
  let bs := FactorData.boolRowsP hf
  let ids := FactorData.idsP hf
  let truth := rowsBool (test := fun _ => (id : Bool → Bool)) false ho ws bs (Procedure.second ..)
  let signed := rowsBool (test := fun _ _ => true) false ho ws bs (Procedure.constant _ _ true)
  let gadget := rowsBool (test := fun _ _ => true) 0 ho ws ids (Procedure.constant _ _ true)
  let p := ifBool (FactorData.tagP true false false false hf) truth
    (ifBool (FactorData.tagP false true false false hf) signed
      (ifBool (FactorData.tagP false false true false hf) gadget (unaryPass ha hf ho hc)))
  exact p.congrFun (fun x => by cases h : f x.1 <;>
    simp only [h,FactorData.tag,FactorData.wires,FactorData.boolRows,FactorData.ids,FactorData.unaryFields,
      Factor.shift,factorPass,ite_true,ite_false,Bool.false_eq_true])

/-- Print the sign-toggle expression of the actual selected factor constructor. -/
noncomputable def factorSignBool {aux : α → ℕ} {f : α → Factor} {off : α → NatExpr}
    (hf : Procedure ea Typed.factor f) (ho : Address ea off) :
    Boolean ea (fun x => factorSign (off x) ((f x).shift (aux x))) := by
  let t := rowsBool (test := fun _ => (id : Bool → Bool)) false ho (FactorData.wiresP hf) (FactorData.boolRowsP hf)
    (Procedure.second ..)
  let p := ifBool (FactorData.tagP false true false false hf) t (constBool ea (.lit false))
  exact p.congrFun (fun x => by cases h : f x.1 <;> simp [h,FactorData.tag,FactorData.wires,
    FactorData.boolRows,Factor.shift,factorSign])

/-- Print the full signed table-factor instruction in its relocated private assignment bank. -/
noncomputable def factorBodyStmt {aux : α → ℕ} {f : α → Factor} {idx off copy : α → NatExpr}
    (ha : Procedure ea Nat.bits aux) (hf : Procedure ea Typed.factor f)
    (ho : Address ea off) (hc : Address ea copy) :
    Statement ea (fun x => factorBody (aux x) (f x) (idx x) (off x) (copy x)) := by
  let physical := addAddr (litAddr ha) ho
  exact seqStmt (guardBool (factorPassBool ha hf physical hc)) (signBool (factorSignBool (aux := aux) hf physical))

/-- Physically emit the range guard including comparison of each selected ID against the report length. -/
noncomputable def rangeBodyStmt {limit : α → ℕ} {f : α → Factor} {off : α → NatExpr}
    (hl : Procedure ea Nat.bits limit) (hf : Procedure ea Typed.factor f) (ho : Address ea off) :
    Statement ea (fun x => (rangeTerm (limit x) (off x) (f x)).guard) := by
  let test := Procedure.binaryLe.comp ((hl.comp (Procedure.first ea Nat.bits)).pair (Procedure.second ea Nat.bits))
  let t := rowsBool (test := fun x v => decide (limit x ≤ v)) 0 ho (FactorData.wiresP hf) (FactorData.idsP hf) test
  let p := ifBool (FactorData.tagP false false true false hf) (notBool t) (constBool ea (.lit true))
  apply guardBool
  exact p.congrFun (fun x => by cases h : f x.1 <;> simp [h,FactorData.tag,FactorData.wires,FactorData.ids,rangeTerm])

/-- Print the gadget selection bit using the original row IDs and an independently computed query ID. -/
noncomputable def factorSelectBool {id aux : α → ℕ} {f : α → Factor} {off : α → NatExpr}
    (hi : Procedure ea Nat.bits id) (hf : Procedure ea Typed.factor f) (ho : Address ea off) :
    Boolean ea (fun x => factorSelect (off x) (id x) ((f x).shift (aux x))) := by
  let test := Procedure.binaryEq.comp ((Procedure.second ea Nat.bits).pair (hi.comp (Procedure.first ea Nat.bits)))
  let t := rowsBool (test := fun x v => decide (v = id x)) 0 ho (FactorData.wiresP hf) (FactorData.idsP hf) test
  let p := ifBool (FactorData.tagP false false true false hf) t (constBool ea (.lit false))
  exact p.congrFun (fun x => by cases h : f x.1 <;> simp [h,FactorData.tag,FactorData.wires,FactorData.ids,Factor.shift,factorSelect])

private theorem weaken_rows {β : Type} (off : NatExpr) (ws : List ℕ) (test : β → Bool) (rs : List β) :
    (rowTest (tableWires off ws) test rs).weaken = rowTest (tableWires off.weaken ws) test rs := by
  unfold rowTest
  generalize rs.zipIdx = zs
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    have hw : (tableWires off ws).map NatExpr.weaken = tableWires off.weaken ws := by
      simp [tableWires,List.map_map,Function.comp_def,NatExpr.weaken]
    simp only [Term.any] at ih ⊢
    cases ht : test z.1 <;> simp [ht,Term.weaken,ih,weaken_wordIs,hw]

private theorem weaken_select (off : NatExpr) (id : ℕ) (f : Factor) :
    (factorSelect off id f).weaken = factorSelect off.weaken id f := by
  cases f with
  | gadget w r => exact weaken_rows off w (fun x => decide (x = id)) r
  | _ => rfl

/-- Emit the actual prefix transition for a repeated table occurrence. The row index and the
physical offset are supplied under the fresh candidate counter. -/
noncomputable def gadgetStepStmt {cap aux id : α → ℕ} {f : α → Factor} {idx off copy : α → NatExpr}
    (hc : Procedure ea Nat.bits cap) (ha : Procedure ea Nat.bits aux) (hi : Procedure ea Nat.bits id)
    (hf : Procedure ea Typed.factor f) (hj : Address ea (fun x => (idx x).weaken))
    (ho : Address ea (fun x => (off x).weaken)) :
    Statement ea (fun x => Gadget.stepBody (cap x) (aux x) (id x) (f x) (idx x) (off x) (copy x)) := by
  let a := addAddr (litAddr ha) ho
  let sel := factorSelectBool (aux := aux) hi hf a
  apply prefixStep (Procedure.constant _ _ 0) hc hj
  exact sel.congrFun (fun x => by dsimp only; rw [weaken_select]; rfl)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellReportedWordEmit
section
/-! # Physical emission of a reported binary subtotal check

The bit at an ordinal is compared to that ordinal of the candidate count.
A unary field width already encodes the all-ones binary mask for that width,
including the empty encoding at width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring ExactQuantumFactoring.BitStackProgram

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool}

/-- Obtain the current ordinal and its original list element together with the source input. -/
noncomputable def withIndexedEntry (b : β) {items : α → List β} (hl : Procedure ea (listCode eb) items) :
    Procedure (prodCode ea Nat.bits) (prodCode ea (prodCode Nat.bits eb))
      (fun x => (x.1,x.2,((items x.1).drop x.2).headD b)) := by
  let arg := Procedure.first ea Nat.bits
  let i := Procedure.second ea Nat.bits
  let value := (Procedure.listGet eb b).comp (i.pair (hl.comp arg))
  exact arg.pair (i.pair value)

/-- Compile a conjunction whose operands read both the original list entry and
its binary position. -/
noncomputable def allIdxList (b : β) {items : α → List β} {t : α → ℕ → β → Term}
    (hl : Procedure ea (listCode eb) items)
    (ht : Boolean (prodCode ea (prodCode Nat.bits eb)) (fun z => t z.1 z.2.1 z.2.2)) :
    Boolean ea (fun x => Term.all ((items x).zipIdx.map fun z => t x z.2 z.1)) := by
  let step := preBool ht (withIndexedEntry b hl)
  let q := allRange (t := fun x i => t x i (((items x).drop i).headD b))
    ((NativeAIG.Emission.listUnaryLength eb b).comp hl) step
  refine q.congrFun fun x => congrArg (fun ts => CellMacro.Generator.serialized 8 ((Term.all ts).emit x.2)) ?_
  refine (map_range_getD_index (items x.1) b (t x.1)).trans ?_
  rw [List.mapIdx_eq_zipIdx_map]

/-- Emit the equality between the addressed input bit and the indicated bit of the candidate. -/
noncomputable def subtotalLane {off : α → ℕ} {k : α → NatExpr}
    (ho : Procedure ea Nat.bits off) (hk : Address ea k) :
    Boolean (prodCode ea (prodCode Nat.bits Nat.bits)) (fun z =>
      (Term.wire (.lit (off z.1+z.2.2))).equal (.paramBit (k z.1) (.lit z.2.1))) := by
  let env := Procedure.first ea (prodCode Nat.bits Nat.bits)
  let data := Procedure.second ea (prodCode Nat.bits Nat.bits)
  let i := (Procedure.first Nat.bits Nat.bits).comp data
  let bit := (Procedure.second Nat.bits Nat.bits).comp data
  let lhs := wireBool (litAddr (Procedure.binaryAdd.comp ((ho.comp env).pair bit)))
  let rhs := paramBool (preAddr hk env) (litAddr i)
  exact equalBool lhs rhs

/-- Print the exact generator that tests every supplied bit of a subtotal. -/
noncomputable def digitChecksBool {off : α → ℕ} {bits : α → List ℕ} {k : α → NatExpr}
    (ho : Procedure ea Nat.bits off) (hs : Procedure ea (listCode Nat.bits) bits) (hk : Address ea k) :
    Boolean ea (fun x => digitChecks (off x) (bits x) (k x)) := by
  exact allIdxList (t := fun x i p => (Term.wire (.lit (off x+p))).equal (.paramBit (k x) (.lit i)))
    0 hs (subtotalLane ho hk)

private theorem mask_bits (n : ℕ) : (2^n-1).bits = unaryCode n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : 2^(n+1)-1 = Nat.bit true (2^n-1) := by
      have hp : 0 < 2^n := pow_pos (by decide) _
      rw [pow_succ, Nat.bit_true]
      dsimp only
      omega
    rw [h, Nat.bits_append_bit _ true (by simp), ih]
    rfl

private noncomputable def fieldLimit {cap : α → ℕ} {bits : α → List ℕ}
    (hc : Procedure ea Nat.bits cap) (hs : Procedure ea (listCode Nat.bits) bits) :
    Procedure ea Nat.bits (fun x => min (cap x) (2^(bits x).length-1)) := by
  let width := (NativeAIG.Emission.listUnaryLength Nat.bits 0).comp hs
  let mask : Procedure ea Nat.bits (fun x => 2^(bits x).length-1) := width.result (fun x => (mask_bits _).symm)
  exact (Procedure.conditional (Procedure.binaryLe.comp (hc.pair mask)) hc mask).congrFun
    (fun x => by dsimp only [Function.comp_apply]; simp only [decide_eq_true_eq, min_def])

/-- Serialize the candidate loop, bounded binary subtotal guard, and the branch
rejecting an active flag for an out-of-range candidate. -/
noncomputable def finishCountStmt {base off cap : α → ℕ} {bits : α → List ℕ}
    (hBase : Procedure ea Nat.bits base) (hOff : Procedure ea Nat.bits off)
    (hCap : Procedure ea Nat.bits cap) (hBits : Procedure ea (listCode Nat.bits) bits) :
    Statement ea (fun x => finishCount (base x) (off x) (cap x) (bits x)) := by
  let k := constAddr ea (.index 0)
  let flag := prefixFlag hBase hCap (litAddr hCap) k
  let digits := digitChecksBool hOff hBits k
  let test := subAddr k (litAddr (fieldLimit hCap hBits))
  exact loopStmt (litAddr (prefixSucc hCap)) (ifEqStmt test (constAddr ea (.lit 0))
    (guardBool (impliesBool flag digits)) (guardBool (notBool flag)))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLocalFactor
section
/-! # Printing a factor from its short local packet

One factor call receives three sweep parameters, the block's starting occurrence, base,
stride, and number of factors, the factor ordinal, and the actual factor table. It has no
pointer to the rest of the cell directory. The fixed local procedure recreates the compact
address expressions under the current loop counter and its weakened version.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

/-- Fixed scalar arguments to one of the three site-factor passes. -/
abbrev Params := ℕ × ℕ × ℕ

/-- Starting occurrence, wire base, copy stride, and one-copy factor count. -/
abbrev BlockFields := ℕ × ℕ × ℕ × ℕ

/-- Local information supplied once to an actual one-factor call. -/
abbrev Input := (Params × BlockFields) × (ℕ × Factor)

/-- Three binary sweep parameters. -/
abbrev paramsCode := prodCode Nat.bits (prodCode Nat.bits Nat.bits)

/-- Binary scalar fields of a block. -/
abbrev fieldsCode := prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits Nat.bits))

/-- The actual tuple encoding on the private procedure's input port. -/
abbrev code := prodCode (prodCode paramsCode fieldsCode) (prodCode Nat.bits Typed.factor)

/-- Signed evaluation, gadget range validation, and gadget multiplicity prefix checking. -/
inductive Pass where
  | signed | range | gadget
  deriving DecidableEq

/-- Exact factor statement required by the original repeated-site scan. -/
def body : Pass → Params → FactorBody
  | .signed, _ => factorBody 0
  | .range, p => fun f _ off _ => (rangeTerm p.1 off f).guard
  | .gadget, p => Gadget.stepBody p.1 p.2.1 p.2.2

/-- Symbolic occurrence index with its counter at lexical index `k`. -/
def index (x : Input) (k : ℕ) : NatExpr :=
  .add (.add (.lit x.1.2.1) (.mul (.index k) (.lit x.1.2.2.2.2))) (.lit x.2.1)

/-- Symbolic block wire offset under the same loop counter. -/
def offset (x : Input) (k : ℕ) : NatExpr :=
  .add (.lit x.1.2.2.1) (.mul (.index k) (.lit x.1.2.2.2.1))

/-- One fully fixed table-printing procedure for each pass. It reads only the local input. -/
noncomputable def printer (mode : Pass) : Statement code (fun x =>
    body mode x.1.1 x.2.2 (index x 0) (offset x 0) (.index 0)) := by
  let ctx := Procedure.first (prodCode paramsCode fieldsCode) (prodCode Nat.bits Typed.factor)
  let params := (Procedure.first paramsCode fieldsCode).comp ctx
  let p₁ := (Procedure.first Nat.bits _).comp params
  let p₂₃ := (Procedure.second Nat.bits _).comp params
  let p₂ := (Procedure.first Nat.bits Nat.bits).comp p₂₃
  let p₃ := (Procedure.second Nat.bits Nat.bits).comp p₂₃
  let bf := (Procedure.second paramsCode fieldsCode).comp ctx
  let start := (Procedure.first Nat.bits _).comp bf
  let tail := (Procedure.second Nat.bits _).comp bf
  let base := (Procedure.first Nat.bits _).comp tail
  let sc := (Procedure.second Nat.bits _).comp tail
  let stride := (Procedure.first Nat.bits Nat.bits).comp sc
  let count := (Procedure.second Nat.bits Nat.bits).comp sc
  let item := Procedure.second (prodCode paramsCode fieldsCode) (prodCode Nat.bits Typed.factor)
  let ord := (Procedure.first Nat.bits Typed.factor).comp item
  let fac := (Procedure.second Nat.bits Typed.factor).comp item
  let loopIndex k := constAddr code (.index k)
  let i k := addAddr (addAddr (litAddr start) (mulAddr (loopIndex k) (litAddr count))) (litAddr ord)
  let o k := addAddr (litAddr base) (mulAddr (loopIndex k) (litAddr stride))
  cases mode with
  | signed => exact factorBodyStmt (idx := fun x => index x 0) (Procedure.constant code Nat.bits 0) fac (o 0) (loopIndex 0)
  | range => exact rangeBodyStmt p₁ fac (o 0)
  | gadget =>
    exact gadgetStepStmt (idx := fun x => index x 0) (off := fun x => offset x 0)
      (copy := fun _ => .index 0) p₁ p₂ p₃ fac (i 1) (o 1)

/-- A uniform bound on the actual native cost and both local port words. Its degree is a
constant of the fixed finite procedure, independent of the directory, wire bank and input order. -/
theorem printer_meter (mode : Pass) : ∃ C j : ℕ, ∀ x : Input,
    (printer mode).meter x ≤ C*((code x).length+1)^j := by
  let p := printer mode
  refine ⟨4*(p.bound.eval 1+1),p.bound.natDegree+1,?_⟩
  intro x
  have hc := p.cost_pow x (Nat.le_refl _)
  have hout := p.output_length_le x
  have hb := Procedure.clock_eval_pow p.bound (code x).length
  have h1 : (code x).length+1 ≤ ((code x).length+1)^(p.bound.natDegree+1) :=
    Nat.le_self_pow (by omega) _
  have h2 : ((code x).length+1)^p.bound.natDegree ≤ ((code x).length+1)^(p.bound.natDegree+1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h3 := Nat.mul_le_mul_left (p.bound.eval 1) h2
  change p.cost x+(code x).length+_+1 ≤ _
  change _ ≤ (code x).length+p.bound.eval (code x).length at hout
  nlinarith only [hc,hout,hb,h1,h3,Nat.zero_le (p.bound.eval 1 * ((code x).length+1)^(p.bound.natDegree+1))]

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLocalFinish
section
/-! # The finite checker for a single local subtotal word

The checker receives the prefix-table base, physical offset, occurrence cap, and
addresses of the bits of one reported count. It does not read the rest of the
cell directory. This makes its full polynomial clock depend only on these fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Finish

open ExactQuantumFactoring.BitStackProgram

/-- Prefix base, relocated-data offset, total occurrence count, and the original
little-endian wires of one binary subtotal. -/
abbrev Input := ℕ × ℕ × ℕ × List ℕ

/-- The actual four-field stack encoding of one terminal check. -/
abbrev code := prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits Typed.naturals))

/-- Fixed deterministic printer of the compact native subtotal statement. -/
noncomputable def printer : Statement code (fun x => finishCount x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let base := Procedure.first Nat.bits (prodCode Nat.bits (prodCode Nat.bits Typed.naturals))
  let rest := Procedure.second Nat.bits (prodCode Nat.bits (prodCode Nat.bits Typed.naturals))
  let off := (Procedure.first Nat.bits _).comp rest
  let pair := (Procedure.second Nat.bits (prodCode Nat.bits Typed.naturals)).comp rest
  let cap := (Procedure.first Nat.bits Typed.naturals).comp pair
  let bits := (Procedure.second Nat.bits Typed.naturals).comp pair
  exact finishCountStmt base off cap bits

/-- Gathering the local arguments and invoking the fixed printer emits exactly
the source check, including empty words and every candidate above the bit mask. -/
noncomputable def localStmt {A : Type} {ea : A → List Bool} {base off cap : A → ℕ} {bits : A → List ℕ}
    (hb : Procedure ea Nat.bits base) (ho : Procedure ea Nat.bits off)
    (hc : Procedure ea Nat.bits cap) (hs : Procedure ea Typed.naturals bits) :
    Statement ea (fun x => finishCount (base x) (off x) (cap x) (bits x)) :=
  (printer.comp (hb.pair (ho.pair (hc.pair hs)))).congrFun (fun _ => rfl)

/-- The word's encoded length is linear in the number of addresses times
their maximum binary length. -/
theorem code_length_le (x : Input) {W B : ℕ} (hw : x.2.2.2.length ≤ W)
    (hb : x.1.bits.length ≤ B) (ho : x.2.1.bits.length ≤ B) (hc : x.2.2.1.bits.length ≤ B)
    (hbits : ∀ i ∈ x.2.2.2, i.bits.length ≤ B) :
    (code x).length+1 ≤ 10*(W+1)*(B+1) := by
  have h := listCode_length_map_bound Nat.bits id x.2.2.2 B hbits
  simp only [List.map_id_fun,id_eq] at h
  have hm := Nat.mul_le_mul_right (2*B+2) hw
  simp only [code,prodCode,pairBits_length,Typed.naturals]
  rw [show 10*(W+1)*(B+1) = 10*(W*(B+1))+10*(B+1) by ring]
  rw [show 2*B+2 = 2*(B+1) by ring,Nat.mul_left_comm _ 2,Nat.mul_left_comm W 2] at hm
  rw [show 2*B+2 = 2*(B+1) by ring,Nat.mul_left_comm _ 2] at h
  omega

/-- Any polynomial bound on the number and binary lengths of one report's
fields yields a polynomial in that same logarithmic scale for the actual local
printer. The constants do not depend on the larger directory. -/
theorem printer_polylog (C j : ℕ) : ∃ A k : ℕ, ∀ (x : Input) (L : ℕ),
    x.2.2.2.length ≤ C*(L+1)^j → x.1.bits.length ≤ C*(L+1)^j →
    x.2.1.bits.length ≤ C*(L+1)^j → x.2.2.1.bits.length ≤ C*(L+1)^j →
    (∀ i ∈ x.2.2.2, i.bits.length ≤ C*(L+1)^j) → printer.meter x ≤ A*(L+1)^k := by
  let d := printer.bound.natDegree+1
  let A := 10*(C+1)^2
  refine ⟨(2*printer.bound.eval 1+2)*A^d, (2*j)*d, fun x L hw hb ho hc hs => ?_⟩
  let R := (L+1)^j
  have hR : 1 ≤ R := Nat.one_le_pow j _ (Nat.succ_pos _)
  have hlen := code_length_le x hw hb ho hc hs
  change _ ≤ 10*(C*R+1)*(C*R+1) at hlen
  have hbnd : C*R+1 ≤ (C+1)*R := by rw [Nat.add_mul,Nat.one_mul]; omega
  have hscale : (code x).length+1 ≤ A*(L+1)^(2*j) := by
    apply hlen.trans
    calc 10*(C*R+1)*(C*R+1) ≤ 10*((C+1)*R)*((C+1)*R) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hbnd) hbnd
         _ = A*(L+1)^(2*j) := by dsimp [A,R]; rw [two_mul,pow_add]; ring
  have h1 : (code x).length+1 ≤ ((code x).length+1)^d := Nat.le_self_pow (by dsimp [d]; omega) _
  have hcost := printer.cost_pow x (show printer.bound.natDegree ≤ d by dsimp [d]; omega)
  have hout := printer.output_length_le_cost x
  simp only [id_eq] at hout
  have htop : printer.meter x ≤ (2*printer.bound.eval 1+2)*((code x).length+1)^d := by
    rw [Nat.add_mul,Nat.mul_assoc]; simp only [Procedure.meter,id_eq]; omega
  apply htop.trans
  have hh := Nat.pow_le_pow_left hscale d
  rw [Nat.mul_pow,← Nat.pow_mul] at hh
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hh

/-- The outer invocation pays only the four source routines and the actual
clock of the fixed printer on the gathered fields. -/
theorem local_meter {A : Type} {ea : A → List Bool} {base off cap : A → ℕ} {bits : A → List ℕ}
    (hb : Procedure ea Nat.bits base) (ho : Procedure ea Nat.bits off)
    (hc : Procedure ea Nat.bits cap) (hs : Procedure ea Typed.naturals bits) (x : A) :
    (localStmt hb ho hc hs).meter x ≤ 10^32*(hb.meter x+ho.meter x+hc.meter x+hs.meter x+
      printer.meter (base x,off x,cap x,bits x)) := by
  have h₁ := Procedure.meter_pair hc hs x
  have h₂ := Procedure.meter_pair ho (hc.pair hs) x
  have h₃ := Procedure.meter_pair hb (ho.pair (hc.pair hs)) x
  apply (Procedure.meter_comp printer (hb.pair (ho.pair (hc.pair hs))) x).trans
  change 6*((hb.pair (ho.pair (hc.pair hs))).meter x+printer.meter (base x,off x,cap x,bits x)) ≤ _
  omega

end CellSparse.Packet.Emit.Finish

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellEmitSweep
section
/-! # Native construction of repeated-site scan templates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- A physical per-factor printer, with both the enclosing and the weakened
addresses available. The weakened addresses are used by a prefix-table body
under its one additional lexical counter. -/
abbrev Body {α : Type} (ea : α → List Bool) (body : α → FactorBody) :=
  ∀ {β : Type} (eb : β → List Bool) {source : β → α} {f : β → Factor} {j off i : β → NatExpr},
    Procedure eb ea source → Procedure eb Typed.factor f → Address eb j → Address eb off →
    Address eb i → Address eb (fun x => (j x).weaken) → Address eb (fun x => (off x).weaken) →
    Statement eb (fun x => body (source x) (f x) (j x) (off x) (i x))

private theorem sweep_eq_sequence (body : FactorBody) (bs : List BoxBlock) (start : ℕ) :
    sweep body bs start = sequence (bs.mapIdx (fun i b => b.fragment
      (start + ((bs.take i).map fun z => z.copies*z.factors.length).sum) body)) := by
  induction bs generalizing start with
  | nil => rfl
  | cons b bs ih =>
    rw [sweep, List.mapIdx_cons, ih]
    simp [sequence, Nat.add_assoc]

/-- Compile one sparse block by printing a single parameterized template per
stored private factor. Copy multiplicity is a binary loop bound. -/
noncomputable def fragmentStmt {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {body : α → FactorBody} {src : β → α} {blk : β → BoxBlock} {start : β → ℕ}
    (origin : Procedure eb ea src) (box : Procedure eb blockCode blk) (hs : Procedure eb Nat.bits start)
    (emit : Body ea body) : Statement eb (fun x => (blk x).fragment (start x) (body (src x))) := by
  let factors := blockFactors.comp box
  let nf := (Procedure.listLength Typed.factor (.truth [] [])).comp factors
  let base := blockBase.comp box
  let stride := blockStride.comp box
  let copies := blockCopies.comp box
  let R := prodCode eb (prodCode Nat.bits Typed.factor)
  let owner := Procedure.first eb (prodCode Nat.bits Typed.factor)
  let fj := Procedure.second eb (prodCode Nat.bits Typed.factor)
  let ord := (Procedure.first Nat.bits Typed.factor).comp fj
  let fac := (Procedure.second Nat.bits Typed.factor).comp fj
  let ix := constAddr R (.index 0)
  let wk := constAddr R (.index 1)
  let lo := litAddr (base.comp owner)
  let strideAddr := litAddr (stride.comp owner)
  let firstRow := litAddr (hs.comp owner)
  let factorCount := litAddr (nf.comp owner)
  let ordinal := litAddr ord
  let step := emit R (origin.comp owner) fac
    (addAddr (addAddr firstRow (mulAddr ix factorCount)) ordinal)
    (addAddr lo (mulAddr ix strideAddr)) ix
    (addAddr (addAddr firstRow (mulAddr wk factorCount)) ordinal)
    (addAddr lo (mulAddr wk strideAddr))
  exact loopStmt (litAddr copies) (sequenceMapIdx (f := fun x j f => body (src x) f
    (.add (.add (.lit (start x)) (.mul (.index 0) (.lit (blk x).factors.length))) (.lit j))
    (.add (.lit (blk x).base) (.mul (.index 0) (.lit (blk x).stride))) (.index 0)) (.truth [] []) factors step)

/-- Real fixed stack code that serializes all compact box blocks in directory
order. Each starting ordinal is computed from the sizes of the preceding
blocks, with no advice about the current scan position. -/
noncomputable def sweepStmt {α : Type} {ea : α → List Bool} {dir : α → Directory} {body : α → FactorBody}
    (hd : Procedure ea Typed.directory dir) (emit : Body ea body) :
    Statement ea (fun x => sweep (body x) (dir x).blocks 0) := by
  let src := Procedure.first ea (prodCode Nat.bits blockCode)
  let bj := Procedure.second ea (prodCode Nat.bits blockCode)
  let j := (Procedure.first Nat.bits blockCode).comp bj
  let b := (Procedure.second Nat.bits blockCode).comp bj
  let start := getBlockStart.comp ((hd.comp src).pair j)
  let out := sequenceMapIdx (f := fun (x : α) i (block : BoxBlock) =>
    block.fragment ((((dir x).blocks.take i).map (fun z : BoxBlock => z.copies*z.factors.length)).sum) (body x))
    (⟨0,0,0,[]⟩ : BoxBlock) (getBlocks.comp hd) (fragmentStmt src b start emit)
  exact out.congrFun (fun x => by
    simp only []
    rw [sweep_eq_sequence,List.mapIdx_eq_zipIdx_map]
    simp)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLocalFactorLength
section
/-! # Binary input length and native clock for a single private factor

The local factor call quotes the sweep parameters, the four block fields, the ordinal,
and the actual factor. Its input length is linear in the scalar count and the largest
binary width, including the stored gadget identifiers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

open private list_length_le port_length_le from OAI.Fused.B0247
open private factor_length_le from OAI.Computability.BorderVNP.CellPacketInputSize

private theorem naturals_width (xs : List ℕ) {U : ℕ} (h : ∀ x ∈ xs, x ≤ U) :
    (Typed.naturals xs).length ≤ xs.length*(2*U.size+2)+1 :=
  list_length_le Nat.bits xs U.size fun x hx => by
    simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (h x hx)

private theorem booleans_width (xs : List Bool) :
    (Typed.booleans xs).length ≤ xs.length*4+1 :=
  list_length_le Procedure.boolCode xs 1 (fun _ _ => le_rfl)

/-- The typed encoding of a factor scales with its transported scalar count,
including every stored gadget ID. -/
theorem typed_factor_length (f : Factor) {U : ℕ} (hf : FactorFields f U) :
    (Typed.factor f).length ≤ 32*(factor f).length*(U.size+1) := by
  cases f with
  | truth ws rs | sign ws rs =>
    obtain ⟨⟨_,hw⟩,_⟩ := hf
    have w := naturals_width ws hw
    have r := booleans_width rs
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      factor,vector,List.length_append,List.length_nil,List.length_map]
    nlinarith only [w,r,Nat.zero_le (ws.length*U.size),Nat.zero_le (rs.length*U.size),
      Nat.zero_le ws.length,Nat.zero_le rs.length,Nat.zero_le U.size]
  | gadget ws rs =>
    obtain ⟨⟨_,hw⟩,hr⟩ := hf
    have w := naturals_width ws hw
    have r := naturals_width rs hr
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      factor,vector,List.length_append,List.length_nil]
    nlinarith only [w,r,Nat.zero_le (ws.length*U.size),Nat.zero_le (rs.length*U.size),
      Nat.zero_le ws.length,Nat.zero_le rs.length,Nat.zero_le U.size]
  | unary i p =>
    obtain ⟨⟨_,hi,hp⟩,_⟩ := hf
    have h := Nat.size_le_size hi
    have hp' := port_length_le p hp
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      Nat.size_eq_bits_len]
    change _ ≤ 32*5*(U.size+1)
    omega

/-- The same typed factor size charged to its one-copy table mass. -/
theorem typed_factor_length_of_mass (f : Factor) {U : ℕ} (hf : FactorFields f U) :
    (Typed.factor f).length ≤ 160*f.staticMass*(U.size+1) := by
  exact (typed_factor_length f hf).trans (by
    calc 32*(factor f).length*(U.size+1) ≤ 32*(5*f.staticMass)*(U.size+1) :=
           Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (factor_length_le f))
         _ = _ := by ring)

/-- A fixed bound for both matrix dimensions bounds the raw one-factor packet. -/
theorem factor_words_of_tableBound (f : Factor) {A : ℕ} (ht : f.TableBound A) :
    (factor f).length ≤ 5*(A+1) := by
  cases f with
  | truth ws rs | sign ws rs | gadget ws rs =>
    obtain ⟨hw,hr⟩ := ht
    simp only [factor,vector,List.length_cons,List.length_append,List.length_nil,List.length_map]
    omega
  | unary i p => change 5 ≤ 5*(A+1); omega

namespace Emit.Local

/-- The three sweep parameters, four block fields and factor ordinal fit in the numeric bound. -/
def ScalarFields (x : Input) (U : ℕ) : Prop :=
  x.1.1.1 ≤ U ∧ x.1.1.2.1 ≤ U ∧ x.1.1.2.2 ≤ U ∧
  x.1.2.1 ≤ U ∧ x.1.2.2.1 ≤ U ∧ x.1.2.2.2.1 ≤ U ∧ x.1.2.2.2.2 ≤ U ∧ x.2.1 ≤ U

/-- Exact local tuple length, with a separator allowance, is bounded by the table
dimension and maximum binary scalar width. -/
theorem code_length (x : Input) {A U : ℕ} (hs : ScalarFields x U)
    (hf : FactorFields x.2.2 U) (ht : x.2.2.TableBound A) :
    (code x).length+1 ≤ 512*(A+1)*(U.size+1) := by
  obtain ⟨s₁,s₂,s₃,s₄,s₅,s₆,s₇,s₈⟩ := hs
  have h := (typed_factor_length x.2.2 hf).trans
    (Nat.mul_le_mul_right (U.size+1) (Nat.mul_le_mul_left 32 (factor_words_of_tableBound x.2.2 ht)))
  simp only [code,paramsCode,fieldsCode,prodCode,pairBits_length,Nat.size_eq_bits_len]
  nlinarith only [h,Nat.size_le_size s₁,Nat.size_le_size s₂,Nat.size_le_size s₃,
    Nat.size_le_size s₄,Nat.size_le_size s₅,Nat.size_le_size s₆,Nat.size_le_size s₇,
    Nat.size_le_size s₈,Nat.zero_le (A*U.size),Nat.zero_le A,Nat.zero_le U.size]

/-- The native printer depends polynomially on the actual binary scalar width.
This applies also to marker IDs whose numerical values exceed a polynomial
in the input order. -/
theorem printer_meter_fields_width (mode : Pass) (A : ℕ) :
    ∃ C j : ℕ, ∀ (x : Input) (U : ℕ),
      ScalarFields x U → FactorFields x.2.2 U → x.2.2.TableBound A →
      (printer mode).meter x ≤ C*(U.size+1)^j := by
  obtain ⟨C,j,hm⟩ := printer_meter mode
  refine ⟨C*(512*(A+1))^j,j,fun x U hs hf ht => ?_⟩
  exact (hm x).trans (by
    calc C*((code x).length+1)^j ≤ C*(512*(A+1)*(U.size+1))^j :=
           Nat.mul_le_mul_left C (Nat.pow_le_pow_left (code_length x hs hf ht) j)
         _ = _ := by rw [mul_pow,Nat.mul_assoc])

/-- A polynomial bound on field widths suffices for one native local factor,
irrespective of the numerical values represented by the marker words. -/
theorem printer_meter_width_scale (mode : Pass) (A B k : ℕ) :
    ∃ C j : ℕ, ∀ (x : Input) (U L : ℕ), U.size+1 ≤ B*(L+1)^k →
      ScalarFields x U → FactorFields x.2.2 U → x.2.2.TableBound A →
      (printer mode).meter x ≤ C*(L+1)^j := by
  obtain ⟨C,j,h⟩ := printer_meter_fields_width mode A
  refine ⟨C*B^j,k*j,fun x U L hscale hs hf ht => ?_⟩
  exact (h x U hs hf ht).trans (by
    calc C*(U.size+1)^j ≤ C*(B*(L+1)^k)^j :=
           Nat.mul_le_mul_left C (Nat.pow_le_pow_left hscale j)
         _ = _ := by rw [mul_pow,pow_mul,Nat.mul_assoc])

/-- A fixed-dimensional local table with polynomially bounded scalar values
takes only polynomial time in the binary size of the order to print on its
actual native stack program. -/
theorem printer_meter_polynomial_fields (mode : Pass) (A B k : ℕ) :
    ∃ C j : ℕ, ∀ (n U : ℕ) (x : Input), U ≤ B*(n+2)^k →
      ScalarFields x U → FactorFields x.2.2 U → x.2.2.TableBound A →
      (printer mode).meter x ≤ C*(n.size+1)^j := by
  obtain ⟨C,j,h⟩ := printer_meter_width_scale mode A (B.size+k+1) 1
  refine ⟨C,j,fun n U x hu hs hf ht => h x U n.size ?_ hs hf ht⟩
  have hwidth := CellMacro.Generator.size_of_polynomial_field hu
  simp only [pow_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at hwidth ⊢
  omega

end Emit.Local
end CellSparse.Packet

end BorderVNP
end Computability
end OAI
end
