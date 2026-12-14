-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0285x0
import OAI.Fused.B0234
import OAI.Fused.B0247
import OAI.Fused.B0267
import OAI.Fused.B0178x2
import OAI.Fused.B0253x0
import OAI.Fused.B0235x1
import OAI.Fused.B0224x1
import OAI.Fused.B0273

-- SOURCE OAI.Computability.BorderVNP.CellBoxPrimitiveMeter
section
/-! # Actual charges for binary arithmetic on resolved block sizes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open private takeWeights sumBinary from OAI.Fused.B0285x0

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private theorem sizeBits_le (i : ℕ) : i.bits.length ≤ i := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

/-- The product routine reads the multiplicity and the length of the one-copy table.
Every intermediate binary field has size linear in that compact block. -/
theorem measured_blockMultiplicity :
    Procedure.Measured (fun b => (blockCode b).length) 9 blockMultiplicity id := by
  unfold blockMultiplicity
  apply Procedure.Measured.comp
  · apply Procedure.Measured.pair
    · exact Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1) (by simp)
    · apply Procedure.Measured.comp
      · exact Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1) (by simp)
      · apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1)
        intro b
        simp only [blockCode,id_eq,prodCode,pairBits_length,Nat.one_mul]
        omega
  · apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1)
    intro b
    have h := (sizeBits_le b.factors.length).trans (list_length_le_code Typed.factor b.factors)
    simp only [blockCode,id_eq,prodCode,pairBits_length,Nat.one_mul,Function.comp_apply]
    omega

/-- The prefix routine reverses a list, drops the suffix, and reverses the result.
Its physical intermediate words are bounded by the original list and binary index. -/
theorem measured_takeWeights :
    Procedure.Measured (fun x => (prodCode Typed.naturals Nat.bits x).length) 9 takeWeights id := by
  let e := prodCode Typed.naturals Nat.bits
  let xs := Procedure.first Typed.naturals Nat.bits
  let i := Procedure.second Typed.naturals Nat.bits
  let n := (Procedure.listLength Nat.bits 0).comp xs
  let left := Procedure.binarySub.comp (n.pair i)
  let rev := Procedure.listReverse Nat.bits 0
  let keep := (Procedure.listDrop Nat.bits).comp (left.pair (rev.comp xs))
  have hx : Procedure.Measured (fun x => (e x).length) 9 xs id :=
    Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1) (by simp [e])
  have hi : Procedure.Measured (fun x => (e x).length) 9 i id :=
    Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1) (by simp [e])
  have hn : Procedure.Measured (fun x => (e x).length) 9 n id := by
    apply Procedure.Measured.comp _ _ _ hx
    apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1)
    rintro ⟨l,j⟩
    simp [e,prodCode,pairBits_length,Typed.naturals]
    omega
  have hl : Procedure.Measured (fun x => (e x).length) 9 left id := by
    apply Procedure.Measured.comp _ _ _ (Procedure.Measured.pair _ _ _ hn hi)
    apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1)
    rintro ⟨l,j⟩
    have := (sizeBits_le l.length).trans (list_length_le_code Nat.bits l)
    simp only [e,prodCode,pairBits_length,Typed.naturals,id_eq,Function.comp_apply,Nat.one_mul]
    omega
  have hr : Procedure.Measured (fun x => (e x).length) 9 (rev.comp xs) id := by
    apply Procedure.Measured.comp _ _ _ hx
    apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1)
    rintro ⟨l,j⟩
    simp only [e,prodCode,pairBits_length,Typed.naturals,id_eq,Nat.one_mul]
    omega
  have hk : Procedure.Measured (fun x => (e x).length) 9 keep id := by
    apply Procedure.Measured.comp _ _ _ (Procedure.Measured.pair _ _ _ hl hr)
    apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 2)
    rintro ⟨l,j⟩
    have := (sizeBits_le (l.length-j)).trans ((Nat.sub_le _ _).trans (list_length_le_code Nat.bits l))
    simp only [e,prodCode,pairBits_length,Typed.naturals,id_eq,Function.comp_apply,listCode_length_rev]
    omega
  unfold takeWeights
  rw [Procedure.Measured.congrFun]
  apply Procedure.Measured.comp _ _ _ hk
  apply Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1)
  rintro ⟨l,j⟩
  have h := listCode_length_drop_le Nat.bits (l.length-j) l.reverse
  rw [listCode_length_rev] at h
  simp only [e,prodCode,pairBits_length,Typed.naturals,id_eq,Function.comp_apply,Nat.one_mul]
  omega

/-- The binary subtotal fold already has a ninth-degree clock in the physical input list. -/
theorem measured_sumBinary :
    Procedure.Measured (fun l => (Typed.naturals l).length) 9 sumBinary id :=
  Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1) (by simp)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellBoxResolutionMeter
section
/-! # Physical clock for compact box reference resolution and prefix sums -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open private resolve resolveP blocks_eq from OAI.Fused.B0285x0
open private weights oneWeight sumBinary takeWeights from OAI.Fused.B0285x0

set_option maxRecDepth 35000
set_option maxHeartbeats 5000000

/-- The source directory and its resolved one-copy descriptors are the largest words
handled by the compact reference and prefix computations. -/
def blockSpan (D : Directory) := (Typed.directory D).length + (listCode blockCode D.blocks).length

private theorem refs_le (rs : List Record) :
    (listCode refCode (rs.flatMap refOf)).length ≤ (recordsCode rs).length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r <;> simp only [List.flatMap_cons,refOf,List.nil_append,List.singleton_append,
      listCode_length_cons,recordsCode] at ih ⊢
    all_goals try omega
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons]
    change 2*(refCode _).length+2+_ ≤ 2*((refCode _).length+1+1+1)+2+_
    omega

private theorem weight_length (b : BoxBlock) : (b.copies*b.factors.length).bits.length ≤ (blockCode b).length := by
  have h := bits_length_mul b.copies b.factors.length
  have hs : b.factors.length.bits.length ≤ b.factors.length := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hl := list_length_le_code Typed.factor b.factors
  simp only [blockCode,prodCode,pairBits_length]
  omega

private theorem weights_le (bs : List BoxBlock) :
    (Typed.naturals (bs.map fun b => b.copies*b.factors.length)).length ≤ (listCode blockCode bs).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have := weight_length b
    simp only [Typed.naturals,List.map_cons,listCode_length_cons] at ih ⊢
    omega

/-- Every actual compact lookup is bounded by degree thirty in the original and resolved
word lengths. This includes repeated references to one private box. -/
theorem measured_getBlocks : Procedure.Measured blockSpan 30 getBlocks id := by
  unfold getBlocks
  rw [Procedure.Measured.congrFun]
  apply Procedure.Measured.comp
  · apply Procedure.Measured.pair
    · exact Procedure.Measured.of_degree _ 30 (by decide) _ _ (by cqf_degree) (H := 1)
        (by simp [blockSpan])
    · exact Procedure.Measured.of_degree _ 30 (by decide) _ _ (by cqf_degree) (H := 1)
        (by simp [blockSpan])
  · apply Procedure.Measured.enlarge (e:=30) (d:=10) _ (by decide)
    apply Procedure.measured_listMapWith (H:=2) (K:=resolveP.bound.eval 1*2^9)
    · intro D
      have h := refs_le D.records
      change (prodCode boxesCode (listCode refCode) (D.boxes,D.records.flatMap refOf)).length+
          (listCode blockCode ((D.records.flatMap refOf).map (resolve D.boxes))).length+1 ≤ _
      rw [blocks_eq]
      simp only [Typed.directory,blockSpan,prodCode,pairBits_length,recordsCode,boxesCode] at h ⊢
      omega
    · intro D b hb
      change b ∈ D.records.flatMap refOf at hb
      have h := code_le_of_mem refCode hb
      have hr := refs_le D.records
      have hlen : (prodCode boxesCode refCode (D.boxes,b)).length+1 ≤ 2*(blockSpan D+1) := by
        simp only [blockSpan,Typed.directory,prodCode,pairBits_length,boxesCode,recordsCode] at hr ⊢
        simp only [refCode,prodCode,pairBits_length] at h hr
        omega
      have hc := resolveP.cost_pow (D.boxes,b) (d:=9) (by cqf_degree)
      exact hc.trans (by simpa only [Nat.mul_pow,Nat.mul_assoc] using
        Nat.mul_le_mul_left (resolveP.bound.eval 1) (Nat.pow_le_pow_left hlen 9))

private theorem measured_oneWeight :
    Procedure.Measured (fun x => (prodCode emptyCode blockCode x).length) 9 oneWeight id := by
  unfold oneWeight
  apply Procedure.Measured.comp
  · exact Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1) (by simp)
  · apply Procedure.Measured.reparam measured_blockMultiplicity _ (H:=1)
    intro x
    simp only [prodCode,pairBits_length,id_eq,Nat.one_mul]
    omega

private theorem measured_weights : Procedure.Measured blockSpan 30 weights id := by
  unfold weights
  apply Procedure.Measured.comp
  · apply Procedure.Measured.pair
    · exact Procedure.Measured.of_degree _ 30 (by decide) _ _ (by cqf_degree) (H:=1)
        (by simp [blockSpan])
    · exact measured_getBlocks
  · obtain ⟨K,hK⟩ := measured_oneWeight
    apply Procedure.Measured.enlarge (e:=30) (d:=10) _ (by decide)
    apply Procedure.measured_listMapWith (H:=3) (K:=K*2^9)
    · intro D
      have h := weights_le D.blocks
      change (prodCode emptyCode (listCode blockCode) ((),D.blocks)).length+
          (Typed.naturals (D.blocks.map fun b => b.copies*b.factors.length)).length+1 ≤ _
      simp only [blockSpan,prodCode,pairBits_length,emptyCode,List.length_nil]
      omega
    · intro D b hb
      change b ∈ D.blocks at hb
      have := code_le_of_mem blockCode hb
      have hsize : (prodCode emptyCode blockCode ((),b)).length+1 ≤ 2*(blockSpan D+1) := by
        simp only [blockSpan,prodCode,pairBits_length,emptyCode,List.length_nil]
        omega
      exact ((Procedure.cost_le_meter oneWeight ((),b)).trans (hK ((),b))).trans (by
        simpa only [Nat.mul_pow,Nat.mul_assoc] using Nat.mul_le_mul_left K (Nat.pow_le_pow_left hsize 9))

/-- The actual binary subtotal computation has a uniform operational bound, including
its compact source resolution and the computation of every original multiplicity. -/
theorem measured_getVisitCount : Procedure.Measured blockSpan 30 getVisitCount id := by
  unfold getVisitCount
  apply Procedure.Measured.comp _ _ _ measured_weights
  apply Procedure.Measured.enlarge (d:=9) _ (by decide)
  apply Procedure.Measured.reparam measured_sumBinary _ (H:=1)
  intro D
  have := weights_le D.blocks
  simp only [blockSpan,id_eq,Nat.one_mul]
  omega

/-- Prefix computations are charged on the actual resolved directory and binary index,
even if the requested index is beyond the number of physical descriptors. -/
theorem measured_getBlockStart : Procedure.Measured (fun x => blockSpan x.1 + x.2.bits.length)
    30 getBlockStart id := by
  let s := fun x : Directory × ℕ => blockSpan x.1 + x.2.bits.length
  let d := Procedure.first Typed.directory Nat.bits
  let i := Procedure.second Typed.directory Nat.bits
  let w := weights.comp d
  have hd : Procedure.Measured s 30 d id := Procedure.Measured.of_degree _ _ (by decide)
    _ _ (by cqf_degree) (H:=3) (by intro x; simp only [s,blockSpan,id_eq,prodCode,pairBits_length]; omega)
  have hi : Procedure.Measured s 30 i id := Procedure.Measured.of_degree _ _ (by decide)
    _ _ (by cqf_degree) (H:=3) (by intro x; simp only [s,blockSpan,id_eq,prodCode,pairBits_length]; omega)
  have hw : Procedure.Measured s 30 w id := by
    apply Procedure.Measured.comp _ _ _ hd
    exact Procedure.Measured.reparam measured_weights _ (H:=1) (by simp [s])
  have hk : Procedure.Measured s 30 (takeWeights.comp (w.pair i)) id := by
    apply Procedure.Measured.comp _ _ _ (Procedure.Measured.pair _ _ _ hw hi)
    apply Procedure.Measured.enlarge (d:=9) _ (by decide)
    apply Procedure.Measured.reparam measured_takeWeights _ (H:=3)
    intro x
    have := weights_le x.1.blocks
    simp only [s,blockSpan,prodCode,pairBits_length,id_eq,Function.comp_apply]
    omega
  unfold getBlockStart
  rw [Procedure.Measured.congrFun]
  apply Procedure.Measured.comp _ _ _ hk
  apply Procedure.Measured.enlarge (d:=9) _ (by decide)
  apply Procedure.Measured.reparam measured_sumBinary _ (H:=1)
  intro x
  have h := listCode_length_take_le Nat.bits x.2 (x.1.blocks.map fun b => b.copies*b.factors.length)
  have h' := weights_le x.1.blocks
  simp only [s,blockSpan,id_eq,Function.comp_apply,Nat.one_mul,Typed.naturals] at h' ⊢
  omega

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellEmitSequenceCost
section
/-! # Indexed command sequences on the actual native compiler -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure

/-- A sequence printer invokes its actual row printer once per stored row. Only the
compact printed word of each row is retained, before their final concatenation. -/
theorem meter_sequenceMapIdx {A B : Type} (ea : A → List Bool) (eb : B → List Bool) (d : B) :
    ∃ K : ℕ, ∀ {rows : A → List B} {f : A → ℕ → B → Stmt}
      (hl : Procedure ea (listCode eb) rows)
      (hf : Statement (prodCode ea (prodCode Nat.bits eb)) (fun z => f z.1 z.2.1 z.2.2))
      (x : A) {L C : ℕ},
      (∀ i : Fin (rows x).length, (CellMacro.Generator.serialized 8 (f x i (rows x)[i])).length ≤ L) →
      (∀ i : Fin (rows x).length, hf.cost (x,i.val,(rows x)[i]) ≤ C) →
      (sequenceMapIdx d hl hf).meter x ≤ K*(hl.meter x+((rows x).length+1)*
        (C+((prodCode ea (listCode eb) (x,rows x)).length+1)^9+
        (tabSpan (prodCode ea (listCode eb)) (rows x).length (x,rows x) L)^2+1)) := by
  obtain ⟨K,hK⟩ := meter_flatMapIdxList ea eb d
  refine ⟨K,?_⟩
  intro rows f hl hf x L C hL hC
  unfold sequenceMapIdx
  rw [meter_congrFun]
  exact hK (f:=fun x i b => CellMacro.Generator.serialized 8 (f x i b)) hl hf x hL hC

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellScanCost
section
/-! # Cost of traversing the compact cell descriptor

A command visit scans at most the stored input and the current lexical environment. A read
additionally emits one unary symbol per offset. These symbols are charged to the actual output
stream. Empty loop bodies and the terminal scans still receive a charge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting.StackLanguage
open private fixedJob readJob from OAI.Fused.B0267

/-- One local visit has space for the entire compact descriptor, the binary expression
procedures, and the lexical environment. -/
noncomputable def visitSize (d H M J S : ℕ) :=
  S + (visitClock d H).eval (visitWidth M M J) + H*(2*M.size+1) + M.size + 1

private theorem scan_single (j : Job) : scanCost [j] = 14*j.input.length+j.ticks+22 := by
  simp [scanCost]; omega

private theorem record_single (row : List Bool) : (records [row]).length = 2*row.length+2 := by
  simp [records,codeWord_length]

private theorem scan_append (xs ys : List Job) : scanCost (xs++ys) ≤ scanCost xs + scanCost ys := by
  simp [scanCost]; omega

private theorem loop_sweep_le (body env : List Bool) (cost weight : ℕ → ℕ) (B cap i n : ℕ)
    (hover : ∀ j, i ≤ j → j < i+n → 1 + Loop.overhead body env j ≤ B)
    (hchild : ∀ j, i ≤ j → j < i+n → cost j ≤ B*(cap+weight j)) :
    Loop.sweepCost body env cost i n ≤ 1+B*(n*(1+cap)+((List.range' i n).map weight).sum) := by
  induction n generalizing i with
  | zero => simp [Loop.sweepCost]
  | succ n ih =>
    have ho := hover i le_rfl (by omega)
    have hc := hchild i le_rfl (by omega)
    have hh := ih (i+1) (fun j hj hk => hover j (by omega) (by omega))
      (fun j hj hk => hchild j (by omega) (by omega))
    simp only [Loop.sweepCost, List.range'_succ, List.map_cons, List.sum_cons, Nat.succ_mul]
    simp only [Nat.mul_add,Nat.mul_one] at hc hh ⊢
    omega

private theorem read_cost (d : ℕ) (e : NatExpr) (env : List ℕ) (X : ℕ)
    (h₁ : ([false,false,true] ++ exprBits d e).length ≤ X)
    (h₂ : (clocks d).expr e env ≤ X) (h₃ : (e.eval env).bits.length ≤ X) (hX : 1 ≤ X) :
    scanCost (jobs (clocks d) d (.read e) env) ≤ 1000*X*(1+work (.read e) env) := by
  let n := e.eval env
  have hc := Nat.mul_le_mul_left (7*n+8) h₃
  have hx := Nat.mul_le_mul_left n hX
  change scanCost [readJob _ _ _ _] ≤ _
  rw [scan_single]
  change 14*([false,false,true] ++ exprBits d e).length +
    (3+(clocks d).expr e env+(7*n+8)*n.bits.length+4*n+9)+22 ≤ _
  have hw : work (.read e) env = n+4 := by simp [work,stream,Stmt.expand,Op.bits,n]
  rw [hw]
  nlinarith only [h₁,h₂,hc,hx,hX]

private theorem fixed_cost (o : Op) (X : ℕ) (hX : 1 ≤ X)
    (hrow : ([false,false,false] ++ o.bits).length ≤ X) :
    scanCost [fixedJob o] ≤ 1000*X := by
  rw [scan_single]
  change 14*([false,false,false] ++ o.bits).length+(3+4*o.bits.length+2)+22 ≤ _
  simp only [List.length_append,List.length_cons,List.length_nil] at *
  omega

private theorem loop_charge {expr body : List Bool} {k X costExpr : ℕ}
    (hin : ([true,false] ++ Loop.payload expr body).length ≤ X) (he : expr.length ≤ X)
    (hb : body.length ≤ X) (hk : k.bits.length ≤ X) (hc : costExpr ≤ X) (hX : 1 ≤ X) :
    14*([true,false] ++ Loop.payload expr body).length +
      (2+Loop.overheadDispatch expr body k+costExpr)+22+1 ≤ 1000*X*(k+1) := by
  have hh := Nat.mul_le_mul_left (7*k+8) hk
  unfold Loop.overheadDispatch
  nlinarith only [hin,he,hb,hk,hc,hX,hh]

private theorem branch_charge {cond yes no : List Bool} {X vlen costExpr : ℕ}
    (hin : ([true,true] ++ branchPayload cond yes no).length ≤ X) (hc : cond.length ≤ X)
    (hy : yes.length ≤ X) (hn : no.length ≤ X) (hv : vlen ≤ X) (hcost : costExpr ≤ X) (hX : 1 ≤ X) :
    14*([true,true] ++ branchPayload cond yes no).length + 2+costExpr+
      20*(cond.length+yes.length+no.length+vlen+3)+22 ≤ 1000*X := by omega

private theorem scan_bound {d H M J S : ℕ} (s : Stmt) (h : ℕ) (env : List ℕ)
    (fit : s.FitsDepth d h) (lit : s.LiteralLoops) (depthEnv : env.length+h ≤ H)
    (vals : ∀ i ∈ env, i ≤ M) (fields : s.field ≤ M) (lex : s.lexical ≤ J)
    (serial : (serialized d s).length ≤ S) :
    scanCost (jobs (clocks d) d s env) ≤
      1000*visitSize d H M J S * ((M+2)^h*s.mass + work s env) := by
  let X := visitSize d H M J S
  let B := 1000*X
  have hX : 1 ≤ X := by dsimp [X,visitSize]; omega
  have hS : S ≤ X := by dsimp [X,visitSize]; omega
  have hV : (visitClock d H).eval (visitWidth M M J) ≤ X := by dsimp [X,visitSize]; omega
  have hB : 1 ≤ B := by dsimp [B]; omega
  change scanCost _ ≤ B*((M+2)^h*s.mass+work s env)
  induction s generalizing h env with
  | nil =>
    have hpow := Nat.one_le_pow h _ (show 0 < M+2 by omega)
    change 1 ≤ B*((M+2)^h*1+0)
    simp only [Nat.mul_one,Nat.add_zero]
    exact one_le_mul_of_one_le_of_one_le hB hpow
  | fixed o =>
    have hpow := Nat.one_le_pow h _ (show 0 < M+2 by omega)
    cases o with
    | read k =>
      have hrow : ([false,false,true] ++ exprBits d (.lit k)).length ≤ X := by
        simp only [serialized,wire,record_single] at serial; omega
      have hv := expression_visit (d := d) (h := H) (M := M) (U := M) (J := J) (by omega) vals
        (.lit k) (Nat.zero_le _) fields (Nat.zero_le _)
      have hh := read_cost d (.lit k) env X hrow (hv.2.1.trans hV) (hv.2.2.trans hV) hX
      change scanCost (jobs _ d (.read (.lit k)) env) ≤ _
      exact hh.trans (Nat.mul_le_mul_left _ (by change 1+work (.read (.lit k)) env ≤ (M+2)^h*1+work (.read (.lit k)) env; omega))
    | literal b | guess | nand | sign | guard =>
      apply (fixed_cost _ X hX ?_).trans
      · exact Nat.le_mul_of_pos_right B (by change 0 < (M+2)^h*1+_; omega)
      · simp only [serialized,wire,record_single] at serial; omega
  | read e =>
    have hrow : ([false,false,true] ++ exprBits d e).length ≤ X := by
      simp only [serialized,wire,record_single] at serial; omega
    have hv := expression_visit (d := d) (h := H) (by omega) vals e fit fields lex
    have hh := read_cost d e env X hrow (hv.2.1.trans hV) (hv.2.2.trans hV) hX
    exact hh.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ _ (by omega)) (by change 1 ≤ 1+_; omega)) _))
  | bit v i =>
    have hb := bit_visit (d := d) (h := H) (by omega) vals v i (max_le_iff.mp fields).1
      (max_le_iff.mp fields).2 (max_le_iff.mp lex).1 (max_le_iff.mp lex).2
    have hcost := hb.2.trans hV
    change scanCost [_] ≤ _
    rw [scan_single]
    have hrow : ([false,true] ++ Coding.code (Address.pack d v,Address.pack d i)).length ≤ X := by
      simp only [serialized,wire,record_single] at serial; omega
    change 14*([false,true] ++ Coding.code (Address.pack d v,Address.pack d i)).length+
      (2+(clocks d).bit v i env)+22 ≤ _
    have hbase : 1 ≤ (M+2)^h*(Stmt.bit v i).mass+work (.bit v i) env :=
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ _ (by omega)) (by change 1 ≤ 1+_+_; omega)).trans (Nat.le_add_right ..)
    apply le_trans _ (Nat.mul_le_mul_left B hbase)
    change _ ≤ 1000*X*1; rw [Nat.mul_one]; omega
  | seq a b ha hb =>
    have hs : (serialized d a).length+(serialized d b).length ≤ S := by
      simpa only [serialized,wire,records_append,List.length_append] using serial
    have h₁ := ha h env fit.1 lit.1 depthEnv vals (max_le_iff.mp fields).1 (max_le_iff.mp lex).1 (by omega)
    have h₂ := hb h env fit.2 lit.2 depthEnv vals (max_le_iff.mp fields).2 (max_le_iff.mp lex).2 (by omega)
    apply (scan_append ..).trans ((Nat.add_le_add h₁ h₂).trans ?_)
    simp only [Stmt.mass,work_seq,Nat.mul_add,Nat.mul_one]
    omega
  | loop e s ih =>
    cases h with
    | zero => exact (Nat.lt_irrefl 0 fit.1).elim
    | succ h =>
      obtain ⟨⟨k,rfl⟩,hchild⟩ := lit
      let expr := exprBits d (.lit k)
      let body := serialized d s
      have hs : (records [[true,false] ++ Loop.payload expr body]).length ≤ S := serial
      rw [record_single] at hs
      have hin : ([true,false] ++ Loop.payload expr body).length ≤ X := by omega
      simp only [Loop.payload,List.length_append,List.length_cons,List.length_nil,codeWord_length] at hs
      have hsBody : body.length ≤ S := by omega
      have he : expr.length ≤ X := by omega
      have hk : k ≤ M := (max_le_iff.mp fields).1
      have hv := expression_visit (d := d) (h := H) (M := M) (U := M) (J := J) (by omega) vals
        (.lit k) (Nat.zero_le _) hk (Nat.zero_le _)
      have hkbits : k.bits.length ≤ X := hv.2.2.trans hV
      have base := loop_charge hin he (hsBody.trans hS) hkbits (hv.2.1.trans hV) hX
      have hEnv : (Coding.code env).length ≤ X := (env_length env H M (by omega) vals).trans (by dsimp [X,visitSize]; omega)
      let cap := (M+2)^h*s.mass
      let weights := fun i => work s (i::env)
      have hsweep := loop_sweep_le body (Coding.code env)
        (fun i => scanCost (jobs (clocks d) d s (i::env))) weights B cap 0 k
        (fun j _ hj => by
          have hj' := Nat.size_le_size (show j ≤ k by omega)
          rw [← Nat.size_eq_bits_len j, ← Nat.size_eq_bits_len k] at hj'
          dsimp [Loop.overhead,B]; omega)
        (fun j _ hj => ih h (j::env) fit.2.2 hchild (by simp; omega)
          (by intro i hi; rcases List.mem_cons.mp hi with rfl|hh; omega; exact vals _ hh)
          (max_le_iff.mp fields).2 (max_le_iff.mp lex).2 hsBody)
      rw [← List.range_eq_range'] at hsweep
      change scanCost [_] ≤ _
      rw [scan_single,work_loop]
      change 14*([true,false] ++ Loop.payload expr body).length+
        (2+Loop.overheadDispatch expr body k+(clocks d).expr (.lit k) env+
        Loop.sweepCost body (Coding.code env) _ 0 k)+22 ≤
        B*((M+2)^(h+1)*(1+1+s.mass)+((List.range k).map weights).sum)
      have room : k+1+k*(1+cap) ≤ (M+2)^(h+1)*(1+1+s.mass) := by
        have hpow := Nat.one_le_pow h _ (show 0 < M+2 by omega)
        have hcap := Nat.mul_le_mul_right cap hk
        have hmul := Nat.mul_le_mul_left (M+2) hpow
        rw [pow_succ']; dsimp [cap] at hcap ⊢
        nlinarith only [hcap,hmul,hk]
      have htotal := Nat.mul_le_mul_left B (Nat.add_le_add_right room ((List.range k).map weights).sum)
      dsimp only [B] at base hsweep htotal ⊢
      simp only [Nat.mul_add,Nat.mul_one] at base hsweep htotal ⊢
      omega
  | ifEq a b y n iy ino =>
    cases h with
    | zero => exact (Nat.lt_irrefl 0 fit.1).elim
    | succ h =>
      let e := difference a b
      let cond := exprBits d e
      let yes := serialized d y
      let no := serialized d n
      have hs : (records [[true,true] ++ branchPayload cond yes no]).length ≤ S := serial
      rw [record_single] at hs
      have hin : ([true,true] ++ branchPayload cond yes no).length ≤ X := by omega
      simp only [branchPayload,List.length_append,List.length_cons,List.length_nil,codeWord_length] at hs
      have hv := expression_visit (d := d) (h := H) (M := M) (U := M) (J := J) (by omega) vals e
        (by rw [show e = difference a b from rfl,depth_difference]; exact fit.2.1)
        (by rw [show e = difference a b from rfl,difference_field]; exact (max_le_iff.mp fields).1)
        (by rw [show e = difference a b from rfl,difference_lexical]; exact (max_le_iff.mp lex).1)
      have base := branch_charge hin (by omega) (by omega) (by omega) (hv.2.2.trans hV) (hv.2.1.trans hV) hX
      have h₁ := iy h env fit.2.2.1 lit.1 (by omega) vals (max_le_iff.mp (max_le_iff.mp fields).2).1
        (max_le_iff.mp (max_le_iff.mp lex).2).1 (show yes.length ≤ S by omega)
      have h₂ := ino h env fit.2.2.2 lit.2 (by omega) vals (max_le_iff.mp (max_le_iff.mp fields).2).2
        (max_le_iff.mp (max_le_iff.mp lex).2).2 (show no.length ≤ S by omega)
      have room (m : ℕ) (hm : m ≤ (Stmt.ifEq a b y n).mass-1) :
          1+(M+2)^h*m ≤ (M+2)^(h+1)*(Stmt.ifEq a b y n).mass := by
        have hp := Nat.one_le_pow h _ (show 0 < M+2 by omega)
        have hmass : m+1 ≤ (Stmt.ifEq a b y n).mass := by simp only [Stmt.mass] at *; omega
        have hmul := Nat.mul_le_mul_left ((M+2)^h) hmass
        have hstep := Nat.mul_le_mul_right (Stmt.ifEq a b y n).mass
          (Nat.pow_le_pow_right (show 0 < M+2 by omega) (Nat.le_succ h))
        change (M+2)^h*(Stmt.ifEq a b y n).mass ≤ (M+2)^(h+1)*(Stmt.ifEq a b y n).mass at hstep
        simp only [Nat.mul_add,Nat.mul_one] at hmul
        omega
      change scanCost [_] ≤ _
      rw [scan_single]
      change 14*([true,true] ++ branchPayload cond yes no).length + (2+(clocks d).expr e env+
        (if a.eval env = b.eval env then scanCost (jobs (clocks d) d y env) else scanCost (jobs (clocks d) d n env))+
        20*(cond.length+yes.length+no.length+(e.eval env).bits.length+3))+22 ≤ _
      by_cases hab : a.eval env = b.eval env
      · rw [ite_eq_left hab,show work (.ifEq a b y n) env = work y env by simp [work,Stmt.expand,hab]]
        have hroom := Nat.mul_le_mul_left B (Nat.add_le_add_right (room y.mass (by simp [Stmt.mass]; omega)) (work y env))
        change _ ≤ B at base; simp only [Nat.mul_add,Nat.mul_one] at hroom h₁ ⊢; omega
      · rw [ite_eq_right hab,show work (.ifEq a b y n) env = work n env by simp [work,Stmt.expand,hab]]
        have hroom := Nat.mul_le_mul_left B (Nat.add_le_add_right (room n.mass (by simp [Stmt.mass]; omega)) (work n env))
        change _ ≤ B at base; simp only [Nat.mul_add,Nat.mul_one] at hroom h₂ ⊢; omega

/-- The generator clock for a bounded-depth program with literal loop bounds. The descriptor
mass pays for repeated empty scans. The emitted stream pays for all unary read offsets. -/
theorem scanCost_le (s : Stmt) (d H : ℕ) (fit : s.FitsDepth d H) (lit : s.LiteralLoops) :
    scanCost (jobs (clocks d) d s []) ≤
      1000*visitSize d H s.field s.lexical (serialized d s).length *
        ((s.field+2)^H*s.mass + work s []) :=
  scan_bound s H [] fit lit (by simp) (by simp) le_rfl le_rfl le_rfl

end CellMacro.Generator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryRuntime
section
/-! # Quantitative cost of the actual generator and interpreter on one cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro CellMacro.Generator

/-- Elementary private steps after loading the compact program, including the reversal
that puts the emitted bytecode into the order expected by the interpreter. -/
noncomputable def generatedWork (s : Stmt) :=
  scanCost (jobs (clocks 8) 8 s []) + (2*work s []+1) + budget (s.expand [])

private theorem field_scale (D : Directory) (p M E : ℕ)
    (h : D.CompactFields p (4*(M+E+1)^3)) :
    (D.program p).field ≤ (10000*6^3)*(M+E+1)^9 := by
  let x := M+E+1
  have h1 : 1 ≤ x^3 := Nat.one_le_pow _ _ (by dsimp [x]; omega)
  have hu : 4*x^3+2 ≤ 6*x^3 := by omega
  apply (D.program_field_le p h).trans
  calc 10000*(4*x^3+2)^3 ≤ 10000*(6*x^3)^3 := by gcongr
       _ = _ := by rw [mul_pow,← pow_mul]; exact (Nat.mul_assoc ..).symm

private theorem trip_product (a p x : ℕ) :
    (a*x^9)^3*(p*x^2) = a^3*p*x^29 := by ring

private theorem runtime_product (a b x l : ℕ) :
    1000*(a*(x^2*l))*(b*x^30) = (1000*a*b)*x^32*l := by ring

/-- A fixed power of the binary input width bounds all expression calls. The physical
local load and delivered bits enter with degree at most 32, including private loop scans
and signed interpretation. -/
theorem directory_runtime_polynomial (A : ℕ) :
    ∃ C k : ℕ, 0 < k ∧ ∀ n M E p : ℕ, M ≤ n → E ≤ n → ∀ D : Directory,
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      generatedWork (D.program p) ≤ C*(M+E+1)^32*(n.size+1)^k := by
  let f := 10000*6^3
  let g := f*2^9
  obtain ⟨T,k,_,hk,vis⟩ := visitClock_polynomial_fields 8 3 2 g 9 g 9
  obtain ⟨P,_,syntaxBound⟩ := uniform_program_input_size A
  let V := P+T+7*(g.size+9)+4
  let W := 30000*6^10
  let Z := (f+2)^3*P+W
  refine ⟨1000*V*Z+7*W+3,k,hk,fun n M E p hMn hEn D st hf hr hg => ?_⟩
  let s := D.program p
  let x := M+E+1
  let L := n.size+1
  have hx : 1 ≤ x := by dsimp [x]; omega
  have hL : 1 ≤ L := by dsimp [L]; omega
  have powx (j : ℕ) : 1 ≤ x^j := Nat.one_le_pow j x hx
  have powL : 1 ≤ L^k := Nat.one_le_pow k L hL
  have Lk : L ≤ L^k := by simpa only [pow_one] using Nat.pow_le_pow_right hL hk
  have hfield : s.field ≤ f*x^9 := field_scale D p M E hf
  have hglobal : s.field ≤ g*(n+2)^9 := by
    apply hfield.trans
    have hx' : x ≤ 2*(n+2) := by dsimp [x]; omega
    calc f*x^9 ≤ f*(2*(n+2))^9 := by gcongr
         _ = _ := by rw [mul_pow]; exact (Nat.mul_assoc ..).symm
  have hsize : s.field.size ≤ (g.size+9)*L := by
    have hh := size_of_polynomial_field hglobal
    change s.field.size ≤ g.size+9*L at hh
    rw [Nat.add_mul]
    exact hh.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hL) _)
  have hvisit : (visitClock 8 3).eval (visitWidth s.field s.field s.lexical) ≤ T*L^k := by
    apply ((visitClock 8 3).monotone ?_).trans (vis n s.field s.field hglobal hglobal)
    have hh := D.program_lexical_le p
    change 1+s.field.size+s.field.size+s.lexical ≤ 1+s.field.size+s.field.size+2
    exact Nat.add_le_add_left hh _
  obtain ⟨hm,hs⟩ := syntaxBound n M E p D hMn hEn st hf
  have hxM : M+1 ≤ x := by dsimp [x]; omega
  have hmass : s.mass ≤ P*x^2 := hm.trans (by gcongr)
  let t := x^2*L^k
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le (powx 2) powL
  have hLt : L^k ≤ t := by dsimp [t]; exact Nat.le_mul_of_pos_left _ (powx 2)
  have hser : (serialized 8 s).length ≤ P*t := hs.trans (by dsimp [t]; rw [← Nat.mul_assoc]; gcongr)
  have hvt := hvisit.trans (Nat.mul_le_mul_left T hLt)
  have hst := hsize.trans (Nat.mul_le_mul_left _ (Lk.trans hLt))
  have hunit : visitSize 8 3 s.field s.lexical (serialized 8 s).length ≤ V*t := by
    dsimp only [visitSize,V]
    simp only [Nat.add_mul,Nat.mul_assoc] at hst ⊢
    omega
  have hu : 4*x^3+2 ≤ 6*x^3 := by have := powx 3; omega
  have he : work s [] ≤ W*x^30 := by
    apply (D.program_work_polynomial p [] _ hf hr hg).trans
    calc 30000*(4*x^3+2)^10 ≤ 30000*(6*x^3)^10 := by gcongr
         _ = _ := by rw [mul_pow,← pow_mul]; exact (Nat.mul_assoc ..).symm
  have hf' : s.field+2 ≤ (f+2)*x^9 := by rw [Nat.add_mul]; have := powx 9; omega
  have htrip : (s.field+2)^3*s.mass ≤ (f+2)^3*P*x^30 := by
    calc _ ≤ ((f+2)*x^9)^3*(P*x^2) := Nat.mul_le_mul (Nat.pow_le_pow_left hf' 3) hmass
         _ = (f+2)^3*P*x^29 := trip_product (f+2) P x
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (show 29 ≤ 30 by decide))
  have hchildren : (s.field+2)^3*s.mass+work s [] ≤ Z*x^30 := by
    rw [show Z*x^30 = (f+2)^3*P*x^30 + W*x^30 from Nat.add_mul ..]
    exact Nat.add_le_add htrip he
  have hscan := scanCost_le s 8 3 (D.program_fitsDepth p) (D.program_literalLoops p)
  have hrun : scanCost (jobs (clocks 8) 8 s []) ≤ (1000*V*Z)*x^32*L^k := by
    apply hscan.trans
    calc 1000*visitSize 8 3 s.field s.lexical (serialized 8 s).length*
          ((s.field+2)^3*s.mass+work s []) ≤ 1000*(V*t)*(Z*x^30) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hunit) hchildren
         _ = _ := runtime_product V Z x (L^k)
  let u := x^32*L^k
  have huu : 1 ≤ u := one_le_mul_of_one_le_of_one_le (powx 32) powL
  have he' : work s [] ≤ W*u := he.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hx
    (show 30 ≤ 32 by decide)).trans (Nat.le_mul_of_pos_right _ powL)))
  have hb : budget (s.expand []) ≤ 5*work s []+2 := budget_le _
  change scanCost (jobs (clocks 8) 8 s []) + (2*work s []+1) + budget (s.expand []) ≤
    (1000*V*Z+7*W+3)*x^32*L^k
  rw [Nat.mul_assoc,show x^32*L^k = u from rfl,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 7]
  rw [Nat.mul_assoc _ (x^32) (L^k)] at hrun
  change _ ≤ 1000*V*Z*u at hrun
  omega

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryPhysical
section
/-! # Physical input and tape allowances for a sparse cell contraction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open Filter TeamScales CellMacro CellMacro.Generator RoutingISA

private theorem width_le_input {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ≤ 1) :
    width n a ≤ n := by
  have h := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) ha)
  simpa only [width,Real.rpow_one,Nat.floor_natCast] using h

/-- Space and time at the actual word interface for a cell with the given local load.
Any additional private translation uses its own measured clock in this statement. -/
theorem eventually_compiled_load_log (A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w p : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ D : Directory, D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      ∀ (payload : List Bool) (extra : ℕ),
      payload.length ≤ B*((M+1)^2+E+1)*(logWidth r n+1)^j →
      extra ≤ B*(M+E+1)^96*(logWidth r n+1)^j →
      (CompactFrame.pack w payload).length ≤ width n (1/2) ∧
      2*(3*((CompactFrame.pack w payload).length*w) + generatedWork (D.program p)+extra) ≤ n^25 := by
  obtain ⟨C,k,_,runtime⟩ := directory_runtime_polynomial A
  obtain ⟨ω,hω,room⟩ := eventually_private_budget (max k j)
  refine ⟨ω,hω,?_⟩
  filter_upwards [room (B+C),eventually_ge_atTop 1] with n budget hn
  intro r M E w p hr hrω hM hE hw hwn D st hf hc hg payload extra hlen he
  have hmn := hM.trans (width_le_input hn (by norm_num))
  have hen := hE.trans (width_le_input hn (by norm_num))
  have run := runtime n M E p hmn hen D st hf hc hg
  let L := (logWidth r n+1)^(max k j)
  have hp (d : ℕ) (hd : d ≤ max k j) : (n.size+1)^d ≤ L :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ (size_le_logWidth n r hr)) d).trans
      (Nat.pow_le_pow_right (by omega) hd)
  have hsmall : (logWidth r n+1)^j ≤ L := Nat.pow_le_pow_right (by omega) (le_max_right ..)
  have hbig := hp k (le_max_left ..)
  have hpre := hlen.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right B C)) hsmall)
  let T := (M+E+1)^96*L
  have hclock : generatedWork (D.program p) ≤ C*T := by
    rw [show C*T = C*(M+E+1)^96*L from (Nat.mul_assoc ..).symm]
    exact run.trans (Nat.mul_le_mul (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (by decide))) hbig)
  have hmore : extra ≤ B*T := by
    rw [show B*T = B*(M+E+1)^96*L from (Nat.mul_assoc ..).symm]
    exact he.trans (Nat.mul_le_mul_left _ hsmall)
  have hwork : generatedWork (D.program p)+extra ≤ (B+C)*(M+E+1)^96*L := by
    rw [Nat.mul_assoc,Nat.add_mul]
    change _ ≤ B*T+C*T; omega
  obtain ⟨hq,ht⟩ := budget r M E w hr hrω hM hE hw hwn payload _ hpre hwork
  exact ⟨hq,by simpa only [Nat.add_assoc] using ht⟩

/-- Specialize the input and translation costs to a polynomial in the binary input length. -/
theorem eventually_compiled_load (A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w p : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ D : Directory, D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      ∀ (payload : List Bool) (extra : ℕ),
      payload.length ≤ B*((M+1)^2+E+1)*(n.size+1)^j →
      extra ≤ B*(M+E+1)^96*(n.size+1)^j →
      (CompactFrame.pack w payload).length ≤ width n (1/2) ∧
      2*(3*((CompactFrame.pack w payload).length*w) + generatedWork (D.program p)+extra) ≤ n^25 := by
  obtain ⟨ω,hω,hp⟩ := eventually_compiled_load_log A B j
  refine ⟨ω,hω,?_⟩
  filter_upwards [hp] with n hn
  intro r M E w p hr hrω hM hE hw hwn D st hf hc hg payload extra hlen he
  have h := Nat.pow_le_pow_left (Nat.succ_le_succ (size_le_logWidth n r hr)) j
  exact hn r M E w p hr hrω hM hE hw hwn D st hf hc hg payload extra
    (hlen.trans (Nat.mul_le_mul_left _ h)) (he.trans (Nat.mul_le_mul_left _ h))

end CellSparse

namespace RoutingISA.CompactMachine

open Filter TeamScales CellSparse CellMacro CellMacro.Generator

/-- The concrete serialized call with its initial boundary literals meets both machine limits. -/
theorem eventually_serialized_clock (A : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ c : CellInput, c.external.length ≤ E → c.directory.StaticBounds A M →
      c.directory.CompactFields c.privateWires (4*(M+E+1)^3) →
      c.directory.records.length ≤ 4*(M+E+1)^3 → c.directory.reportedCounts.length ≤ 4*(M+E+1)^3 →
      (CompactFrame.pack w (serialized 8 c.stmt)).length ≤ width n (1/2) ∧ 2*c.allowance w 8 ≤ n^25 := by
  obtain ⟨P,_,syntaxBound⟩ := uniform_program_input_size A
  obtain ⟨ω,hω,hp⟩ := eventually_compiled_load A (P+111) 1
  refine ⟨ω,hω,?_⟩
  filter_upwards [hp,eventually_ge_atTop 1] with n hn hn1
  intro r M E w hr hrω hM hE hw hwn c he st hf hc hg
  let s := c.directory.program c.privateWires
  have hmn := hM.trans (width_le_input hn1 (by norm_num))
  have hen := hE.trans (width_le_input hn1 (by norm_num))
  have hs := (syntaxBound n M E c.privateWires c.directory hmn hen st hf).2
  let Y := (M+1)^2+E+1
  let L := n.size+1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hY : (M+1)^2 ≤ Y := by dsimp [Y]; omega
  have hEY : E ≤ Y := by dsimp [Y]; omega
  have hEL : c.external.length ≤ Y*L := (he.trans hEY).trans (Nat.le_mul_of_pos_right _ hL)
  have hsize : (serialized 8 c.stmt).length ≤ (P+111)*Y*L^1 := by
    rw [CellInput.stmt,serialized_withExternal,List.length_append,length_externalRecords,pow_one,Nat.mul_assoc,Nat.add_mul]
    have hb := hs.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left P hY))
    rw [Nat.mul_assoc] at hb
    omega
  have hX : 1 ≤ M+E+1 := by omega
  have hX' : M+E+1 ≤ (M+E+1)^96 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hX (show 1 ≤ 96 by decide)
  have he' : c.external.length ≤ (M+E+1)^96*L := (he.trans (show E ≤ M+E+1 by omega)).trans
    (hX'.trans (Nat.le_mul_of_pos_right _ hL))
  have hm : 111*c.external.length ≤ (P+111)*(M+E+1)^96*L^1 := by
    rw [pow_one,Nat.mul_assoc]; exact Nat.mul_le_mul (Nat.le_add_left ..) he'
  obtain ⟨hq,ht⟩ := hn r M E w c.privateWires hr hrω hM hE hw hwn c.directory st hf hc hg _ _ hsize hm
  refine ⟨hq,?_⟩
  have hgen := scanCost_withExternal c.external s (clocks 8) 8 []
  obtain ⟨hslen,hbudget⟩ := byteCosts_withExternal c.external s []
  change scanCost (jobs (clocks 8) 8 c.stmt []) = 104*c.external.length + scanCost _ at hgen
  change (stream (c.stmt.expand [])).length = 2*c.external.length + work s [] at hslen
  change budget (c.stmt.expand []) = 3*c.external.length + budget (s.expand []) at hbudget
  unfold CellInput.allowance
  rw [hgen,hslen,hbudget]
  change 2*(3*((CompactFrame.pack w (serialized 8 c.stmt)).length*w)+generatedWork s+111*c.external.length) ≤ n^25 at ht
  unfold generatedWork at ht
  omega

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedDirectory
section
/-!
# Product of private sparse-packet cell values at the assigned directory rows

Only the compact typed packet and the actual external bank travel on the burst.
All sparse-command translation and instruction expansion take place in the
finite private machine at slot zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open CellMacro CellMacro.Generator CellSparse CellDispatch VPVNP.BurstRAM
open CompactMachine (CellInput)

/-- Stack work on the typed packet, after substituting the actual private translator time. -/
noncomputable def allowance (w d : ℕ) (c : CellInput) (translatorCost : ℕ) :=
  let D := c.directory
  let k := c.privateWires
  let e := c.external
  let ops := c.stmt.expand []
  3*((CompactFrame.pack w (Packet.input D k e)).length*w) +
    generationCost d (Packet.bits D k) e (D.program k) translatorCost + (2*(stream ops).length+1) + budget ops

/-- The explicit cost uses the typed metadata size, the actual translation time, the
unseeded generator costs, and the linear private sweep of the supplied external bits. -/
theorem allowance_eq (w d : ℕ) (c : CellInput) (t : ℕ) :
    let D := c.directory
    let k := c.privateWires
    let e := c.external
    let s := D.program k
    allowance w d c t =
      3*((CompactFrame.pack w (Packet.input D k e)).length*w) +
      (2*(7*(Packet.bits D k).length+10)+t+2) + scanCost (jobs (clocks d) d s []) +
      (2*(stream (s.expand [])).length+1) + budget (s.expand []) + 12*e.length := by
  dsimp only [allowance,generationCost,CellInput.stmt]
  obtain ⟨h,b⟩ := CompactMachine.byteCosts_withExternal c.external (c.directory.program c.privateWires) []
  rw [h,b]
  omega

/-- The concrete finite driver, actual directory bursts and clocked translated
program supply the packed private-machine witness on every owned row. -/
theorem packedRows {w d h n : ℕ} {f : Frame} {m : Memory w}
    (translate : Fragment IO) (cells : ℕ → CellInput) (hw : 0 < w)
    (span : ∀ i < f.count, (m (f.address i)).val = f.team →
      (m (f.address i+1)).val + (m (f.address i+2)).val ≤ 2^w)
    (cap : ∀ i < f.count, (m (f.address i)).val = f.team →
      (m (f.address i+2)).val ≤ TeamScales.width n (1/2))
    (words : ∀ i < f.count, (m (f.address i)).val = f.team →
      TeamRAM.previous m (f.burst m i) =
        CompactFrame.pack w (Packet.input (cells i).directory (cells i).privateWires (cells i).external))
    (depth : ∀ i < f.count, (m (f.address i)).val = f.team →
      ((cells i).directory.program (cells i).privateWires).FitsDepth d h)
    (translation : ∀ i < f.count, (m (f.address i)).val = f.team → ∃ t,
      translate.Runs t (io (Packet.bits (cells i).directory (cells i).privateWires) (cells i).external [])
        (io [] (cells i).external (serialized d ((cells i).directory.program (cells i).privateWires))) ∧
      2*allowance w d (cells i) t ≤ n^25) :
    CompactMachine.PackedRows f m (driver translate d h) n
      (fun i => Packet.input (cells i).directory (cells i).privateWires (cells i).external)
      (fun i => (cells i).stmt.expand []) := by
  refine ⟨hw,span,cap,words,?_⟩
  intro i hi own
  obtain ⟨t,trans,clock⟩ := translation i hi own
  obtain ⟨cost,bound,run⟩ := driver_run translate d h _ _ _ (depth i hi own) trans
  refine ⟨cost,run,?_⟩
  dsimp only [allowance] at clock
  omega

/-- A native directory accepting path over the typed-packet macro is fully determined
by the independent private choices at its owned rows. Summing their signs gives the
actual product of the cell contractions on the observed exterior bits. -/
theorem sum_typed_directory {w d h n : ℕ} {f : Frame} {m : Memory w} (pub : Arg → Word w)
    (translate : Fragment IO) (cells : ℕ → CellInput) (hw : 0 < w)
    (span : ∀ i < f.count, (m (f.address i)).val = f.team →
      (m (f.address i+1)).val + (m (f.address i+2)).val ≤ 2^w)
    (cap : ∀ i < f.count, (m (f.address i)).val = f.team →
      (m (f.address i+2)).val ≤ TeamScales.width n (1/2))
    (words : ∀ i < f.count, (m (f.address i)).val = f.team →
      TeamRAM.previous m (f.burst m i) =
        CompactFrame.pack w (Packet.input (cells i).directory (cells i).privateWires (cells i).external))
    (depth : ∀ i < f.count, (m (f.address i)).val = f.team →
      ((cells i).directory.program (cells i).privateWires).FitsDepth d h)
    (translation : ∀ i < f.count, (m (f.address i)).val = f.team → ∃ t,
      translate.Runs t (io (Packet.bits (cells i).directory (cells i).privateWires) (cells i).external [])
        (io [] (cells i).external (serialized d ((cells i).directory.program (cells i).privateWires))) ∧
      2*allowance w d (cells i) t ≤ n^25) :
    ∑ es ∈ f.histories pub m (CompactMachine.choices (driver translate d h) n),
        (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod := by
  let payload (i : ℕ) := Packet.input (cells i).directory (cells i).privateWires (cells i).external
  let ops (i : ℕ) := (cells i).stmt.expand []
  have packed : CompactMachine.PackedRows f m (driver translate d h) n payload ops :=
    packedRows translate cells hw span cap words depth translation
  rw [CompactMachine.sum_directory pub _ n packed]
  congr 1
  apply List.map_congr_left
  intro i _
  exact CompactMachine.value_external_directory ..

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingParallelFrame
section
/-! # Parallel Boolean verifiers on a shared input

The fusion construction tests one local crossing per step. Their input references
can point to the same guessed occupancy bits. Concatenating the verifier programs
retains all outputs and charges each local gate list only once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP.VerifierNetwork

variable {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]

/-- Run two verifier frames on the same input and expose both output arrays. -/
noncomputable def parallelFrame (f : Frame σ τ) (g : Frame σ ρ) : Frame σ (τ ⊕ ρ) :=
  VPVNP.JointScalar.parallel f g

@[simp] theorem parallelFrame_size (f : Frame σ τ) (g : Frame σ ρ) :
    (parallelFrame f g).size = f.size + g.size := by simp [parallelFrame]

@[simp] theorem parallelFrame_eval_inl (f : Frame σ τ) (g : Frame σ ρ) (x : σ → Bool) (i : τ) :
    (parallelFrame f g).eval x (.inl i) = f.eval x i := by simp [parallelFrame]

@[simp] theorem parallelFrame_eval_inr (f : Frame σ τ) (g : Frame σ ρ) (x : σ → Bool) (j : ρ) :
    (parallelFrame f g).eval x (.inr j) = g.eval x j := by simp [parallelFrame]

/-- A finite family of verifier frames with potentially different output arities
has one combined frame. Only a single shared initialization gate is needed. -/
theorem exists_parallelFrames {ι : Type*} [Fintype ι] {out : ι → Type*} [∀ i, Fintype (out i)]
    (f : ∀ i, Frame σ (out i)) :
    ∃ p : Frame σ (Σ i, out i), p.size ≤ 1 + ∑ i, (f i).size ∧
      ∀ x i j, p.eval x ⟨i,j⟩ = (f i).eval x j := by
  classical
  have partials (s : Finset ι) :
      ∃ p : Frame σ (Σ i, out i), p.size ≤ 1 + ∑ i ∈ s, (f i).size ∧
        ∀ i ∈ s, ∀ x j, p.eval x ⟨i,j⟩ = (f i).eval x j := by
    induction s using Finset.induction_on with
    | empty =>
      let start : Frame σ Empty := Frame.initial Empty.elim
      let init : Frame σ Unit := start.step fun _ => .const false
      have h := Frame.step_size_le start (fun _ : Unit => .const false) 1 (fun _ => le_rfl)
      exact ⟨init.select (fun _ => ()), by simpa [init, start] using h, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨p, hsize, h⟩ := ih
      let pick (a : Σ j, out j) : (Σ j, out j) ⊕ out i :=
        if h : a.1 = i then .inr (h ▸ a.2) else .inl a
      refine ⟨(parallelFrame p (f i)).select pick, ?_, ?_⟩
      · simp only [Frame.select_size, parallelFrame_size, Finset.sum_insert hi]
        omega
      · intro j hj x v
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp [pick]
        · have hne : j ≠ i := fun e => hi (e ▸ hj)
          simpa [pick, hne] using h j hj x v
  obtain ⟨p, hp, he⟩ := partials Finset.univ
  exact ⟨p, hp, fun x i j => he i (Finset.mem_univ _) x j⟩

end Crossing

end BorderVNP
end Computability
end OAI
end
