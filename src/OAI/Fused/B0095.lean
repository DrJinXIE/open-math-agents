-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0068
import OAI.Fused.B0025

-- SOURCE OAI.Computability.QuantumFactoring.BitStackAdder
section
namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram

/-- Literal full-adder truth tables, not an arithmetic oracle. -/
def sumBit (a b c : Bool) : Bool := xor a (xor b c)
def carryBit (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

lemma sum_carry (a b c : Bool) :
    a.toNat+b.toNat+c.toNat=(sumBit a b c).toNat+2*(carryBit a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

abbrev AddState := List Bool × List Bool × Bool × List Bool
abbrev addStateCode : AddState→List Bool :=
  prodCode id (prodCode id (prodCode Procedure.boolCode id))

def addStep (s : AddState) : AddState :=
  (s.1.tail,s.2.1.tail,
    carryBit (s.1.headD false) (s.2.1.headD false) s.2.2.1,
    sumBit (s.1.headD false) (s.2.1.headD false) s.2.2.1 :: s.2.2.2)

def addMeasure (s : AddState) : ℕ := s.1.length+s.2.1.length+s.2.2.1.toNat

def residual (s : AddState) : ℕ := binaryValue s.1+binaryValue s.2.1+s.2.2.1.toNat

def addInvariant (s : AddState) : ℕ :=
  binaryValue s.2.2.2.reverse+2^s.2.2.2.length*residual s

lemma binaryValue_head_tail (xs : List Bool) :
    binaryValue xs=(xs.headD false).toNat+2*binaryValue xs.tail := by
  cases xs <;> rfl

lemma addInvariant_step (s : AddState) : addInvariant (addStep s)=addInvariant s := by
  have hx:=binaryValue_head_tail s.1
  have hy:=binaryValue_head_tail s.2.1
  have hh:=sum_carry (s.1.headD false) (s.2.1.headD false) s.2.2.1
  simp only [addInvariant,addStep,List.reverse_cons,binaryValue_append,List.length_reverse,
    binaryValue,List.length_cons,pow_succ,residual]
  rw [hx,hy]
  nlinarith [congrArg (fun n : ℕ=>2^s.2.2.2.length*n) hh]

lemma addMeasure_step (s : AddState) : addMeasure (addStep s)≤addMeasure s-1 := by
  rcases s with ⟨xs,ys,c,zs⟩
  cases xs with
  | nil=>cases ys with
    | nil=>cases c <;> simp [addMeasure,addStep,carryBit]
    | cons b bs=>cases b <;> cases c <;> simp [addMeasure,addStep,carryBit]
  | cons a as=>cases ys with
    | nil=>cases a <;> cases c <;> simp [addMeasure,addStep,carryBit]
    | cons b bs=>cases a <;> cases b <;> cases c <;>
        simp [addMeasure,addStep,carryBit] <;> omega

lemma addMeasure_iterate (i : ℕ) (s : AddState) :
    addMeasure (addStep^[i] s)≤addMeasure s-i := by
  induction i with
  | zero=>simp
  | succ i ih=>
    rw [Function.iterate_succ_apply']
    exact (addMeasure_step _).trans (by omega)

lemma addInvariant_iterate (i : ℕ) (s : AddState) :
    addInvariant (addStep^[i] s)=addInvariant s := by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [Function.iterate_succ_apply',addInvariant_step,ih]

lemma residual_zero {s : AddState} (h : addMeasure s=0) : residual s=0 := by
  have hx : s.1=[]:=List.length_eq_zero_iff.mp (by unfold addMeasure at h;omega)
  have hy : s.2.1=[]:=List.length_eq_zero_iff.mp (by unfold addMeasure at h;omega)
  have hc : s.2.2.1.toNat=0:=by unfold addMeasure at h;omega
  simp [residual,hx,hy,hc,binaryValue]

def wordAdd (x : List Bool×List Bool) : List Bool :=
  (addStep^[x.1.length+x.2.length+1] (x.1,x.2,false,[])).2.2.2.reverse

lemma wordAdd_value (x : List Bool×List Bool) :
    binaryValue (wordAdd x)=binaryValue x.1+binaryValue x.2 := by
  let s : AddState:=(x.1,x.2,false,[])
  let i:=x.1.length+x.2.length+1
  have hz : addMeasure (addStep^[i] s)=0:=by
    have hh:=addMeasure_iterate i s
    simp only [s,i,addMeasure,Bool.toNat_false,Nat.add_zero] at hh
    dsimp only [s,i,addMeasure]
    omega
  have hh:=addInvariant_iterate i s
  simp only [addInvariant,residual_zero hz,Nat.mul_zero,Nat.add_zero] at hh
  simpa [s,i,wordAdd,residual,binaryValue] using hh

lemma addStep_size (s : AddState) :
    (addStateCode (addStep s)).length≤(addStateCode s).length+1 := by
  simp only [addStateCode,addStep,prodCode,pairBits_length,id_eq,Procedure.boolCode,
    List.length_cons,List.length_tail]
  omega

namespace Procedure
variable {α : Type} {ea : α→List Bool} {f : α→α}

noncomputable def iterateLinear (p : Procedure ea ea f) (c : ℕ)
    (hg : ∀a,(ea (f a)).length≤(ea a).length+c) :
    Procedure (prodCode unaryCode ea) ea (fun x=>f^[x.1] x.2) := by
  have hh : ∀ i a,(ea (f^[i] a)).length≤(ea a).length+i*c:=by
    intro i a
    induction i with
    | zero=>simp
    | succ i ih=>
      rw [Function.iterate_succ_apply']
      have h:=hg (f^[i] a)
      nlinarith
  exact p.iterate (Polynomial.C (c+1)*Polynomial.X) (by
    intro n a i hi
    have h:=hh i a
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    nlinarith)

noncomputable def addStepP : Procedure addStateCode addStateCode addStep := by
  let x:=first (id : List Bool→List Bool) (prodCode id (prodCode boolCode id))
  let rem:=second (id : List Bool→List Bool) (prodCode id (prodCode boolCode id))
  let y:=(first (id : List Bool→List Bool) (prodCode boolCode id)).comp rem
  let co:=(second (id : List Bool→List Bool) (prodCode boolCode id)).comp rem
  let c:=(first boolCode (id : List Bool→List Bool)).comp co
  let zs:=(second boolCode (id : List Bool→List Bool)).comp co
  let bits:=(head.comp x).pair ((head.comp y).pair c)
  let newc:=(ofBool₃ boolCode carryBit).comp bits
  let newb:=(ofBool₃ boolCode sumBit).comp bits
  exact ((tail.comp x).pair ((tail.comp y).pair
    (newc.pair (cons.comp (newb.pair zs))))).congrFun (by intro s;rfl)

noncomputable def wordAddP : Procedure (prodCode (id : List Bool→List Bool) id) id wordAdd := by
  let x:=first (id : List Bool→List Bool) (id : List Bool→List Bool)
  let y:=second (id : List Bool→List Bool) (id : List Bool→List Bool)
  let len:=unarySuccessor.comp (unaryAdd.comp ((length.comp x).pair (length.comp y)))
  let start:=x.pair (y.pair ((constant (prodCode id id) boolCode false).pair
    (constant (prodCode id id) (id : List Bool→List Bool) [])))
  let rep:=addStepP.iterateLinear 1 addStep_size
  let co:=(second (id : List Bool→List Bool) (prodCode boolCode id)).comp
    (second (id : List Bool→List Bool) (prodCode id (prodCode boolCode id)))
  let zs:=(second boolCode (id : List Bool→List Bool)).comp co
  exact (reverse.comp (zs.comp (rep.comp (len.pair start)))).congrFun (by intro x;rfl)

noncomputable def binaryAdd : Procedure (prodCode Nat.bits Nat.bits) Nat.bits
    (fun x=>x.1+x.2) :=
  ((normalize.comp wordAddP).precompose (fun x : ℕ×ℕ=>(x.1.bits,x.2.bits))).congrFun
    (by
      intro x
      change binaryValue (wordAdd (x.1.bits,x.2.bits))=x.1+x.2
      rw [wordAdd_value,binaryValue_bits,binaryValue_bits])

end Procedure
end ExactQuantumFactoring.BitStackProgram

end


end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.BitStackSubtractor
section
namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram

def borrowBit (a b c : Bool) : Bool := (!a && b) || (!a && c) || (b && c)

lemma difference_borrow (a b c : Bool) :
    (a.toNat : ℤ)-b.toNat-c.toNat=(sumBit a b c).toNat-2*(borrowBit a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

lemma binaryValue_lt (xs : List Bool) : binaryValue xs<2^xs.length := by
  induction xs with
  | nil=>simp [binaryValue]
  | cons b bs ih=>
    simp only [List.length_cons,binaryValue,pow_succ]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

abbrev SubState := AddState
abbrev subStateCode := addStateCode

def subStep (s : SubState) : SubState :=
  (s.1.tail,s.2.1.tail,
    borrowBit (s.1.headD false) (s.2.1.headD false) s.2.2.1,
    sumBit (s.1.headD false) (s.2.1.headD false) s.2.2.1 :: s.2.2.2)

def subInvariant (s : SubState) : ℤ :=
  (binaryValue s.2.2.2.reverse : ℤ)+2^s.2.2.2.length*
    ((binaryValue s.1 : ℤ)-binaryValue s.2.1-s.2.2.1.toNat)

lemma subInvariant_step (s : SubState) : subInvariant (subStep s)=subInvariant s := by
  have hx:=binaryValue_head_tail s.1
  have hy:=binaryValue_head_tail s.2.1
  have hh:=difference_borrow (s.1.headD false) (s.2.1.headD false) s.2.2.1
  simp only [subInvariant,subStep,List.reverse_cons,binaryValue_append,List.length_reverse,
    binaryValue,List.length_cons,pow_succ]
  push_cast
  have hx' : (binaryValue s.1 : ℤ)=(s.1.headD false).toNat+2*binaryValue s.1.tail:=by
    exact_mod_cast hx
  have hy' : (binaryValue s.2.1 : ℤ)=(s.2.1.headD false).toNat+2*binaryValue s.2.1.tail:=by
    exact_mod_cast hy
  rw [hx',hy']
  nlinarith [congrArg (fun n : ℤ=>2^s.2.2.2.length*n) hh]

lemma subInvariant_iterate (i : ℕ) (s : SubState) :
    subInvariant (subStep^[i] s)=subInvariant s := by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [Function.iterate_succ_apply',subInvariant_step,ih]

lemma subStep_tapes (i : ℕ) (s : SubState) :
    (subStep^[i] s).1=s.1.drop i ∧ (subStep^[i] s).2.1=s.2.1.drop i := by
  induction i with
  | zero=>simp
  | succ i ih=>
    rw [Function.iterate_succ_apply']
    simp only [subStep,ih.1,ih.2,List.tail_drop]
    trivial

def wordSubtract (x : List Bool×List Bool) : Bool×List Bool :=
  let s:=subStep^[x.1.length+x.2.length+1] (x.1,x.2,false,[])
  (s.2.2.1,s.2.2.2.reverse)

lemma wordSubtract_spec (x : List Bool×List Bool) :
    (binaryValue (wordSubtract x).2 : ℤ) -
      2^(wordSubtract x).2.length*((wordSubtract x).1.toNat : ℤ)=
      (binaryValue x.1 : ℤ)-binaryValue x.2 := by
  let s : SubState:=(x.1,x.2,false,[])
  let i:=x.1.length+x.2.length+1
  have hx : (subStep^[i] s).1=[]:=by
    rw [(subStep_tapes i s).1]
    exact List.drop_eq_nil_iff.mpr (by dsimp [s,i];omega)
  have hy : (subStep^[i] s).2.1=[]:=by
    rw [(subStep_tapes i s).2]
    exact List.drop_eq_nil_iff.mpr (by dsimp [s,i];omega)
  have hh:=subInvariant_iterate i s
  simp only [subInvariant,hx,hy,binaryValue,Int.natCast_zero,zero_sub] at hh
  simpa [wordSubtract,s,i,List.length_reverse,subInvariant,binaryValue,sub_eq_add_neg] using hh

lemma wordSubtract_borrow (x : List Bool×List Bool) :
    (wordSubtract x).1=decide (binaryValue x.1<binaryValue x.2) := by
  have hh:=wordSubtract_spec x
  have hl:=binaryValue_lt (wordSubtract x).2
  have hl' : (binaryValue (wordSubtract x).2 : ℤ)<2^(wordSubtract x).2.length:=by
    exact_mod_cast hl
  cases hb : (wordSubtract x).1 <;> simp only [hb,Bool.toNat_false,Bool.toNat_true,
    Int.natCast_zero,Int.natCast_one,mul_zero,mul_one,sub_zero] at hh
  · symm;apply decide_eq_false;omega
  · symm;apply decide_eq_true;omega

lemma wordSubtract_value (x : List Bool×List Bool) :
    (if (wordSubtract x).1 then 0 else binaryValue (wordSubtract x).2)=
      binaryValue x.1-binaryValue x.2 := by
  have hh:=wordSubtract_spec x
  have hb:=wordSubtract_borrow x
  cases hc : (wordSubtract x).1
  · simp only [hc,Bool.false_eq_true,ite_false,Bool.toNat_false,Int.natCast_zero,mul_zero,sub_zero] at *
    omega
  · simp only [hc,ite_true,true_eq_decide_iff] at *
    omega

lemma subStep_size (s : SubState) :
    (subStateCode (subStep s)).length≤(subStateCode s).length+1 := by
  simp only [subStateCode,addStateCode,subStep,prodCode,pairBits_length,id_eq,Procedure.boolCode,
    List.length_cons,List.length_tail]
  omega


end ExactQuantumFactoring.BitStackProgram
end

end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.BitStackMultiplier
section
namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram

lemma bits_length_mono {a b : ℕ} (h : a≤b) : a.bits.length≤b.bits.length := by
  simpa only [Nat.size_eq_bits_len] using Nat.size_le_size h

lemma bits_length_value (xs : List Bool) : (binaryValue xs).bits.length≤xs.length := by
  rw [Nat.size_eq_bits_len,Nat.size_le]
  exact binaryValue_lt xs

lemma bits_length_add (a b : ℕ) : (a+b).bits.length≤a.bits.length+b.bits.length+1 := by
  rw [Nat.size_eq_bits_len,Nat.size_le]
  have ha:=Nat.lt_size_self a
  have hb:=Nat.lt_size_self b
  have hap : 2^a.size≤2^(a.bits.length+b.bits.length):=by
    apply Nat.pow_le_pow_right (by omega)
    simp only [Nat.size_eq_bits_len];omega
  have hbp : 2^b.size≤2^(a.bits.length+b.bits.length):=by
    apply Nat.pow_le_pow_right (by omega)
    simp only [Nat.size_eq_bits_len];omega
  rw [pow_succ]
  omega

lemma bits_length_mul (a b : ℕ) : (a*b).bits.length≤a.bits.length+b.bits.length := by
  rw [Nat.size_eq_bits_len,Nat.size_le,pow_add]
  have h:=Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)
  simpa only [Nat.size_eq_bits_len] using h

lemma bits_length_pow2 (n : ℕ) : (2^n).bits.length=n+1 := by
  rw [Nat.size_eq_bits_len,Nat.size_pow]

def mulZeroStep (x : ℕ×ℕ) : ℕ×ℕ := (x.1,2*x.2)
def mulOneStep (x : ℕ×ℕ) : ℕ×ℕ := (x.1,2*x.2+x.1)

lemma mul_fold (xs : List Bool) (x : ℕ×ℕ) :
    xs.foldl (bitAction mulZeroStep mulOneStep) x=
      (x.1,x.1*binaryValue xs.reverse+2^xs.length*x.2) := by
  induction xs generalizing x with
  | nil=>simp [binaryValue]
  | cons b bs ih=>
    rw [List.foldl_cons,ih]
    simp only [List.reverse_cons,binaryValue_append,List.length_reverse,List.length_cons,
      binaryValue,pow_succ]
    cases b <;> simp [bitAction,mulZeroStep,mulOneStep] <;> ring

namespace Procedure
noncomputable def mulZeroStepP : Procedure (prodCode Nat.bits Nat.bits)
    (prodCode Nat.bits Nat.bits) mulZeroStep :=
  ((first Nat.bits Nat.bits).pair (double.comp (second Nat.bits Nat.bits))).congrFun (by intro x;rfl)
noncomputable def mulOneStepP : Procedure (prodCode Nat.bits Nat.bits)
    (prodCode Nat.bits Nat.bits) mulOneStep := by
  let first:=first Nat.bits Nat.bits
  let second:=second Nat.bits Nat.bits
  exact (first.pair (binaryAdd.comp ((double.comp second).pair first))).congrFun (by intro x;rfl)

noncomputable def mulFoldP : Procedure (prodCode id (prodCode Nat.bits Nat.bits))
    (prodCode Nat.bits Nat.bits) (fun x=>x.1.foldl (bitAction mulZeroStep mulOneStep) x.2) :=
  foldBits mulZeroStepP mulOneStepP (Polynomial.C 3*Polynomial.X+Polynomial.C 3) (by
    intro xs x i
    rw [mul_fold]
    simp only [prodCode,pairBits_length]
    have hs:=bits_length_add (x.1*binaryValue (xs.take i).reverse) (2^(xs.take i).length*x.2)
    have hm:=bits_length_mul x.1 (binaryValue (xs.take i).reverse)
    have hn:=bits_length_mul (2^(xs.take i).length) x.2
    have hv:=bits_length_value (xs.take i).reverse
    rw [List.length_reverse] at hv
    rw [bits_length_pow2] at hn
    have hl : (xs.take i).length≤xs.length:=by simp only [List.length_take];omega
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega)

noncomputable def binaryMul : Procedure (prodCode Nat.bits Nat.bits) Nat.bits
    (fun x=>x.1*x.2) := by
  let first:=first Nat.bits Nat.bits
  let second:=second Nat.bits Nat.bits
  let bits : Procedure Nat.bits (id : List Bool→List Bool) Nat.bits:=
    (identity (id : List Bool→List Bool)).precompose Nat.bits
  let start:=(reverse.comp (bits.comp second)).pair
    (first.pair (constant (prodCode Nat.bits Nat.bits) Nat.bits 0))
  exact ((Procedure.second Nat.bits Nat.bits).comp (mulFoldP.comp start)).congrFun (by
    intro x
    simp [mul_fold,binaryValue_bits])
end Procedure
end ExactQuantumFactoring.BitStackProgram

end



end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.Procedure
section
namespace OAI

section
namespace ExactQuantumFactoring.BitStackProgram

namespace Procedure
noncomputable def subStepP : Procedure subStateCode subStateCode subStep := by
  let x:=first (id : List Bool→List Bool) (prodCode id (prodCode boolCode id))
  let rem:=second (id : List Bool→List Bool) (prodCode id (prodCode boolCode id))
  let y:=(first (id : List Bool→List Bool) (prodCode boolCode id)).comp rem
  let co:=(second (id : List Bool→List Bool) (prodCode boolCode id)).comp rem
  let c:=(first boolCode (id : List Bool→List Bool)).comp co
  let zs:=(second boolCode (id : List Bool→List Bool)).comp co
  let bits:=(head.comp x).pair ((head.comp y).pair c)
  let newc:=(ofBool₃ boolCode borrowBit).comp bits
  let newb:=(ofBool₃ boolCode sumBit).comp bits
  exact ((tail.comp x).pair ((tail.comp y).pair
    (newc.pair (cons.comp (newb.pair zs))))).congrFun (by intro s;rfl)

noncomputable def wordSubtractP :
    Procedure (prodCode (id : List Bool→List Bool) id) (prodCode boolCode id) wordSubtract := by
  let x:=first (id : List Bool→List Bool) (id : List Bool→List Bool)
  let y:=second (id : List Bool→List Bool) (id : List Bool→List Bool)
  let len:=unarySuccessor.comp (unaryAdd.comp ((length.comp x).pair (length.comp y)))
  let start:=x.pair (y.pair ((constant (prodCode id id) boolCode false).pair
    (constant (prodCode id id) (id : List Bool→List Bool) [])))
  let rep:=subStepP.iterateLinear 1 subStep_size
  let co:=(second (id : List Bool→List Bool) (prodCode boolCode id)).comp
    (second (id : List Bool→List Bool) (prodCode id (prodCode boolCode id)))
  let c:=(first boolCode (id : List Bool→List Bool)).comp co
  let zs:=(second boolCode (id : List Bool→List Bool)).comp co
  exact ((c.pair (reverse.comp zs)).comp (rep.comp (len.pair start))).congrFun (by intro x;rfl)

noncomputable def binaryLt : Procedure (prodCode Nat.bits Nat.bits) boolCode
    (fun x=>decide (x.1<x.2)) :=
  (((first boolCode (id : List Bool→List Bool)).comp wordSubtractP).precompose
    (fun x : ℕ×ℕ=>(x.1.bits,x.2.bits))).congrFun
      (by
        intro x
        change (wordSubtract (x.1.bits,x.2.bits)).1=decide (x.1<x.2)
        rw [wordSubtract_borrow,binaryValue_bits,binaryValue_bits])

noncomputable def binaryLe : Procedure (prodCode Nat.bits Nat.bits) boolCode
    (fun x=>decide (x.1≤x.2)) :=
  (boolNot.comp (binaryLt.comp (swap Nat.bits Nat.bits))).congrFun (by
    intro x
    change (!(decide (x.2<x.1)))=decide (x.1≤x.2)
    simp only [← decide_not,Nat.not_lt])

noncomputable def binarySub : Procedure (prodCode Nat.bits Nat.bits) Nat.bits
    (fun x=>x.1-x.2) :=
  (((choose normalize (constant (id : List Bool→List Bool) Nat.bits 0)).comp
    wordSubtractP).precompose (fun x : ℕ×ℕ=>(x.1.bits,x.2.bits))).congrFun
      (by
        intro x
        change (if (wordSubtract (x.1.bits,x.2.bits)).1 then 0 else
          binaryValue (wordSubtract (x.1.bits,x.2.bits)).2)=x.1-x.2
        rw [wordSubtract_value,binaryValue_bits,binaryValue_bits])
end Procedure
end ExactQuantumFactoring.BitStackProgram

end



end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.BitStackDivision
section
namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram
namespace Procedure
variable {α β : Type} {ea : α→List Bool} {eb : β→List Bool}
    {c : α→Bool} {f g : α→β}
noncomputable def conditional (test : Procedure ea boolCode c)
    (yes : Procedure ea eb f) (no : Procedure ea eb g) :
    Procedure ea eb (fun x=>if c x then f x else g x) :=
  (choose no yes).comp (test.pair (identity ea))

noncomputable def binaryZero : Procedure Nat.bits boolCode (fun n=>decide (n=0)) :=
  (isEmpty.precompose Nat.bits).congrFun (by
    intro n
    by_cases hn : n=0
    · subst n;rfl
    · have hh : n.bits≠[]:=by
        intro h
        have hy:=binaryValue_bits n
        rw [h] at hy
        exact hn hy.symm
      simp [hh,hn])
end Procedure

abbrev DivState := ℕ×ℕ×ℕ
abbrev divStateCode := prodCode Nat.bits (prodCode Nat.bits Nat.bits)

def divStep (b : Bool) (x : DivState) : DivState :=
  let t:=2*x.2.2+b.toNat
  if x.1≤t then (x.1,2*x.2.1+1,t-x.1) else (x.1,2*x.2.1,t)

lemma divStep_fst (b : Bool) (x : DivState) : (divStep b x).1=x.1 := by
  dsimp only [divStep];split <;> rfl

lemma divStep_size (b : Bool) (x : DivState) :
    (divStateCode (divStep b x)).length≤(divStateCode x).length+3 := by
  have hq : (2*x.2.1+1).bits.length≤x.2.1.bits.length+1:=doubleOne_bits_length _
  have hq0:=double_bits_length x.2.1
  have hr : (2*x.2.2+b.toNat).bits.length≤x.2.2.bits.length+1:=by
    cases b
    · simpa using double_bits_length x.2.2
    · exact doubleOne_bits_length x.2.2
  have hs : (2*x.2.2+b.toNat-x.1).bits.length≤(2*x.2.2+b.toNat).bits.length:=
    bits_length_mono (Nat.sub_le _ _)
  simp only [divStateCode,divStep,prodCode,pairBits_length]
  split <;> dsimp only <;> omega

lemma divStep_spec (b : Bool) (x : DivState) (hr : x.2.2<x.1) :
    (divStep b x).2.2<x.1 ∧
      (divStep b x).2.1*x.1+(divStep b x).2.2=
        2*(x.2.1*x.1+x.2.2)+b.toNat := by
  have hb : b.toNat≤1:=by cases b <;> decide
  dsimp only [divStep]
  split
  · rename_i h
    have ht:=Nat.sub_add_cancel h
    dsimp only
    constructor <;> nlinarith
  · rename_i h
    dsimp only
    constructor <;> nlinarith

lemma div_fold_spec (xs : List Bool) (x : DivState) (hr : x.2.2<x.1) :
    let y:=xs.foldl (bitAction (divStep false) (divStep true)) x
    y.1=x.1 ∧ y.2.2<x.1 ∧
      y.2.1*x.1+y.2.2=binaryValue xs.reverse+2^xs.length*(x.2.1*x.1+x.2.2) := by
  induction xs generalizing x with
  | nil=>simp [binaryValue,hr]
  | cons b bs ih=>
    have he : bitAction (divStep false) (divStep true) x b=divStep b x:=by cases b <;> rfl
    rw [List.foldl_cons,he]
    have H:=divStep_spec b x hr
    have hi:=ih (divStep b x) (by rw [divStep_fst];exact H.1)
    simp only [divStep_fst] at hi
    refine ⟨hi.1,hi.2.1,?_⟩
    rw [hi.2.2,H.2]
    simp only [List.reverse_cons,binaryValue_append,List.length_reverse,List.length_cons,
      binaryValue,pow_succ]
    ring

def divideRaw (x : List Bool×ℕ) : ℕ×ℕ :=
  (x.1.reverse.foldl (bitAction (divStep false) (divStep true)) (x.2,0,0)).2

lemma divideRaw_spec (x : List Bool×ℕ) (hp : 0<x.2) :
    divideRaw x=(binaryValue x.1/x.2,binaryValue x.1%x.2) := by
  have hh:=div_fold_spec x.1.reverse (x.2,0,0) hp
  simp only [List.reverse_reverse,zero_mul,mul_zero,Nat.add_zero] at hh
  have hq : binaryValue x.1/x.2=(divideRaw x).1:=by
    apply Nat.div_eq_of_lt_le <;> dsimp [divideRaw] <;> nlinarith [hh.2.1,hh.2.2]
  have hm:=Nat.mod_add_div (binaryValue x.1) x.2
  rw [hq] at hm
  apply Prod.ext
  · exact hq.symm
  · dsimp [divideRaw] at hm ⊢;nlinarith [hh.2.2]

namespace Procedure
noncomputable def divStepP (b : Bool) : Procedure divStateCode divStateCode (divStep b) := by
  let d:=first Nat.bits (prodCode Nat.bits Nat.bits)
  let qr:=second Nat.bits (prodCode Nat.bits Nat.bits)
  let q:=(first Nat.bits Nat.bits).comp qr
  let r:=(second Nat.bits Nat.bits).comp qr
  let db : Procedure Nat.bits Nat.bits (fun n=>2*n+b.toNat):=by
    cases b
    · exact double.congrFun (by intro n;simp)
    · exact doubleOne
  let t:=db.comp r
  let test:=binaryLe.comp (d.pair t)
  let yes:=d.pair ((doubleOne.comp q).pair (binarySub.comp (t.pair d)))
  let no:=d.pair ((double.comp q).pair t)
  exact (conditional test yes no).congrFun (by intro x;simp only [Function.comp_apply,divStep,decide_eq_true_eq])

noncomputable def divideRawP : Procedure (prodCode (id : List Bool→List Bool) Nat.bits)
    (prodCode Nat.bits Nat.bits) divideRaw := by
  let x:=first (id : List Bool→List Bool) Nat.bits
  let d:=second (id : List Bool→List Bool) Nat.bits
  let zero:=constant (prodCode (id : List Bool→List Bool) Nat.bits) Nat.bits 0
  let start:=(reverse.comp x).pair (d.pair (zero.pair zero))
  let fold:=foldBitsLinear (divStepP false) (divStepP true) 3 (divStep_size false) (divStep_size true)
  exact ((second Nat.bits (prodCode Nat.bits Nat.bits)).comp (fold.comp start)).congrFun (by intro x;rfl)

noncomputable def binaryDivMod : Procedure (prodCode Nat.bits Nat.bits)
    (prodCode Nat.bits Nat.bits) (fun x=>(x.1/x.2,x.1%x.2)) := by
  let raw:=(divideRawP.precompose (fun x : ℕ×ℕ=>(x.1.bits,x.2)))
  let test:=binaryZero.comp (second Nat.bits Nat.bits)
  let zerocase:=(constant (prodCode Nat.bits Nat.bits) Nat.bits 0).pair (first Nat.bits Nat.bits)
  exact (conditional test zerocase raw).congrFun (by
    intro x
    change (if decide (x.2=0) then (0,x.1) else divideRaw (x.1.bits,x.2))=(x.1/x.2,x.1%x.2)
    by_cases hz : x.2=0
    · simp [hz]
    · simp only [hz,decide_false,Bool.false_eq_true,ite_false]
      simpa only [binaryValue_bits] using divideRaw_spec (x.1.bits,x.2) (by omega))

noncomputable def binaryDiv : Procedure (prodCode Nat.bits Nat.bits) Nat.bits
    (fun x=>x.1/x.2) := (first Nat.bits Nat.bits).comp binaryDivMod
noncomputable def binaryMod : Procedure (prodCode Nat.bits Nat.bits) Nat.bits
    (fun x=>x.1%x.2) := (second Nat.bits Nat.bits).comp binaryDivMod
end Procedure
end ExactQuantumFactoring.BitStackProgram

end


end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.BitStackOptions
section
namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram
variable {α β : Type}
def optionCode (ea : α→List Bool) : Option α→List Bool
  | none=>[false]
  | some a=>true::ea a
def optionView : Option α→Unit⊕α
  | none=>.inl ()
  | some a=>.inr a
lemma optionCode_length_some (ea : α→List Bool) (a : α) :
    (optionCode ea (some a)).length=(ea a).length+1 := rfl

namespace Procedure
variable {ea : α→List Bool} {eb : β→List Bool}
noncomputable def optionSome (ea : α→List Bool) : Procedure ea (optionCode ea) some :=
  (prepend ea [true]).result (by intro a;rfl)
noncomputable def optionCases {f : Unit→β} {g : α→β}
    (p : Procedure emptyCode eb f) (q : Procedure ea eb g) :
    Procedure (optionCode ea) eb (fun x=>Sum.elim f g (optionView x)) :=
  ((casesSum p q).precompose optionView).congrEncoding
    (by intro x;cases x <;> rfl) (by intro x;rfl)
noncomputable def optionGet (ea : α→List Bool) (d : α) :
    Procedure (optionCode ea) ea (fun x=>x.getD d) :=
  (optionCases (constant emptyCode ea d) (identity ea)).congrFun
    (by intro x;cases x <;> rfl)
noncomputable def optionIsSome (ea : α→List Bool) :
    Procedure (optionCode ea) boolCode Option.isSome :=
  (optionCases (constant emptyCode boolCode false) (constant ea boolCode true)).congrFun
    (by intro x;cases x <;> rfl)
noncomputable def binaryEq : Procedure (prodCode Nat.bits Nat.bits) boolCode
    (fun x=>decide (x.1=x.2)) := by
  let swap:=(second Nat.bits Nat.bits).pair (first Nat.bits Nat.bits)
  exact (boolAnd.comp (binaryLe.pair (binaryLe.comp swap))).congrFun
    (by intro x;apply Bool.eq_iff_iff.mpr;simp only [Function.comp_apply,Bool.and_eq_true,decide_eq_true_eq];omega)
noncomputable def prodEq [DecidableEq α] [DecidableEq β]
    (pa : Procedure (prodCode ea ea) boolCode (fun x=>decide (x.1=x.2)))
    (pb : Procedure (prodCode eb eb) boolCode (fun x=>decide (x.1=x.2))) :
    Procedure (prodCode (prodCode ea eb) (prodCode ea eb)) boolCode
      (fun x=>decide (x.1=x.2)) := by
  let l:=first (prodCode ea eb) (prodCode ea eb)
  let r:=second (prodCode ea eb) (prodCode ea eb)
  let a:=pa.comp (((first ea eb).comp l).pair ((first ea eb).comp r))
  let b:=pb.comp (((second ea eb).comp l).pair ((second ea eb).comp r))
  exact (boolAnd.comp (a.pair b)).congrFun (by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩;apply Bool.eq_iff_iff.mpr;simp only [Function.comp_apply,Bool.and_eq_true,decide_eq_true_eq,Prod.mk.injEq])
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.BitStackAssociation
section
namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram
variable {α β : Type} [DecidableEq α]
def assocLookup (k : α) : List (α×β)→Option β
  | []=>none
  | (a,v)::as=>if k=a then some v else assocLookup k as
def assocStep (x : (α×β)×(α×Option β)) : α×Option β :=
  (x.2.1,if x.2.1=x.1.1 then some x.1.2 else x.2.2)
lemma assocFold_reverse (xs : List (α×β)) (k : α) (o : Option β) :
    xs.reverse.foldl (fun s a=>assocStep (a,s)) (k,o)=
      (k,match assocLookup k xs with | none=>o | some b=>some b) := by
  induction xs with
  | nil=>rfl
  | cons a as ih=>
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,ih]
    by_cases h:k=a.1 <;> simp [assocStep,assocLookup,h]
lemma assocFold_size (ea : α→List Bool) (eb : β→List Bool)
    (xs : List (α×β)) (s : α×Option β) :
    (prodCode ea (optionCode eb) (xs.foldl (fun s a=>assocStep (a,s)) s)).length≤
      (prodCode ea (optionCode eb) s).length+(listCode (prodCode ea eb) xs).length := by
  induction xs generalizing s with
  | nil=>simp
  | cons a as ih=>
    have hh:=ih (assocStep (a,s))
    have hb : (prodCode ea (optionCode eb) (assocStep (a,s))).length≤
        (prodCode ea (optionCode eb) s).length+2*(prodCode ea eb a).length+2:=by
      unfold assocStep
      split <;> simp only [prodCode,pairBits_length,optionCode,List.length_cons] <;> omega
    simp only [List.foldl_cons,listCode_length_cons]
    omega

namespace Procedure
variable {ea : α→List Bool} {eb : β→List Bool}
noncomputable def association (da : α) (db : β)
    (eqp : Procedure (prodCode ea ea) boolCode (fun x=>decide (x.1=x.2))) :
    Procedure (prodCode ea (listCode (prodCode ea eb))) (optionCode eb)
      (fun x=>assocLookup x.1 x.2) := by
  let ent:=prodCode ea eb
  let st:=prodCode ea (optionCode eb)
  let e:=first ent st
  let s:=second ent st
  let key:=(first ea (optionCode eb)).comp s
  let ky:=(first ea eb).comp e
  let value:=(second ea eb).comp e
  let upd:=conditional (eqp.comp (key.pair ky)) ((optionSome eb).comp value)
    ((second ea (optionCode eb)).comp s)
  let step : Procedure (prodCode ent st) st (assocStep (α:=α) (β:=β)):=
    (key.pair upd).congrFun (by intro x; simp only [assocStep,Function.comp_apply,decide_eq_true_eq])
  let fold:=foldList (da,db) step Polynomial.X (by
    intro xs s i
    have hh:=assocFold_size ea eb (xs.take i) s
    have ht:=listCode_length_take_le ent i xs
    simp only [Polynomial.eval_X]
    dsimp only [ent,st] at ht ⊢
    omega)
  let start:=((listReverse ent (da,db)).comp (second ea (listCode ent))).pair
    ((first ea (listCode ent)).pair (constant (prodCode ea (listCode ent)) (optionCode eb) none))
  exact ((second ea (optionCode eb)).comp (fold.comp start)).congrFun (by
    intro x
    change (x.2.reverse.foldl (fun s a=>assocStep (a,s)) (x.1,none)).2=assocLookup x.1 x.2
    rw [assocFold_reverse]
    cases assocLookup x.1 x.2 <;> rfl)
end Procedure
end ExactQuantumFactoring.BitStackProgram

end



end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.BitStackListIndex
section
namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram
variable {α : Type}
def dropStep : ℕ×List α→ℕ×List α
  | (n,xs)=>if n=0 then (n,xs) else (n-1,xs.tail)
lemma dropStep_iterate (i n : ℕ) (xs : List α) :
    dropStep^[i] (n,xs)=(n-i,xs.drop (min i n)) := by
  induction i generalizing n xs with
  | zero=>simp
  | succ i ih=>
    rw [Function.iterate_succ_apply]
    by_cases hn : n=0
    · subst n;simp [dropStep,ih]
    · obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn
      simp only [dropStep,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,ih]
      rw [←List.drop_one,List.drop_drop]
      congr 1
      · omega
      · congr 1; omega

namespace Procedure
variable (ea : α→List Bool)
noncomputable def listDrop : Procedure (prodCode Nat.bits (listCode ea)) (listCode ea)
    (fun x=>x.2.drop x.1) := by
  let en:=prodCode Nat.bits (listCode ea)
  let n:=first Nat.bits (listCode ea)
  let xs:=second Nat.bits (listCode ea)
  let pred:=binarySub.comp (n.pair (constant en Nat.bits 1))
  let step:=(conditional (binaryZero.comp n) (identity en)
    (pred.pair ((listTail ea).comp xs))).congrFun (by intro x;rfl)
  have stepType : Procedure en en (dropStep (α:=α)):=
    step.congrFun (by intro x;simp only [Function.comp_apply,decide_eq_true_eq,id_eq,dropStep])
  let rep:=stepType.iterate Polynomial.X (by
    intro k x i _
    rw [dropStep_iterate]
    simp only [en,prodCode,pairBits_length,Polynomial.eval_X]
    have hn:=bits_length_mono (Nat.sub_le x.1 i)
    have hl:=listCode_length_drop_le ea (min i x.1) x.2
    omega)
  let times:=(length.precompose (listCode ea)).comp xs
  exact (xs.comp (rep.comp (times.pair (identity en)))).congrFun (by
    intro x
    change (dropStep^[(listCode ea x.2).length] x).2=x.2.drop x.1
    rw [dropStep_iterate]
    by_cases h:x.1≤(listCode ea x.2).length
    · rw [Nat.min_eq_right h]
    · have hlen:=list_length_le_code ea x.2
      rw [Nat.min_eq_left (by omega),List.drop_eq_nil_of_le (by omega),List.drop_eq_nil_of_le (by omega)])
noncomputable def listGet (d : α) : Procedure (prodCode Nat.bits (listCode ea)) ea
    (fun x=>(x.2.drop x.1).headD d) := (listHead ea d).comp (listDrop ea)
end Procedure
end ExactQuantumFactoring.BitStackProgram

end



end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.BitStackBoundedUnary
section
namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram

def unaryDecodeStep (s : ℕ×ℕ) : ℕ×ℕ := if s.1=0 then s else (s.1-1,s.2+1)
lemma unaryDecodeStep_iterate (k : ℕ) (s : ℕ×ℕ) :
    (unaryDecodeStep^[k]) s=(s.1-k,s.2+min k s.1) := by
  induction k generalizing s with
  | zero=>simp
  | succ k ih=>
    rw [Function.iterate_succ_apply,ih]
    unfold unaryDecodeStep
    split
    · rename_i hz
      apply Prod.ext <;> dsimp only <;> omega
    · rename_i hz
      apply Prod.ext <;> dsimp only <;> omega
namespace Procedure
noncomputable def unaryDecodeStepP : Procedure (prodCode Nat.bits unaryCode) (prodCode Nat.bits unaryCode)
    unaryDecodeStep := by
  let x:=first Nat.bits unaryCode
  let y:=second Nat.bits unaryCode
  let next:=(binarySub.comp (x.pair (Procedure.constant _ Nat.bits 1))).pair (unarySuccessor.comp y)
  exact (conditional (binaryZero.comp x) (identity _) next).congrFun (by
    intro s;unfold unaryDecodeStep;split <;> simp_all)
noncomputable def clippedUnary : Procedure (prodCode unaryCode Nat.bits) unaryCode (fun x=>min x.1 x.2) := by
  let rep:=unaryDecodeStepP.iterate Polynomial.X (by
    intro n s i hi
    rw [unaryDecodeStep_iterate]
    have hbits:=bits_length_mono (Nat.sub_le s.1 i)
    simp only [prodCode,pairBits_length,unaryCode,List.length_replicate,Polynomial.eval_X]
    omega)
  let inp:=(first unaryCode Nat.bits).pair
    ((second unaryCode Nat.bits).pair (Procedure.constant _ unaryCode 0))
  exact ((second Nat.bits unaryCode).comp (rep.comp inp)).congrFun (by
    intro x;dsimp only [Function.comp_def];rw [unaryDecodeStep_iterate];simp)
noncomputable def boundedUnary {α : Type} {ea : α→List Bool} {f B : α→ℕ}
    (p : Procedure ea Nat.bits f) (b : Procedure ea unaryCode B) (h : ∀a,f a ≤ B a) :
    Procedure ea unaryCode f :=
  (clippedUnary.comp (b.pair p)).congrFun (by intro a;exact min_eq_right (h a))
end Procedure
end ExactQuantumFactoring.BitStackProgram

end



end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.NativeAIGProcedures
section
namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG
open BitStackProgram BitStackProgram.Procedure
abbrev refCode := prodCode Nat.bits boolCode
abbrev keyCode := prodCode refCode refCode
abbrev entryCode := prodCode keyCode Nat.bits
def declView : Decl→Unit⊕(ℕ⊕Key)
  | .zero=>.inl ()
  | .atom i=>.inr (.inl i)
  | .gate a b=>.inr (.inr (a,b))
def declCode (d : Decl) := sumCode emptyCode (sumCode Nat.bits keyCode) (declView d)
def graphCode (g : Graph) := prodCode (listCode declCode) (listCode entryCode) (g.decls,g.cache)

namespace Emission
open Procedure
noncomputable def refEq : Procedure (prodCode refCode refCode) boolCode
    (fun x=>decide (x.1=x.2)) := prodEq binaryEq (ofBool₂ boolCode fun a b=>decide (a=b))
noncomputable def keyEq : Procedure (prodCode keyCode keyCode) boolCode
    (fun x=>decide (x.1=x.2)) := prodEq refEq refEq
noncomputable def lookupP : Procedure (prodCode keyCode (listCode entryCode)) (optionCode Nat.bits)
    (fun x=>lookup x.1 x.2) :=
  (association ((0,false),(0,false)) 0 keyEq).congrFun (by
    rintro ⟨k,es⟩
    induction es with
    | nil=>rfl
    | cons e es ih=>simp only [assocLookup,lookup,ih])
noncomputable def decls : Procedure graphCode (listCode declCode) Graph.decls :=
  ((first (listCode declCode) (listCode entryCode)).precompose (fun g : Graph=>(g.decls,g.cache)))
noncomputable def cache : Procedure graphCode (listCode entryCode) Graph.cache :=
  ((second (listCode declCode) (listCode entryCode)).precompose (fun g : Graph=>(g.decls,g.cache)))
noncomputable def packGraph : Procedure (prodCode (listCode declCode) (listCode entryCode)) graphCode
    (fun x=>Graph.mk x.1 x.2) := (identity _).result (by intro x;rfl)
noncomputable def atomDecl : Procedure Nat.bits declCode Decl.atom :=
  (prepend Nat.bits [true,false]).result (by intro x;rfl)
noncomputable def gateDecl : Procedure keyCode declCode (fun x=>Decl.gate x.1 x.2) :=
  (prepend keyCode [true,true]).result (by intro x;rfl)
noncomputable def zeroDecl : Procedure declCode boolCode (fun x=>decide (x=Decl.zero)) :=
  ((casesSum (Procedure.constant emptyCode boolCode true)
    (Procedure.constant (sumCode Nat.bits keyCode) boolCode false)).precompose declView).congrFun
      (by intro x;cases x <;> rfl)
noncomputable def singleton {α : Type} (ea : α→List Bool) : Procedure ea (listCode ea) (fun a=>[a]) :=
  ((listCons ea).comp ((identity ea).pair (Procedure.constant ea (listCode ea) [])))
noncomputable def emptyP : Procedure emptyCode graphCode (fun _=>empty) :=
  Procedure.constant emptyCode graphCode empty
noncomputable def atomP : Procedure (prodCode graphCode Nat.bits) (prodCode graphCode refCode)
    (fun x=>atom x.1 x.2) := by
  let r:=first graphCode Nat.bits
  let i:=second graphCode Nat.bits
  let ds:=decls.comp r
  let cs:=cache.comp r
  let nd:=(listAppend declCode .zero).comp (ds.pair ((singleton declCode).comp (atomDecl.comp i)))
  let nr:=((listLength declCode .zero).comp ds).pair (Procedure.constant _ boolCode false)
  exact ((packGraph.comp (nd.pair cs)).pair nr).congrFun (by intro x;rfl)
noncomputable def addGateP : Procedure (prodCode graphCode keyCode) (prodCode graphCode refCode)
    (fun x=>addGate x.1 x.2.1 x.2.2) := by
  let r:=first graphCode keyCode
  let k:=second graphCode keyCode
  let ds:=decls.comp r
  let cs:=cache.comp r
  let sz:=(listLength declCode .zero).comp ds
  let nd:=(listAppend declCode .zero).comp (ds.pair ((singleton declCode).comp (gateDecl.comp k)))
  let nc:=(listCons entryCode).comp ((k.pair sz).pair cs)
  let nr:=sz.pair (Procedure.constant _ boolCode false)
  exact ((packGraph.comp (nd.pair nc)).pair nr).congrFun (by intro x;rfl)
noncomputable def constantP : Procedure (prodCode graphCode refCode) (optionCode boolCode)
    (fun x=>constant x.1 x.2) := by
  let r:=first graphCode refCode
  let a:=second graphCode refCode
  let idx:=(first Nat.bits boolCode).comp a
  let inv:=(second Nat.bits boolCode).comp a
  let d:=(listGet declCode .zero).comp (idx.pair (decls.comp r))
  exact (conditional (zeroDecl.comp d) ((optionSome boolCode).comp inv)
    (Procedure.constant _ (optionCode boolCode) none)).congrFun (by
      rintro ⟨g,⟨i,b⟩⟩
      simp only [Function.comp_apply,decide_eq_true_eq]
      have he : (g.decls.drop i).headD Decl.zero=g.decls[i]?.getD Decl.zero := by
        rw [List.headD_eq_head?_getD,List.head?_drop]
      rw [he]
      unfold constant
      cases g.decls[i]?.getD Decl.zero <;> simp)
end Emission
end ExactQuantumFactoring.NativeAIG

end



end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.NativeAIGGateProcedure
section
namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG.Emission
open BitStackProgram BitStackProgram.Procedure
noncomputable def optionTrue : Procedure (optionCode boolCode) boolCode
    (fun x=>x=some true) :=
  (optionGet boolCode false).congrFun (by intro x;cases x with
    | none=>rfl
    | some b=>cases b <;> rfl)
noncomputable def optionFalse : Procedure (optionCode boolCode) boolCode
    (fun x=>x=some false) :=
  (optionCases (Procedure.constant emptyCode boolCode false) boolNot).congrFun
    (by intro x;cases x with
    | none=>rfl
    | some b=>cases b <;> rfl)
noncomputable def goP : Procedure (prodCode graphCode keyCode) (prodCode graphCode refCode)
    (fun x=>go x.1 x.2.1 x.2.2) := by
  let r:=first graphCode keyCode
  let k:=second graphCode keyCode
  let a:=(first refCode refCode).comp k
  let b:=(second refCode refCode).comp k
  let ca:=constantP.comp (r.pair a)
  let cb:=constantP.comp (r.pair b)
  let lk:=lookupP.comp (k.pair (cache.comp r))
  let z:=r.pair (Procedure.constant _ refCode (0,false))
  let ra:=r.pair a
  let rb:=r.pair b
  let cm:=(binaryEq.comp (((first Nat.bits boolCode).comp a).pair
    ((first Nat.bits boolCode).comp b)))
  let ci:=((ofBool₂ boolCode (fun a b=>decide (a=b))).comp
    (((second Nat.bits boolCode).comp a).pair ((second Nat.bits boolCode).comp b)))
  let twins:=conditional cm (conditional ci ra z) addGateP
  let rest:=conditional (boolOr.comp ((optionFalse.comp ca).pair (optionFalse.comp cb))) z
    (conditional (optionTrue.comp ca) rb (conditional (optionTrue.comp cb) ra twins))
  let hit:=r.pair (((optionGet Nat.bits 0).comp lk).pair (Procedure.constant _ boolCode false))
  exact (conditional ((optionIsSome Nat.bits).comp lk) hit rest).congrFun (by
    rintro ⟨g,⟨a,b⟩⟩
    simp only [Function.comp_apply]
    unfold go
    cases hl : lookup (a,b) g.cache with
    | some i=>simp
    | none=>
      simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,Bool.or_eq_true,decide_eq_true_eq]
      cases ha : constant g a with
      | none=>
        cases hb : constant g b with
        | none=>simp
        | some bb=>cases bb <;> simp
      | some aa=>cases aa <;> cases hb : constant g b with
        | none=>simp
        | some bb=>cases bb <;> simp)
noncomputable def gateP : Procedure (prodCode graphCode keyCode) (prodCode graphCode refCode)
    (fun x=>gate x.1 x.2.1 x.2.2) := by
  let r:=first graphCode keyCode
  let k:=second graphCode keyCode
  let a:=(first refCode refCode).comp k
  let b:=(second refCode refCode).comp k
  let t:=binaryLt.comp (((first Nat.bits boolCode).comp a).pair ((first Nat.bits boolCode).comp b))
  exact (conditional t goP (goP.comp (r.pair (b.pair a)))).congrFun
    (by intro x;simp only [Function.comp_apply,decide_eq_true_eq,gate])
end ExactQuantumFactoring.NativeAIG.Emission

end



end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.NativeAIGBoolean
section
namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG
open Std.Sat
def notRef (a : Ref) : Ref := (a.1,!a.2)
def orGate (r : Graph) (a b : Ref) : Graph×Ref :=
  let s:=gate r (notRef a) (notRef b)
  (s.1,notRef s.2)
def xorGate (r : Graph) (a b : Ref) : Graph×Ref :=
  let s:=gate r a b
  let t:=gate s.1 (notRef a) (notRef b)
  gate t.1 (notRef s.2) (notRef t.2)
lemma or_rel {n : ℕ} {r : Graph} {g : AIG (Fin n)} (h : Rel r g) (i : AIG.BinaryInput g) :
    EPRel (orGate r (i.lhs.gate,i.lhs.invert) (i.rhs.gate,i.rhs.invert))
      (g.mkOrCached i) := by
  have hs:=gate_rel h (i.invert true true)
  simpa only [EPRel,orGate,AIG.mkOrCached,AIG.BinaryInput.invert,AIG.Ref.not,
    AIG.Ref.flip,Bool.true_xor,notRef] using And.intro hs.1 (congrArg notRef hs.2)
lemma xor_rel {n : ℕ} {r : Graph} {g : AIG (Fin n)} (h : Rel r g) (i : AIG.BinaryInput g) :
    EPRel (xorGate r (i.lhs.gate,i.lhs.invert) (i.rhs.gate,i.rhs.invert))
      (g.mkXorCached i) := by
  let s:=g.mkGateCached i
  let sr:=gate r (i.lhs.gate,i.lhs.invert) (i.rhs.gate,i.rhs.invert)
  have hs : EPRel sr s:=gate_rel h i
  let i':=i.cast (AIG.LawfulOperator.le_size (f:=AIG.mkGateCached) g i)
  let t:=s.aig.mkGateCached (i'.invert true true)
  let tr:=gate sr.1 (notRef (i.lhs.gate,i.lhs.invert)) (notRef (i.rhs.gate,i.rhs.invert))
  have ht : EPRel tr t := by
    simpa only [tr,t,i',notRef,AIG.BinaryInput.cast,AIG.BinaryInput.invert,
      AIG.Ref.cast,AIG.Ref.flip,Bool.true_xor] using gate_rel hs.1 (i'.invert true true)
  let a:=s.ref.cast (AIG.LawfulOperator.le_size (f:=AIG.mkGateCached) s.aig (i'.invert true true))
  have hh:=gate_rel ht.1 (⟨a.not,t.ref.not⟩ : AIG.BinaryInput t.aig)
  have ha : (a.not.gate,a.not.invert)=notRef sr.2 := by
    simpa only [a,AIG.Ref.cast,AIG.Ref.not,AIG.Ref.flip,Bool.true_xor,notRef]
      using congrArg notRef hs.2.symm
  have hb : (t.ref.not.gate,t.ref.not.invert)=notRef tr.2 := by
    simpa only [AIG.Ref.not,AIG.Ref.flip,Bool.true_xor,notRef]
      using congrArg notRef ht.2.symm
  change EPRel (gate tr.1 (a.not.gate,a.not.invert) (t.ref.not.gate,t.ref.not.invert)) _ at hh
  rw [ha,hb] at hh
  exact hh

namespace Emission
open BitStackProgram BitStackProgram.Procedure
noncomputable def notRefP : Procedure refCode refCode notRef :=
  ((first Nat.bits boolCode).pair (boolNot.comp (second Nat.bits boolCode)))
noncomputable def orP : Procedure (prodCode graphCode keyCode) (prodCode graphCode refCode)
    (fun x=>orGate x.1 x.2.1 x.2.2) := by
  let r:=first graphCode keyCode
  let k:=second graphCode keyCode
  let a:=(first refCode refCode).comp k
  let b:=(second refCode refCode).comp k
  let s:=gateP.comp (r.pair ((notRefP.comp a).pair (notRefP.comp b)))
  exact (((first graphCode refCode).comp s).pair
    (notRefP.comp ((second graphCode refCode).comp s))).congrFun (by intro x;rfl)
noncomputable def xorP : Procedure (prodCode graphCode keyCode) (prodCode graphCode refCode)
    (fun x=>xorGate x.1 x.2.1 x.2.2) := by
  let k:=second graphCode keyCode
  let a:=(first refCode refCode).comp k
  let b:=(second refCode refCode).comp k
  let s:=gateP
  let t:=gateP.comp (((first graphCode refCode).comp s).pair
    ((notRefP.comp a).pair (notRefP.comp b)))
  exact (gateP.comp (((first graphCode refCode).comp t).pair
    ((notRefP.comp ((second graphCode refCode).comp s)).pair
      (notRefP.comp ((second graphCode refCode).comp t))))).congrFun (by intro x;rfl)
end Emission
end ExactQuantumFactoring.NativeAIG

end



end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.NativeAIGFullAdder
section
namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG
open Std.Sat Std.Tactic.BVDecide.BVExpr.bitblast
abbrev Triple := Ref×Ref×Ref
def fullOut (r : Graph) (a b c : Ref) : Graph×Ref :=
  let s:=xorGate r a b
  xorGate s.1 s.2 c
def fullCarry (r : Graph) (a b c : Ref) : Graph×Ref :=
  let s:=xorGate r a b
  let t:=gate s.1 s.2 c
  let u:=gate t.1 a b
  orGate u.1 t.2 u.2
def full (r : Graph) (a b c : Ref) : Graph×(Ref×Ref) :=
  let o:=fullOut r a b c
  let k:=fullCarry o.1 a b c
  (k.1,(o.2,k.2))
lemma fullOut_rel {n : ℕ} {r : Graph} {g : AIG (Fin n)} (h : Rel r g)
    (i : FullAdderInput g) :
    EPRel (fullOut r (i.lhs.gate,i.lhs.invert) (i.rhs.gate,i.rhs.invert) (i.cin.gate,i.cin.invert))
      (mkFullAdderOut g i) := by
  let s:=g.mkXorCached ⟨i.lhs,i.rhs⟩
  have hs:=xor_rel h (⟨i.lhs,i.rhs⟩ : AIG.BinaryInput g)
  have hh:=xor_rel hs.1 (⟨s.ref,i.cin.cast (AIG.LawfulOperator.le_size (f:=AIG.mkXorCached) ..)⟩ :
    AIG.BinaryInput s.aig)
  change EPRel (xorGate _ (s.ref.gate,s.ref.invert) (i.cin.gate,i.cin.invert)) _ at hh
  rw [←hs.2] at hh
  exact hh
lemma fullCarry_rel {n : ℕ} {r : Graph} {g : AIG (Fin n)} (h : Rel r g)
    (i : FullAdderInput g) :
    EPRel (fullCarry r (i.lhs.gate,i.lhs.invert) (i.rhs.gate,i.rhs.invert) (i.cin.gate,i.cin.invert))
      (mkFullAdderCarry g i) := by
  let si : AIG.BinaryInput g:=⟨i.lhs,i.rhs⟩
  let s:=g.mkXorCached si
  have hs:=xor_rel h si
  let hsub:=AIG.LawfulOperator.le_size (f:=AIG.mkXorCached) g si
  let ti : AIG.BinaryInput s.aig:=⟨s.ref,i.cin.cast hsub⟩
  let t:=s.aig.mkAndCached ti
  have ht:=gate_rel hs.1 ti
  change EPRel (gate _ (s.ref.gate,s.ref.invert) (i.cin.gate,i.cin.invert)) t at ht
  rw [←hs.2] at ht
  let hlor:=AIG.LawfulOperator.le_size (f:=AIG.mkAndCached) s.aig ti
  let ui : AIG.BinaryInput t.aig:=⟨(i.lhs.cast hsub).cast hlor,(i.rhs.cast hsub).cast hlor⟩
  let u:=t.aig.mkAndCached ui
  have hu:=gate_rel ht.1 ui
  change EPRel (gate _ (i.lhs.gate,i.lhs.invert) (i.rhs.gate,i.rhs.invert)) u at hu
  let hror:=AIG.LawfulOperator.le_size (f:=AIG.mkAndCached) t.aig ui
  have hh:=or_rel hu.1 (⟨t.ref.cast hror,u.ref⟩ : AIG.BinaryInput u.aig)
  change EPRel (orGate _ (t.ref.gate,t.ref.invert) (u.ref.gate,u.ref.invert)) _ at hh
  rw [←ht.2,←hu.2] at hh
  exact hh
lemma full_rel {n : ℕ} {r : Graph} {g : AIG (Fin n)} (h : Rel r g)
    (i : FullAdderInput g) :
    Rel (full r (i.lhs.gate,i.lhs.invert) (i.rhs.gate,i.rhs.invert) (i.cin.gate,i.cin.invert)).1
      (mkFullAdder g i).aig ∧
    (full r (i.lhs.gate,i.lhs.invert) (i.rhs.gate,i.rhs.invert) (i.cin.gate,i.cin.invert)).2 =
      (((mkFullAdder g i).out.gate,(mkFullAdder g i).out.invert),
        ((mkFullAdder g i).cout.gate,(mkFullAdder g i).cout.invert)) := by
  have ho:=fullOut_rel h i
  have hk:=fullCarry_rel ho.1 (i.cast (AIG.LawfulOperator.le_size (f:=mkFullAdderOut) g i))
  exact ⟨hk.1,congrArg₂ Prod.mk ho.2 hk.2⟩

end ExactQuantumFactoring.NativeAIG
end

end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.NativeAIGBounds
section
namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG
open BitStackProgram BitStackProgram.Procedure

def DeclBound (B : ℕ) : Decl→Prop
  | .zero=>True
  | .atom i=>i≤B
  | .gate a b=>a.1≤B ∧ b.1≤B
structure Bounded (B : ℕ) (r : Graph) : Prop where
  decl_length : r.decls.length≤B
  cache_length : r.cache.length≤B
  decls : ∀d∈r.decls,DeclBound B d
  cache : ∀e∈r.cache,e.1.1.1≤B ∧ e.1.2.1≤B ∧ e.2≤B
lemma DeclBound.mono {A B : ℕ} (h : A≤B) {d : Decl} (hd : DeclBound A d) : DeclBound B d := by
  cases d <;> simp only [DeclBound] at * <;> omega
lemma Bounded.mono {A B : ℕ} {r : Graph} (h : A≤B) (hr : Bounded A r) : Bounded B r :=
  ⟨hr.decl_length.trans h,hr.cache_length.trans h,fun d hd=>(hr.decls d hd).mono h,
    fun e he=>by have hh:=hr.cache e he;omega⟩
lemma lookup_bound {B : ℕ} {es : List (Key×ℕ)}
    (h : ∀e∈es,e.2≤B) (k : Key) {v : ℕ} (hv : lookup k es=some v) : v≤B := by
  induction es with
  | nil=>simp [lookup] at hv
  | cons e es ih=>
    simp only [lookup] at hv
    split_ifs at hv with he
    · cases hv;exact h e (by simp)
    · exact ih (fun a ha=>h a (by simp [ha])) hv
lemma addGate_bound {B : ℕ} {r : Graph} (h : Bounded B r) (a b : Ref)
    (ha : a.1≤B) (hb : b.1≤B) :
    Bounded (B+1) (addGate r a b).1 ∧ (addGate r a b).2.1≤B+1 := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · simp only [addGate,List.length_append,List.length_cons,List.length_nil];have:=h.decl_length;omega
  · simp only [addGate,List.length_cons];have:=h.cache_length;omega
  · intro d hd
    simp only [addGate,List.mem_append,List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact (h.decls d hd).mono (by omega)
    · simp only [DeclBound];omega
  · intro e he
    simp only [addGate,List.mem_cons] at he
    rcases he with rfl | he
    · dsimp only;have:=h.decl_length;omega
    · have:=h.cache e he;omega
  · exact h.decl_length.trans (by omega)
lemma go_bound {B : ℕ} {r : Graph} (h : Bounded B r) (a b : Ref)
    (ha : a.1≤B) (hb : b.1≤B) :
    Bounded (B+1) (go r a b).1 ∧ (go r a b).2.1≤B+1 := by
  have hg:=h.mono (Nat.le_add_right B 1)
  unfold go
  cases hl : lookup (a,b) r.cache with
  | some v=>
    dsimp only
    have hv:=lookup_bound (fun e he=>(h.cache e he).2.2) (a,b) hl
    exact ⟨hg,by omega⟩
  | none=>
    dsimp only
    cases hc : constant r a with
    | some a'=>
      cases a' <;> cases hd : constant r b with
      | none=>dsimp only;exact ⟨hg,by omega⟩
      | some b'=>cases b' <;> dsimp only <;> exact ⟨hg,by omega⟩
    | none=>
      cases hd : constant r b with
      | some b'=>cases b' <;> dsimp only <;> exact ⟨hg,by omega⟩
      | none=>
        dsimp only
        split_ifs
        · exact ⟨hg,ha.trans (by omega)⟩
        · exact ⟨hg,Nat.zero_le _⟩
        · exact addGate_bound h a b ha hb
lemma gate_bound {B : ℕ} {r : Graph} (h : Bounded B r) (a b : Ref)
    (ha : a.1≤B) (hb : b.1≤B) :
    Bounded (B+1) (gate r a b).1 ∧ (gate r a b).2.1≤B+1 := by
  unfold gate;split <;> exact go_bound h _ _ (by omega) (by omega)
lemma orGate_bound {B : ℕ} {r : Graph} (h : Bounded B r) (a b : Ref)
    (ha : a.1≤B) (hb : b.1≤B) :
    Bounded (B+1) (orGate r a b).1 ∧ (orGate r a b).2.1≤B+1 :=
  gate_bound h (notRef a) (notRef b) ha hb
lemma xorGate_bound {B : ℕ} {r : Graph} (h : Bounded B r) (a b : Ref)
    (ha : a.1≤B) (hb : b.1≤B) :
    Bounded (B+3) (xorGate r a b).1 ∧ (xorGate r a b).2.1≤B+3 := by
  have hs:=gate_bound h a b ha hb
  have ht:=gate_bound hs.1 (notRef a) (notRef b) (by exact ha.trans (by omega)) (by exact hb.trans (by omega))
  have hh:=gate_bound ht.1 (notRef (gate r a b).2)
    (notRef (gate (gate r a b).1 (notRef a) (notRef b)).2) (by exact hs.2.trans (by omega)) ht.2
  exact hh
lemma fullOut_bound {B : ℕ} {r : Graph} (h : Bounded B r) (a b c : Ref)
    (ha : a.1≤B) (hb : b.1≤B) (hc : c.1≤B) :
    Bounded (B+6) (fullOut r a b c).1 ∧ (fullOut r a b c).2.1≤B+6 := by
  have hs:=xorGate_bound h a b ha hb
  exact xorGate_bound hs.1 _ c hs.2 (hc.trans (by omega))
lemma fullCarry_bound {B : ℕ} {r : Graph} (h : Bounded B r) (a b c : Ref)
    (ha : a.1≤B) (hb : b.1≤B) (hc : c.1≤B) :
    Bounded (B+6) (fullCarry r a b c).1 ∧ (fullCarry r a b c).2.1≤B+6 := by
  have hs:=xorGate_bound h a b ha hb
  have ht:=gate_bound hs.1 _ c hs.2 (hc.trans (by omega))
  have hu:=gate_bound ht.1 a b (ha.trans (by omega)) (hb.trans (by omega))
  exact orGate_bound hu.1 _ _ (ht.2.trans (by omega)) hu.2
lemma full_bound {B : ℕ} {r : Graph} (h : Bounded B r) (a b c : Ref)
    (ha : a.1≤B) (hb : b.1≤B) (hc : c.1≤B) :
    Bounded (B+12) (full r a b c).1 ∧
      (full r a b c).2.1.1≤B+12 ∧ (full r a b c).2.2.1≤B+12 := by
  have ho:=fullOut_bound h a b c ha hb hc
  have hk:=fullCarry_bound ho.1 a b c (ha.trans (by omega)) (hb.trans (by omega)) (hc.trans (by omega))
  exact ⟨hk.1,ho.2.trans (by omega),hk.2⟩
lemma nat_bits_length_bound (n : ℕ) : n.bits.length≤n := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self
lemma refCode_length_bound {B : ℕ} (a : Ref) (ha : a.1≤B) : (refCode a).length≤2*B+2 := by
  have hn:=nat_bits_length_bound a.1
  simp only [refCode,prodCode,pairBits_length,boolCode,List.length_singleton]
  omega
lemma keyCode_length_bound {B : ℕ} (k : Key) (ha : k.1.1≤B) (hb : k.2.1≤B) :
    (keyCode k).length≤6*B+7 := by
  have h1:=refCode_length_bound k.1 ha
  have h2:=refCode_length_bound k.2 hb
  change (pairBits (refCode k.1) (refCode k.2)).length≤_
  rw [pairBits_length]
  omega
lemma declCode_length_bound {B : ℕ} (d : Decl) (hd : DeclBound B d) :
    (declCode d).length≤6*B+9 := by
  cases d with
  | zero=>simp [declCode,declView,sumCode,emptyCode]
  | atom i=>
    have hh:=nat_bits_length_bound i
    simp only [DeclBound] at hd
    simp only [declCode,declView,sumCode,List.length_cons];omega
  | gate a b=>
    have hh:=keyCode_length_bound (a,b) hd.1 hd.2
    simp only [declCode,declView,sumCode,List.length_cons];omega
lemma entryCode_length_bound {B : ℕ} (e : Key×ℕ) (h : e.1.1.1≤B ∧ e.1.2.1≤B ∧ e.2≤B) :
    (entryCode e).length≤13*B+15 := by
  have hk:=keyCode_length_bound e.1 h.1 h.2.1
  have hn:=nat_bits_length_bound e.2
  change (pairBits (keyCode e.1) e.2.bits).length≤_
  rw [pairBits_length]
  omega
lemma listCode_length_bound {α : Type} (e : α→List Bool) (xs : List α) (B : ℕ)
    (h : ∀x∈xs,(e x).length≤B) : (listCode e xs).length≤xs.length*(2*B+2)+1 := by
  simpa only [List.map_id] using listCode_length_map_bound e id xs B h
lemma graphCode_length_bound {B : ℕ} {r : Graph} (h : Bounded B r) :
    (graphCode r).length≤100*(B+1)^2 := by
  have hd:=listCode_length_bound declCode r.decls (6*B+9)
    (fun d hd=>declCode_length_bound d (h.decls d hd))
  have hc:=listCode_length_bound entryCode r.cache (13*B+15)
    (fun e he=>entryCode_length_bound e (h.cache e he))
  have hdm:=Nat.mul_le_mul_right (2*(6*B+9)+2) h.decl_length
  have hcm:=Nat.mul_le_mul_right (2*(13*B+15)+2) h.cache_length
  change (pairBits (listCode declCode r.decls) (listCode entryCode r.cache)).length≤_
  rw [pairBits_length]
  nlinarith
end ExactQuantumFactoring.NativeAIG

end



end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.NativeAIGAdd
section
namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG
open Std.Sat Std.Tactic.BVDecide.BVExpr.bitblast
@[simp] lemma countKnown_nil (r : Graph) : countKnown r []=0 := rfl
lemma countKnown_cons (r : Graph) (a : Ref) (as : List Ref) :
    countKnown r (a::as)=(if known r a then 1 else 0)+countKnown r as := by
  simp only [countKnown,List.filter_cons]
  split <;> simp_all [Nat.add_comm]
lemma countKnown_go_eq {n w : ℕ} {r : Graph} {g : AIG (Fin n)} (hr : Rel r g)
    (v : AIG.RefVec g w) (idx acc : ℕ) :
    AIG.RefVec.countKnown.go g v idx acc = acc+countKnown r ((eraseVec v).drop idx) := by
  rw [AIG.RefVec.countKnown.go]
  by_cases hi : idx<w
  · rw [dite_eq_left hi]
    have hl : idx<(eraseVec v).length:=by simpa only [eraseVec_length] using hi
    rw [List.drop_eq_getElem_cons hl,countKnown_cons]
    have he : (eraseVec v)[idx]'hl=((v.get idx hi).gate,(v.get idx hi).invert) := by
      simp [eraseVec]
    rw [he,known_eq hr]
    simp only [refVec_get_gate]
    cases g.decls[v.refs[idx].gate]'(v.hrefs hi) <;>
      simp only [Bool.false_eq_true,↓reduceIte] <;>
      rw [countKnown_go_eq hr v (idx+1)] <;> omega
  · rw [dite_eq_right hi,List.drop_eq_nil_of_le (by simpa only [eraseVec_length] using Nat.le_of_not_gt hi)]
    simp only [countKnown_nil,Nat.add_zero]
termination_by w-idx
@[simp] lemma countKnown_eq {n w : ℕ} {r : Graph} {g : AIG (Fin n)} (hr : Rel r g)
    (v : AIG.RefVec g w) : AIG.RefVec.countKnown g v=countKnown r (eraseVec v) := by
  simpa only [AIG.RefVec.countKnown,List.drop_zero,Nat.zero_add] using countKnown_go_eq hr v 0 0

def addLoop : ℕ→Graph→List Ref→List Ref→ℕ→Ref→List Ref→Graph×List Ref
  | 0,r,_,_,_,_,out=>(r,out)
  | k+1,r,lhs,rhs,curr,cin,out=>
    let s:=full r ((lhs.drop curr).headD (0,false)) ((rhs.drop curr).headD (0,false)) cin
    addLoop k s.1 lhs rhs (curr+1) s.2.2 (out++[s.2.1])
def addBlast (r : Graph) (lhs rhs : List Ref) : Graph×List Ref :=
  addLoop lhs.length r lhs rhs 0 (0,false) []
def add (r : Graph) (lhs rhs : List Ref) : Graph×List Ref :=
  if countKnown r lhs<countKnown r rhs then addBlast r lhs rhs else addBlast r rhs lhs

lemma addLoop_rel {n w : ℕ} {r : Graph} {g : AIG (Fin n)} (hr : Rel r g)
    (lhs rhs : AIG.RefVec g w) (curr : ℕ) (hc : curr≤w) (cin : AIG.Ref g)
    (out : AIG.RefVec g curr) :
    VecRel (addLoop (w-curr) r (eraseVec lhs) (eraseVec rhs) curr (cin.gate,cin.invert) (eraseVec out))
      (blastAdd.go g lhs rhs curr hc cin out) := by
  rw [blastAdd.go]
  by_cases hi : curr<w
  · rw [dite_eq_left hi]
    have hd : w-curr=(w-(curr+1))+1:=by omega
    rw [hd,addLoop,eraseVec_get lhs hi,eraseVec_get rhs hi]
    let i : FullAdderInput g:=⟨lhs.get curr hi,rhs.get curr hi,cin⟩
    let s:=mkFullAdder g i
    have hs:=full_rel hr i
    have hh:=addLoop_rel hs.1 (lhs.cast s.hle) (rhs.cast s.hle) (curr+1) (by omega)
      s.cout ((out.cast s.hle).push s.out)
    simp only [eraseVec_cast,eraseVec_push] at hh
    rw [hs.2]
    exact hh
  · rw [dite_eq_right hi]
    have he : curr=w:=by omega
    subst curr
    rw [Nat.sub_self,addLoop]
    exact ⟨hr,rfl⟩
termination_by w-curr
lemma addBlast_rel {n w : ℕ} {r : Graph} {g : AIG (Fin n)} (hr : Rel r g)
    (i : AIG.BinaryRefVec g w) :
    VecRel (addBlast r (eraseVec i.lhs) (eraseVec i.rhs)) (blastAdd.blast g i) := by
  cases i with
  | mk lhs rhs=>
   simpa only [blastAdd.blast,addBlast,eraseVec_length,Nat.sub_zero,AIG.mkConstCached,
     AIG.RefVec.emptyWithCapacity_eq,eraseVec_empty] using
    addLoop_rel hr lhs rhs 0 (Nat.zero_le _) (g.mkConstCached false) (.emptyWithCapacity w)
lemma add_rel {n w : ℕ} {r : Graph} {g : AIG (Fin n)} (hr : Rel r g)
    (i : AIG.BinaryRefVec g w) :
    VecRel (add r (eraseVec i.lhs) (eraseVec i.rhs)) (blastAdd g i) := by
  cases i with
  | mk lhs rhs=>
    unfold add blastAdd
    rw [countKnown_eq hr,countKnown_eq hr]
    split
    · exact addBlast_rel hr ⟨lhs,rhs⟩
    · exact addBlast_rel hr ⟨rhs,lhs⟩
end ExactQuantumFactoring.NativeAIG

end


end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.Emission
section
namespace OAI

section
namespace ExactQuantumFactoring.NativeAIG
open Std.Sat Std.Tactic.BVDecide.BVExpr.bitblast

namespace Emission
open BitStackProgram BitStackProgram.Procedure
def tripleCode : Triple→List Bool:=prodCode refCode (prodCode refCode refCode)
noncomputable def fullOutP : Procedure (prodCode graphCode tripleCode) (prodCode graphCode refCode)
    (fun x=>fullOut x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let r:=first graphCode tripleCode
  let abc:=second graphCode tripleCode
  let a:=(first refCode keyCode).comp abc
  let bc:=(second refCode keyCode).comp abc
  let b:=(first refCode refCode).comp bc
  let c:=(second refCode refCode).comp bc
  let s:=xorP.comp (r.pair (a.pair b))
  exact (xorP.comp (((first graphCode refCode).comp s).pair
    (((second graphCode refCode).comp s).pair c))).congrFun (by intro x;rfl)
noncomputable def fullCarryP : Procedure (prodCode graphCode tripleCode) (prodCode graphCode refCode)
    (fun x=>fullCarry x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let r:=first graphCode tripleCode
  let abc:=second graphCode tripleCode
  let a:=(first refCode keyCode).comp abc
  let bc:=(second refCode keyCode).comp abc
  let b:=(first refCode refCode).comp bc
  let c:=(second refCode refCode).comp bc
  let s:=xorP.comp (r.pair (a.pair b))
  let t:=gateP.comp (((first graphCode refCode).comp s).pair
    (((second graphCode refCode).comp s).pair c))
  let u:=gateP.comp (((first graphCode refCode).comp t).pair (a.pair b))
  exact (orP.comp (((first graphCode refCode).comp u).pair
    (((second graphCode refCode).comp t).pair ((second graphCode refCode).comp u)))).congrFun (by intro x;rfl)
noncomputable def fullP : Procedure (prodCode graphCode tripleCode) (prodCode graphCode keyCode)
    (fun x=>full x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let o:=fullOutP
  let abc:=second graphCode tripleCode
  let k:=fullCarryP.comp (((first graphCode refCode).comp o).pair abc)
  exact (((first graphCode refCode).comp k).pair
    (((second graphCode refCode).comp o).pair ((second graphCode refCode).comp k))).congrFun (by intro x;rfl)
end Emission
end ExactQuantumFactoring.NativeAIG

end



end OAI
end
