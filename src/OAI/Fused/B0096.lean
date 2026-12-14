-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0068

-- SOURCE OAI.Computability.QuantumFactoring.BitStackTestBit
section
namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram
namespace Procedure
noncomputable def dropWord : Procedure (prodCode unaryCode (id : List Bool→List Bool)) id
    (fun x=>x.2.drop x.1):=by
  refine (tail.iterate Polynomial.X ?_).congrFun ?_
  · intro n xs i hi
    have h : (List.tail^[i] xs).length≤xs.length:=by
      induction i with
      | zero=>rfl
      | succ i ih=>
        rw [Function.iterate_succ_apply']
        simp only [List.length_tail]
        omega
    simp only [Polynomial.eval_X,id_eq]
    exact h.trans (Nat.le_add_left _ _)
  · rintro ⟨n,xs⟩
    change List.tail^[n] xs=xs.drop n
    induction n with
    | zero=>rfl
    | succ n ih=> rw [Function.iterate_succ_apply',ih,List.tail_drop]
noncomputable def testBit : Procedure (prodCode Nat.bits unaryCode) boolCode
    (fun x=>x.1.testBit x.2):=by
  let p:=head.comp (dropWord.comp
    ((second Nat.bits unaryCode).pair ((identity (id : List Bool→List Bool)).precompose Nat.bits |>.comp
      (first Nat.bits unaryCode))))
  refine p.congrFun ?_
  intro x
  change (x.1.bits.drop x.2).headD false=x.1.testBit x.2
  rw [Nat.testBit_eq_inth,List.headD_eq_head?_getD,List.head?_drop]
  rfl
end Procedure
end ExactQuantumFactoring.BitStackProgram

end


end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.BitStackListFlatten
section
namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram
variable {α : Type}
lemma fold_append_flatten (xss : List (List α)) (xs : List α) :
    xss.foldl (fun xs ys=>xs++ys) xs=xs++xss.flatten:=by
  induction xss generalizing xs with
  | nil=>simp
  | cons ys yss ih=>simp [ih,List.append_assoc]
lemma listCode_length_flatten_le (ea : α→List Bool) (xss : List (List α)) :
    (listCode ea xss.flatten).length≤(listCode (listCode ea) xss).length:=by
  induction xss with
  | nil=>simp [listCode]
  | cons xs xss ih=>
    simp only [List.flatten_cons,listCode_length_cons]
    have hh:=listCode_length_append ea xs xss.flatten
    omega
namespace Procedure
noncomputable def listFlatten (ea : α→List Bool) (d : α) :
    Procedure (listCode (listCode ea)) (listCode ea) List.flatten:=by
  let step:=(listAppend ea d).comp ((second (listCode ea) (listCode ea)).pair
    (first (listCode ea) (listCode ea)))
  let p:=foldList [] step Polynomial.X (by
    intro xss xs i
    change (listCode ea ((xss.take i).foldl (fun xs ys=>xs++ys) xs)).length≤_
    rw [fold_append_flatten]
    have hh:=listCode_length_append ea xs (xss.take i).flatten
    have hl:=listCode_length_flatten_le ea (xss.take i)
    have ht:=listCode_length_take_le (listCode ea) i xss
    simp only [Polynomial.eval_X];omega)
  exact (p.comp ((identity (listCode (listCode ea))).pair (constant _ (listCode ea) []))).congrFun (by
    intro xss;exact fold_append_flatten xss [])
end Procedure
end ExactQuantumFactoring.BitStackProgram

end



end OAI
end
