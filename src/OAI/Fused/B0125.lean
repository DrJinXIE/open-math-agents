-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0095
import OAI.Fused.B0068

-- SOURCE OAI.Computability.QuantumFactoring.NativeAIGAddBounded
section
namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG
open BitStackProgram BitStackProgram.Procedure

def RefsBound (B : ℕ) (xs : List Ref) : Prop := xs.length≤B ∧ ∀a∈xs,a.1≤B
lemma RefsBound.mono {A B : ℕ} {xs : List Ref} (h : A≤B) (hx : RefsBound A xs) : RefsBound B xs :=
  ⟨hx.1.trans h,fun a ha=>(hx.2 a ha).trans h⟩
lemma RefsBound.get {B : ℕ} {xs : List Ref} (hx : RefsBound B xs) (i : ℕ) :
    ((xs.drop i).headD (0,false)).1≤B := by
  cases he : (xs.drop i).head? with
  | none=>simp only [List.headD_eq_head?_getD,he,Option.getD_none];omega
  | some a=>
    rw [List.headD_eq_head?_getD,he,Option.getD_some]
    exact hx.2 a (List.mem_of_mem_drop (List.mem_of_head? he))
lemma RefsBound.push {B : ℕ} {xs : List Ref} (hx : RefsBound B xs) (a : Ref) (ha : a.1≤B+13) :
    RefsBound (B+13) (xs++[a]) := by
  refine ⟨?_,?_⟩
  · simp only [List.length_append,List.length_singleton];have:=hx.1;omega
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (hx.2 r hr).trans (by omega)
    · have he : r=a:=List.mem_singleton.mp hr
      simpa only [he] using ha
lemma refsCode_bound {B : ℕ} {xs : List Ref} (h : RefsBound B xs) :
    (listCode refCode xs).length≤10*(B+1)^2 := by
  have hh:=listCode_length_bound refCode xs (2*B+2) (fun a ha=>refCode_length_bound a (h.2 a ha))
  have hm : xs.length*(2*(2*B+2)+2)≤B*(2*(2*B+2)+2) := Nat.mul_le_mul_right _ h.1
  nlinarith
structure AddData where
  budget : ℕ
  graph : Graph
  lhs : List Ref
  rhs : List Ref
  curr : ℕ
  cin : Ref
  output : List Ref

def AddOK (s : AddData) : Prop :=
  Bounded s.budget s.graph ∧ RefsBound s.budget s.lhs ∧ RefsBound s.budget s.rhs ∧
  s.curr≤ s.budget ∧ s.cin.1≤ s.budget ∧ RefsBound s.budget s.output
abbrev AddState := {s : AddData // AddOK s}
def addStepData (s : AddData) : AddData :=
  let r:=full s.graph ((s.lhs.drop s.curr).headD (0,false)) ((s.rhs.drop s.curr).headD (0,false)) s.cin
  ⟨s.budget+13,r.1,s.lhs,s.rhs,s.curr+1,r.2.2,s.output++[r.2.1]⟩
lemma addStep_ok (s : AddState) : AddOK (addStepData s.val) := by
  obtain ⟨hg,hl,hr,hc,hci,ho⟩:=s.property
  have hh:=full_bound hg _ _ s.val.cin (hl.get s.val.curr) (hr.get s.val.curr) hci
  unfold AddOK
  dsimp only [addStepData]
  refine ⟨hh.1.mono (by omega),hl.mono (by omega),hr.mono (by omega),by omega,
    hh.2.2.trans (by omega),?_⟩
  exact ho.push _ (hh.2.1.trans (by omega))
def addStep (s : AddState) : AddState := ⟨addStepData s.val,addStep_ok s⟩
def addDataView (s : AddData) := (s.budget,(s.graph,(s.lhs,(s.rhs,(s.curr,(s.cin,s.output))))))
def addDataCode (s : AddData) : List Bool :=
  prodCode unaryCode (prodCode graphCode (prodCode (listCode refCode)
    (prodCode (listCode refCode) (prodCode Nat.bits (prodCode refCode (listCode refCode)))))) (addDataView s)
def addStateCode (s : AddState) : List Bool := addDataCode s.val
lemma addStateCode_bound (s : AddState) : (addStateCode s).length≤300*(s.val.budget+1)^2 := by
  obtain ⟨hg,hl,hr,hc,hci,ho⟩:=s.property
  have h1:=graphCode_length_bound hg
  have h2:=refsCode_bound hl
  have h3:=refsCode_bound hr
  have h4:=(nat_bits_length_bound s.val.curr).trans hc
  have h5:=refCode_length_bound s.val.cin hci
  have h6:=refsCode_bound ho
  simp only [refCode,prodCode,pairBits_length] at h5
  simp only [addStateCode,addDataCode,addDataView,prodCode,pairBits_length,unaryCode,List.length_replicate]
  nlinarith
lemma budget_le_code (s : AddState) : s.val.budget≤(addStateCode s).length := by
  simp only [addStateCode,addDataCode,addDataView,prodCode,pairBits_length,unaryCode,List.length_replicate]
  omega
lemma addStep_budget (s : AddState) : (addStep s).val.budget=s.val.budget+13 := rfl
lemma addStep_iterate_budget (s : AddState) (k : ℕ) :
    ((addStep^[k]) s).val.budget=s.val.budget+13*k := by
  induction k generalizing s with
  | zero=>simp
  | succ k ih=>rw [Function.iterate_succ_apply,ih,addStep_budget];omega
lemma addStep_iterate_loop (s : AddState) (k : ℕ) :
    (((addStep^[k]) s).val.graph,((addStep^[k]) s).val.output)=
      addLoop k s.val.graph s.val.lhs s.val.rhs s.val.curr s.val.cin s.val.output := by
  induction k generalizing s with
  | zero=>rfl
  | succ k ih=>
    rw [Function.iterate_succ_apply,ih]
    rfl
end ExactQuantumFactoring.NativeAIG

end



end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.NativeAIGAddProcedure
section
namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG
open BitStackProgram BitStackProgram.Procedure
namespace Emission
abbrev addTail5 := prodCode refCode (listCode refCode)
abbrev addTail4 := prodCode Nat.bits addTail5
abbrev addTail3 := prodCode (listCode refCode) addTail4
abbrev addTail2 := prodCode (listCode refCode) addTail3
abbrev addTail1 := prodCode graphCode addTail2
abbrev addPayload := prodCode unaryCode addTail1
noncomputable def addViewP : Procedure addDataCode addPayload addDataView :=
  ((identity addPayload).precompose addDataView)
noncomputable def packAddP : Procedure addPayload addDataCode
    (fun x=>AddData.mk x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) :=
  (identity addPayload).result (by intro x;rfl)
noncomputable def addGraphP : Procedure addDataCode graphCode AddData.graph :=
  (first graphCode addTail2).comp ((second unaryCode addTail1).comp addViewP)
noncomputable def addLhsP : Procedure addDataCode (listCode refCode) AddData.lhs :=
  (first (listCode refCode) addTail3).comp ((second graphCode addTail2).comp
    ((second unaryCode addTail1).comp addViewP))
noncomputable def addRhsP : Procedure addDataCode (listCode refCode) AddData.rhs :=
  (first (listCode refCode) addTail4).comp ((second (listCode refCode) addTail3).comp
    ((second graphCode addTail2).comp ((second unaryCode addTail1).comp addViewP)))
noncomputable def addCurrP : Procedure addDataCode Nat.bits AddData.curr :=
  (first Nat.bits addTail5).comp ((second (listCode refCode) addTail4).comp
    ((second (listCode refCode) addTail3).comp ((second graphCode addTail2).comp
      ((second unaryCode addTail1).comp addViewP))))
noncomputable def addCinP : Procedure addDataCode refCode AddData.cin :=
  (first refCode (listCode refCode)).comp ((second Nat.bits addTail5).comp
    ((second (listCode refCode) addTail4).comp ((second (listCode refCode) addTail3).comp
      ((second graphCode addTail2).comp ((second unaryCode addTail1).comp addViewP)))))
noncomputable def addOutputP : Procedure addDataCode (listCode refCode) AddData.output :=
  (second refCode (listCode refCode)).comp ((second Nat.bits addTail5).comp
    ((second (listCode refCode) addTail4).comp ((second (listCode refCode) addTail3).comp
      ((second graphCode addTail2).comp ((second unaryCode addTail1).comp addViewP)))))
noncomputable def addStepDataP : Procedure addDataCode addDataCode addStepData := by
  let budget:=(first unaryCode addTail1).comp addViewP
  let newBudget:=unaryAdd.comp (budget.pair (Procedure.constant _ unaryCode 13))
  let lhsBit:=(listGet refCode (0,false)).comp (addCurrP.pair addLhsP)
  let rhsBit:=(listGet refCode (0,false)).comp (addCurrP.pair addRhsP)
  let s:=fullP.comp (addGraphP.pair (lhsBit.pair (rhsBit.pair addCinP)))
  let g:=(first graphCode keyCode).comp s
  let refs:=(second graphCode keyCode).comp s
  let outBit:=(first refCode refCode).comp refs
  let cin:=(second refCode refCode).comp refs
  let out:=(listAppend refCode (0,false)).comp (addOutputP.pair ((singleton refCode).comp outBit))
  exact (packAddP.comp (newBudget.pair (g.pair (addLhsP.pair (addRhsP.pair
    ((successor.comp addCurrP).pair (cin.pair out))))))).congrFun (by intro s;rfl)
noncomputable def addStepP : Procedure addStateCode addStateCode addStep :=
  (addStepDataP.precompose Subtype.val).result (by intro s;rfl)
noncomputable def addIterationP : Procedure (prodCode unaryCode addStateCode) addStateCode
    (fun x=>(addStep^[x.1]) x.2) :=
  addStepP.iterate (Polynomial.C 50700*(Polynomial.X+1)^2) (by
    intro n s i hi
    have hh:=addStateCode_bound ((addStep^[i]) s)
    rw [addStep_iterate_budget] at hh
    have hb:=budget_le_code s
    have hb' : s.val.budget+13*i+1≤13*(n+(addStateCode s).length+1):=by omega
    have hs:=Nat.pow_le_pow_left hb' 2
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    nlinarith)
noncomputable def addLoopP : Procedure (prodCode unaryCode addStateCode)
    (prodCode graphCode (listCode refCode))
    (fun x=>addLoop x.1 x.2.val.graph x.2.val.lhs x.2.val.rhs x.2.val.curr x.2.val.cin x.2.val.output) :=
  (((addGraphP.pair addOutputP).precompose Subtype.val).comp addIterationP).congrFun
    (fun x=>addStep_iterate_loop x.2 x.1)
end Emission
end ExactQuantumFactoring.NativeAIG

end


end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.NativeAIGKnownProcedure
section
namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG
open BitStackProgram BitStackProgram.Procedure
namespace Emission
noncomputable def knownP : Procedure (prodCode graphCode refCode) boolCode
    (fun x=>known x.1 x.2) := by
  let r:=first graphCode refCode
  let a:=second graphCode refCode
  let idx:=(first Nat.bits boolCode).comp a
  let d:=(listGet declCode .zero).comp (idx.pair (decls.comp r))
  exact (zeroDecl.comp d).congrFun (by
    rintro ⟨g,⟨i,b⟩⟩
    simp only [Function.comp_apply]
    have he : (g.decls.drop i).headD Decl.zero=g.decls[i]?.getD Decl.zero := by
      rw [List.headD_eq_head?_getD,List.head?_drop]
    simp only [he]
    unfold known
    cases g.decls[i]?.getD Decl.zero <;> rfl)
def knownStep (x : Ref×(Graph×ℕ)) : Graph×ℕ :=
  (x.2.1,x.2.2+(if known x.2.1 x.1 then 1 else 0))
lemma knownStep_fold (xs : List Ref) (g : Graph) (acc : ℕ) :
    xs.foldl (fun s a=>knownStep (a,s)) (g,acc)=(g,acc+countKnown g xs) := by
  induction xs generalizing acc with
  | nil=>simp
  | cons a as ih=>
    rw [List.foldl_cons]
    change as.foldl (fun s a=>knownStep (a,s)) (g,acc+(if known g a then 1 else 0))=_
    rw [ih,countKnown_cons,Nat.add_assoc]
noncomputable def knownStepP : Procedure (prodCode refCode (prodCode graphCode unaryCode))
    (prodCode graphCode unaryCode) knownStep := by
  let a:=first refCode (prodCode graphCode unaryCode)
  let rest:=second refCode (prodCode graphCode unaryCode)
  let g:=(first graphCode unaryCode).comp rest
  let acc:=(second graphCode unaryCode).comp rest
  let test:=knownP.comp (g.pair a)
  exact (conditional test (g.pair (unarySuccessor.comp acc)) rest).congrFun (by
    intro x
    unfold knownStep
    split <;> simp_all)
noncomputable def countKnownUnaryP : Procedure (prodCode graphCode (listCode refCode)) unaryCode
    (fun x=>countKnown x.1 x.2) := by
  let fold:=foldList (0,false) knownStepP (Polynomial.C 2*Polynomial.X) (by
    rintro xs ⟨g,acc⟩ i
    rw [knownStep_fold]
    have hh : countKnown g (xs.take i)≤xs.length :=
      (List.length_filter_le _ _).trans (by simp only [List.length_take];omega)
    have hc:=list_length_le_code refCode xs
    simp only [prodCode,pairBits_length,unaryCode,List.length_replicate,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega)
  let g:=first graphCode (listCode refCode)
  let xs:=second graphCode (listCode refCode)
  exact ((second graphCode unaryCode).comp (fold.comp (xs.pair
    (g.pair (Procedure.constant _ unaryCode 0))))).congrFun (by
      intro x
      change (x.2.foldl (fun s a=>knownStep (a,s)) (x.1,0)).2=countKnown x.1 x.2
      rw [knownStep_fold,Nat.zero_add])
noncomputable def countKnownP : Procedure (prodCode graphCode (listCode refCode)) Nat.bits
    (fun x=>countKnown x.1 x.2) := unaryToBits.comp countKnownUnaryP
end Emission
end ExactQuantumFactoring.NativeAIG

end



end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.NativeAIGAddWrapper
section
namespace OAI



section

namespace ExactQuantumFactoring.NativeAIG
open BitStackProgram BitStackProgram.Procedure

def initializeAddData (s : AddData) : AddData:=⟨s.budget,s.graph,s.lhs,s.rhs,0,(0,false),[]⟩
lemma initializeAdd_ok (s : AddState) : AddOK (initializeAddData s.val) := by
  exact ⟨s.property.1,s.property.2.1,s.property.2.2.1,Nat.zero_le _,Nat.zero_le _,
    ⟨Nat.zero_le _,by intro a ha;cases ha⟩⟩
def initializeAdd (s : AddState) : AddState:=⟨initializeAddData s.val,initializeAdd_ok s⟩
def swapAddData (s : AddData) : AddData:=⟨s.budget,s.graph,s.rhs,s.lhs,s.curr,s.cin,s.output⟩
def swapAdd (s : AddState) : AddState:=⟨swapAddData s.val,
  ⟨s.property.1,s.property.2.2.1,s.property.2.1,s.property.2.2.2⟩⟩
def addBlastState (s : AddState) : AddState:=(addStep^[s.val.lhs.length]) (initializeAdd s)
def addState (s : AddState) : AddState:=
  if countKnown s.val.graph s.val.lhs<countKnown s.val.graph s.val.rhs then
    addBlastState s else addBlastState (swapAdd s)
lemma addBlastState_value (s : AddState) :
    ((addBlastState s).val.graph,(addBlastState s).val.output)=addBlast s.val.graph s.val.lhs s.val.rhs :=
  addStep_iterate_loop (initializeAdd s) s.val.lhs.length
lemma addState_value (s : AddState) :
    ((addState s).val.graph,(addState s).val.output)=add s.val.graph s.val.lhs s.val.rhs := by
  unfold addState add
  split <;> exact addBlastState_value _
lemma addBlastState_budget (s : AddState) :
    (addBlastState s).val.budget=s.val.budget+13*s.val.lhs.length :=
  addStep_iterate_budget (initializeAdd s) s.val.lhs.length
lemma addState_budget (s : AddState) : (addState s).val.budget≤14*s.val.budget := by
  unfold addState
  split
  · rw [addBlastState_budget];have:=s.property.2.1.1;omega
  · rw [addBlastState_budget];change s.val.budget+13*s.val.rhs.length≤_
    have:=s.property.2.2.1.1;omega

namespace Emission
noncomputable def listUnaryLength {α : Type} (ea : α→List Bool) (d : α) :
    Procedure (listCode ea) unaryCode List.length := by
  let step:=unarySuccessor.comp (second ea unaryCode)
  let rep:=foldList d step Polynomial.X (by
    intro xs n i
    change (unaryCode ((xs.take i).foldl (fun n _=>n+1) n)).length≤_
    rw [fold_count]
    simp only [unaryCode,List.length_replicate,Polynomial.eval_X,List.length_take]
    have hh:=list_length_le_code ea xs
    omega)
  let start:=(identity (listCode ea)).pair (Procedure.constant (listCode ea) unaryCode 0)
  exact (rep.comp start).congrFun (by
    intro xs;simpa only [Function.comp_apply,id_eq,Nat.zero_add] using fold_count xs 0)
noncomputable def initializeAddDataP : Procedure addDataCode addDataCode initializeAddData := by
  let b:=(first unaryCode addTail1).comp addViewP
  exact (packAddP.comp (b.pair (addGraphP.pair (addLhsP.pair (addRhsP.pair
    ((Procedure.constant _ Nat.bits 0).pair ((Procedure.constant _ refCode (0,false)).pair
      (Procedure.constant _ (listCode refCode) [])))))))).congrFun (by intro x;rfl)
noncomputable def initializeAddP : Procedure addStateCode addStateCode initializeAdd :=
  (initializeAddDataP.precompose (fun s:AddState=>s.val)).result (by intro s;rfl)
noncomputable def swapAddDataP : Procedure addDataCode addDataCode swapAddData := by
  let b:=(first unaryCode addTail1).comp addViewP
  exact (packAddP.comp (b.pair (addGraphP.pair (addRhsP.pair
    (addLhsP.pair (addCurrP.pair (addCinP.pair addOutputP))))))).congrFun (by intro x;rfl)
noncomputable def swapAddP : Procedure addStateCode addStateCode swapAdd :=
  (swapAddDataP.precompose (fun s:AddState=>s.val)).result (by intro s;rfl)
noncomputable def addBlastStateP : Procedure addStateCode addStateCode addBlastState :=
  addIterationP.comp (((listUnaryLength refCode (0,false)).comp
    (addLhsP.precompose (fun s:AddState=>s.val))).pair initializeAddP)
noncomputable def addStateP : Procedure addStateCode addStateCode addState := by
  let g:=addGraphP.precompose (fun s:AddState=>s.val)
  let lhs:=addLhsP.precompose (fun s:AddState=>s.val)
  let rhs:=addRhsP.precompose (fun s:AddState=>s.val)
  let lk:=countKnownP.comp (g.pair lhs)
  let rk:=countKnownP.comp (g.pair rhs)
  let test:=binaryLt.comp (lk.pair rk)
  exact (conditional test addBlastStateP (addBlastStateP.comp swapAddP)).congrFun (by
    intro s;unfold addState
    split <;> simp_all)
noncomputable def addP : Procedure addStateCode (prodCode graphCode (listCode refCode))
    (fun s=>add s.val.graph s.val.lhs s.val.rhs) :=
  (((addGraphP.pair addOutputP).precompose (fun s:AddState=>s.val)).comp addStateP).congrFun addState_value
end Emission
end ExactQuantumFactoring.NativeAIG

end


end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.BitStackListMapIdx
section
namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram
variable {α β γ : Type}
lemma map_range_getD_index (xs : List β) (d : β) (f : ℕ→β→γ) :
    (List.range xs.length).map (fun i=>f i ((xs.drop i).headD d))=xs.mapIdx f:=by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i<xs.length:=by simpa using h1
    simp only [List.getElem_map,List.getElem_range,List.getElem_mapIdx]
    rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hi,Option.getD_some]
namespace Procedure
variable {ea : α→List Bool} {eb : β→List Bool} {ec : γ→List Bool} {f : α→ℕ→β→γ}
noncomputable def listMapIdxWith (d : β) (e : γ)
    (p : Procedure (prodCode ea (prodCode Nat.bits eb)) ec (fun x=>f x.1 x.2.1 x.2.2)) :
    Procedure (prodCode ea (listCode eb)) (listCode ec) (fun x=>x.2.mapIdx (f x.1)):=by
  let i:=unaryToBits.comp (first unaryCode (prodCode ea (listCode eb)))
  let env:=second unaryCode (prodCode ea (listCode eb))
  let a:=(first ea (listCode eb)).comp env
  let xs:=(second ea (listCode eb)).comp env
  let get:=(listGet eb d).comp (i.pair xs)
  let step:=p.comp (a.pair (i.pair get))
  let len:=(NativeAIG.Emission.listUnaryLength eb d).comp (second ea (listCode eb))
  exact ((tabulate (f:=fun (env : α×List β) i=>f env.1 i ((env.2.drop i).headD d)) e step).comp
    (len.pair (identity (prodCode ea (listCode eb))))).congrFun (by
      intro x;exact map_range_getD_index x.2 d (f x.1))
end Procedure
end ExactQuantumFactoring.BitStackProgram

end



end OAI
end


-- SOURCE OAI.Computability.QuantumFactoring.BitStackListMapWith
section
namespace OAI



section

namespace ExactQuantumFactoring.BitStackProgram
variable {α β γ : Type}
lemma map_range_getD (xs : List β) (d : β) (f : β→γ) :
    (List.range xs.length).map (fun i=>f ((xs.drop i).headD d))=xs.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map,List.getElem_range]
    have hi : i<xs.length:=by simpa using h1
    rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hi,Option.getD_some]
namespace Procedure
variable {ea : α→List Bool} {eb : β→List Bool} {ec : γ→List Bool} {f : α→β→γ}
noncomputable def listMapWith (d : β) (e : γ)
    (p : Procedure (prodCode ea eb) ec (fun x=>f x.1 x.2)) :
    Procedure (prodCode ea (listCode eb)) (listCode ec) (fun x=>x.2.map (f x.1)) := by
  let i:=unaryToBits.comp (first unaryCode (prodCode ea (listCode eb)))
  let env:=second unaryCode (prodCode ea (listCode eb))
  let a:=(first ea (listCode eb)).comp env
  let xs:=(second ea (listCode eb)).comp env
  let get:=(listGet eb d).comp (i.pair xs)
  let step:=p.comp (a.pair get)
  let len:=(NativeAIG.Emission.listUnaryLength eb d).comp (second ea (listCode eb))
  exact ((tabulate (f:=fun (env : α×List β) i=>f env.1 ((env.2.drop i).headD d)) e step).comp (len.pair (identity (prodCode ea (listCode eb))))).congrFun (by
    intro x;exact map_range_getD x.2 d (f x.1))
end Procedure
end ExactQuantumFactoring.BitStackProgram

end



end OAI
end
