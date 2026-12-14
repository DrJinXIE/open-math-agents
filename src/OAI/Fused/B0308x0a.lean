-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0293x0
import OAI.Fused.B0234
import OAI.Fused.B0292x1
import OAI.Fused.B0293x2
import OAI.Fused.B0284x2
import OAI.Fused.B0193x0
import OAI.Computability.BorderVNP.CubeHostScatterTeamClock
import OAI.Fused.B0211
import OAI.Fused.B0061x1

-- SOURCE OAI.Computability.BorderVNP.CellRecordEmitPhysicalCost
section
/-! # Public-record construction on the physical private clock

The complete directory can grow quadratically in the cell's load. A single
profile record is polylogarithmic for the fixed paid crossing dictionary.
Only that smaller word reaches the profile serializer. Consequently the
exponent in the load is twenty, independent of the profile leaf's clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- An arbitrary binary width scale can be used for the bounded metadata fields;
the exponent in the physical cell size is the fixed value twenty. -/
theorem getRecordGuards_meter_physical (B j : ℕ) : ∃ K k : ℕ, ∀ (D : Directory) (M E L : ℕ),
    1 ≤ L → (Typed.directory D).length ≤ B*(M+E+1)^2*L^j → RowInputs D (B*L^j) →
    getRecordGuards.meter D ≤ K*(M+E+1)^20*L^k := by
  obtain ⟨C,hC⟩ := getRecordGuards_cost
  let d := smallGuard.bound.natDegree
  let a := smallGuard.bound.eval 1*(B+1)^d
  let c := 2*B+a+4
  let e := j*(d+1)
  refine ⟨2*C*c^10+2*B+1,e*10,?_⟩
  intro D M E L hL hd hr
  let N := M+E+1
  let Z := N^2*L^e
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hp : 1 ≤ Z := Nat.mul_pos (Nat.one_le_pow _ _ hN) (Nat.one_le_pow _ _ hL)
  have hj : j ≤ e := Nat.le_mul_of_pos_right _ (by omega)
  have hjd : j*d ≤ e := by dsimp [e]; rw [Nat.mul_succ]; omega
  have hpow (k : ℕ) (hk : k ≤ e) : L^k ≤ Z := (Nat.pow_le_pow_right (by omega) hk).trans
    (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hN))
  have hplus : B*L^j+1 ≤ (B+1)*L^j := by
    rw [Nat.succ_mul]
    have := Nat.one_le_pow j L hL
    omega
  have heval : smallGuard.bound.eval (B*L^j) ≤ a*Z := by
    apply (Procedure.clock_eval_pow ..).trans
    calc _ ≤ smallGuard.bound.eval 1*((B+1)*L^j)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hplus _)
         _ = a*L^(j*d) := by rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_assoc]
         _ ≤ _ := Nat.mul_le_mul_left _ (hpow _ hjd)
  have hdata : (Typed.directory D).length ≤ B*Z :=
    hd.trans (by dsimp [Z,N]; rw [Nat.mul_assoc]; gcongr)
  have hscale : recordScale D (B*L^j) ≤ c*Z := by
    have h₁ := Nat.mul_le_mul_left B (hpow _ hj)
    dsimp [recordScale,c]
    nlinarith only [hdata,heval,h₁,hp]
  have hZ : Z^10 = N^20*L^(e*10) := by
    rw [show Z = N^2*L^e from rfl,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]
  have h₁ := (hC D (B*L^j) hr).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hscale 10))
  rw [Nat.mul_pow,hZ,← Nat.mul_assoc] at h₁
  have hdom : Z ≤ N^20*L^(e*10) := by
    rw [← hZ]
    exact Nat.le_self_pow (by decide) _
  have hdata' := hdata.trans (Nat.mul_le_mul_left B hdom)
  have h1 : 1 ≤ N^20*L^(e*10) := hp.trans hdom
  have ho := getRecordGuards.output_length_le_cost D
  unfold Procedure.meter
  change _ ≤ (2*C*c^10+2*B+1)*N^20*L^(e*10)
  rw [Nat.mul_assoc (2*C*c^10+2*B+1),Nat.add_mul,Nat.add_mul,Nat.one_mul]
  rw [Nat.mul_assoc 2 C (c^10),Nat.mul_assoc 2 (C*c^10),Nat.mul_assoc 2 B]
  dsimp only [id_eq] at ho ⊢
  omega

/-- The stored one-copy mass, numerical field bounds, and fixed field count of each
physical record suffice for the clock of the native serializer. -/
theorem getRecordGuards_meter_of_fields (A B j R : ℕ) : ∃ K k : ℕ, ∀ (D : Directory) (p M E U n : ℕ),
    D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U ≤ B*(n+2)^j →
    (∀ r ∈ D.records, (Packet.record r).length ≤ R) →
    getRecordGuards.meter D ≤ K*(M+E+1)^20*(n.size+1)^k := by
  let c₁ := 300*(8*A+4)*(B.size+j+1)
  let c₂ := (64*R+3)*(B.size+j+1)
  let c := max c₁ c₂
  obtain ⟨K,k,h⟩ := getRecordGuards_meter_physical c 1
  refine ⟨K,k,fun D p M E U n hs hstore hr hu hrows => h D M E (n.size+1) (by omega) ?_ ?_⟩
  · rw [pow_one]
    have ht := typed_directory_length_static D p hs hstore hr hu
    change (Typed.directory D).length ≤ c₁*(M+1)^2*(n.size+1) at ht
    exact ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_max_left ..)
      (Nat.pow_le_pow_left (by omega) 2)))
  · rw [pow_one]
    intro r hx
    apply (rowInputs_of_fields D p hr hrows r hx).trans
    have hw := CellMacro.Generator.size_of_polynomial_field hu
    have hw' : U.size+1 ≤ (B.size+j+1)*(n.size+1) := by
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_succ B.size]
      omega
    calc
      _ ≤ (64*R+3)*((B.size+j+1)*(n.size+1)) := Nat.mul_le_mul_left _ hw'
      _ = c₂*(n.size+1) := (Nat.mul_assoc ..).symm
      _ ≤ c*(n.size+1) := Nat.mul_le_mul_right _ (le_max_right ..)

/-- The public pass also works with a binary width bound directly, allowing
record addresses to depend on both the base input and the stretching factor. -/
theorem getRecordGuards_meter_of_width (A B j R : ℕ) :
    ∃ K k : ℕ, 0 < K ∧ 0 < k ∧ ∀ (D : Directory) (p M E U L : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U →
      1 ≤ L → U.size+1 ≤ B*L^j → (∀ r ∈ D.records, (Packet.record r).length ≤ R) →
      getRecordGuards.meter D ≤ K*(M+E+1)^20*L^k := by
  let c₁ := 300*(8*A+4)*B
  let c₂ := (64*R+3)*B
  let c := max c₁ c₂
  obtain ⟨K,k,h⟩ := getRecordGuards_meter_physical c j
  refine ⟨K+1,k+1,by omega,by omega,?_⟩
  intro D p M E U L hs hm hr hL hw hrows
  apply (h D M E L hL ?_ ?_).trans
  · exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.pow_le_pow_right hL (by omega))
  · apply (typed_directory_length D p hr).trans
    have hW := words_length_from_static D p hs hm
    calc _ ≤ 300*((8*A+4)*(M+1)^2)*(B*L^j) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hW) hw
         _ = c₁*(M+1)^2*L^j := by dsimp [c₁]; ring
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_max_left ..) (Nat.pow_le_pow_left (by omega) _))
  · intro r hx
    apply (rowInputs_of_fields D p hr hrows r hx).trans
    calc _ ≤ (64*R+3)*(B*L^j) := Nat.mul_le_mul_left _ hw
         _ = c₂*L^j := (Nat.mul_assoc ..).symm
         _ ≤ c*L^j := Nat.mul_le_mul_right _ (le_max_right ..)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellReportObservationFacts
section
/-! # Range and size of a genuine observed scalar count word -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Every stored named scalar is one of the declared report coordinates. -/
def Factor.IDRange (n : ℕ) : Factor → Prop
  | .gadget _ ids => ∀ i ∈ ids, i<n
  | _ => True

theorem Factor.IDBound.range {f : Factor} {n : ℕ} (h : f.IDBound (n-1)) (positive : 0<n) : f.IDRange n := by
  cases f with
  | gadget => intro i hi; exact (h i hi).trans_lt (by omega)
  | _ => trivial

private theorem factor_seen {f : Factor} {n : ℕ} (hf : f.IDRange n) (bank : ℕ → Bool)
    (off copy : ℕ) {o : Bool × Option ℕ} (run : f.observe bank off copy = some o) :
    ∀ i, o.2=some i → i<n := by
  cases f with
  | gadget ws ids =>
    cases ha : ids[word bank (ws.map (off+·))]? with
    | none => simp [Factor.observe,ha] at run
    | some k =>
      have eq := Option.some.inj (show some (false,some k)=some o by simpa only [Factor.observe,ha,Option.map_some] using run)
      subst o
      intro i hki
      have e : k=i := Option.some.inj hki
      exact e ▸ hf k (List.mem_of_getElem? ha)
  | sign ws rs =>
    cases ha : rs[word bank (ws.map (off+·))]? <;> simp only [Factor.observe,ha,Option.map_none,Option.map_some] at run
    all_goals cases run <;> simp
  | truth | unary =>
    simp only [Factor.observe] at run
    split at run <;> cases run
    simp

private theorem list_seen {n : ℕ} (os : List Occurrence) (h : ∀ o ∈ os, o.factor.IDRange n) (bank : ℕ → Bool)
    {out : List (Bool × Option ℕ)}
    (seen : os.mapM (fun o => o.factor.observe bank o.offset o.copy) = some out) :
    (∀ i ∈ out.filterMap Prod.snd, i<n) ∧ out.length=os.length := by
  induction os generalizing out with
  | nil => simp at seen; subst out; simp
  | cons o os ih =>
    cases first : o.factor.observe bank o.offset o.copy with
    | none => simp [List.mapM_cons,first] at seen
    | some a =>
      cases tail : os.mapM (fun o => o.factor.observe bank o.offset o.copy) with
      | none => simp [List.mapM_cons,first,tail] at seen
      | some rest =>
        simp [List.mapM_cons,first,tail] at seen
        subst out
        obtain ⟨ids,length⟩ := ih (fun x hx => h x (.tail _ hx)) tail
        refine ⟨?_,by simp [length]⟩
        intro i hi
        rcases a with ⟨b,tag⟩
        cases tag with
        | none => exact ids i hi
        | some j =>
          rcases List.mem_cons.mp hi with eq|hi
          · exact eq ▸ factor_seen (h o List.mem_cons_self) bank o.offset o.copy first j rfl
          · exact ids i hi

/-- The observed IDs are in the true table directory and each multiplicity
is at most the actual number of factor visits. -/
theorem Directory.observed_range_counts {D : Directory} {n : ℕ}
    (stored : ∀ fs ∈ D.boxes, ∀ f ∈ fs, f.IDRange n) (bank : ℕ → Bool) {out : List (Bool × Option ℕ)}
    (seen : D.guardedObservations bank=some out) :
    (∀ i ∈ out.filterMap Prod.snd, i<n) ∧ ∀ i, (out.filterMap Prod.snd).count i ≤ D.visitCount := by
  have oc (o : Occurrence) (ho : o ∈ D.occurrences) : o.factor.IDRange n := by
    obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp ho
    cases r with
    | box id base copies stride =>
      change o ∈ (List.range copies).flatMap (fun i => (D.boxes.getD id []).map
        (fun f => (⟨f,base+i*stride,i⟩ : Occurrence))) at hr
      obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp hr
      obtain ⟨f,hf,e⟩ := List.mem_map.mp hm
      subst o
      by_cases hi : id < D.boxes.length
      · rw [List.getD_eq_getElem _ _ hi] at hf
        exact stored _ (List.getElem_mem hi) f hf
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)] at hf
        cases hf
    | _ => cases hr
  obtain ⟨hr,hl⟩ := list_seen D.occurrences oc bank (Directory.guarded_some.mp seen).2
  refine ⟨hr,fun i => (List.count_le_length ..).trans ?_⟩
  have bound := List.length_filterMap_le Prod.snd out
  rw [hl] at bound
  exact bound.trans_eq D.visitCount_eq.symm

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellTeamIncomingCharge
section
/-! # Charging true cell inputs to the checked group schedule

The exterior bank of an owned cell consists of its original attached port
words and the incident ends of surviving crossing cables. Port deliveries and
one-copy opaque site descriptions charge the actual received intervals. Both
ends of a real cable may belong to the same processor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Crossing Packing.CellAddresses
open scoped Classical

/-- Sum a quantity only over members assigned to the running team. -/
def assignedSum {I : Type*} [Fintype I] (owner : I → ℕ) (team : ℕ) (size : I → ℕ) :=
  ∑ i, if owner i = team then size i else 0

/-- Grouping a family of delivered or attached items by its actual receiving cell
preserves the selected total with its complete multiplicities. -/
theorem assignedSum_fibers {I C : Type*} [Fintype I] [Fintype C] (cell : I → C)
    (owner : C → ℕ) (team : ℕ) (size : I → ℕ) :
    assignedSum owner team (fun c => ∑ i : {i // cell i=c}, size i.val) =
      assignedSum (owner ∘ cell) team size := by
  classical
  rw [assignedSum,assignedSum,← Fintype.sum_fiberwise cell (fun i => if (owner ∘ cell) i=team then size i else 0)]
  apply Finset.sum_congr rfl
  intro c _
  have eq (i : {i // cell i=c}) : cell i.val=c := i.property
  by_cases own : owner c=team <;> simp [Function.comp_apply,eq,own]

/-- Charge a subset of the genuinely delivered fields at their true receiver.
Injectivity prevents a paid private site string from being reused as multiple
independently transported boxes. -/
theorem assignedSum_subitems {I A C : Type*} [Fintype I] [Fintype A] (select : I ↪ A)
    (cell : I → C) (recv : A → C) (owner : C → ℕ) (team : ℕ) (size : I → ℕ) (incoming : A → ℕ)
    (route : ∀ i, recv (select i)=cell i) (span : ∀ i, size i ≤ incoming (select i)) :
    assignedSum (owner ∘ cell) team size ≤ assignedSum (owner ∘ recv) team incoming := by
  classical
  let load (a : A) := if owner (recv a)=team then incoming a else 0
  calc
    _ ≤ ∑ i : I, load (select i) := by
      apply Finset.sum_le_sum
      intro i _
      dsimp only [Function.comp_apply,load]
      rw [route]
      split <;> first | exact span i | rfl
    _ = ∑ a ∈ Finset.univ.map select, load a := (Finset.sum_map ..).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

variable {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n g.groups}
variable {A : Type*} [Fintype A] {label : Fin g.cells → Label (n+1) g.groups}
variable {recv : A → Fin g.cells} {incoming : A → ℕ}

/-- Incoming width counts the actual words in the stored group weight at its
full scale. Thus the true checked native team total bounds every received bit. -/
theorem assignedIncoming_le_stored (result : GroupWeights.ScheduleResult g teams orig mem)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming) (team : Fin (teams.r+1)) :
    let owner := fun s : Fin g.groups => mem (teams.owners+s.val)
    1000000*assignedSum (fun a => owner (label (recv a) D.1)) team.val incoming ≤ mem (teams.totals+team.val) := by
  classical
  intro owner
  let group (a : A) := label (recv a) D.1
  have byGroup : assignedSum (fun a => owner (group a)) team.val incoming =
      assignedSum owner team.val (incomingWidth label recv incoming D.1) := by
    change assignedSum (owner ∘ group) team.val incoming = _
    rw [← assignedSum_fibers group owner team.val incoming]
    apply Finset.sum_congr rfl
    intro s _
    by_cases yes : owner s = team.val
    · simp only [yes,ite_true,incomingWidth]
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (fun _ => by simp [group]) _).symm
    · simp [yes]
  rw [byGroup,assignedSum,Finset.mul_sum,stored_team_eq result team]
  apply Finset.sum_le_sum
  intro s _
  by_cases owns : owner s = team.val
  · simp only [← show mem (teams.owners+s.val) = owner s from rfl] at owns
    simp only [show owner s = mem (teams.owners+s.val) from rfl,owns,ite_true,result.weights _ s.isLt,
      image.weight_eq s,TeamNative.scaledWeight,Nat.mul_add]
    omega
  · change 1000000*(if owner s=team.val then _ else _) ≤ (if owner s=team.val then _ else _)
    simp [owns]

/-- Exact physical delivery words and raw padded incidence charged to one successful
native capacity check, in the unscaled bit units used by the cell preparer. -/
theorem assigned_input_bounds (result : GroupWeights.ScheduleResult g teams orig mem)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming) (team : Fin (teams.r+1))
    (X : ℕ) (pass : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    let owner := fun s : Fin g.groups => mem (teams.owners+s.val)
    assignedSum (fun a => owner (label (recv a) D.1)) team.val incoming ≤ X ∧
      ownedRaw owner team.val (blocks*(h*b)) D.1 ≤ 1000000*X/256 := by
  intro owner
  have limit := (TeamBudget.Layout.le_teamLimit ⟨teams.r+1,X,teams.totals⟩ _).2 pass
  change mem (teams.totals+team.val) ≤ 1000000*X/256 at limit
  have h := assignedIncoming_le_stored result image team
  have d := Nat.div_le_self (1000000*X) 256
  change 1000000*assignedSum (fun a => owner (label (recv a) D.1)) team.val incoming ≤ mem (teams.totals+team.val) at h
  exact ⟨by omega,(ownedRaw_le_stored result image team).trans limit⟩

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI
end
