-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0377x0
import OAI.Fused.B0364
import OAI.Fused.B0349x1
import OAI.Fused.B0365
import OAI.Fused.B0289
import OAI.Fused.B0360
import OAI.Fused.B0285x1

-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentScanImage
section
/-! # Exact chronological image of the sparse physical coalescing circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork
open private input advance_bit from OAI.Fused.B0377x0

variable {w n : ℕ} (p : Frame (Bool × Column w) (Bool × Column w))

private theorem list_mem (x : Pin n w → Bool) (i : Fin n) {a : Parsed}
    (ha : a ∈ read (fun j => x (i,j))) : a ∈ list x := by
  apply List.mem_filterMap.mpr
  exact ⟨i,List.mem_finRange i,ha⟩

private theorem no_rows (x : Pin (n+1) w → Bool) (hc : Compact x) (h : active x 0 = false) : list x = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro i _
  have dead : active x i = false := by
    by_contra! live
    exact Bool.noConfusion (h.symm.trans (hc 0 i (Fin.zero_le _) (Bool.eq_true_of_not_eq_false live)))
  simp only [dead,Bool.false_eq_true,ite_false]

private theorem tail_compact (x : Pin (n+1) w → Bool) (hc : Compact x) : Compact (tail x) :=
  fun i j h => hc i.succ j.succ (Fin.succ_le_succ_iff.mpr h)

private theorem absorb_front (a b : Option Parsed) : (absorb a b).1.isSome = a.isSome := by
  cases a <;> cases b <;> simp [absorb,apply_ite Prod.fst,apply_ite Option.isSome]

private theorem absorb_list (a b : Option Parsed) (rest : List Parsed) (empty : b=none → rest=[]) :
    (absorb a b).1.toList ++ ((absorb a b).2.toList ++ rest) =
      a.elim (b.toList ++ rest) (fun r => prepend r (b.toList ++ rest)) := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rw [empty rfl]; rfl
    | some b => by_cases h : a.compatible b <;> simp [absorb,prepend,h]

private theorem read_flag (x : Column w → Bool) : (read x).isSome = x (.inl false) := by
  cases h : x (.inl false) <;> simp [read,h]

private theorem identity_eval (x : Pin n w → Bool) : (Frame.initial (id : Pin n w → _)).eval x = x :=
  funext (Frame.initial_eval _ _)

/-- Every enabled output is one maximal run, in the old-lane order of the sorted
positive source, and the first source position is retained whenever it is live. -/
theorem scan_state (hp : PairSpec p) (n : ℕ) (x : Pin n w → Bool) (hc : Compact x)
    (fit : ∀ a ∈ list x, a.Fits w) :
    list ((scan p n).eval x) = coalesce (list x) ∧
      ∀ i : Fin n, i.val = 0 → active ((scan p n).eval x) i = active x i := by
  induction n with
  | zero => exact ⟨rfl,fun i => i.elim0⟩
  | succ n ih =>
    cases n with
    | zero =>
      rw [scan,identity_eval]
      refine ⟨?_,fun _ _ => rfl⟩
      rw [list_cons]
      change _ ++ [] = coalesce (_ ++ [])
      cases read (fun j => x (0,j)) <;> rfl
    | succ n =>
      let xx := tail x
      let y := (scan p (n+1)).eval xx
      let z := (scan p (n+2)).eval x
      let u := input x y
      let a := read (fun j => x (0,j))
      let b := read (fun j => y (0,j))
      have priorImage := ih xx (tail_compact x hc) (fun r hr => fit r (list_cons x ▸ List.mem_append_right _ hr))
      have raw : (∀ k : Bool, ∀ t ∈ read (fun j => u (k,j)), t.Fits w) := by
        rintro (_|_) t h
        · exact fit t (list_mem x 0 h)
        · exact coalesce_fits (fun r hr => fit r (list_cons x ▸ List.mem_append_right _ hr)) t
            (priorImage.1 ▸ list_mem y 0 h)
      have update := hp u raw
      have same := advance_bit p (scan p (n+1)) x
      have left : (fun j => z (0,j)) = (fun j => p.eval u (false,j)) :=
        funext (same 0)
      have right : (fun j => z ((0 : Fin (n+1)).succ,j)) = (fun j => p.eval u (true,j)) :=
        funext (same (0 : Fin (n+1)).succ)
      have later : tail (tail z) = tail y := by
        funext q
        exact same q.1.succ.succ q.2
      have pairEq : (read (fun j => z (0,j)),read (fun j => (tail z) (0,j))) = absorb a b := by
        change (read (fun j => z (0,j)),read (fun j => z ((0 : Fin (n+1)).succ,j))) = _
        rw [left,right]
        exact update
      have lh : read (fun j => z (0,j)) = (absorb a b).1 := congrArg Prod.fst pairEq
      have rh : read (fun j => (tail z) (0,j)) = (absorb a b).2 := congrArg Prod.snd pairEq
      have head : active z 0 = active x 0 := by
        simpa only [a,read_flag,active] using (congrArg Option.isSome (congrArg Prod.fst pairEq)).trans (absorb_front a b)
      have vacant (h : b=none) : list (tail y) = [] := by
        have first : active xx 0 = false := by
          have val := congrArg Option.isSome h
          rw [←priorImage.2 0 rfl]
          exact (read_flag (fun j => y (0,j))).symm.trans val
        have noneLeft := no_rows xx (tail_compact x hc) first
        have nil : list y = [] := priorImage.1.trans ((congrArg coalesce noneLeft).trans rfl)
        rw [list_cons] at nil
        exact (List.append_eq_nil_iff.mp nil).2
      refine ⟨?_,?_⟩
      · change list z = _
        rw [list_cons z,list_cons (tail z),later,lh,rh,
          absorb_list a b (list (tail y)) vacant]
        rw [show b.toList ++ list (tail y) = list y from (list_cons y).symm,show list y = coalesce (list xx) from priorImage.1,list_cons x]
        cases aeq : read (fun j => x (0,j)) <;> simp [a,aeq,xx,coalesce]
      · intro i hi
        have eqn : i = 0 := Fin.ext hi
        exact eqn ▸ head

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentCanonical
section
/-! # Canonical zero source word for a clamped physical interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {n w : ℕ}

private def zeroClamp (z : Pin n w) : Expr (Pin n w) :=
  match z.2 with
  | .inr (k,j) => if k = 3 then .and (.input (z.1,.inl true)) (.input (z.1,.inr (k,j))) else .input z
  | .inl _ => .input z

/-- A clamp writes a physical zero operand into its unused source position. -/
noncomputable def canonical (n w : ℕ) : Frame (Pin n w) (Pin n w) :=
  (Frame.initial id).step zeroClamp

/-- Only the existing source bits need one gate each to clear clamped words. -/
theorem canonical_size : (canonical n w).size ≤ n*(2+4*w)*3 := by
  have h (z : Pin n w) : (zeroClamp z).size ≤ 3 := by
    rcases z with ⟨i,c|⟨k,j⟩⟩
    · change 1 ≤ 3; decide
    · by_cases h : k=3 <;> simp [zeroClamp,h,StatementCircuit.Expr.size]
  simpa only [canonical,Frame.initial_size,Nat.zero_add,Pin,Column,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin] using Frame.step_size_le (Frame.initial (id : Pin n w → _)) zeroClamp 3 h

private theorem flags (x : Pin n w → Bool) (i : Fin n) (b : Bool) :
    (canonical n w).eval x (i,.inl b) = x (i,.inl b) := by
  simp [canonical,zeroClamp,StatementCircuit.Expr.eval]

private theorem values (x : Pin n w → Bool) (i : Fin n) (k : Fin 4) :
    word (fun j => (canonical n w).eval x (i,j)) k =
      if k=3 ∧ x (i,.inl true)=false then 0 else word (fun j => x (i,j)) k := by
  have zero : ∀ w, value (fun _ : Fin w => false) = 0 := by
    intro w
    induction w with
    | zero => rfl
    | succ w ih => simpa [value] using ih
  by_cases hk : k=3 <;> cases hb : x (i,.inl true) <;>
    simp [word,canonical,zeroClamp,StatementCircuit.Expr.eval,hk,hb,zero]

/-- Every nonsourced output has a literal numerical zero in its source column. -/
theorem canonical_clamp (x : Pin n w → Bool) (i : Fin n) (clamp : (canonical n w).eval x (i,.inl true)=false) :
    word (fun j => (canonical n w).eval x (i,j)) 3 = 0 := by
  rw [flags] at clamp
  simp [values,clamp]

/-- Clearing the ignored physical operand preserves the entire decoded chronology. -/
theorem canonical_list (x : Pin n w → Bool) : list ((canonical n w).eval x) = list x := by
  apply List.filterMap_congr
  intro i _
  simp only [active,parse,parseRow,flags,values]
  have h₀ : (0 : Fin 4) ≠ 3 := by decide
  have h₁ : (1 : Fin 4) ≠ 3 := by decide
  have h₂ : (2 : Fin 4) ≠ 3 := by decide
  by_cases h : x (i,.inl true) = true <;> simp [h,h₀,h₁,h₂]

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnWireFragments
section
/-! # Public gates for the retained wire intervals of exterior sewing

Every old cable has two potential sparse rows. A live, positive-width cable
contributes at each incident site, with a single source row for a self-loop.
The two singleton scans supply its local start before and after sewing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing PackedHistogram CellAddressCircuit CellAddressViews Inherited ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open private eqWord eqWord_eval eqWord_size from OAI.Fused.B0289
open private zero_value from OAI.Fused.B0330x0
open scoped Classical

/-- Stable raw slot of an old row and its endpoint selector. The true selector denotes the source. -/
def ordinal {m : ℕ} : (Fin m × Bool) ≃ Fin (2*m) :=
  ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm m 2))

variable {s m n M N C k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (before : Fields s m n C w k w σ) (after : Fields s M N C w k w τ)
variable (old : σ → τ) (present : Fin m → σ) (retained : Fin m → Fin M)

private abbrev Pins (τ : Type) (s m n M N w : ℕ) :=
  τ ⊕ ((View s m n s × Fin w) ⊕ (View s M N s × Fin w))

private noncomputable def starts : Frame τ (Pins τ s m n M N w) :=
  (parallelFrame ((Views.frame before).subst (Frame.initial old)) (Views.frame after)).withInput

private def ptr (i : Fin m) (src : Bool) (j : Fin w) : Expr (Pins τ s m n M N w) :=
  .input (.inl (old (before.ptr (Layer.edgeEnd i src) j)))

private def width (i : Fin m) (j : Fin w) : Expr (Pins τ s m n M N w) :=
  .input (.inl (old (before.edgeWidth i j)))

private def live (i : Fin m) (src : Bool) : Expr (Pins τ s m n M N w) :=
  let nonzero := .not (eqWord (width before old i) (fun _ => .const false))
  let keep := if src then .const true else .not (eqWord (ptr before old i true) (ptr before old i false))
  .and (.input (.inl (old (present i)))) (.and nonzero keep)

private def select (i : Fin m) (src : Bool) : Fragment.Column w → Expr (Pins τ s m n M N w)
  | .inl false => live before old present i src
  | .inl true => .const true
  | .inr (field,j) =>
    match field.val with
    | 0 => ptr before old i src j
    | 1 => .input (.inr (.inl (.inl (Layer.edgeEnd i src),j)))
    | 2 => width before old i j
    | _ => .input (.inr (.inr (.inl (Layer.edgeEnd (retained i) src),j)))

/-- Executable four-word rows on the actual old and sewn cable tables. -/
noncomputable def frame : Frame τ (Fragment.Pin (2*m) w) :=
  (starts before after old).step fun z => select before old present retained (ordinal.symm z.1).1 (ordinal.symm z.1).2 z.2

private theorem raw {x : τ → Bool} (z : τ) : (starts before after old).eval x (.inl z) = x z :=
  Frame.withInput_eval_inl ..

/-- The flags test actual occupancy, positive width and distinct endpoint pointers. -/
theorem frame_active (x : τ → Bool) (i : Fin m) (src : Bool) :
    Fragment.active ((frame before after old present retained).eval x) (ordinal (i,src)) = true ↔
    x (old (present i)) = true ∧ 0 < value (x ∘ old ∘ before.edgeWidth i) ∧
    (src=true ∨ value (x ∘ old ∘ before.ptr (Layer.edgeEnd i true)) ≠ value (x ∘ old ∘ before.ptr (Layer.edgeEnd i false))) := by
  let z := (starts before after old).eval x
  have ptrEq : (eqWord (ptr (M := M) (N := N) before old i true) (ptr before old i false)).eval z = true ↔
      value (x ∘ old ∘ before.ptr (Layer.edgeEnd i true)) = value (x ∘ old ∘ before.ptr (Layer.edgeEnd i false)) := by
    rw [eqWord_eval]
    simp only [wordValue,ptr,StatementCircuit.Expr.eval,z,raw,Function.comp_def]
  have zeroEq : (eqWord (width (M := M) (N := N) before old i) (fun _ => .const false)).eval z = true ↔
      value (x ∘ old ∘ before.edgeWidth i) = 0 := by
    rw [eqWord_eval]
    simp only [wordValue,width,StatementCircuit.Expr.eval,z,raw,Function.comp_def,zero_value]
  cases src <;> simp [Fragment.active,frame,select,live,StatementCircuit.Expr.eval,raw,z,←Bool.not_eq_true,ptrEq,zeroEq,Nat.pos_iff_ne_zero]

/-- The four decoded scalar fields use the raw owner pointer, the old and new
singleton incidence starts, and the live old word width. -/
theorem frame_parse (x : τ → Bool) (i : Fin m) (src : Bool) :
    Fragment.parse ((frame before after old present retained).eval x) (ordinal (i,src)) =
      ⟨value (x ∘ old ∘ before.ptr (Layer.edgeEnd i src)),
        ⟨value (fun j => (Views.frame before).eval (x ∘ old) (.inl (Layer.edgeEnd i src),j)),
         value (x ∘ old ∘ before.edgeWidth i),
         some (value (fun j => (Views.frame after).eval x (.inl (Layer.edgeEnd (retained i) src),j)))⟩⟩ := by
  have projection : (Frame.initial old).eval x = x ∘ old := funext (Frame.initial_eval old x)
  simp [Fragment.parse,Fragment.parseRow,Fragment.word,frame,select,ptr,width,starts,StatementCircuit.Expr.eval,projection,Function.comp_def]

/-- The only additional gates after the two scans are the word comparisons and sparse output pins. -/
theorem frame_size :
    (frame before after old present retained).size ≤ (Views.frame before).size+(Views.frame after).size+
      (2*m)*(2+4*w)*(60*w+20) := by
  have cmp {u v : Fin w → Expr (Pins τ s m n M N w)} (hu : ∀ j, (u j).size ≤ 1) (hv : ∀ j, (v j).size ≤ 1) :=
    eqWord_size u v hu hv
  have bound (i : Fin m) (b : Bool) : (live (M := M) (N := N) before old present i b).size ≤ 60*w+20 := by
    have p := cmp (u := ptr before old i true) (v := ptr before old i false) (fun _ => le_rfl) (fun _ => le_rfl)
    have z := cmp (u := width before old i) (v := fun _ => .const false) (fun _ => le_rfl) (fun _ => le_rfl)
    cases b <;> simp only [live,Bool.false_eq_true,ite_false,ite_true,StatementCircuit.Expr.size] <;> omega
  have all (z : Fragment.Pin (2*m) w) :
      (select before old present retained (ordinal.symm z.1).1 (ordinal.symm z.1).2 z.2 :
        Expr (Pins τ s m n M N w)).size ≤ 60*w+20 := by
    rcases z with ⟨i,b|⟨f,j⟩⟩
    · cases b
      · exact bound _ _
      · simp [select,StatementCircuit.Expr.size]
    · fin_cases f <;> simp [select,ptr,width,StatementCircuit.Expr.size]
  have h := Frame.step_size_le (starts before after old) _ (60*w+20) all
  simpa only [frame,starts,Frame.withInput_size,parallelFrame_size,Frame.subst_size,Frame.initial_size,zero_add,
    Fragment.Pin,Fragment.Column,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,Nat.mul_assoc] using h

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnTileViews
section
/-! # Real singleton incidence columns for the six tile fragment slots

The two public site-local address scans run on the shared previous and
sewn endpoint columns. The owner is read through the old port pointer,
including zero extension to the common scalar width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

open CellAddressCircuit CellAddressViews Inherited Crossing ParseBatchSort VPVNP.VerifierNetwork

variable {γ σ τ : Type*} [Fintype γ] [Fintype σ] [Fintype τ]
variable {s old p m n C C' d d' k k' w : ℕ}

/-- Shared upstream pins followed by the two virtual singleton-cell view tables. -/
abbrev Banks (γ : Type*) (s old p m n w : ℕ) :=
  γ ⊕ ((View s old p s × Fin w) ⊕ (View s m n s × Fin w))

variable (F : Fields s old p C d k w σ) (B : Fields s m n C' d' k' w τ)
variable (oldPin : σ → γ) (newPin : τ → γ)

/-- Gather both virtual singleton-cell passes on the same shared upstream pins. -/
noncomputable def physicalBase : Frame γ (Banks γ s old p m n w) :=
  (parallelFrame ((Views.frame F).subst (Frame.initial oldPin)) ((Views.frame B).subst (Frame.initial newPin))).withInput

/-- Actual physical sources of the four frozen fragment words. -/
def physicalFields (hd : d≤w) (zero : γ) : Inputs (Banks γ s old p m n w) p m n w where
  owner a j := .inl (widthPins hd zero (oldPin ∘ F.ptr (.inr a)) j)
  oldStart a j := .inr (.inl (.inl (.inr a),j))
  newStart e j := .inr (.inr (.inl e,j))

/-- The old owner word on the actual joined input. -/
theorem physical_owner (hd : d≤w) (zero : γ) (x : γ → Bool) (hz : x zero=false) (a : Fin p) :
    value ((physicalBase F B oldPin newPin).eval x ∘ (physicalFields (m:=m) (n:=n) F oldPin hd zero).owner a) =
      value (x ∘ oldPin ∘ F.ptr (.inr a)) := by
  have e : ((physicalBase F B oldPin newPin).eval x ∘ (physicalFields (m:=m) (n:=n) F oldPin hd zero).owner a) =
      x ∘ widthPins hd zero (oldPin ∘ F.ptr (.inr a)) := by funext j; simp [physicalFields,physicalBase]
  rw [e,widthPins_value hd zero _ x hz]

/-- The old slot is an address in the original site's one-copy slab. -/
theorem physical_oldStart (hd : d≤w) (zero : γ) (x : γ → Bool) (a : Fin p) :
    value ((physicalBase F B oldPin newPin).eval x ∘ (physicalFields (m:=m) (n:=n) F oldPin hd zero).oldStart a) =
      value (fun j => (Views.frame F).eval (x ∘ oldPin) (.inl (.inr a),j)) := by
  apply congrArg value
  funext j
  simp [physicalBase,physicalFields,Frame.subst_eval]
  rw [show (Frame.initial oldPin).eval x = x ∘ oldPin from funext (Frame.initial_eval oldPin x)]

/-- Every chosen new source uses its true singleton-cell incidence column. -/
theorem physical_newStart (hd : d≤w) (zero : γ) (x : γ → Bool) (e : End m n) :
    value ((physicalBase F B oldPin newPin).eval x ∘ (physicalFields (m:=m) (n:=n) F oldPin hd zero).newStart e) =
      value (fun j => (Views.frame B).eval (x ∘ newPin) (.inl e,j)) := by
  apply congrArg value
  funext j
  simp [physicalBase,physicalFields,Frame.subst_eval]
  rw [show (Frame.initial newPin).eval x = x ∘ newPin from funext (Frame.initial_eval newPin x)]

/-- The complete source of frozen tile fragments after the common geometry
state. Old and new coordinate fields may be wired to different subbanks. -/
noncomputable def physicalFrame {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n)) :
    Frame γ (Pin slots w) :=
  (frame (physicalFields F oldPin hd zero) rows).subst (physicalBase F B oldPin newPin)

theorem physicalFrame_eval {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n))
    (x : γ → Bool) :
    (physicalFrame F B oldPin newPin hd zero rows).eval x =
      (frame (physicalFields F oldPin hd zero) rows).eval ((physicalBase F B oldPin newPin).eval x) :=
  funext (Frame.subst_eval _ _ x)

/-- Both public singleton scans are shared across all tile slots. -/
theorem physicalFrame_size {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n)) :
    (physicalFrame F B oldPin newPin hd zero rows).size ≤
      (Views.frame F).size+(Views.frame B).size+slots*(2+4*w)*(16*w+22) := by
  simp only [physicalFrame,Frame.subst_size,physicalBase,Frame.withInput_size,parallelFrame_size,Frame.initial_size,zero_add]
  have bound := frame_size (physicalFields F oldPin hd zero) rows
  omega

/-- Exactly the genuine positive intervals survive the fixed rectangle. -/
theorem physicalFrame_active {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n))
    (x : γ → Bool) (i : Fin slots) :
    active ((physicalFrame F B oldPin newPin hd zero rows).eval x) i = true ↔ ∃ a, rows i=some a ∧ 0<a.span := by
  rw [physicalFrame_eval,active_iff]

/-- A populated physical row reads the parsed data of its actual input banks. -/
theorem physicalFrame_parse {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n))
    (x : γ → Bool) {i : Fin slots} {a : Item p m n} (row : rows i=some a)
    (fits : (physicalFields F oldPin hd zero).Fits ((physicalBase F B oldPin newPin).eval x) a) :
    parse ((physicalFrame F B oldPin newPin hd zero rows).eval x) i =
      (physicalFields F oldPin hd zero).parsed ((physicalBase F B oldPin newPin).eval x) a := by
  rw [physicalFrame_eval]
  exact parse_eq _ _ _ row fits

end Packing.SewnField.Fragment.Tile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnTileColumnReads
section
/-! # Both physical endpoints of a sewn cable in the virtual singleton-site address scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical CellAddressViews ParseBatchSort VPVNP.VerifierNetwork
open private virtual_rep from OAI.Fused.B0365
open private capacity from OAI.Fused.B0330x1b

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) {x : σ → Bool}
variable (h : EndpointData N F siteID edgeID portID x) (fit : ∀ v, incoming N v < 2^w)

include h fit in
/-- The source column of the endpoint-only frame gives the exact site-local wire start. -/
theorem source_from_endpoints (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (Layer.edgeEnd (edgeID e) true),j)) =
      wireStart N edgeID portID (N.src e) ⟨e,Or.inl rfl⟩ := by
  change value (fun j => (frame F).eval x (.inl (.inl (.inl (edgeID e))),j)) = _
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.source_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (virtual_rep N F siteID edgeID portID h) (capacity N siteID fit) e).trans (wire_relabel N siteID edgeID portID _ _)

include h fit in
/-- The destination column also reads the shared input on a self-loop. -/
theorem dest_from_endpoints (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (Layer.edgeEnd (edgeID e) false),j)) =
      wireStart N edgeID portID (N.dst e) ⟨e,Or.inr rfl⟩ := by
  change value (fun j => (frame F).eval x (.inl (.inl (.inr (edgeID e))),j)) = _
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.dest_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (virtual_rep N F siteID edgeID portID h) (capacity N siteID fit) e).trans (wire_relabel N siteID edgeID portID _ _)

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI
end
