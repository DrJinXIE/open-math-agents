-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.FiniteOutputClock
import OAI.Fused.B0130x5
import OAI.Fused.B0107x0
import OAI.Fused.B0018
import OAI.Fused.B0021
import OAI.Fused.B0022
import OAI.Fused.B0061x1
import OAI.Fused.B0178x2
import OAI.Fused.B0177
import OAI.Fused.B0176
import OAI.Fused.B0102x1

-- SOURCE OAI.Computability.BorderVNP.FiniteOutputProduct
section
/-! # Local field multipliers in the finite-field processors

A fixed finite field is held in the finite control. Each local table lookup
can multiply the accumulator by the element attached to its selected control
label. Compiling the accumulator preserves the instruction count, and the
literal one-hot field machine realizes the resulting path products.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape VPVNP.UniversalMachine StackCompiler Filter

variable {K Q : Type} [DecidableEq K] {F : Type*} [Field F] [Fintype F]

/-- Sum of the products of local field weights on the accepting paths. -/
def productPaths (c : StackCode K Q) (factor terminal : Q → F) : ℕ → Q → Stacks K → F
  | 0, _, _ => 0
  | t+1, q, s => factor q * (match c q with
    | .push k b r => productPaths c factor terminal t r (Function.update s k (b :: s k))
    | .pop k f => productPaths c factor terminal t (f (s k).head?) (Function.update s k (s k).tail)
    | .goto r => productPaths c factor terminal t r s
    | .choose l r => productPaths c factor terminal t l s + productPaths c factor terminal t r s
    | .halt b => if b then terminal q else 0)

/-- The field accumulator uses one of finitely many control states. Its numbering
works for fields in any type universe. -/
abbrev ProductState (Q : Type) (F : Type*) [Fintype F] := Q × Fin (Fintype.card F)

/-- Each transition carries its running product into the following control label. -/
noncomputable def productCode (c : StackCode K Q) (factor : Q → F) : StackCode K (ProductState Q F) :=
  fun x => (c x.1).rename id
    (fun q => (q, Fintype.equivFin F ((Fintype.equivFin F).symm x.2 * factor x.1)))

/-- The last instruction's factor and terminal output are included at an accepting halt. -/
noncomputable def productOutput (factor terminal : Q → F) (x : ProductState Q F) : F :=
  (Fintype.equivFin F).symm x.2 * factor x.1 * terminal x.1

/-- One elementary instruction suffices for each source instruction with field weight.
Branch multiplicities and the initial accumulator are retained exactly. -/
theorem productCode_value (c : StackCode K Q) (factor terminal : Q → F) (t : ℕ) (q : Q)
    (s : Stacks K) (acc : F) :
    paths (productCode c factor) (productOutput factor terminal) t (q,Fintype.equivFin F acc) s =
      acc * productPaths c factor terminal t q s := by
  induction t generalizing q s acc with
  | zero => simp [paths, productPaths]
  | succ t ih =>
    rw [paths, productPaths]
    cases h : c q <;> simp only [productCode, Equiv.symm_apply_apply, h, StackOp.rename,
      id_eq, Function.comp_apply, ih, productOutput]
    all_goals simp [mul_assoc, mul_add, mul_ite]

variable [Fintype K] [Fintype Q]

/-- A single fixed literal field program realizes the weighted local validator at
every sufficiently large processor length, including arbitrary link and advice bits. -/
theorem eventually_product_program (input : K) (u : ℕ) (hu : 1 ≤ u) (hexp : 2*(u+2)+1 ≤ 100)
    (src : StackCode K Q) (factor terminal : Q → F) (start : Q) :
    ∃ P : Program, ∀ᶠ n : ℕ in atTop, ∀ payload : Word,
      let raw := programPrefix P ++ payload
      raw.length = n → FPath.U F raw.get =
        productPaths src factor terminal (n^u) start (labeledInput input raw) := by
  let q := (start,Fintype.equivFin F 1)
  refine ⟨clockedMachine input u (productCode src factor) (productOutput factor terminal) q, ?_⟩
  filter_upwards [eventually_prefix_value input u hu hexp (productCode src factor)
    (productOutput factor terminal) q] with n compiled
  intro payload raw hlen
  simpa only [q, productCode_value, one_mul] using compiled payload hlen

end FieldStack

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteContraction
section
/-! # Exact finite-field contractions in §§7–8

The live contraction uses the actual field-valued universal program. A proposed
batch network is substituted at the same exterior slots but summed with an
independent internal assignment. Through adaptive packing the substituted
value becomes the sum of products of the contracted cell tables. Each routed
assignment of a fixed expansion term is counted once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing Packing Diagonal
open VPVNP.RAMTape VPVNP.UniversalMachine Filter
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

/-- The batched finite-field tensor of Theorem 3.4, as a bit tensor with one
external port per processor input bit. -/
noncomputable def tensorPower (F : Type*) [Field F] [Fintype F] (n r : ℕ)
    (x : Ports (fun _ : Fin r × Fin n => 1)) : F :=
  ∏ j : Fin r, FPath.U F (fun i => x (j,i) 0)

/-- Restrict the exterior bits of a recursively packed network to a particular
original copy. The remaining indices are its original terminal types and widths. -/
def copyPorts {P : Type} {bits : P → ℕ} (b K : ℕ) : (t : ℕ) →
    Ports (packWidth bits b K t) → PackPorts Unit b K t → Ports bits
  | 0, x, i => fun p => x (i.1,p)
  | t+1, x, i => copyPorts b K t (fun p => x (i.1,p)) i.2

omit [Fintype F] in
/-- Original copies inside a pack have independent internal indices. -/
theorem unshortened_copies {P : Type} {bits : P → ℕ} {D : ℕ}
    (B : ValuedPack F D bits) (b K t : ℕ) (x : Ports (packWidth bits b K t)) :
    (unshortened B b K t).tensor x =
      ∏ i : PackPorts Unit b K t, B.tensor (copyPorts b K t x i) := by
  induction t with
  | zero =>
    calc
      _ = ∏ i : Fin b, B.tensor (fun p => x (i,p)) :=
        Network.parallel_value (fun _ : Fin b => B.1) (fun _ => B.2) x
      _ = _ := by
        change _ = ∏ i : Fin b × Unit, B.tensor (fun p => x (i.1,p))
        rw [Fintype.prod_prod_type]
        simp
  | succ t ih =>
    calc
      _ = ∏ i : Fin K, (unshortened B b K t).tensor (fun p => x (i,p)) :=
        Network.parallel_value (fun _ : Fin K => (unshortened B b K t).1)
          (fun _ => (unshortened B b K t).2) x
      _ = _ := by
        change _ = ∏ i : Fin K × PackPorts Unit b K t, B.tensor (copyPorts b K t (fun p => x (i.1,p)) i.2)
        rw [Fintype.prod_prod_type]
        exact Finset.prod_congr rfl fun i _ => ih (fun p => x (i,p))

variable {n r D b K : ℕ}
private abbrev unitBits (n r : ℕ) := fun _ : Fin r × Fin n => 1

/-- With one bit assignment for the shared live links, the exterior values of each
original network copy can be read by the same physical pin layout. -/
noncomputable def live {Wire : Type*} [Fintype Wire] (t : ℕ)
    (inputs : (Wire → Bool) → Ports (packWidth (unitBits n r) b K t)) : F :=
  ∑ links, ∏ team : PackPorts Unit b K t, tensorPower F n r (copyPorts b K t (inputs links) team)

/-- Substituting a network for each team preserves the live scalar contraction
if and only insofar as the network is used on inputs where the batched identity holds. -/
theorem live_eq_substituted {Wire : Type*} [Fintype Wire] (t : ℕ)
    (B : ValuedPack F D (unitBits n r))
    (computes : ∀ x, B.tensor x = tensorPower F n r x)
    (inputs : (Wire → Bool) → Ports (packWidth (unitBits n r) b K t)) :
    live t inputs = ∑ substitutedLinks, (unshortened B b K t).tensor (inputs substitutedLinks) := by
  apply Finset.sum_congr rfl
  intro links _
  rw [unshortened_copies]
  exact Finset.prod_congr rfl fun _ _ => (computes _).symm

/-- The exact adaptive history and its independently assigned cell interiors give
the substituted value in the finite-field model. No invertibility of any local
entry, including zero weights, is required. -/
theorem live_eq_cell_expansion {Wire Cell : Type} [Fintype Wire] [Fintype Cell] [DecidableEq Cell]
    (B : ValuedPack F D (unitBits n r)) (computes : ∀ x, B.tensor x = tensorPower F n r x)
    (t : ℕ) (select : ∀ l (child : Fin K → ValuedPack F D (packWidth (unitBits n r) b K l)),
      Shortening.History (parallelPacks child))
    (inputs : (Wire → Bool) → Ports (packWidth (unitBits n r) b K t)) :
    let epoch := fun l child => replacementProfiles (select l child)
    let H := packHistory (unshortened B b K 0) epoch t
    ∀ (cells : (h : H.Index) → (H.term h).1.Site → Cell)
      (pos : Cell → {x : EuclideanSpace ℝ (Fin D) // ‖x‖ ≤ 1}),
    live t inputs = ∑ links, ∑ h : H.Index,
      let pack := H.term h
      (pack.1.cellNetwork (cells h) pos).value (pack.1.cellTables (cells h) pos pack.2) (inputs links) := by
  intro epoch H cells pos
  rw [live_eq_substituted t B computes]
  apply Finset.sum_congr rfl
  intro links _
  rw [show (unshortened B b K t).tensor (inputs links) =
      ∑ h : H.Index, (H.term h).tensor (inputs links) from
    value_packHistory B epoch (exactEpoch_of_replacements select) t (inputs links)]
  exact Finset.sum_congr rfl fun h _ => (Network.value_cellNetwork _ _ _ _ _).symm

omit [Fintype F] in
/-- The routed header, two checked hops, and padding have exactly one compatible
physical assignment for each fixed contraction term. This also counts the unit term
with its single all-zero padding assignment. -/
theorem sum_routed {R : ℕ} (hR : 2 < R) (width : Fin R → Fin R → ℕ)
    {Header Pad : Type*}
    [Fintype (Routing.Messages hR width Header Pad)] (fixed : Routing.Block R)
    (header : Header) (high payload : Fin R → Fin R → ℕ → Bool) (v : F) :
    (∑ m : Routing.Messages hR width Header Pad,
      if Routing.Checks hR width fixed header high payload m then v else 0) = v := by
  obtain ⟨chosen,ok,unique⟩ := Routing.existsUnique_messages (Pad := Pad) hR width fixed header high payload
  have he m : Routing.Checks hR width fixed header high payload m ↔ m = chosen :=
    ⟨unique m, fun h => h ▸ ok⟩
  simp [he]

/-- Compile one weighted validator for every processor, with its own literal prefix
in the physical input, then evaluate the product over all team and link choices. -/
theorem native_contraction {Port State : Type} [DecidableEq Port] [Fintype Port] [Fintype State]
    (input : Port) (u : ℕ) (hu : 1 ≤ u) (hexp : 2*(u+2)+1 ≤ 100)
    (code : StackCode Port State) (factor terminal : State → F) (start : State) :
    ∃ program : Program, ∀ᶠ n : ℕ in atTop, ∀ (Wire Proc : Type) [Fintype Wire] [Fintype Proc]
      (layout : Proc → Fin n → InputSlot Empty Wire) (tails : Proc → List (InputSlot Empty Wire)),
      (∀ s, List.ofFn (layout s) = (programPrefix program).map InputSlot.literal ++ tails s) →
      (∑ links, ∏ proc, FPath.U F (fun j => (layout proc j).read Empty.elim links)) =
      ∑ links, ∏ proc, FieldStack.productPaths code factor terminal (n^u) start
        (StackCompiler.labeledInput input
          (programPrefix program ++ (tails proc).map (InputSlot.read Empty.elim links))) := by
  obtain ⟨program,hprog⟩ := FieldStack.eventually_product_program input u hu hexp code factor terminal start
  refine ⟨program,?_⟩
  filter_upwards [hprog] with n hn
  intro Wire Proc _ _ layout tails hprefix
  refine Finset.sum_congr rfl fun links _ => Finset.prod_congr rfl fun s _ => ?_
  let word := fun j => (layout s j).read Empty.elim links
  have hr : List.ofFn word = programPrefix program ++ (tails s).map (InputSlot.read Empty.elim links) := by
    change List.ofFn (InputSlot.read Empty.elim links ∘ layout s) = _
    rw [← List.map_ofFn, hprefix s, List.map_append, List.map_map]
    simp [InputSlot.read, Function.comp_def]
  have hlen := congrArg List.length hr.symm
  rw [List.length_ofFn] at hlen
  have h := hn ((tails s).map (InputSlot.read Empty.elim links)) hlen
  rw [← hr] at h ⊢
  change FPath.U F (List.ofFn word).get = _ at h
  simpa only [FPath.U_eq_paths, List.ofFn_get, List.length_ofFn, List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self] using h

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteCellPower
section
/-! # Field powers from checked cell multiplicities

The weighted field validator reads the little-endian binary count at each
table position. A control state remembers the current base and squares it at
the next bit. The program scans each reported bit once and has no guesses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldPowers

open VPVNP.RAMTape

/-- Natural value of little-endian count bits. -/
def digits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2*digits bs

/-- Reading designated addresses from the assignment bank supplies exactly the
integer that the sparse cell checker compares with the actual multiplicity. -/
theorem digits_map (bank : ℕ → Bool) (indices : List ℕ) :
    digits (indices.map bank) = CellSparse.word bank indices := by
  induction indices with
  | nil => rfl
  | cons j js ih => cases h : bank j <;> simp [digits, CellSparse.word, h, ih]

/-- Descending table-position loop, bit reader, and weighted transition. -/
inductive State (k f : ℕ) where
  | visit (left : Fin (k+1))
  | read (idx : Fin k) (base : Fin f)
  | useBit (idx : Fin k) (base : Fin f) (bit : Bool)
  deriving DecidableEq, Fintype

variable {F : Type*} [Field F] [Fintype F] {k : ℕ}

/-- A fixed field position has one input stack carrying the bits of its reported count. -/
noncomputable def program (v : Fin k → F) : StackCode (Fin k) (State k (Fintype.card F))
  | .visit l => if h : l.val = 0 then .halt true else
      let i : Fin k := ⟨l.val-1, by have := l.isLt; omega⟩
      .goto (.read i (Fintype.equivFin F (v i)))
  | .read i base => .pop i (fun z => z.elim (.visit i.castSucc) (.useBit i base))
  | .useBit i base _ => .goto (.read i (Fintype.equivFin F ((Fintype.equivFin F).symm base ^ 2)))

/-- Only a set count bit contributes the current power of the field scalar. -/
noncomputable def factor : State k (Fintype.card F) → F
  | .useBit _ base true => (Fintype.equivFin F).symm base
  | _ => 1

private theorem read_loop (v : Fin k → F) (i : Fin k) (bits : List Bool) (fuel : ℕ)
    (base : F) (s : Stacks (Fin k)) (hs : s i = bits) :
    FieldStack.productPaths (program v) factor (fun _ => 1) (2*bits.length+1+fuel)
      (.read i (Fintype.equivFin F base)) s =
    base ^ digits bits * FieldStack.productPaths (program v) factor (fun _ => 1) fuel
      (.visit i.castSucc) (Function.update s i []) := by
  induction bits generalizing base s with
  | nil =>
    rw [show 2*List.length ([] : List Bool)+1+fuel = fuel+1 by simp; omega]
    simp [FieldStack.productPaths, program, factor, hs, digits]
  | cons b bs ih =>
    rw [show 2*(b::bs).length+1+fuel = (2*bs.length+1+fuel)+1+1 by simp; omega]
    simp only [FieldStack.productPaths, program, factor, hs, List.head?_cons, List.tail_cons,
      Option.elim_some, Equiv.symm_apply_apply, one_mul]
    rw [ih (base^2) (Function.update s i bs) (Function.update_self ..)]
    simp only [Function.update_idem, digits, pow_add, pow_mul, mul_assoc]
    cases b <;> simp

private theorem visit_step (v : Fin k → F) (i : Fin k) (s : Stacks (Fin k)) (fuel : ℕ) :
    FieldStack.productPaths (program v) factor (fun _ => 1) (2*(s i).length+2+fuel) (.visit i.succ) s =
    v i ^ digits (s i) * FieldStack.productPaths (program v) factor (fun _ => 1) fuel
      (.visit i.castSucc) (Function.update s i []) := by
  rw [show 2*(s i).length+2+fuel = (2*(s i).length+1+fuel)+1 by omega]
  simpa [FieldStack.productPaths, program, factor] using read_loop v i (s i) fuel (v i) s rfl

/-- With `j` remaining positions, the deterministic program takes two transitions per
bit and two per visited position, then one terminal instruction. -/
theorem visit_value (v : Fin k → F) (j : ℕ) (hj : j ≤ k) (s : Stacks (Fin k)) :
    let read : Fin j → Fin k := Fin.castLE hj
    FieldStack.productPaths (program v) factor (fun _ => 1)
      (1 + ∑ i : Fin j, (2*(s (read i)).length+2)) (.visit ⟨j,by omega⟩) s =
    ∏ i : Fin j, v (read i) ^ digits (s (read i)) := by
  induction j generalizing s with
  | zero => simp [FieldStack.productPaths, program, factor]
  | succ j ih =>
    dsimp only
    let p : Fin k := ⟨j,by omega⟩
    let hle : j ≤ k := by omega
    let r : Fin j → Fin k := Fin.castLE hle
    have cast₁ (i : Fin j) : Fin.castLE hj i.castSucc = r i := rfl
    have cast₂ : Fin.castLE hj (Fin.last j) = p := rfl
    have neq (i : Fin j) : r i ≠ p := by intro he; have hv := congrArg Fin.val he; exact i.isLt.ne hv
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [cast₁, cast₂]
    have he : (⟨j+1,by omega⟩ : Fin (k+1)) = p.succ := rfl
    rw [he, show 1 + ((∑ i : Fin j, (2*(s (r i)).length+2)) + (2*(s p).length+2)) =
      (2*(s p).length+2) + (1 + ∑ i : Fin j, (2*(s (r i)).length+2)) by omega, visit_step]
    have h := ih hle (Function.update s p [])
    change FieldStack.productPaths (program v) factor (fun _ => 1)
      (1 + ∑ i : Fin j, (2*((Function.update s p []) (r i)).length+2)) (.visit p.castSucc)
      (Function.update s p []) = ∏ i : Fin j, v (r i) ^ digits (Function.update s p [] (r i)) at h
    simp only [Function.update_of_ne (neq _)] at h
    rw [h,mul_comm]

/-- The full finite control computes the exact product of powers of all reported entries. -/
theorem evaluate (v : Fin k → F) (s : Stacks (Fin k)) :
    FieldStack.productPaths (program v) factor (fun _ => 1)
      (1 + ∑ i, (2*(s i).length+2)) (.visit (Fin.last k)) s =
      ∏ i, v i ^ digits (s i) := visit_value v k le_rfl s

end FieldPowers

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteCellEntries
section
/-! # Exact cell factors from the sparse directory

A finite-field table entry is named by its position in a fixed field table.
The cell validates every proposed multiplicity, including that of a zero scalar.
The independently checked count bits then give the product of precisely the
selected entries, without expanding a shared table description in the advice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldPowers

open CellSparse
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

/-- Look up a finite scalar position. Unallocated positions have value zero. -/
def entry {k : ℕ} (v : Fin k → F) (i : ℕ) : F :=
  if hi : i < k then v ⟨i,hi⟩ else 0

omit [Fintype F] in
private theorem prod_counted {k : ℕ} (v : Fin k → F) (ids : List ℕ) (h : ∀ j ∈ ids, j < k) :
    (ids.map (entry v)).prod = ∏ i, v i ^ ids.count i.val := by
  induction ids with
  | nil => simp
  | cons j ids ih =>
    have hj : j < k := h j (by simp)
    let p : Fin k := ⟨j,hj⟩
    have hi := ih (fun z hz => h z (by simp [hz]))
    have factors (i : Fin k) : v i ^ (j::ids).count i.val =
        (if i = p then v i else 1) * v i ^ ids.count i.val := by
      by_cases he : i = p
      · subst i; simp [p, pow_succ, mul_comm]
      · have hn : j ≠ i.val := fun hh => he (Fin.ext hh.symm)
        simp [hn, he]
    simp only [List.map_cons, List.prod_cons, hi, factors, Finset.prod_mul_distrib,
      Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    simp [p, entry, hj]

/-- The sparse checker validates every exponent used by the actual finite-state
power scanner. The result equals the direct product of all observed table positions. -/
theorem checked_count_product (D : Directory) (bank : ℕ → Bool)
    (v : Fin D.reportedCounts.length → F) (obs : List (Bool × Option ℕ))
    (h : countsValid bank D.reportedCounts obs) :
    let counts := fun i : Fin D.reportedCounts.length => D.reportedCounts[i].map bank
    FieldStack.productPaths (program v) factor (fun _ => 1)
      (1 + ∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts =
      ((obs.filterMap Prod.snd).map (entry v)).prod := by
  intro counts
  rw [evaluate, prod_counted v _ h.1]
  apply Finset.prod_congr rfl
  intro i _
  rw [show digits (counts i) = (obs.filterMap Prod.snd).count i.val from
    (digits_map bank D.reportedCounts[i]).trans (h.2 i).symm]

/-- The cell's signed flags times the scanner output reproduce the full field product.
A missing row or invalid declaration contributes zero. -/
theorem cell_weight (D : Directory) (bank : ℕ → Bool) (v : Fin D.reportedCounts.length → F) :
    let counts := fun i : Fin D.reportedCounts.length => D.reportedCounts[i].map bank
    (D.weight bank : F) * FieldStack.productPaths (program v) factor (fun _ => 1)
      (1 + ∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts =
    (D.observations bank).elim 0 (fun obs =>
      if (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ countsValid bank D.reportedCounts obs then
        (if (obs.map Prod.fst).foldl Bool.xor false then -1 else 1) * ((obs.filterMap Prod.snd).map (entry v)).prod
      else 0) := by
  intro counts
  unfold Directory.weight
  cases he : D.observations bank with
  | none => simp
  | some obs =>
    by_cases hv : (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ countsValid bank D.reportedCounts obs
    · have h := checked_count_product D bank v obs hv.2
      change FieldStack.productPaths _ _ _ _ _ counts = _ at h
      rw [h]
      cases hs : (obs.map Prod.fst).foldl Bool.xor false <;> simp [hv.2, hs]
    · simp [hv]

end FieldPowers

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedFieldWeight
section
/-! # Field interpretation of a sparse site's local observations

Successful factor observations contribute their joint sign and one scalar for
each selected gadget position. This uses the field product in the cell entry
processor's evaluation formula.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

/-- Field interpretation of a successful sequence of local box observations. -/
def fieldWeight {K : Type*} [Field K] (values : ℕ → K) (obs : List (Bool × Option ℕ)) : K :=
  (if (obs.map Prod.fst).foldl Bool.xor false then -1 else 1) * ((obs.filterMap Prod.snd).map values).prod

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCellAddressRead
section
/-! # Absolute addresses on the actual assignment stack

The private stack begins with canonical internal wires, followed by the site
staging slabs. Supplied bits follow these guesses. Equality and profile rows
can reference any wire using a single base plus its lane number.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing CellSparse
open private ends incidence from OAI.Fused.B0061x1
open scoped Classical

variable {D m n s : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (aux : N.Site → ℕ)

/-- The supplied external block starts directly after all guessed words. -/
noncomputable def externalBase : ℕ := guessedSize N cell c + siteSize N cell c aux

/-- Absolute address of the first lane of a cable read by a fine site. -/
noncomputable def wireBase (v : {v : N.Site // cell v = c})
    (e : {e : N.Edge // N.src e = v.val ∨ N.dst e = v.val}) : ℕ :=
  if h : cell (N.src e.val) = cell (N.dst e.val) then
    CellSlabs.start (guessedRow N cell c edgeID) (fun u => N.width u.val)
      ⟨e.val, ends N cell c v.property e.property h⟩
  else externalBase N cell c aux + CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
    (.inl ⟨⟨e.val,h⟩, incidence N cell c v.property e.property⟩)

/-- Absolute start address of an attached argument port. -/
noncomputable def portBase (v : {v : N.Site // cell v = c}) (p : {p : P // N.attach p = v.val}) : ℕ :=
  externalBase N cell c aux + CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
    (.inr ⟨p.val, (congrArg cell p.property).trans v.property⟩)

/-- Physical bit order at the start of the local checker. -/
noncomputable def bank (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c aux) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) : List Bool :=
  List.ofFn g ++ (List.ofFn a ++ List.ofFn x)

private theorem read_external (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c aux) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (i : Fin (suppliedSize N cell c)) :
    lookup (bank N cell c aux g a x) (externalBase N cell c aux + i.val) = x i := by
  simp only [bank,externalBase,Nat.add_assoc,lookup_after_prefix]
  simpa only [List.append_nil] using lookup_prefix x [] i

/-- Cable reads by the private machine use the shared guessed word or the appropriate crossing endpoint. -/
theorem wire_at (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c aux) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (v : {v : N.Site // cell v = c})
    (e : {e : N.Edge // N.src e = v.val ∨ N.dst e = v.val}) (i : Fin (N.width e.val)) :
    lookup (bank N cell c aux g a x) (wireBase N cell c edgeID portID aux v e + i.val) =
      (wire N cell c edgeID portID v e i).elim g x := by
  by_cases h : cell (N.src e.val) = cell (N.dst e.val)
  · simp only [wireBase,wire,h,dite_true]
    exact lookup_prefix g (List.ofFn a ++ List.ofFn x) (CellSlabs.ordinal (guessedRow N cell c edgeID)
      (fun u => N.width u.val) ⟨⟨e.val,ends N cell c v.property e.property h⟩,i⟩)
  · simp only [wireBase,wire,h,dite_false,Sum.elim_inr,Nat.add_assoc]
    exact read_external N cell c aux g a x (suppliedOrdinal N cell c edgeID portID
      (.inl ⟨⟨e.val,h⟩,incidence N cell c v.property e.property⟩) i)

/-- An attached argument port reads the supplied value on every lane. -/
theorem port_at (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c aux) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (v : {v : N.Site // cell v = c})
    (p : {p : P // N.attach p = v.val}) (i : Fin (bits p.val)) :
    lookup (bank N cell c aux g a x) (portBase N cell c edgeID portID aux v p + i.val) =
      x (port N cell c edgeID portID v p i) := by
  rw [portBase, Nat.add_assoc]
  exact read_external N cell c aux g a x (port N cell c edgeID portID v p i)

/-- Absolute address of a site staging bit in the macro's lookup language. -/
theorem site_at (siteID : N.Site ↪ Fin s) (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c aux) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (v : {v : N.Site // cell v = c}) (i : Fin (aux v.val)) :
    lookup (bank N cell c aux g a x) (siteBase N cell c siteID aux v + i.val) =
      siteWords N cell c siteID aux a v i := by
  rw [bank,siteBase,Nat.add_assoc,lookup_after_prefix]
  exact lookup_prefix a (List.ofFn x) (CellSlabs.ordinal
    (((Function.Embedding.subtype _).trans siteID).trans Fin.valEmbedding) (fun v => aux v.val) ⟨v,i⟩)

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCellWireView
section
/-! # Viewing one cell's physical wire inputs as a network assignment

Every incident edge has one unambiguous word, supplied at a crossing or
guessed at an internal wire. Extending these words by zero away from the
cell provides a full network assignment with exactly the local checker reads.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing
open scoped Classical

variable {D m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {C : Type} (cell : N.Site → C) (c : C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Complete the physical cable words at this cell to an assignment on the full layout. -/
noncomputable def assignment (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) : N.Assignment := fun e k =>
  if hi : cell (N.src e) = c ∧ cell (N.dst e) = c then
    guessedWords N cell c edgeID g ⟨e,hi⟩ k
  else if ho : cell (N.src e) = c ∨ cell (N.dst e) = c then
    let cross : cell (N.src e) ≠ cell (N.dst e) := fun h => hi (by rcases ho with h'|h' <;> simp_all)
    suppliedWords N cell c edgeID portID x (.inl ⟨⟨e,cross⟩,ho⟩) k
  else false

/-- Every original site in the cell sees the completed assignment at every incident bit. -/
theorem assignment_wire (g : Fin (guessedSize N cell c) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (v : {v : N.Site // cell v = c}) (e : {e : N.Edge // N.src e = v.val ∨ N.dst e = v.val})
    (k : Fin (N.width e.val)) :
    (wire N cell c edgeID portID v e k).elim g x = assignment N cell c edgeID portID g x e.val k := by
  have hv : cell (N.src e.val) = c ∨ cell (N.dst e.val) = c := e.property.imp
    (fun h => (congrArg cell h).trans v.property) (fun h => (congrArg cell h).trans v.property)
  by_cases hs : cell (N.src e.val) = cell (N.dst e.val)
  · have hi : cell (N.src e.val) = c ∧ cell (N.dst e.val) = c := by rcases hv with h|h <;> simp_all
    simp only [assignment,dite_eq_left hi,wire,dite_eq_left hs]
    rfl
  · have hi : ¬ (cell (N.src e.val) = c ∧ cell (N.dst e.val) = c) := fun h => hs (h.1.trans h.2.symm)
    simp only [assignment,dite_eq_right hi,dite_eq_left hv,wire,dite_eq_right hs,Sum.elim_inr]
    rfl

/-- A local bank lookup at the canonical cable base reads this full assignment. -/
theorem assignment_at (aux : N.Site → ℕ) (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c aux) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (v : {v : N.Site // cell v = c}) (e : {e : N.Edge // N.src e = v.val ∨ N.dst e = v.val})
    (k : Fin (N.width e.val)) :
    CellSparse.lookup (bank N cell c aux g a x) (wireBase N cell c edgeID portID aux v e + k.val) =
      assignment N cell c edgeID portID g x e.val k :=
  (wire_at N cell c edgeID portID aux g a x v e k).trans (assignment_wire N cell c edgeID portID g x v e k)

/-- Complete the actual external port inputs of a cell by zero at other cells. -/
noncomputable def external (x : Fin (suppliedSize N cell c) → Bool) : Ports bits := fun p k =>
  if h : cell (N.attach p) = c then suppliedWords N cell c edgeID portID x (.inr ⟨p,h⟩) k else false

/-- The exterior word read at an attached argument port agrees with its physical
address in the supplied bit block. -/
theorem external_port (x : Fin (suppliedSize N cell c) → Bool) (v : {v : N.Site // cell v = c})
    (p : {p : P // N.attach p = v.val}) (k : Fin (bits p.val)) :
    x (port N cell c edgeID portID v p k) = external N cell c edgeID portID x p.val k := by
  have h := (congrArg cell p.property).trans v.property
  rw [external,dite_eq_left h]
  rfl

/-- Lookup at the external base yields the completed external-port assignment. -/
theorem external_at (aux : N.Site → ℕ) (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c aux) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (v : {v : N.Site // cell v = c}) (p : {p : P // N.attach p = v.val}) (k : Fin (bits p.val)) :
    CellSparse.lookup (bank N cell c aux g a x) (portBase N cell c edgeID portID aux v p + k.val) =
      external N cell c edgeID portID x p.val k :=
  (port_at N cell c edgeID portID aux g a x v p k).trans (external_port N cell c edgeID portID x v p k)

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDenseNames
section
/-! # Dense physical layouts behind sparse descriptor arrays

Static rectangles reserve slots for two hooks and a retained cable. A given history uses
only the slots whose cable constructors occur. Order real cables by their stable row IDs
and relabel them by their rank among those rows. This changes neither the tensor nor either
local record count. It also makes sorting by sparse row ID agree with the geometric allocator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening Shortening.SeedIntervals
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M)

/-- Increasing rank among the occupied sparse cable slots. -/
noncomputable def denseRank : N.Edge ≃ Fin (Fintype.card N.Edge) :=
  letI := LinearOrder.lift' rows rows.injective
  (Fintype.orderIsoFinOfCardEq N.Edge rfl).symm.toEquiv

/-- Comparing dense ranks is exactly comparing the stable sparse row IDs. -/
theorem denseRank_lt (e f : N.Edge) :
    denseRank N rows e < denseRank N rows f ↔ rows e < rows f := by
  let _ := LinearOrder.lift' rows rows.injective
  exact (Fintype.orderIsoFinOfCardEq N.Edge rfl).symm.lt_iff_lt

/-- Physical presentation containing one edge per occupied descriptor row. -/
noncomputable abbrev denseLayout : Network D P bits :=
  layout N (denseRank N rows).toEmbedding (fun i => N.src ((denseRank N rows).symm i))

/-- Maps a real cable to its unique edge in the reordered physical presentation. -/
noncomputable def denseSlot : N.Edge ≃ (denseLayout N rows).Edge := slotEquiv N (denseRank N rows)

/-- The physical allocator compares cables in public sparse array order. -/
theorem denseName_lt (e f : N.Edge) :
    cableName (denseLayout N rows) (denseSlot N rows e) <
      cableName (denseLayout N rows) (denseSlot N rows f) ↔ rows e < rows f := by
  rw [denseSlot,slotEquiv_apply,slotEquiv_apply,cableName_slot,cableName_slot]
  exact denseRank_lt N rows e f

/-- Reordering the real cable records preserves the tensor on every exterior input. -/
theorem value_denseLayout {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports bits) :
    (denseLayout N rows).value (tables N (denseRank N rows).toEmbedding
      (fun i => N.src ((denseRank N rows).symm i)) T) x = N.value T x :=
  value_layout N _ _ T x

/-- Both expanded and public local resource counts agree at every set of sites. -/
theorem localRecords_denseLayout [Fintype P] (expanded : Bool)
    (prior payload : N.Site → ℕ) (test : N.Site → Prop) :
    localRecords (denseLayout N rows) expanded prior payload test =
      localRecords N expanded prior payload test := by
  classical
  let L := denseLayout N rows
  let e := denseSlot N rows
  have edges (old : N.Edge → N.Site) (new : L.Edge → L.Site)
      (eq : ∀ i, new (e i) = old i) :
      testedWidth (fun i => recordCost expanded (L.width i)) (fun i => test (new i)) =
        testedWidth (fun i => recordCost expanded (N.width i)) (fun i => test (old i)) := by
    unfold testedWidth
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    change (if test (new (e i)) then recordCost expanded (L.width (e i)) else 0) =
      (if test (old i) then recordCost expanded (N.width i) else 0)
    rw [eq i, show L.width (e i) = N.width i from width_slot N _ _ i]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
    (edges N.src L.src (fun i => src_slot N _ _ i)))
    (edges N.dst L.dst (fun i => dst_slot N _ _ i))) rfl

/-- The ordinal at the first bit of a live cable is the sum of preceding equal-bin
widths in the sparse array. Empty reserved rows contribute zero. -/
theorem denseOffset {A : Type} (bin : N.Edge → Option A) (a : A) (e : N.Edge) :
    cableOffset (denseLayout N rows) (bin ∘ (denseSlot N rows).symm) a (denseSlot N rows e) =
      ∑ f, if bin f = some a ∧ rows f < rows e then N.width f else 0 := by
  classical
  rw [cableOffset_eq_sum, ← (denseSlot N rows).sum_comp]
  apply Finset.sum_congr rfl
  intro f _
  change (if bin ((denseSlot N rows).symm (denseSlot N rows f)) = some a ∧
      cableName (denseLayout N rows) (denseSlot N rows f) <
        cableName (denseLayout N rows) (denseSlot N rows e)
    then (denseLayout N rows).width (denseSlot N rows f) else 0) = _
  rw [Equiv.symm_apply_apply]
  by_cases h : bin f = some a ∧ rows f < rows e
  · have hh := And.intro h.1 ((denseName_lt N rows f e).mpr h.2)
    rw [ite_eq_left h, ite_eq_left hh]
    exact width_slot N _ _ f
  · have hh : ¬(bin f = some a ∧ cableName (denseLayout N rows) (denseSlot N rows f) <
        cableName (denseLayout N rows) (denseSlot N rows e)) :=
      fun t => h ⟨t.1,(denseName_lt N rows f e).mp t.2⟩
    rw [ite_eq_right h,ite_eq_right hh]

end Packing.Names

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTaggedRound
section
/-! # Actual public pool splitting and simultaneous profile insertion on tagged boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening SeedIntervals Packing MvPolynomial
open scoped BigOperators Classical

variable {D m b : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ}
    {Team Param Gadget E : Type*} [Field E]
variable (src : Pack D P bits (Entry Param Gadget))
    {A : Type} [Fintype A] (bin : src.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- The physical interval decomposition used by the seed pools. -/
noncomputable def roundPieces : Pack D P bits (Entry Param Gadget) :=
  ⟨src.layout.bands (label src.layout bin perm m),
    src.layout.bandTables (label src.layout bin perm m) src.table⟩

/-- Use-bit readback in the same sparse cable rows selected by the seed allocator. -/
noncomputable def roundPieceWords [Fintype Team] [Fintype Param]
    (words : PowerWords Team Param Gadget b src.layout src.table) :
    PowerWords Team Param Gadget b (roundPieces src bin perm m).layout
      (roundPieces src bin perm m).table where
  site := words.site
  selected := src.layout.bandTables (label src.layout bin perm m) words.selected
  located v _ _ w h := words.located v _ _ w h
  exact v _ _ := words.exact v _ _

variable {m} (e : PaidIdentity E D m) (position : e.Entry → Gadget)
    (positive : src.layout.Edge → Bool) (first : Fin D × Bool)

/-- The output network and its tagged factors for one attained public count tuple. -/
noncomputable def roundTags (q : ProfileCounts e (blocks src.layout bin perm m)) :
    Pack D P bits (Entry Param Gadget) :=
  seedTags (roundPieces src bin perm m) e position (blocks src.layout bin perm m)
    (partition src.layout bin perm m) (bundle src.layout bin perm m positive) first q

/-- The integer row names and intervals in the output agree with the actual
field-valued shortening step used by the geometric recursion. -/
theorem roundTags_layout (fieldTable : src.layout.Tables E)
    (q : ProfileCounts e (blocks src.layout bin perm m)) :
    (roundTags src bin perm e position positive first q).layout =
      (CombiningStep.output e ⟨src.layout,fieldTable⟩ bin perm positive first q).layout := rfl

/-- Every tagged input gives a genuine exact sum of the tagged outputs in
the parameter polynomial ring. The identity uses precisely the same choices
as the public geometry, which consults the row names and widths. -/
theorem roundTags_sum (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i)
    (x : Ports bits) :
    (interpretPack values src).tensor x =
      ∑ q, (interpretPack values (roundTags src bin perm e position positive first q)).tensor x :=
  (src.layout.value_bands (label src.layout bin perm m) (interpretPack values src).table x).symm.trans
    (sum_seedTags (roundPieces src bin perm m) e position _ _ _ first values lookup x)

/-- Reading the original parameter bits from the current boxes remains
valid after this particular combining round, including cuts of old gadgets. -/
noncomputable def roundWords [Fintype Team] [Fintype Param]
    (words : PowerWords Team Param Gadget b src.layout src.table)
    (q : ProfileCounts e (blocks src.layout bin perm m)) :
    PowerWords Team Param Gadget b (roundTags src bin perm e position positive first q).layout
      (roundTags src bin perm e position positive first q).table :=
  seedWords (roundPieces src bin perm m) e position _ _ _ first q (roundPieceWords src bin perm m words)

/-- Removing unused sparse row names preserves the local readback at the
original host sites and introduces no extra slot or scalar occurrence. -/
noncomputable def denseWords [Fintype Team] [Fintype Param]
    {M : ℕ} (rows : src.layout.Edge ↪ Fin M)
    (words : PowerWords Team Param Gadget b src.layout src.table) :
    PowerWords Team Param Gadget b (Names.denseLayout src.layout rows)
      (Names.tables src.layout (Names.denseRank src.layout rows).toEmbedding
        (fun i => src.layout.src ((Names.denseRank src.layout rows).symm i)) src.table) where
  site := words.site
  selected := Names.tables src.layout (Names.denseRank src.layout rows).toEmbedding
    (fun i => src.layout.src ((Names.denseRank src.layout rows).symm i)) words.selected
  located v _ _ w h := words.located v _ _ w h
  exact v _ _ := words.exact v _ _

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenStaticRows
section
/-!
# Static row numbers for one sewn profile output

Reserve three rectangles over the old cable bands: source hooks, destination
hooks, and retained bands. The new seed cables have one fixed bank rectangle
per seed. These names and capacities are independent of the public histogram.
Unused candidate rows may be padded by the stable-name network presentation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

private def appendRows {X Y : Type} {n m : ℕ} (x : X ↪ Fin n) (y : Y ↪ Fin m) :
    X ⊕ Y ↪ Fin (n+m) := (x.sumMap y).trans finSumFinEquiv.toEmbedding

private def rectRows {X Y : Type} {n m : ℕ} (x : X ↪ Fin n) (y : Y ↪ Fin m) :
    X × Y ↪ Fin (n*m) := (x.prodMap y).trans finProdFinEquiv.toEmbedding

/-- Static band number: tail zero, then a residual and a matched prefix per axis. -/
def bandRow (D : ℕ) : Band D ↪ Fin (2*D+1) where
  toFun
    | none => ⟨0,by omega⟩
    | some (d,false) => ⟨2*d.val+1,by omega⟩
    | some (d,true) => ⟨2*d.val+2,by omega⟩
  inj' := by
    rintro (_ | ⟨i,b⟩) (_ | ⟨j,c⟩) h
    · rfl
    · cases c <;> have he := congrArg Fin.val h <;> dsimp at he <;> omega
    · cases b <;> have he := congrArg Fin.val h <;> dsimp at he <;> omega
    · cases b <;> cases c <;> have he := congrArg Fin.val h <;> dsimp at he
      all_goals first | omega | (congr 3; apply Fin.ext; omega)

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed site template shared by all multiplicities and all histogram tuples. -/
abbrev TemplateSite := Unit ⊕ (Fin D × Bool) ⊕ Σ a, (e.net a).Site

/-- Fixed cable template shared by all multiplicities and all histogram tuples. -/
abbrev TemplateEdge := (Fin D × Bool) ⊕ (Fin e.count × (Fin D × Bool)) ⊕ Σ a, (e.net a).Edge

variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

/-- Site tags in a sewn output, independent of any chosen histogram. -/
abbrev SiteShape (A : Type) := p.layout.Site ⊕ Σ _ : A, TemplateSite e

/-- Cable tags in a sewn output, including both old cut slots and the retained old bands. -/
noncomputable abbrev EdgeShape :=
  let L := layout p.layout bin perm m
  let t := partition p.layout bin perm m
  L.CutPorts t.selected ⊕ {c : L.Edge // c ∉ t.selected} ⊕ Σ _ : A, TemplateEdge e

variable {nSites nEdges nSeeds : ℕ}

/-- Site-row capacity: one row per old site plus the fixed bank template for each seed. -/
abbrev siteCapacity (old seeds : ℕ) := old + seeds * Fintype.card (TemplateSite e)

/-- Cable-row capacity: three band rectangles plus a fixed cable template for each seed. -/
abbrev edgeCapacity (old seeds : ℕ) :=
  let r := old * (2*D+1)
  (r+r) + (r+seeds * Fintype.card (TemplateEdge e))

omit [NeZero D] in
/-- The rectangular cable capacity grows linearly with the numbers of old records and seeds. -/
theorem edgeCapacity_eq (old seeds : ℕ) : edgeCapacity e old seeds =
    3*(2*D+1)*old + Fintype.card (TemplateEdge e)*seeds := by unfold edgeCapacity; ring

/-- Injective static site-row names. Only the fixed paid-identity template is enumerated. -/
noncomputable def siteRows (old : p.layout.Site ↪ Fin nSites) (seed : A ↪ Fin nSeeds) :
    SiteShape e p A ↪ Fin (siteCapacity e nSites nSeeds) :=
  appendRows old ((Equiv.sigmaEquivProd A (TemplateSite e)).toEmbedding.trans
    (rectRows seed (Fintype.equivFin (TemplateSite e)).toEmbedding))

/-- Injective static cable-row names. Choosing new multiplicities never renumbers old or new records. -/
noncomputable def edgeRows (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds) :
    EdgeShape e p bin perm ↪ Fin (edgeCapacity e nEdges nSeeds) :=
  let t := partition p.layout bin perm m
  let r := rectRows old (bandRow D)
  let selected := (Function.Embedding.subtype (fun c => c ∈ t.selected)).trans r
  let retained := (Function.Embedding.subtype (fun c => c ∉ t.selected)).trans r
  let bank := (Equiv.sigmaEquivProd A (TemplateEdge e)).toEmbedding.trans
    (rectRows seed (Fintype.equivFin (TemplateEdge e)).toEmbedding)
  appendRows (appendRows selected selected) (appendRows retained bank)

variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- Every actual output uses these same site and cable shapes. -/
theorem output_shape :
    (output e p bin perm positive first q).layout.Site = SiteShape e p A ∧
      (output e p bin perm positive first q).layout.Edge = EdgeShape e p bin perm := ⟨rfl,rfl⟩

/-- Static public edge rows supplied directly to the padded stable-name adapter. -/
noncomputable abbrev outputRows (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds) :
    (output e p bin perm positive first q).layout.Edge ↪ Fin (edgeCapacity e nEdges nSeeds) :=
  edgeRows e p bin perm old seed

/-- The next allocator reads these exact row integers from the padded output presentation. -/
theorem next_cableName (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
    (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A) (c : EdgeShape e p bin perm) :
    let L := (output e p bin perm positive first q).layout
    let rows := outputRows e p bin perm positive first q old seed
    cableName (Packing.Names.layout L rows dummy) (Packing.Names.slot L rows c) =
      (edgeRows e p bin perm old seed c).val :=
  Packing.Names.cableName_slot _ _ _ _

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenStaticRowsAccess
section
/-!
# Accessing the static rows of the sewn pack

Old intervals retain their own sites. Each chosen prefix supplies one hook
at each old end, terminating at the appropriate signed terminal in the
seed bank. Inside the bank the endpoints are fixed and only widths depend
on the histogram counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable {nSites nEdges nSeeds : ℕ}
variable (oldSite : p.layout.Site ↪ Fin nSites) (oldEdge : p.layout.Edge ↪ Fin nEdges)
variable (seed : A ↪ Fin nSeeds)

/-- Arithmetic address of an interval in the old-band rectangle. -/
def bandAddress (c : p.layout.Edge × Band D) : ℕ := (bandRow D c.2).val + (2*D+1)*(oldEdge c.1).val

omit [NeZero D] [Fintype A] in
/-- Static site names keep the old site numbers and shift seed sites into fixed bank rectangles. -/
theorem siteRow_old (v : p.layout.Site) :
    (siteRows e p oldSite seed (.inl v)).val = (oldSite v).val := rfl

omit [NeZero D] [Fintype A] in
/-- Arithmetic address of a seed's site in the fixed paid bank. -/
theorem siteRow_seed (a : A) (v : TemplateSite e) :
    (siteRows e p oldSite seed (.inr ⟨a,v⟩)).val =
      nSites + ((Fintype.equivFin (TemplateSite e) v).val + Fintype.card (TemplateSite e)*(seed a).val) := rfl

/-- Every selected cable has exactly these two reserved hook addresses. -/
theorem hookRows (c : ↥((partition p.layout bin perm m).selected)) :
    (edgeRows e p bin perm oldEdge seed (.inl (.inl c))).val = bandAddress p oldEdge c.val ∧
      (edgeRows e p bin perm oldEdge seed (.inl (.inr c))).val =
        nEdges*(2*D+1) + bandAddress p oldEdge c.val := ⟨rfl,rfl⟩

/-- Arithmetic address of an unselected band, after both hook rectangles. -/
theorem retainedRow (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}) :
    (edgeRows e p bin perm oldEdge seed (.inr (.inl c))).val =
      (nEdges*(2*D+1)+nEdges*(2*D+1)) + bandAddress p oldEdge c.val := rfl

/-- Arithmetic address of a bank edge, after the two hook rectangles and retained-band rectangle. -/
theorem bankRow (a : A) (c : TemplateEdge e) :
    (edgeRows e p bin perm oldEdge seed (.inr (.inr ⟨a,c⟩))).val =
      (nEdges*(2*D+1)+nEdges*(2*D+1)) + (nEdges*(2*D+1) +
        ((Fintype.equivFin (TemplateEdge e) c).val + Fintype.card (TemplateEdge e)*(seed a).val)) := rfl

/-- Fixed initial site of a selector spoke, bank feeder, or original paid-network wire. -/
def templateSrc : TemplateEdge e → TemplateSite e
  | .inl _ => .inl ()
  | .inr (.inl (_,u)) => .inr (.inl u)
  | .inr (.inr ⟨a,z⟩) => .inr (.inr ⟨a,(e.net a).src z⟩)

/-- Fixed destination site of a selector spoke, bank feeder, or original paid-network wire. -/
def templateDst : TemplateEdge e → TemplateSite e
  | .inl u => .inr (.inl u)
  | .inr (.inl (a,u)) => .inr (.inr ⟨a,(e.net a).attach u⟩)
  | .inr (.inr ⟨a,z⟩) => .inr (.inr ⟨a,(e.net a).dst z⟩)

/-- The exact width formula for the three cable kinds in a bank template. -/
def templateWidth (j : ℕ) (histogram : Fin e.count → ℕ) : TemplateEdge e → ℕ
  | .inl _ => j * Nat.clog 2 e.count
  | .inr (.inl (a,_)) => histogram a * m
  | .inr (.inr ⟨a,z⟩) => histogram a * (e.net a).width z

variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- Source, destination and width accessors for retained old bands in the actual sewn layout. -/
theorem retained_fields
    (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}) :
    let L := (output e p bin perm positive first q).layout
    let z : L.Edge := .inr (.inl c)
    L.src z = .inl (p.layout.src c.val.1) ∧ L.dst z = .inl (p.layout.dst c.val.1) ∧
      L.width z = (layout p.layout bin perm m).width c.val := ⟨rfl,rfl,rfl⟩

/-- All bank endpoint and width columns come from the fixed template and actual public histogram. -/
theorem bank_fields (a : A) (u : TemplateEdge e) :
    let L := (output e p bin perm positive first q).layout
    let z : L.Edge := .inr (.inr ⟨a,u⟩)
    L.src z = .inr ⟨a,templateSrc e u⟩ ∧ L.dst z = .inr ⟨a,templateDst e u⟩ ∧
      L.width z = templateWidth e (blocks p.layout bin perm m a) (q a).val u := by
  rcases u with _ | ⟨u,v⟩ | ⟨u,z⟩ <;> exact ⟨rfl,rfl,rfl⟩

/-- The global hook name of one concrete selected cable endpoint. -/
noncomputable def seedHook (a : A) (d : Fin D) (c : {c : p.layout.Edge // bin c = some (perm d a)})
    (source : Bool) : EdgeShape e p bin perm :=
  .inl ((partition p.layout bin perm m).includePort a (cutSlot p.layout bin perm m a d c source))

/-- The public endpoint row gives the exact attachment sites and width of its sewn hook.
In particular no inverse search over the selected cables is needed at a terminal. -/
theorem hook_fields (binName : A → ℕ) (a : A) (d : Fin D)
    (c : {c : p.layout.Edge // bin c = some (perm d a)}) (source : Bool) :
    let L := (output e p bin perm positive first q).layout
    let z := seedHook e p bin perm a d c source
    L.src z = .inl (if source then p.layout.src c.val else p.layout.dst c.val) ∧
      L.dst z = .inr ⟨a,.inr (.inl (d, if source then positive c.val else !(positive c.val)))⟩ ∧
      L.width z = (descriptor p.layout bin perm m binName c (some (d,true))).span := by
  let t := partition p.layout bin perm m
  let j := blocks p.layout bin perm m
  let b := bundle p.layout bin perm m positive
  let G := seedNetwork e j (p := pieces (m := m) p bin perm) t b q
  have hg := t.attach_include G a (cutSlot p.layout bin perm m a d c source)
  refine ⟨?_,?_,?_⟩
  · cases source <;> rfl
  · change Sum.inr ((t.parallel G).attach (t.includePort a (cutSlot p.layout bin perm m a d c source))) = _
    rw [hg]
    cases source <;> rfl
  · cases source <;> exact descriptor_width p.layout bin perm m binName c (some (d,true))

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPaddedCapacity
section
/-!
# Padded site and cable capacities over the full shortening history

The static old-edge rectangles reserve both hooks and a retained band, including
holes. Each combining round first places the complete arrays of all child packs
side by side and then reserves the actual bank templates. Congruence reduction
bounds the number of geometric seed tiles by the starting cover volume.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing
open scoped Classical

/-- Numbers of reserved site and cable identifiers in one stable pack. -/
structure Shape where
  /-- Number of reserved site records. -/
  sites : ℕ
  /-- Number of reserved cable records, including unused band names. -/
  edges : ℕ

/-- Global array length, counting a single query lane per available tile. -/
def Shape.volume (s : Shape) (tiles : ℕ) : ℕ := s.sites+s.edges+tiles+1

/-- Row-major disjoint union of complete child tables. -/
def Shape.parallel (s : Shape) (fan : ℕ) : Shape := ⟨fan*s.sites,fan*s.edges⟩

/-- An epoch's initial subdivision reserves up to `extra` interior sites per
old cable and up to `extra+1` resulting hop cables, including holes. -/
def Shape.subdivide (s : Shape) (extra : ℕ) : Shape :=
  ⟨s.sites+extra*s.edges,(extra+1)*s.edges⟩

/-- Actual capacity of one sparse successor serialization, including all
retained and cut band slots regardless of which histogram selects them. -/
noncomputable def Shape.sew {D m : ℕ} {K : Type*} [Field K] (s : Shape)
    (e : PaidIdentity K D m) (seeds : ℕ) : Shape :=
  ⟨StaticRows.siteCapacity e s.sites seeds,StaticRows.edgeCapacity e s.edges seeds⟩

/-- Congruence reduction gives enough distinct initial tiles for every
intermediate stage, uniformly in the varying cover level. -/
theorem tiles_mono (I : Type*) [Fintype I] {l z : ℕ} (h : l ≤ z) :
    Fintype.card (I → Deck l) ≤ Fintype.card (I → Deck z) :=
  Fintype.card_le_of_surjective (fun x i => deckReduction h (x i))
    (Function.Surjective.piMap fun _ : I => deckReduction_surjective h)

/-- Exact geometric seed arity, bounded using the common starting cover. -/
theorem seed_card_le (I B : Type*) [Fintype I] [Fintype B] {l z bins : ℕ}
    (h : l ≤ z) (hb : Fintype.card B ≤ bins) :
    Fintype.card ((I → Deck l) × B) ≤ Fintype.card (I → Deck z)*bins := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (tiles_mono I h) hb

/-- Subdivision and pack replication multiply the linear volume only by
their fixed arities. -/
theorem Shape.subdivide_volume (s : Shape) (extra V : ℕ) :
    (s.subdivide extra).volume V ≤ (2*extra+1)*s.volume V := by
  simp only [Shape.volume,Shape.subdivide]
  nlinarith

theorem Shape.parallel_volume (s : Shape) {fan : ℕ} (hf : 1 ≤ fan) (V : ℕ) :
    (s.parallel fan).volume V ≤ fan*s.volume V := by
  simp only [Shape.volume,Shape.parallel]
  nlinarith [Nat.mul_le_mul_right (V+1) hf]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed factor covering every rectangular old-band and seed allocation. -/
noncomputable def sewFactor (bins : ℕ) :=
  3*(2*D+1)+bins*(Fintype.card (StaticRows.TemplateSite e)+Fintype.card (StaticRows.TemplateEdge e))+1

theorem sewFactor_pos (bins : ℕ) : 1 ≤ sewFactor e bins := by unfold sewFactor; omega

/-- Concrete stable row capacity of a combine: K complete old arrays plus the
fixed cut and bank rectangles. Unused cable names are all charged in this bound. -/
theorem Shape.sew_volume (s : Shape) (bins V seeds : ℕ) (hs : seeds ≤ V*bins) :
    (s.sew e seeds).volume V ≤ sewFactor e bins*s.volume V := by
  let N := s.volume V
  let bank := Fintype.card (StaticRows.TemplateSite e)+Fintype.card (StaticRows.TemplateEdge e)
  let bands := 3*(2*D+1)
  have hsites : s.sites+V+1 ≤ N := by dsimp [N,Shape.volume]; omega
  have hedges : bands*s.edges ≤ bands*N := Nat.mul_le_mul_left _ (by dsimp [N,Shape.volume]; omega)
  have htiles : V ≤ N := by dsimp [N,Shape.volume]; omega
  have hb : seeds*bank ≤ bins*bank*N := (Nat.mul_le_mul_right _ hs).trans (by
    rw [show V*bins*bank = bins*bank*V by ring]
    exact Nat.mul_le_mul_left _ htiles)
  calc
    _ = s.sites+V+1 + bands*s.edges + seeds*bank := by
      simp only [Shape.volume,Shape.sew,StaticRows.edgeCapacity_eq,StaticRows.siteCapacity,bank,bands]; ring
    _ ≤ N + bands*N + bins*bank*N := Nat.add_le_add (Nat.add_le_add hsites hedges) hb
    _ = _ := by change _ = (bands+bins*bank+1)*N; ring

/-- State after `j` combining subrounds of one epoch. -/
noncomputable def combineRows (fan : ℕ) (seeds : ℕ → ℕ) (base : Shape) : ℕ → Shape
  | 0 => base
  | j+1 => ((combineRows fan seeds base j).parallel fan).sew e (seeds j)

/-- Capacity growth throughout the subrounds, even if every possible band
and bank is reserved at every stage. -/
theorem combineRows_le {fan : ℕ} (hf : 1 ≤ fan) (V bins : ℕ) (seeds : ℕ → ℕ)
    (hs : ∀ j, seeds j ≤ V*bins) (base : Shape) (j : ℕ) :
    (combineRows e fan seeds base j).volume V ≤ (sewFactor e bins*fan)^j * base.volume V := by
  induction j with
  | zero => simp [combineRows]
  | succ j ih =>
    calc
      _ ≤ sewFactor e bins*((combineRows e fan seeds base j).parallel fan).volume V :=
        Shape.sew_volume e _ _ _ _ (hs j)
      _ ≤ sewFactor e bins*(fan*((sewFactor e bins*fan)^j*base.volume V)) :=
        Nat.mul_le_mul_left _ ((Shape.parallel_volume _ hf _).trans (Nat.mul_le_mul_left _ ih))
      _ = _ := by rw [pow_succ]; ring

/-- The static pack at each epoch boundary. Rounding changes physical sites
and charge flags, while the row and cable shapes are those of the sewn layout. -/
noncomputable def epochRows (fan rounds extra : ℕ) (seeds : ℕ → ℕ → ℕ) (initial : Shape) : ℕ → Shape
  | 0 => initial
  | t+1 => combineRows e fan (seeds t) ((epochRows fan rounds extra seeds initial t).subdivide extra) rounds

/-- Total fixed row multiplier in one epoch, including subdivision and all pack copies. -/
noncomputable def epochFactor (fan rounds extra bins : ℕ) :=
  (sewFactor e bins*fan)^rounds*(2*extra+1)

theorem epochFactor_pos {fan : ℕ} (hf : 1 ≤ fan) (rounds extra bins : ℕ) :
    1 ≤ epochFactor e fan rounds extra bins := by
  exact Nat.mul_pos (Nat.one_le_pow _ _ (Nat.mul_pos (sewFactor_pos e bins) hf)) (by omega)

/-- Actual stable rectangle capacity at every epoch boundary. -/
theorem epochRows_le {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) (t : ℕ) :
    (epochRows e fan rounds extra seeds initial t).volume V ≤
      (epochFactor e fan rounds extra bins)^t * initial.volume V := by
  induction t with
  | zero => simp [epochRows]
  | succ t ih =>
    let old := epochRows e fan rounds extra seeds initial t
    calc
      _ ≤ (sewFactor e bins*fan)^rounds * (old.subdivide extra).volume V :=
        combineRows_le e hf V bins (seeds t) (hs t) _ rounds
      _ ≤ (sewFactor e bins*fan)^rounds *
          ((2*extra+1)*((epochFactor e fan rounds extra bins)^t*initial.volume V)) :=
        Nat.mul_le_mul_left _ ((old.subdivide_volume _ _).trans (Nat.mul_le_mul_left _ ih))
      _ = _ := by rw [pow_succ]; unfold epochFactor; ring

/-- Raw histogram inputs include the K children of the currently processed
node. One remaining combining step already pays for this replication. Thus
there is a single geometric-growth power per epoch, including padded holes. -/
theorem joinedRows_le {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) {t T j : ℕ} (ht : t<T) (hj : j<rounds) :
    let old := epochRows e fan rounds extra seeds initial t
    let sub := combineRows e fan (seeds t) (old.subdivide extra) j
    (sub.parallel fan).volume V ≤ (epochFactor e fan rounds extra bins)^T * initial.volume V := by
  intro old sub
  let C := sewFactor e bins*fan
  let G := epochFactor e fan rounds extra bins
  have hp : 1 ≤ C := Nat.mul_pos (sewFactor_pos e bins) hf
  have hfan : fan ≤ C := Nat.le_mul_of_pos_left fan (sewFactor_pos e bins)
  have pow : fan*C^j ≤ C^rounds := (Nat.mul_le_mul_right _ hfan).trans
    ((by rw [←pow_succ']; exact Nat.pow_le_pow_right hp hj : C*C^j ≤ C^rounds))
  have oldcap := epochRows_le e hf rounds extra V bins seeds hs initial t
  have subcap := combineRows_le e hf V bins (seeds t) (hs t) (old.subdivide extra) j
  calc
    _ ≤ fan*(C^j*((2*extra+1)*(G^t*initial.volume V))) :=
      (sub.parallel_volume hf _).trans (Nat.mul_le_mul_left _ (subcap.trans (Nat.mul_le_mul_left _
        ((old.subdivide_volume _ _).trans (Nat.mul_le_mul_left _ oldcap)))))
    _ = (fan*C^j)*((2*extra+1)*(G^t*initial.volume V)) := by ring
    _ ≤ C^rounds*((2*extra+1)*(G^t*initial.volume V)) := Nat.mul_le_mul_right _ pow
    _ = G^(t+1)*initial.volume V := by rw [pow_succ']; dsimp [G,epochFactor,C]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (epochFactor_pos e hf _ _ _) ht)

/-- Across the whole tree, the number of nodes at a level cancels the
fan-in powers already included in each node's rectangle. All levels thus
carry just one full leaf multiplicity, including every padded hole. -/
theorem tree_level_volume {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) {t T j : ℕ} (ht : t<T) (hj : j<rounds) :
    let old := epochRows e fan rounds extra seeds initial t
    let sub := combineRows e fan (seeds t) (old.subdivide extra) j
    fan^(rounds*T-(rounds*t+j+1))*(sub.parallel fan).volume V ≤
      (epochFactor e fan rounds extra bins)^T * initial.volume V := by
  intro old sub
  let F := sewFactor e bins
  let P := 2*extra+1
  let G := epochFactor e fan rounds extra bins
  have hF : 1 ≤ F := sewFactor_pos e bins
  have hP : 1 ≤ P := by dsimp [P]; omega
  have hdepth : rounds*t+j+1 ≤ rounds*T := by
    have hm := Nat.mul_le_mul_left rounds ht
    rw [Nat.mul_succ] at hm
    omega
  have hleaf : fan^(rounds*T-(rounds*t+j+1)) * fan^(rounds*t+j+1) = fan^(rounds*T) := by
    rw [←pow_add,Nat.sub_add_cancel hdepth]
  have each : (sub.parallel fan).volume V ≤
      fan^(rounds*t+j+1)*(F^(rounds*t+j)*P^(t+1))*initial.volume V := by
    have oldcap := epochRows_le e hf rounds extra V bins seeds hs initial t
    have subcap := combineRows_le e hf V bins (seeds t) (hs t) (old.subdivide extra) j
    apply (sub.parallel_volume hf _).trans
    apply (Nat.mul_le_mul_left fan (subcap.trans (Nat.mul_le_mul_left _
      ((old.subdivide_volume _ _).trans (Nat.mul_le_mul_left _ oldcap))))).trans_eq
    dsimp only [G,epochFactor,F,P]
    simp only [mul_pow,pow_add,pow_mul,pow_one]
    ring
  have Fbound := Nat.pow_le_pow_right hF (show rounds*t+j ≤ rounds*T by omega)
  have Pbound := Nat.pow_le_pow_right hP ht
  calc
    _ ≤ fan^(rounds*T-(rounds*t+j+1))*(fan^(rounds*t+j+1)*(F^(rounds*t+j)*P^(t+1))*initial.volume V) :=
      Nat.mul_le_mul_left _ each
    _ = fan^(rounds*T)*(F^(rounds*t+j)*P^(t+1))*initial.volume V := by
      rw [←hleaf]; ring
    _ ≤ fan^(rounds*T)*(F^(rounds*T)*P^T)*initial.volume V :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul Fbound Pbound))
    _ = _ := by dsimp [epochFactor,F,P]; simp only [mul_pow,pow_mul]; ring

/-- Summing over every epoch and combining subround charges at most
the number of levels times the single terminal tree capacity. -/
theorem tree_volume {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) (T : ℕ) :
    (∑ tj : Fin T × Fin rounds,
      let old := epochRows e fan rounds extra seeds initial tj.1.val
      let sub := combineRows e fan (seeds tj.1.val) (old.subdivide extra) tj.2.val
      fan^(rounds*T-(rounds*tj.1.val+tj.2.val+1))*(sub.parallel fan).volume V) ≤
      T*rounds*((epochFactor e fan rounds extra bins)^T*initial.volume V) := by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
    Finset.sum_le_sum (s := Finset.univ) fun (tj : Fin T × Fin rounds) _ =>
      tree_level_volume e hf rounds extra V bins seeds hs initial tj.1.isLt tj.2.isLt

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI
end
