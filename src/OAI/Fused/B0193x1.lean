-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0193x0
import OAI.Fused.B0178x2

-- SOURCE OAI.Computability.BorderVNP.CellBoxCost
section
/-! # Actual private work of the factor, range and count-row scans

The scalar table is addressed by the original list of private wires. Bounds below separately
charge the number of table rows, the width of their keys, and the actual physical read addresses.
Repeated sites are charged exactly once for each visited copy and factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open private wordIs_nodes wordIs_bounded from OAI.Fused.B0193x0

/-- Bound both the arity of each key and the number of stored rows. -/
def Factor.TableBound (f : Factor) (M : ℕ) : Prop :=
  match f with
  | .truth ws rs | .sign ws rs => ws.length ≤ M ∧ rs.length ≤ M
  | .gadget ws rs => ws.length ≤ M ∧ rs.length ≤ M
  | .unary .. => True

/-- Bound the literal wire addresses consulted by a factor at a particular copy. -/
def Factor.ReadBound (f : Factor) (off copy A : ℕ) : Prop :=
  match f with
  | .truth ws _ | .sign ws _ | .gadget ws _ => ∀ w ∈ ws, off + w ≤ A
  | .unary w p => off + w ≤ A ∧ p.atBit copy 0 ≤ A

/-- Relocating the public use bit never changes table dimensions. -/
@[simp] theorem Factor.tableBound_shift (f : Factor) (aux M : ℕ) :
    (f.shift aux).TableBound M ↔ f.TableBound M := by cases f <;> rfl

/-- A bank prefix shifts the address bound of every original wire by its length. -/
theorem Factor.readBound_shift (f : Factor) (aux off copy A : ℕ) (h : f.ReadBound off copy A) :
    (f.shift aux).ReadBound (aux + off) copy (aux + A) := by
  cases f <;> simp only [Factor.shift, Factor.ReadBound, Port.atBit_shift, Nat.add_assoc,
    Nat.add_le_add_iff_left] at h ⊢ <;> exact h

/-- Uniform syntax-node bound for any pass, sign, range or gadget-ID test. -/
def factorNodeBound (M : ℕ) := (10*M+10)*(M+1)

private theorem rowTest_member {α : Type} (as : List NatExpr) (p : α → Bool) (rs : List α)
    (t : Term) (h : t ∈ rs.zipIdx.filterMap (fun z => if p z.1 then some (wordIs as z.2) else none)) :
    ∃ j, t = wordIs as j := by
  obtain ⟨z, _, hz⟩ := List.mem_filterMap.mp h
  split at hz
  · exact ⟨z.2, (Option.some.inj hz).symm⟩
  · contradiction

/-- Each selected row contributes at most one word equality and one disjunction node. -/
theorem rowTest_nodes_le {α : Type} (as : List NatExpr) (p : α → Bool) (rs : List α) :
    (rowTest as p rs).nodes ≤ rs.length*(10*as.length+2)+1 := by
  let ts := rs.zipIdx.filterMap fun z => if p z.1 then some (wordIs as z.2) else none
  have hlen : ts.length ≤ rs.length := by
    exact (List.length_filterMap_le ..).trans_eq (List.length_zipIdx ..)
  have hs := sum_map_le ts Term.nodes (10*as.length+1) (fun t ht => by
    obtain ⟨j,rfl⟩ := rowTest_member as p rs t ht
    rw [wordIs_nodes])
  change (Term.any ts).nodes ≤ _
  rw [Term.nodes_any]
  calc
    _ ≤ ts.length*(10*as.length+2)+1 := by rw [show 10*as.length+2 = 10*as.length+1+1 by omega, Nat.mul_succ]; omega
    _ ≤ _ := by gcongr

private theorem row_nodes {α : Type} (off : NatExpr) (ws : List ℕ) (p : α → Bool) (rs : List α)
    {M : ℕ} (h : ws.length ≤ M ∧ rs.length ≤ M) :
    (rowTest (tableWires off ws) p rs).nodes + 1 ≤ factorNodeBound M := by
  have hr := rowTest_nodes_le (tableWires off ws) p rs
  rw [show (tableWires off ws).length = ws.length by simp [tableWires]] at hr
  have hb := Nat.mul_le_mul h.2 (show 10*ws.length+2 ≤ 10*M+2 by omega)
  unfold factorNodeBound
  nlinarith

private theorem row_bounded {α : Type} (off : NatExpr) (ws : List ℕ) (p : α → Bool) (rs : List α)
    (e : List ℕ) {A : ℕ} (h : ∀ w ∈ ws, off.eval e + w ≤ A) :
    (rowTest (tableWires off ws) p rs).Bounded e A := by
  apply Term.bounded_any
  intro t ht
  obtain ⟨j,rfl⟩ := rowTest_member _ _ _ t ht
  apply wordIs_bounded
  intro a ha
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
  exact h _ hw

/-- Size of the positive-or-present factor test, including the unary-use equality. -/
theorem factorPass_nodes_le (off copy : NatExpr) (f : Factor) {M : ℕ} (h : f.TableBound M) :
    (factorPass off copy f).nodes ≤ factorNodeBound M := by
  cases f with
  | truth w r => exact (Nat.le_succ _).trans (row_nodes off w id r h)
  | sign w r | gadget w r => exact (Nat.le_succ _).trans (row_nodes off w (fun _ => true) r h)
  | unary w p => simp [factorPass, Term.nodes, factorNodeBound]; nlinarith

/-- Size of the sign parity test. -/
theorem factorSign_nodes_le (off : NatExpr) (f : Factor) {M : ℕ} (h : f.TableBound M) :
    (factorSign off f).nodes ≤ factorNodeBound M := by
  cases f with
  | sign w r => exact (Nat.le_succ _).trans (row_nodes off w id r h)
  | _ => change 1 ≤ (10*M+10)*(M+1); nlinarith

/-- Size of one gadget selector, used in every generated count candidate. -/
theorem factorSelect_nodes_le (off : NatExpr) (id : ℕ) (f : Factor) {M : ℕ} (h : f.TableBound M) :
    (factorSelect off id f).nodes ≤ factorNodeBound M := by
  cases f with
  | gadget w r => exact (Nat.le_succ _).trans (row_nodes off w (fun x => decide (x = id)) r h)
  | _ => change 1 ≤ (10*M+10)*(M+1); nlinarith

/-- Size of the test for an out-of-range identifier. -/
theorem rangeTerm_nodes_le (limit : ℕ) (off : NatExpr) (f : Factor) {M : ℕ} (h : f.TableBound M) :
    (rangeTerm limit off f).nodes ≤ factorNodeBound M := by
  cases f with
  | gadget w r => exact row_nodes off w (fun x => decide (limit ≤ x)) r h
  | _ => change 1 ≤ (10*M+10)*(M+1); nlinarith

/-- All reads of the factor-presence test are covered by its physical address bound. -/
theorem factorPass_bounded (off copy : NatExpr) (f : Factor) (e : List ℕ) {A : ℕ}
    (h : f.ReadBound (off.eval e) (copy.eval e) A) : (factorPass off copy f).Bounded e A := by
  cases f with
  | truth w r => exact row_bounded off w id r e h
  | sign w r | gadget w r => exact row_bounded off w (fun _ => true) r e h
  | unary w p => exact (Term.bounded_equal ..).mpr h

/-- All reads of a sign table occur at its original wires. -/
theorem factorSign_bounded (off copy : NatExpr) (f : Factor) (e : List ℕ) {A : ℕ}
    (h : f.ReadBound (off.eval e) (copy.eval e) A) : (factorSign off f).Bounded e A := by
  cases f with
  | sign w r => exact row_bounded off w id r e h
  | _ => trivial

/-- The gadget-ID test is bounded even for a missing or out-of-range table row. -/
theorem factorSelect_bounded (off copy : NatExpr) (id : ℕ) (f : Factor) (e : List ℕ) {A : ℕ}
    (h : f.ReadBound (off.eval e) (copy.eval e) A) : (factorSelect off id f).Bounded e A := by
  cases f with
  | gadget w r => exact row_bounded off w (fun x => decide (x = id)) r e h
  | _ => trivial

/-- The range test inspects only its actual private table wires. -/
theorem rangeTerm_bounded (limit : ℕ) (off copy : NatExpr) (f : Factor) (e : List ℕ) {A : ℕ}
    (h : f.ReadBound (off.eval e) (copy.eval e) A) : (rangeTerm limit off f).Bounded e A := by
  cases f with
  | gadget w r => exact row_bounded off w (fun x => decide (limit ≤ x)) r e h
  | _ => trivial

/-- One sign update costs the same five-symbol opcode as a guard. -/
theorem Term.work_sign_le (t : Term) (e : List ℕ) {A N : ℕ} (hA : t.Bounded e A) (hN : t.nodes ≤ N) :
    work t.sign e ≤ guardCost A N := by
  have hw := t.work_guard_le e hA hN
  simpa only [sign, guard, work_seq, work_fixed, guardCost, Op.bits, List.length_cons, List.length_nil] using hw

/-- One box contributes its copy multiplicity times its one-copy row count. The
per-row hypothesis can use both the occurring factor and its absolute row number. -/
theorem BoxBlock.fragment_work_le (b : BoxBlock) (start : ℕ) (body : FactorBody) (e : List ℕ) (C : ℕ)
    (h : ∀ f j off i env, (⟨f, off.eval env, i.eval env⟩ : Occurrence) ∈ b.visits →
      j.eval env < start + b.visits.length → work (body f j off i) env ≤ C) :
    work (b.fragment start body) e ≤ b.visits.length*C := by
  rw [BoxBlock.length_visits, Nat.mul_assoc]
  apply work_loop_le
  intro i hi
  change i < b.copies at hi
  rw [work_sequence]
  simp only [List.map_map]
  apply (sum_map_le b.factors.zipIdx _ C ?_).trans_eq (by simp)
  intro z hz
  have hi' := List.mem_zipIdx_iff_getElem?.mp hz
  have hzlt : z.2 < b.factors.length := by
    by_contra! hh
    simp [List.getElem?_eq_none_iff.mpr hh] at hi'
  have hzmem : z.1 ∈ b.factors := List.mem_of_getElem? hi'
  apply h
  · exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨z.1,hzmem,rfl⟩⟩
  · simp only [NatExpr.eval, List.getD_cons_zero, BoxBlock.length_visits]
    have hu : (i+1)*b.factors.length ≤ b.copies*b.factors.length := by gcongr; omega
    rw [Nat.succ_mul] at hu
    omega

/-- Aggregate any uniform per-occurrence work bound over the compact repeated-box sweep. -/
theorem sweep_work_le (body : FactorBody) (bs : List BoxBlock) (start : ℕ) (e : List ℕ) (C : ℕ)
    (h : ∀ f j off i env, (⟨f, off.eval env, i.eval env⟩ : Occurrence) ∈ bs.flatMap BoxBlock.visits →
      j.eval env < start + (bs.flatMap BoxBlock.visits).length → work (body f j off i) env ≤ C) :
    work (sweep body bs start) e ≤ (bs.flatMap BoxBlock.visits).length*C := by
  induction bs generalizing start with
  | nil => simp [sweep, work, Stmt.expand, stream]
  | cons b bs ih =>
    rw [sweep, work_seq, List.flatMap_cons, List.length_append, Nat.add_mul]
    apply Nat.add_le_add
    · apply b.fragment_work_le
      intro f j off i env hz hj
      apply h _ _ _ _ _ (List.mem_append_left _ hz)
      simp only [List.flatMap_cons, List.length_append]; omega
    · apply ih
      intro f j off i env hz hj
      apply h _ _ _ _ _ (List.mem_append_right _ hz)
      simp only [List.flatMap_cons, List.length_append, BoxBlock.length_visits]
      omega

/-- Bound a directory sweep by the privately expanded number of visited factors. -/
theorem Directory.sweep_work_le (D : Directory) (body : FactorBody) (e : List ℕ) (C : ℕ)
    (h : ∀ f j off i env, (⟨f, off.eval env, i.eval env⟩ : Occurrence) ∈ D.occurrences →
      j.eval env < D.visitCount → work (body f j off i) env ≤ C) :
    work (sweep body D.blocks 0) e ≤ D.visitCount*C := by
  rw [D.visitCount_eq, ← D.blocks_visits]
  apply BorderVNP.CellSparse.sweep_work_le
  simpa only [D.blocks_visits, Nat.zero_add, D.visitCount_eq] using h

/-- Physical span and table dimensions for every occurrence, prior to adding a scratch bank. -/
def Directory.BoxBounds (D : Directory) (M A : ℕ) : Prop :=
  ∀ o ∈ D.occurrences, o.factor.TableBound M ∧ o.factor.ReadBound o.offset o.copy A

/-- Expanded work of the sign/presence scan, charging both tests on each row. -/
theorem factorSweep_work_le (D : Directory) (aux : ℕ) (e : List ℕ) {M A : ℕ} (h : D.BoxBounds M A) :
    work (sweep (factorBody aux) D.blocks 0) e ≤ D.visitCount*(2*guardCost (aux+A) (factorNodeBound M)) := by
  apply D.sweep_work_le
  intro f j off i env hz _
  obtain ⟨ht,hr⟩ := h _ hz
  have hA := f.readBound_shift aux _ _ _ hr
  have hM := (f.tableBound_shift aux M).mpr ht
  let physical := NatExpr.add (.lit aux) off
  have h₁ := Term.work_guard_le _ env (factorPass_bounded physical i (f.shift aux) env hA)
    (factorPass_nodes_le physical i (f.shift aux) hM)
  have h₂ := Term.work_sign_le _ env (factorSign_bounded physical i (f.shift aux) env hA)
    (factorSign_nodes_le physical (f.shift aux) hM)
  rw [factorBody, work_seq]
  change _ ≤ 2*guardCost (aux+A) (factorNodeBound M)
  exact (Nat.add_le_add h₁ h₂).trans_eq (by simp [two_mul, guardCost])

/-- Expanded work of all gadget range checks. -/
theorem Directory.rangeGuard_work_le (D : Directory) (e : List ℕ) {M A : ℕ} (h : D.BoxBounds M A) :
    work D.rangeGuard e ≤ D.visitCount*guardCost A (factorNodeBound M) := by
  apply D.sweep_work_le
  intro f j off i env hz _
  obtain ⟨ht,hr⟩ := h _ hz
  exact Term.work_guard_le _ _ (rangeTerm_bounded _ off i f env hr) (rangeTerm_nodes_le _ off f ht)

/-- All candidate prefix flags and gadget selectors are charged for every original row. -/
theorem Gadget.steps_work_le (D : Directory) (cap aux id : ℕ) (e : List ℕ) {M A : ℕ}
    (h : D.BoxBounds M A)
    (ha : ∀ i ≤ D.visitCount, ∀ k ≤ cap, Prefix.address 0 cap i k ≤ aux + A) :
    work (sweep (stepBody cap aux id) D.blocks 0) e ≤
      D.visitCount*((cap+1)*guardCost (aux+A) (4*factorNodeBound M+19)) := by
  apply D.sweep_work_le
  intro f j off i env hz hj
  obtain ⟨ht,hr⟩ := h _ hz
  let physical := NatExpr.add (.lit aux) off
  have hn := factorSelect_nodes_le physical id (f.shift aux) ((f.tableBound_shift aux M).mpr ht)
  apply Prefix.stepGen_work_le _ _ _ _ _ _ _
  · exact factorSelect_bounded physical i id (f.shift aux) env (f.readBound_shift aux _ _ _ hr)
  · dsimp only [physical] at hn
    omega
  · exact fun k hk => ⟨ha _ hj.le k hk, ha _ hj k hk⟩

/-- Physical interpreter clock of the signed scan, including terminal dispatch. -/
theorem factorSweep_budget_le (D : Directory) (aux : ℕ) (e : List ℕ) {M A : ℕ} (h : D.BoxBounds M A) :
    budget ((sweep (factorBody aux) D.blocks 0).expand e) ≤
      5*(D.visitCount*(2*guardCost (aux+A) (factorNodeBound M)))+2 :=
  (budget_le _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (factorSweep_work_le D aux e h)) _)

/-- Physical interpreter clock of the range scan, including terminal dispatch. -/
theorem Directory.rangeGuard_budget_le (D : Directory) (e : List ℕ) {M A : ℕ} (h : D.BoxBounds M A) :
    budget (D.rangeGuard.expand e) ≤ 5*(D.visitCount*guardCost A (factorNodeBound M))+2 :=
  (budget_le _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (D.rangeGuard_work_le e h)) _)

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellAuxSlabs
section
/-!
# Disjoint exhaustive auxiliary flag storage

A cell puts the finite flag slabs consecutively at the top of its value stack.
The row-major equivalence occupies exactly the sum of the slab sizes. Every
guessed bit belongs to a checked slab, including when some slab sizes vanish.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.AuxSlabs

variable {n : ℕ}

/-- Starting stack offset of a slab, after all preceding slabs in row order. -/
def offset (size : Fin n → ℕ) (r : Fin n) : ℕ :=
  ∑ i : Fin r.val, size (Fin.castLE r.isLt.le i)

/-- The slab view of a single full physical flag vector. -/
def view (size : Fin n → ℕ) (x : Fin (∑ r, size r) → Bool) (r : Fin n) (i : Fin (size r)) : Bool :=
  x (finSigmaFinEquiv ⟨r,i⟩)

/-- Pack all prescribed slab values into the unique physical bit vector. -/
def pack (size : Fin n → ℕ) (values : ∀ r, Fin (size r) → Bool) (k : Fin (∑ r, size r)) : Bool :=
  let q := (finSigmaFinEquiv (n := size)).symm k
  values q.1 q.2

/-- Natural-address reads from the prepended physical stack agree with the slab view. -/
theorem lookup_slab (size : Fin n → ℕ) (x : Fin (∑ r, size r) → Bool) (tail : List Bool)
    (r : Fin n) (i : Fin (size r)) :
    lookup (List.ofFn x ++ tail) (offset size r + i.val) = view size x r i := by
  rw [show offset size r + i.val = (finSigmaFinEquiv (n := size) ⟨r,i⟩).val from
    (finSigmaFinEquiv_apply (n := size) ⟨r,i⟩).symm]
  exact lookup_prefix x tail _

/-- All rows of the packed vector return exactly their stipulated flags. -/
theorem view_pack (size : Fin n → ℕ) (values : ∀ r, Fin (size r) → Bool) (r : Fin n) :
    view size (pack size values) r = values r := by
  funext i
  exact congrArg (fun (q : Σ r, Fin (size r)) => values q.1 q.2)
    ((finSigmaFinEquiv (n := size)).symm_apply_apply ⟨r, i⟩)

/-- Checking every slab fixes the entire vector, with no unexamined padding slots. -/
theorem valid_iff (size : Fin n → ℕ) (canonical : ∀ r, Fin (size r) → Bool)
    (valid : Fin n → Prop) (check : ∀ r, (Fin (size r) → Bool) → Prop)
    (hcheck : ∀ r y, check r y ↔ valid r ∧ y = canonical r)
    (x : Fin (∑ r, size r) → Bool) :
    (∀ r, check r (view size x r)) ↔ (∀ r, valid r) ∧ x = pack size canonical := by
  constructor
  · intro h
    refine ⟨fun r => ((hcheck r _).1 (h r)).1, ?_⟩
    funext k
    obtain ⟨⟨r,i⟩, rfl⟩ := (finSigmaFinEquiv (n := size)).surjective k
    change view size x r i = view size (pack size canonical) r i
    rw [view_pack, ((hcheck r _).1 (h r)).2]
  · rintro ⟨h, rfl⟩ r
    exact (hcheck r _).2 ⟨h r, view_pack size canonical r⟩

open scoped Classical in
/-- The signed (or more general additive) sum over all slab guesses retains
one continuation value exactly when every original row is valid. -/
theorem sum_checked {M : Type*} [AddCommMonoid M] (size : Fin n → ℕ)
    (canonical : ∀ r, Fin (size r) → Bool) (valid : Fin n → Prop)
    (check : ∀ r, (Fin (size r) → Bool) → Prop)
    (hcheck : ∀ r y, check r y ↔ valid r ∧ y = canonical r)
    (weight : (Fin (∑ r, size r) → Bool) → M) :
    (∑ x, if ∀ r, check r (view size x r) then weight x else 0) =
      if ∀ r, valid r then weight (pack size canonical) else 0 := by
  classical
  by_cases h : ∀ r, valid r <;> simp [valid_iff size canonical valid check hcheck, h]

end CellSparse.AuxSlabs

namespace CellMacro

open scoped Classical

/-- Execute the actual guesses, checker, and deterministic flag disposal before
an arbitrary signed continuation. A forced vector contributes exactly once. -/
theorem value_uniqueBlock (n : ℕ) (canonical : Fin n → Bool) (test : Prop) (check : List Op)
    (ops : List Op) (f : Flags) (bank : List Bool)
    (hcheck : ∀ (x : Fin n → Bool) (tail : List Op),
      value (check ++ tail) f (List.ofFn x ++ bank) =
        value tail ⟨f.ok && decide (test ∧ x = canonical), f.minus⟩ (List.ofFn x ++ bank)) :
    value (List.replicate n .guess ++ check ++ discardBlock n ++ ops) f bank =
      if test then value ops f bank else 0 := by
  classical
  simp only [List.append_assoc]
  rw [value_guessBlock]
  have step (x : Fin n → Bool) :
      value (check ++ (discardBlock n ++ ops)) f (List.ofFn x ++ bank) =
        if test ∧ x = canonical then value ops f bank else 0 := by
    rw [hcheck]
    have hd := value_discardBlock (List.ofFn x) bank ops
      (⟨f.ok && decide (test ∧ x = canonical), f.minus⟩ : Flags)
    rw [List.length_ofFn] at hd
    rw [hd]
    by_cases h : test ∧ x = canonical
    · cases f
      simp [h]
    · simp [h, value_failed]
  simp_rw [step]
  by_cases h : test <;> simp [h]

/-- Sum over the actual internal wire guesses, followed by the exhaustive auxiliary
flag block. A successful continuation sees the original wire bank and its supplied
external suffix. Every rejected wire assignment contributes zero. -/
theorem value_wireAndAux (wires aux : ℕ)
    (canonical : (Fin wires → Bool) → Fin aux → Bool) (test : (Fin wires → Bool) → Prop)
    (check ops : List Op) (f : Flags) (external : List Bool)
    (hcheck : ∀ (w : Fin wires → Bool) (x : Fin aux → Bool) (tail : List Op),
      value (check ++ tail) f (List.ofFn x ++ (List.ofFn w ++ external)) =
        value tail ⟨f.ok && decide (test w ∧ x = canonical w), f.minus⟩
          (List.ofFn x ++ (List.ofFn w ++ external))) :
    value (List.replicate wires .guess ++ (List.replicate aux .guess ++ check ++ discardBlock aux ++ ops))
        f external =
      ∑ w, if test w then value ops f (List.ofFn w ++ external) else 0 := by
  rw [value_guessBlock]
  exact Finset.sum_congr rfl fun w _ =>
    value_uniqueBlock aux (canonical w) (test w) check ops f (List.ofFn w ++ external) (hcheck w)

end CellMacro

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileAux
section
/-!
# Exact summation of a profile checker's private guesses

The flag cube of each term occupies every address in its finite physical
slab. Its bits are forced by the selector word. The profile program can
therefore guess the entire slab, run its actual NAND guards, discard the
flags and continue, with signed multiplicity one on valid data.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open scoped Classical
open CellMacro (Op)

/-- Row-major address of each private prefix flag. This is a bijection
onto the entire allocated contiguous auxiliary block. -/
def flagIndex (copies terms : ℕ) :
    (Fin terms × Fin (copies+1) × Fin (copies+1)) ≃ Fin (auxSize copies terms) :=
  ((Equiv.refl (Fin terms)).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- The physical address used by the checker is its slab base plus the
numeric row-major index, with the candidate count varying fastest. -/
theorem flagAddress (base copies terms : ℕ) (t : Fin terms) (i k : Fin (copies+1)) :
    Prefix.address (termBase base copies t) copies i k =
      base + (flagIndex copies terms (t, i, k)).val := by
  change base + t.val * ((copies + 1) * (copies + 1)) + i.val * (copies + 1) + k.val =
    base + (k.val + (copies + 1) * i.val + ((copies + 1) * (copies + 1)) * t.val)
  ring

/-- The single physical vector of all true prefix-count flags. -/
def canonicalAux (bank : ℕ → Bool) (copies terms : ℕ) (s : Port) (w : ℕ)
    (q : Fin (auxSize copies terms)) : Bool :=
  let z := (flagIndex copies terms).symm q
  decide (earlier bank s w z.1.val z.2.1.val = z.2.2.val)

/-- Each addressed bit in the canonical auxiliary word equals the corresponding flag. -/
theorem canonicalAux_at (bank : ℕ → Bool) (copies terms : ℕ) (s : Port) (w : ℕ)
    (t : Fin terms) (i k : Fin (copies+1)) :
    canonicalAux bank copies terms s w (flagIndex copies terms (t,i,k)) =
      decide (earlier bank s w t i = k) := by
  unfold canonicalAux
  rw [Equiv.symm_apply_apply]

/-- Characterization for a slab at any offset, including a profile row
embedded between other profile or gadget-count rows. -/
theorem accept_iff_aux (dataBank physical : ℕ → Bool) (base copies : ℕ) (s : Port) (w : ℕ)
    (hist : List ℕ) (routes : List Route) (x : Fin (auxSize copies hist.length) → Bool)
    (hx : ∀ q, physical (base + q.val) = x q) :
    Accept dataBank copies s w hist routes (bankFlags physical base copies) ↔
      profileValid dataBank copies s w hist routes ∧ x = canonicalAux dataBank copies hist.length s w := by
  have hg (t : Fin hist.length) (i k : Fin (copies+1)) :
      bankFlags physical base copies t i k = x (flagIndex copies hist.length (t,i,k)) := by
    rw [bankFlags, flagAddress base copies hist.length t i k, hx]
  rw [accept_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h
    funext q
    obtain ⟨⟨t,i,k⟩, rfl⟩ := (flagIndex copies hist.length).surjective q
    rw [canonicalAux_at, ← hg]
    exact h t t.isLt i (Nat.le_of_lt_succ i.isLt) k (Nat.le_of_lt_succ k.isLt)
  · rintro rfl t ht i hi k hk
    let t' : Fin hist.length := ⟨t, ht⟩
    let i' : Fin (copies+1) := ⟨i, Nat.lt_succ_of_le hi⟩
    let k' : Fin (copies+1) := ⟨k, Nat.lt_succ_of_le hk⟩
    exact (hg t' i' k').trans (canonicalAux_at ..)

/-- The checker sees the untouched original assignment after the prepended
slab and reads the guessed vector at its row-major addresses. -/
theorem accept_stack_iff (copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) (v : List Bool) (x : Fin (auxSize copies hist.length) → Bool) :
    Accept (data (auxSize copies hist.length) (lookup (List.ofFn x ++ v))) copies s w hist routes
        (bankFlags (lookup (List.ofFn x ++ v)) 0 copies) ↔
      profileValid (lookup v) copies s w hist routes ∧ x = canonicalAux (lookup v) copies hist.length s w := by
  have hd : data (auxSize copies hist.length) (lookup (List.ofFn x ++ v)) = lookup v :=
    funext (lookup_after_prefix x v)
  rw [hd]
  apply accept_iff_aux
  intro q
  rw [Nat.zero_add, lookup_prefix]

/-- The genuine signed machine value of the guessed block and compiled
profile guard, followed by a deterministic disposal and an arbitrary
continuation on the original wire bank. -/
theorem value_profileAux (copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (routes : List Route)
    (env : List ℕ) (ops : List Op) (f : CellMacro.Flags) (v : List Bool) :
    let n := auxSize copies hist.length
    CellMacro.value (List.replicate n .guess ++ (profileGen 0 n copies s w hist routes).expand env ++
      CellMacro.discardBlock n ++ ops) f v =
      if profileValid (lookup v) copies s w hist routes then CellMacro.value ops f v else 0 := by
  let n := auxSize copies hist.length
  apply CellMacro.value_uniqueBlock n (canonicalAux (lookup v) copies hist.length s w)
  intro x tail
  have hc := profileGen_checks 0 n copies s w hist routes env tail f (List.ofFn x ++ v)
  simpa only [n, accept_stack_iff] using hc

end CellSparse.Profile

end BorderVNP
end Computability
end OAI
end
