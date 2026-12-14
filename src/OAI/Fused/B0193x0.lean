-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0178x2
import Mathlib.Tactic.GCongr
import OAI.Fused.B0022
import Mathlib.Data.Nat.BinaryRec

-- SOURCE OAI.Computability.BorderVNP.CellProfileCounts
section
/-!
# Prefix flags certify a histogram and the ranks on every routed cable

For each selector term the auxiliary rectangle records its count before each copy.
The final row certifies the advertised histogram, and the row at the source copy
gives its index on the compact cable. The selector and all lane bits stay fixed
when these auxiliary flags are guessed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix

/-- Private Boolean flags indexed by term, prefix length and candidate occurrence count. -/
abbrev Flags := ℕ → ℕ → ℕ → Bool

/-- Size of the allocated flag block. -/
def auxSize (copies terms : ℕ) := terms * ((copies+1)*(copies+1))

/-- Row-major origin for one term's private prefix table. -/
def termBase (base copies term : ℕ) := base + term * ((copies+1)*(copies+1))

/-- The labelled bit table viewed inside the physical value stack. -/
def bankFlags (bank : ℕ → Bool) (base copies : ℕ) : Flags := fun t i k =>
  bank (address (termBase base copies t) copies i k)

/-- Match sequence for a single label in the fixed selector word. -/
def selects (bank : ℕ → Bool) (s : Port) (w t i : ℕ) := decide (label bank s w i = t)

/-- Prefix flags count exactly the strict predecessors used in the manuscript's route. -/
theorem count_matches (bank : ℕ → Bool) (s : Port) (w t i : ℕ) :
    count (selects bank s w t) i = earlier bank s w t i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [count, ih]
    by_cases h : t = label bank s w i <;> simp [earlier, List.range_succ, selects, h, eq_comm]

/-- Initialization, transitions and final value for an advertised term count. -/
def CountCheck (bank : ℕ → Bool) (copies : ℕ) (s : Port) (w t advertised : ℕ)
    (flags : Flags) : Prop :=
  Valid copies copies (selects bank s w t) (flags t) ∧
    advertised ≤ copies ∧ flags t copies advertised = true

/-- A selected copy uses the unique active prefix-count flag to compare its
original and compact cable lanes. -/
def RouteCheck (bank : ℕ → Bool) (copies : ℕ) (s : Port) (w terms : ℕ) (flags : Flags) (r : Route) : Prop :=
  r.term < terms ∧ ∀ i < copies, ∀ k ≤ copies, ∀ lane < r.lanes,
    label bank s w i = r.term → flags r.term i k = true →
      bank (r.original.atBit i lane) = bank (r.compact.atBit k lane)

/-- Denotation of the compiled checker, including its auxiliary flags. -/
def Accept (bank : ℕ → Bool) (copies : ℕ) (s : Port) (w : ℕ)
    (hist : List ℕ) (routes : List Route) (flags : Flags) : Prop :=
  (∀ i < copies, label bank s w i < hist.length) ∧
  (∀ t : Fin hist.length, CountCheck bank copies s w t.val hist[t] flags) ∧
  ∀ r ∈ routes, RouteCheck bank copies s w hist.length flags r

/-- Every flag of a passing checker is the Boolean equality to the exact occurrence
rank. The remaining constraints are precisely the original sparse profile semantics. -/
theorem accept_iff (bank : ℕ → Bool) (copies : ℕ) (s : Port) (w : ℕ)
    (hist : List ℕ) (routes : List Route) (flags : Flags) :
    Accept bank copies s w hist routes flags ↔
      profileValid bank copies s w hist routes ∧
      ∀ t < hist.length, ∀ i ≤ copies, ∀ k ≤ copies,
        flags t i k = decide (earlier bank s w t i = k) := by
  constructor
  · rintro ⟨hr,hc,hl⟩
    have correct (t : ℕ) (ht : t < hist.length) (i : ℕ) (hi : i ≤ copies) (k : ℕ) (hk : k ≤ copies) :
        flags t i k = decide (earlier bank s w t i = k) := by
      simpa only [count_matches] using (valid_iff copies copies _ _).mp (hc ⟨t,ht⟩).1 i hi k hk
    refine ⟨⟨hr,?_,?_⟩,correct⟩
    · intro t
      have hh := (hc t).2.2
      rw [correct _ t.isLt _ le_rfl _ (hc t).2.1, decide_eq_true_eq] at hh
      exact hh
    · intro r hm
      have h := hl r hm
      refine ⟨h.1,?_⟩
      intro i hi hm lane hl
      have hk : earlier bank s w r.term i ≤ copies :=
        (count_matches bank s w r.term i) ▸ (count_le _ i).trans hi.le
      exact h.2 i hi _ hk lane hl hm (by rw [correct _ h.1 _ hi.le _ hk]; simp)
  · rintro ⟨⟨hr,hc,hl⟩,correct⟩
    refine ⟨hr,?_,?_⟩
    · intro t
      have hk : hist[t] ≤ copies := by
        rw [← hc t, ← count_matches]; exact count_le _ _
      refine ⟨(valid_iff ..).mpr ?_, hk, ?_⟩
      · intro i hi k hk
        rw [count_matches]; exact correct _ t.isLt _ hi _ hk
      · rw [correct _ t.isLt _ le_rfl _ hk, hc t]; simp
    · intro r hm
      have h := hl r hm
      refine ⟨h.1, ?_⟩
      intro i hi k hk lane hLane hs hflag
      rw [correct _ h.1 _ hi.le _ hk,decide_eq_true_eq] at hflag
      rw [← hflag]
      exact h.2 _ hi hs _ hLane

/-- Zero-extended lookup of the finite private flag cube. -/
def get {terms copies : ℕ} (f : Fin terms → Fin (copies+1) → Fin (copies+1) → Bool) : Flags :=
  fun t i k => if ht : t < terms then getFlags (f ⟨t,ht⟩) i k else false

/-- A fixed data bank has exactly one satisfying choice of the private flags precisely
when the original profile is valid. Every finite flag position is forced. -/
theorem existsUnique_accept_iff (bank : ℕ → Bool) (copies : ℕ) (s : Port) (w : ℕ)
    (hist : List ℕ) (routes : List Route) :
    (∃! f : Fin hist.length → Fin (copies+1) → Fin (copies+1) → Bool,
      Accept bank copies s w hist routes (get f)) ↔ profileValid bank copies s w hist routes := by
  constructor
  · rintro ⟨f,h,_⟩
    exact ((accept_iff ..).mp h).1
  · intro h
    refine ⟨fun t i k => decide (earlier bank s w t i = k), (accept_iff ..).mpr ⟨h,?_⟩, ?_⟩
    · intro t ht i hi k hk; simp [get,getFlags,ht,hi,hk]
    · intro f hf; funext t i k
      have hi : i.val ≤ copies := by omega
      have hk : k.val ≤ copies := by omega
      simpa [get,getFlags,t.isLt,hi,hk] using ((accept_iff ..).mp hf).2 t t.isLt i hi k hk

end CellSparse.Profile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileGenerator
section
/-!
# The compiled private profile checker

The loops use original copy order, candidate count order, and lane order. Original
data wires start after the auxiliary prefix, and rank flags select the precise
destination copy. The program stores each copy-loop body once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix
open scoped Classical

/-- Conjunctive compiled test for a proposition about an immutable value bank. -/
def Tests (s : Stmt) (e : List ℕ) (P : (ℕ → Bool) → Prop) : Prop :=
  Checks s e fun bank => decide (P bank)

private theorem tests_congr {s : Stmt} {e : List ℕ} {p q : (ℕ → Bool) → Prop}
    (h : Tests s e p) (he : ∀ b, p b ↔ q b) : Tests s e q :=
  checks_congr h (fun bank => by simp only [he bank])

private theorem tests_term (a : Term) (e : List ℕ) (P : (ℕ → Bool) → Prop)
    (h : ∀ b, a.eval e b = true ↔ P b) : Tests a.guard e P :=
  checks_congr (term_checks a e) (fun b => Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact h b))

private theorem tests_loop (n : ℕ) (s : Stmt) (e : List ℕ) (P : ℕ → (ℕ → Bool) → Prop)
    (h : ∀ i < n, Tests s (i::e) (P i)) :
    Tests (.loop (.lit n) s) e (fun b => ∀ i < n, P i b) :=
  checks_congr (loop_checks (.lit n) s e (fun i b => decide (P i b)) h)
    (fun b => Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq,NatExpr.eval]))

private theorem tests_seq {a b : Stmt} {e : List ℕ} {P Q : (ℕ → Bool) → Prop}
    (h : Tests a e P) (j : Tests b e Q) : Tests (.seq a b) e (fun v => P v ∧ Q v) :=
  checks_congr (seq_checks h j) fun v => by simp

private theorem tests_list {α : Type*} (xs : List α) (s : α → Stmt) (e : List ℕ)
    (P : α → (ℕ → Bool) → Prop) (h : ∀ x ∈ xs, Tests (s x) e (P x)) :
    Tests (sequence (xs.map s)) e (fun b => ∀ x ∈ xs, P x b) :=
  checks_congr (sequence_checks xs s e (fun x b => decide (P x b)) h)
    (fun b => Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true,decide_eq_true_eq]))

/-- Data-bank lookup after the separately guessed auxiliary prefix. -/
def data (off : ℕ) (b : ℕ → Bool) : ℕ → Bool := fun j => b (off+j)

/-- Physical address expression for one original port after the auxiliary prefix. -/
def portExpr (off : ℕ) (p : Port) (i k : NatExpr) := NatExpr.add (.lit off) (p.expr i k)

/-- The selector match test reads its little-endian lanes and checks even the high
bits of the constant term code. -/
def selectTerm (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) : Term :=
  wordIs ((List.range w).map fun k => portExpr off p i (.lit k)) t

private theorem word_shift (bank : ℕ → Bool) (off : ℕ) (js : List ℕ) :
    word bank (js.map (off+·)) = word (data off bank) js := by
  induction js with
  | nil => rfl
  | cons j js ih => cases h : bank (off+j) <;> simp [word,data,ih,h]

/-- Interpreting the match predicate is equality to the true selector label. -/
theorem selectTerm_correct (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) (e : List ℕ) (b : ℕ → Bool) :
    (selectTerm off p w t i).eval e b = true ↔ label (data off b) p w (i.eval e) = t := by
  rw [selectTerm,wordIs_correct,label,← word_shift]
  simp [Port.lanes,List.map_map,Function.comp_def,portExpr,NatExpr.eval]

/-- Every copy's selector must name one of the actual terms. -/
def rangeGen (off copies : ℕ) (s : Port) (w terms : ℕ) : Stmt :=
  .loop (.lit copies) ((Term.any ((List.range terms).map fun t => selectTerm off s w t (.index 0))).guard)

private theorem rangeGen_checks (off copies : ℕ) (s : Port) (w terms : ℕ) (e : List ℕ) :
    Tests (rangeGen off copies s w terms) e (fun b => ∀ i < copies, label (data off b) s w i < terms) := by
  apply tests_loop
  intro i _
  apply tests_term
  intro b
  simp only [Term.eval_any, List.any_eq_true, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩, hm⟩
    have he := (selectTerm_correct ..).mp hm
    change label (data off b) s w i = t at he
    omega
  · intro h
    refine ⟨_, ⟨label (data off b) s w i,h,rfl⟩, (selectTerm_correct ..).mpr rfl⟩

/-- Generate one auxiliary prefix table and check its final count. An advertised
count beyond the table cap fails immediately. -/
def termGen (base off copies : ℕ) (s : Port) (w t advertised : ℕ) : Stmt :=
  let origin := termBase base copies t
  .seq (generator origin copies copies (selectTerm off s w t))
    ((if advertised ≤ copies then flagTerm origin copies (.lit copies) (.lit advertised) else .lit false).guard)

private theorem termGen_checks (base off copies : ℕ) (s : Port) (w t advertised : ℕ) (e : List ℕ) :
    Tests (termGen base off copies s w t advertised) e
      (fun b => CountCheck (data off b) copies s w t advertised (bankFlags b base copies)) := by
  apply tests_seq
  · apply generator_checks
    intro bank i
    apply Bool.eq_iff_iff.mpr
    rw [selectTerm_correct, selects, decide_eq_true_eq]
    rfl
  · apply tests_term
    intro b
    by_cases h : advertised ≤ copies <;> simp [h,Term.eval,flagTerm,address,bankFlags,NatExpr.eval]

/-- The one-lane comparison conditional on the selector and its active rank. -/
def laneTest (base off copies : ℕ) (s : Port) (w : ℕ) (r : Route) : Term :=
  let i := NatExpr.index 2
  let k := NatExpr.index 1
  let lane := NatExpr.index 0
  let enabled := (selectTerm off s w r.term i).and (flagTerm (termBase base copies r.term) copies i k)
  enabled.implies ((Term.wire (portExpr off r.original i lane)).equal (.wire (portExpr off r.compact k lane)))

/-- One route record checks each occupied rank/copy pair using the forced flag
at the strictly earlier prefix. Lane comparisons are separate instructions. -/
def routeGen (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) : Stmt :=
  .seq ((Term.lit (decide (r.term < terms))).guard) (.loop (.lit copies)
    (.loop (.lit (copies+1)) (.loop (.lit r.lanes) (laneTest base off copies s w r).guard)))

private theorem implies_eval (a b : Term) (e : List ℕ) (v : ℕ → Bool) :
    (a.implies b).eval e v = true ↔ (a.eval e v = true → b.eval e v = true) := by
  cases ha : a.eval e v <;> simp [Term.implies,Term.eval,ha]

private theorem routeGen_checks (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) (e : List ℕ) :
    Tests (routeGen base off copies s w terms r) e
      (fun b => RouteCheck (data off b) copies s w terms (bankFlags b base copies) r) := by
  apply tests_seq
  · apply tests_term; intro b; simp [Term.eval]
  · apply tests_congr (tests_loop copies _ e (fun i b => ∀ k < copies+1, ∀ l < r.lanes,
      label (data off b) s w i = r.term → bankFlags b base copies r.term i k = true →
        data off b (r.original.atBit i l) = data off b (r.compact.atBit k l)) ?_)
    · intro b; simp only [Nat.lt_succ_iff]
    · intro i _
      apply tests_loop
      intro k _
      apply tests_loop
      intro l _
      apply tests_term
      intro b
      simp only [laneTest,implies_eval,Term.eval, Bool.and_eq_true, selectTerm_correct, Term.eval_equal,
        decide_eq_true_eq, eval_flagTerm, portExpr, Port.eval_expr, NatExpr.eval, List.getD_cons_zero,
        List.getD_cons_succ, bankFlags, data, and_imp]

/-- Full compact descriptor for the private profile tests. -/
def profileGen (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (routes : List Route) : Stmt :=
  .seq (rangeGen off copies s w hist.length) (.seq
    (sequence (hist.zipIdx.map fun p => termGen base off copies s w p.2 p.1))
    (sequence (routes.map (routeGen base off copies s w hist.length))))

/-- The compact generator checks all and only the profile constraints, including
the uniquely forced private count flags, and preserves the bank for its continuation. -/
theorem profileGen_checks (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) (e : List ℕ) :
    Tests (profileGen base off copies s w hist routes) e
      (fun b => Accept (data off b) copies s w hist routes (bankFlags b base copies)) := by
  apply tests_seq (rangeGen_checks off copies s w hist.length e)
  apply tests_seq
  · apply tests_congr (tests_list hist.zipIdx (fun p => termGen base off copies s w p.2 p.1) e
      (fun p b => CountCheck (data off b) copies s w p.2 p.1 (bankFlags b base copies))
      (fun p _ => termGen_checks base off copies s w p.2 p.1 e))
    intro b
    constructor
    · intro h t
      exact h (hist[t],t.val) (List.mem_zipIdx_iff_getElem?.mpr (by simp))
    · rintro h ⟨v,i⟩ hm
      obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hm)
      change hist[i] = v at he
      change CountCheck (data off b) copies s w i v (bankFlags b base copies)
      rw [← he]
      exact h ⟨i,hi⟩
  · apply tests_list
    intro r _
    exact routeGen_checks base off copies s w hist.length r e

end CellSparse.Profile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileCost
section
/-!
# Private execution budget of the profile checker

The estimates count the encoded lengths of the stack scans, including temporary
addresses. The number of loop iterations is separate from the length of the public
loop body. Only bits of the actual selector, cable ranges and auxiliary bank are read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix CellMacro

/-- Bounds on the actual physical wires read by this one profile. All count flags
are in the stated rectangular slabs. Route terms can be out of range on malformed
metadata, so their syntactic flag reads are bounded explicitly as well. -/
structure ReadBound (base off copies : ℕ) (s : CellSparse.Port) (w terms : ℕ) (routes : List Route)
    (A : ℕ) : Prop where
  /-- Reads of all original selector bits. -/
  selector : ∀ i < copies, ∀ k < w, off+s.atBit i k ≤ A
  /-- Reads in the auxiliary slabs initialized by the profile. -/
  flags : ∀ t < terms, ∀ i ≤ copies, ∀ k ≤ copies, address (termBase base copies t) copies i k ≤ A
  /-- Actual reads in each fixed route body, including rejected records. -/
  lanes : ∀ r ∈ routes, ∀ i < copies, ∀ k ≤ copies, ∀ j < r.lanes,
    off+r.original.atBit i j ≤ A ∧ off+r.compact.atBit k j ≤ A ∧
      address (termBase base copies r.term) copies i k ≤ A

private theorem wordIs_nodes (as : List NatExpr) (j : ℕ) : (wordIs as j).nodes = 10*as.length+1 := by
  induction as generalizing j with
  | nil => rfl
  | cons a as ih =>
    simp only [wordIs,Term.nodes,Term.nodes_equal,List.length_cons]
    rw [ih]; omega

private theorem wordIs_bounded (as : List NatExpr) (j : ℕ) (e : List ℕ) (A : ℕ)
    (h : ∀ a ∈ as, a.eval e ≤ A) : (wordIs as j).Bounded e A := by
  induction as generalizing j with
  | nil => trivial
  | cons a as ih =>
    refine ⟨?_, ih _ (fun x hx => h _ (.tail _ hx))⟩
    rw [Term.bounded_equal]
    exact ⟨h _ List.mem_cons_self,trivial⟩

@[simp] theorem selectTerm_nodes (off : ℕ) (s : CellSparse.Port) (w t : ℕ) (i : NatExpr) :
    (selectTerm off s w t i).nodes = 10*w+1 := by simp [selectTerm,wordIs_nodes]

/-- The match term reads only the declared selector lanes. -/
theorem selectTerm_bounded (off : ℕ) (s : CellSparse.Port) (w t : ℕ) (i : NatExpr) (e : List ℕ)
    (A : ℕ) (h : ∀ k < w, off+s.atBit (i.eval e) k ≤ A) : (selectTerm off s w t i).Bounded e A := by
  apply wordIs_bounded
  intro a ha
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
  exact h k (List.mem_range.mp hk)

/-- A bound for the number of nodes in every expression guarded by a profile record. -/
def maxNodes (w terms : ℕ) := (40*w+40)*(terms+1)

/-- The selector-range guard for each copy reads a disjunction of the allowed codes. -/
theorem rangeGen_work_le (off copies : ℕ) (s : CellSparse.Port) (w terms : ℕ) (e : List ℕ) (A : ℕ)
    (h : ∀ i < copies, ∀ k < w, off+s.atBit i k ≤ A) :
    work (rangeGen off copies s w terms) e ≤ copies*guardCost A (maxNodes w terms) := by
  apply work_loop_le
  intro i hi
  apply Term.work_guard_le
  · apply Term.bounded_any
    intro v hv
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
    apply selectTerm_bounded
    exact h i hi
  · rw [Term.nodes_any, List.length_map, List.length_range]
    have hh := sum_map_le ((List.range terms).map fun t => selectTerm off s w t (.index 0)) Term.nodes
      (10*w+1) (fun v hv => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv; simp)
    simp only [List.length_map,List.length_range] at hh
    unfold maxNodes
    nlinarith

/-- One term's rectangular prefix table and its final histogram comparison. -/
theorem termGen_work_le (base off copies : ℕ) (s : CellSparse.Port) (w terms t adv : ℕ) (e : List ℕ)
    (A : ℕ) (hs : ∀ i < copies, ∀ k < w, off+s.atBit i k ≤ A)
    (hf : ∀ i ≤ copies, ∀ k ≤ copies, address (termBase base copies t) copies i k ≤ A) :
    work (termGen base off copies s w t adv) e ≤ ((copies+1)*(copies+1)+1)*guardCost A (maxNodes w terms) := by
  rw [termGen,work_seq]
  have h := generator_work_le (termBase base copies t) copies copies A (maxNodes w terms)
    (selectTerm off s w t) e (fun i hi => selectTerm_bounded _ _ _ _ _ _ _ (hs i hi))
    (by rw [selectTerm_nodes]; unfold maxNodes; nlinarith) hf
  have hz : work ((if adv ≤ copies then flagTerm (termBase base copies t) copies (.lit copies) (.lit adv)
      else .lit false).guard) e ≤ guardCost A (maxNodes w terms) := by
    split <;> rename_i ha <;> apply Term.work_guard_le
    · exact hf copies le_rfl adv ha
    · simp [maxNodes]; nlinarith
    · trivial
    · simp [Term.nodes,maxNodes]; nlinarith
  rw [Nat.succ_mul]
  omega

/-- Rank-mediated lane comparisons use one guard per copy, count candidate and lane. -/
theorem routeGen_work_le (base off copies : ℕ) (s : CellSparse.Port) (w terms : ℕ) (r : Route)
    (e : List ℕ) (A : ℕ) (hs : ∀ i < copies, ∀ k < w, off+s.atBit i k ≤ A)
    (hf : ∀ i < copies, ∀ k ≤ copies, ∀ j < r.lanes, off+r.original.atBit i j ≤ A ∧
      off+r.compact.atBit k j ≤ A ∧ address (termBase base copies r.term) copies i k ≤ A) :
    work (routeGen base off copies s w terms r) e ≤
      (1+copies*(copies+1)*r.lanes)*guardCost A (maxNodes w terms) := by
  let C := guardCost A (maxNodes w terms)
  rw [routeGen, work_seq]
  have hg : work (Term.lit (decide (r.term < terms))).guard e ≤ C :=
    Term.work_guard_le _ _ trivial (by simp [Term.nodes,maxNodes]; nlinarith)
  have hloop := work_loop_le (.lit copies) _ e ((copies+1)*(r.lanes*C)) (fun i hi =>
    work_loop_le (.lit (copies+1)) _ (i::e) (r.lanes*C) (fun k hk =>
      work_loop_le (.lit r.lanes) _ (k::i::e) C (fun j hj =>
        show work (laneTest base off copies s w r).guard (j::k::i::e) ≤ C from by
          change k < copies+1 at hk
          obtain ⟨ha,hb,hc⟩ := hf i hi k (by omega) j hj
          apply Term.work_guard_le
          · simp only [laneTest,Term.implies,Term.Bounded,Term.bounded_equal,bounded_flagTerm,
              portExpr,NatExpr.eval,Port.eval_expr,List.getD_cons_zero,List.getD_cons_succ]
            exact ⟨⟨selectTerm_bounded off s w r.term (.index 2) (j::k::i::e) A (hs i hi),hc⟩,ha,hb⟩
          · simp only [laneTest,Term.implies,Term.nodes,Term.nodes_equal,selectTerm_nodes,nodes_flagTerm]
            unfold maxNodes; nlinarith)))
  change work _ e ≤ copies*((copies+1)*(r.lanes*C)) at hloop
  change _ + _ ≤ (1+copies*(copies+1)*r.lanes)*C
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_assoc]
  omega

/-- Uniform private clock bound for one whole profile. The read span `A` includes
the named ports and the guessed count tables. -/
theorem profileGen_budget_le (base off copies : ℕ) (s : CellSparse.Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) (e : List ℕ) (A L : ℕ) (hA : ReadBound base off copies s w hist.length routes A)
    (hL : ∀ r ∈ routes, r.lanes ≤ L) :
    budget ((profileGen base off copies s w hist routes).expand e) ≤
      5*(copies + hist.length*((copies+1)*(copies+1)+1) + routes.length*(1+copies*(copies+1)*L))*
        guardCost A (maxNodes w hist.length)+2 := by
  let C := guardCost A (maxNodes w hist.length)
  have hx := rangeGen_work_le off copies s w hist.length e A hA.selector
  have ht := sum_map_le hist.zipIdx (fun p => work (termGen base off copies s w p.2 p.1) e)
    (((copies+1)*(copies+1)+1)*C) (fun p hp => by
      have hh := List.mem_zipIdx_iff_getElem?.mp hp
      obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hh
      exact termGen_work_le base off copies s w hist.length p.2 p.1 e A hA.selector (hA.flags p.2 hi))
  have hr := sum_map_le routes (fun r => work (routeGen base off copies s w hist.length r) e)
    ((1+copies*(copies+1)*L)*C) (fun r h => (routeGen_work_le base off copies s w hist.length r e A
      hA.selector (hA.lanes r h)).trans (Nat.mul_le_mul_right C (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (hL r h)) 1)))
  have hb := budget_le ((profileGen base off copies s w hist routes).expand e)
  change _ ≤ 5*work (profileGen base off copies s w hist routes) e+2 at hb
  simp only [profileGen,work_seq,work_sequence,List.map_map,Function.comp_def] at hb
  simp only [List.length_zipIdx] at ht
  change _ ≤ copies*C at hx
  change _ ≤ 5*(copies+hist.length*((copies+1)*(copies+1)+1)+routes.length*(1+copies*(copies+1)*L))*C+2
  apply hb.trans
  rw [Nat.mul_assoc, Nat.add_mul, Nat.add_mul, Nat.mul_assoc hist.length, Nat.mul_assoc routes.length]
  omega

end CellSparse.Profile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileWeaken
section
/-! # Moving the selector test under a fresh candidate-count loop -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Every bit address, including those compared to a zero bit, shifts uniformly
when a word test is nested under one fresh lexical counter. -/
theorem weaken_wordIs (as : List NatExpr) (t : ℕ) :
    (wordIs as t).weaken = wordIs (as.map NatExpr.weaken) t := by
  induction as generalizing t with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,wordIs,Term.equal,Term.weaken,ih]

/-- The prefix-candidate loop uses the same physical bit addresses with the
enclosing copy variable shifted outward by one. -/
theorem Profile.weaken_selectTerm (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) :
    (selectTerm off p w t i).weaken = selectTerm off p w t i.weaken := by
  unfold selectTerm
  rw [weaken_wordIs,List.map_map]
  rfl

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileBudget
section
/-! # A fixed polynomial private clock for a bounded profile record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix CellMacro

/-- All three integer fields in a port are bounded by the cell's expanded size. -/
def PortBound (M : ℕ) (p : CellSparse.Port) := p.base ≤ M ∧ p.copyStride ≤ M ∧ p.laneStride ≤ M

private theorem port_le {M off i k : ℕ} {p : CellSparse.Port} (hp : PortBound M p)
    (ho : off ≤ (M+1)^3) (hi : i ≤ M) (hk : k ≤ M) :
    off+p.atBit i k ≤ 4*(M+1)^3 := by
  calc
    _ ≤ (M+1)^3+(M+M*M+M*M) := by obtain ⟨_,_,_⟩ := hp; unfold Port.atBit; gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (M^3)]

private theorem flags_le {M base copies t i k : ℕ} (hb : base ≤ (M+1)^3) (hc : copies ≤ M) (ht : t ≤ M)
    (hi : i ≤ M) (hk : k ≤ M) : address (termBase base copies t) copies i k ≤ 4*(M+1)^3 := by
  calc
    _ ≤ (M+1)^3+M*((M+1)*(M+1))+M*(M+1)+M := by unfold termBase address; gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (M^3)]

/-- At scale `M` the complete profile check, including all decoded unary offsets, has
a fixed degree-nine private clock. No cost assumption about compiled tests is needed. -/
theorem budget_polynomial {base off copies w M : ℕ} {s : CellSparse.Port} {hist : List ℕ}
    {routes : List Route} (e : List ℕ) (hbase : base ≤ (M+1)^3) (hoff : off ≤ (M+1)^3)
    (hc : copies ≤ M) (hw : w ≤ M) (hh : hist.length ≤ M) (hr : routes.length ≤ M)
    (hs : PortBound M s)
    (hroute : ∀ r ∈ routes, r.term ≤ M ∧ r.lanes ≤ M ∧ PortBound M r.original ∧ PortBound M r.compact) :
    budget ((profileGen base off copies s w hist routes).expand e) ≤ 15000*(M+2)^9 := by
  let A := 4*(M+1)^3
  have ha : ReadBound base off copies s w hist.length routes A := by
    constructor
    · intro i hi k hk; exact port_le hs hoff (hi.le.trans hc) (hk.le.trans hw)
    · intro t ht i hi k hk
      exact flags_le hbase hc (ht.le.trans hh) (hi.trans hc) (hk.trans hc)
    · intro r hm i hi k hk j hj
      obtain ⟨ht,hl,hp,hp'⟩ := hroute r hm
      exact ⟨port_le hp hoff (hi.le.trans hc) (hj.le.trans hl), port_le hp' hoff (hk.trans hc) (hj.le.trans hl),
        flags_le hbase hc ht (hi.le.trans hc) (hk.trans hc)⟩
  apply (profileGen_budget_le _ _ _ _ _ _ _ e A M ha (fun r hm => (hroute _ hm).2.1)).trans
  let N := 40*(M+1)^2
  have hn : maxNodes w hist.length ≤ N := by
    change (40*w+40)*(hist.length+1) ≤ 40*(M+1)^2
    calc
      _ ≤ (40*M+40)*(M+1) := by gcongr
      _ = _ := by ring
  have htests : copies+hist.length*((copies+1)*(copies+1)+1)+routes.length*(1+copies*(copies+1)*M) ≤
      M+M*((M+1)*(M+1)+1)+M*(1+M*(M+1)*M) := by gcongr
  have hguard : guardCost A (maxNodes w hist.length) ≤ N*(A+N+20)+5 := by unfold guardCost; gcongr
  calc
    _ ≤ 5*(M+M*((M+1)*(M+1)+1)+M*(1+M*(M+1)*M))*(N*(A+N+20)+5)+2 := by gcongr
    _ ≤ _ := by
      dsimp [N,A]
      nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3), Nat.zero_le (M^4),
        Nat.zero_le (M^5), Nat.zero_le (M^6), Nat.zero_le (M^7), Nat.zero_le (M^8), Nat.zero_le (M^9)]

end CellSparse.Profile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseSweep
section
/-! # Scanning original private boxes while retaining their copy multiplicities -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- A single public descriptor referencing a one-copy site description. -/
structure BoxBlock where
  /-- Base index of the first copy in the original bank. -/
  base : ℕ
  /-- Number of co-located copies. -/
  copies : ℕ
  /-- Distance between the banks of consecutive copies. -/
  stride : ℕ
  /-- Original private one-copy factor records. -/
  factors : List Factor

/-- Resolve each sparse site reference once, in record order. -/
def Directory.blocks (D : Directory) : List BoxBlock :=
  D.records.filterMap fun r => match r with
    | .box id base copies stride => some ⟨base, copies, stride, D.boxes.getD id []⟩
    | _ => none

/-- Ordered factor occurrences in one block. -/
def BoxBlock.visits (b : BoxBlock) : List Occurrence :=
  (List.range b.copies).flatMap fun i => b.factors.map (fun f => ⟨f, b.base + i * b.stride, i⟩)

/-- A block contributes exactly one occurrence per factor and copy. -/
theorem BoxBlock.length_visits (b : BoxBlock) : b.visits.length = b.copies * b.factors.length := by
  simp [visits, List.length_flatMap, List.map_const']

/-- The sparse directory visits exactly the local factors in the specified cell semantics. -/
theorem Directory.blocks_visits (D : Directory) : D.blocks.flatMap BoxBlock.visits = D.occurrences := by
  rcases D with ⟨boxes, rs, counts⟩
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [blocks, occurrences, BoxBlock.visits] at ih ⊢ <;> exact ih

/-- Compiled actions can update guard and sign while preserving the original value bank. -/
def Acts (s : Stmt) (e : List ℕ) (step : (ℕ → Bool) → Flags → Flags) : Prop :=
  ∀ ops f v, value (s.expand e ++ ops) f v = value ops (step (lookup v) f) v

private theorem flatActs {α : Type*} (xs : List α) (emit : α → List Op)
    (step : (ℕ → Bool) → Flags → α → Flags)
    (h : ∀ x ∈ xs, ∀ ops f v, value (emit x ++ ops) f v = value ops (step (lookup v) f x) v)
    (ops : List Op) (f : Flags) (v : List Bool) :
    value (xs.flatMap emit ++ ops) f v = value ops (xs.foldl (step (lookup v)) f) v := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.foldl_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- Folding a sequence of compact fragments composes their flag updates. -/
theorem sequence_acts {α : Type*} (xs : List α) (s : α → Stmt) (e : List ℕ)
    (step : (ℕ → Bool) → Flags → α → Flags)
    (h : ∀ x ∈ xs, Acts (s x) e (fun bank f => step bank f x)) :
    Acts (sequence (xs.map s)) e (fun bank f => xs.foldl (step bank) f) := by
  intro ops f v
  rw [expand_sequence, List.flatMap_map]
  exact flatActs xs _ step h ops f v

/-- One loop body suffices for every copy in an interval. -/
theorem loop_acts (n : ℕ) (s : Stmt) (e : List ℕ) (step : (ℕ → Bool) → Flags → ℕ → Flags)
    (h : ∀ i < n, Acts s (i :: e) (fun bank f => step bank f i)) :
    Acts (.loop (.lit n) s) e (fun bank f => (List.range n).foldl (step bank) f) :=
  fun ops f v => flatActs _ _ _ (fun i hi => h i (List.mem_range.mp hi)) ops f v

/-- A factor body takes the global occurrence number, copy base, and copy number. -/
abbrev FactorBody := Factor → NatExpr → NatExpr → NatExpr → Stmt

/-- Store each one-copy factor fragment once, inside the copy loop. -/
def BoxBlock.fragment (b : BoxBlock) (start : ℕ) (body : FactorBody) : Stmt :=
  let i := NatExpr.index 0
  let off := NatExpr.add (.lit b.base) (.mul i (.lit b.stride))
  let row := NatExpr.add (.lit start) (.mul i (.lit b.factors.length))
  .loop (.lit b.copies) (sequence (b.factors.zipIdx.map fun fj => body fj.1 (.add row (.lit fj.2)) off i))

/-- Compact traversal over public box descriptors, retaining consecutive global occurrence numbers. -/
def sweep (body : FactorBody) : List BoxBlock → ℕ → Stmt
  | [], _ => .nil
  | b :: bs, start => .seq (b.fragment start body) (sweep body bs (start + b.copies * b.factors.length))

private theorem shift_zip {α : Type*} (xs : List α) (n k : ℕ) :
    xs.zipIdx (n+k) = (xs.zipIdx k).map (fun z => (z.1, n + z.2)) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.map_cons, Nat.add_assoc]
    exact congrArg _ (ih (k + 1))

private theorem indexedVisits (base stride count start : ℕ) (fs : List Factor) :
    ((List.range count).flatMap (fun i => fs.map (fun f => (⟨f, base+i*stride, i⟩ : Occurrence)))).zipIdx start =
      (List.range count).flatMap (fun i => fs.zipIdx.map (fun fj =>
        ((⟨fj.1, base+i*stride, i⟩ : Occurrence), start+i*fs.length+fj.2))) := by
  induction count with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.zipIdx_append, ih]
    congr 1
    have hl := BoxBlock.length_visits (⟨base, n, stride, fs⟩ : BoxBlock)
    simp only [BoxBlock.visits] at hl
    rw [hl, List.zipIdx_map, ← Nat.add_zero (start + n * fs.length),
      shift_zip fs (start + n * fs.length) 0]
    simp [List.map_map, Function.comp_def]

private theorem block_acts (b : BoxBlock) (start : ℕ) (body : FactorBody) (e : List ℕ)
    (step : (ℕ → Bool) → Flags → Occurrence × ℕ → Flags)
    (h : ∀ f j off i env, Acts (body f j off i) env (fun bank st =>
      step bank st (⟨f, off.eval env, i.eval env⟩, j.eval env))) :
    Acts (b.fragment start body) e (fun bank st => (b.visits.zipIdx start).foldl (step bank) st) := by
  let g (i : ℕ) (z : Factor × ℕ) : Occurrence × ℕ :=
    (⟨z.1, b.base + i * b.stride, i⟩, start + i * b.factors.length + z.2)
  have hk := loop_acts b.copies _ e (fun bank st i =>
    b.factors.zipIdx.foldl (fun s z => step bank s (g i z)) st) (fun i _ => sequence_acts
      b.factors.zipIdx _ (i :: e) (fun bank st z => step bank st (g i z)) (fun z _ =>
        h z.1 (.add (.add (.lit start) (.mul (.index 0) (.lit b.factors.length))) (.lit z.2))
          (.add (.lit b.base) (.mul (.index 0) (.lit b.stride))) (.index 0) (i :: e)))
  intro ops st v
  unfold BoxBlock.fragment
  rw [hk ops st v]
  simp only [BoxBlock.visits, indexedVisits, List.foldl_flatMap, List.foldl_map, g]

/-- The unexpanded sparse scan produces the same signed guard-state update as
visiting the complete list of indexed factor occurrences. -/
theorem sweep_acts (body : FactorBody) (bs : List BoxBlock) (start : ℕ) (e : List ℕ)
    (step : (ℕ → Bool) → Flags → Occurrence × ℕ → Flags)
    (h : ∀ f j off i env, Acts (body f j off i) env (fun bank st =>
      step bank st (⟨f, off.eval env, i.eval env⟩, j.eval env))) :
    Acts (sweep body bs start) e (fun bank st =>
      ((bs.flatMap BoxBlock.visits).zipIdx start).foldl (step bank) st) := by
  induction bs generalizing start with
  | nil => intro _ _ _; rfl
  | cons b bs ih =>
    intro ops f v
    simp only [sweep, Stmt.expand, List.append_assoc, List.flatMap_cons, List.zipIdx_append,
      List.foldl_append, BoxBlock.length_visits]
    rw [block_acts b start body e step h, ih]

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseFactorCode
section
/-! # Signed and Boolean observations of the private one-copy boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)

/-- Relocate a cell bit port behind the guessed auxiliary prefix. -/
def Port.shift (p : Port) (off : ℕ) : Port := {p with base := off + p.base}

@[simp] theorem Port.atBit_shift (p : Port) (off i k : ℕ) :
    (p.shift off).atBit i k = off + p.atBit i k := by simp [Port.shift, Port.atBit, Nat.add_assoc]

/-- Only the outer usage-bit port is absolute inside a one-copy table; its own
table arguments are relative to the physical base of the box copy. -/
def Factor.shift (off : ℕ) : Factor → Factor
  | .unary i p => .unary i (p.shift off)
  | f => f

private theorem word_offset (ws : List ℕ) (bank : ℕ → Bool) (shift off : ℕ) :
    word bank (ws.map (shift + off + ·)) = word (data shift bank) (ws.map (off + ·)) := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    simp only [List.map_cons, word, ih]
    simp [data, Nat.add_assoc]
    rfl

/-- Physical offsets behind the auxiliary scratch region realize the original
unshifted site-box assignment. -/
theorem Factor.observe_shift (f : Factor) (shift off copy : ℕ) (bank : ℕ → Bool) :
    (f.shift shift).observe bank (shift+off) copy = f.observe (data shift bank) off copy := by
  cases f <;> simp only [Factor.shift, observe, word_offset, Port.atBit_shift]; simp [data, Nat.add_assoc]
  rfl

/-- A local observation updates success and sign, without evaluating the field
coefficient associated with its optional gadget identifier. -/
def updateObservation (obs : Option (Bool × Option ℕ)) (f : Flags) : Flags :=
  ⟨f.ok && obs.isSome, f.minus ^^ (obs.map Prod.fst).getD false⟩

private theorem sign_total (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool) :
    (factorSign off f).eval e bank =
      ((f.observe bank (off.eval e) (copy.eval e)).map Prod.fst).getD false := by
  cases h : f.observe bank (off.eval e) (copy.eval e) with
  | some bg => exact factorSign_correct f off copy e bank bg.1 bg.2 h
  | none =>
    cases f with
    | sign ws rs =>
      apply Bool.eq_false_iff.mpr
      intro ht
      rw [factorSign, rowTest_correct, tableWires_eval] at ht
      simp only [Factor.observe, Option.map_eq_none_iff] at h
      simp [h] at ht
    | _ => rfl

/-- Check the factor and toggle the sign only for a selected negative entry. -/
def factorBody (aux : ℕ) : FactorBody := fun f _ off copy =>
  let g := f.shift aux
  let physical := NatExpr.add (.lit aux) off
  .seq (factorPass physical copy g).guard (factorSign physical g).sign

private theorem factor_acts (aux : ℕ) (f : Factor) (idx off copy : NatExpr) (e : List ℕ) :
    Acts (factorBody aux f idx off copy) e (fun bank st =>
      updateObservation (f.observe (data aux bank) (off.eval e) (copy.eval e)) st) := by
  intro ops st v
  simp only [factorBody, Stmt.expand, List.append_assoc, Term.value_guard, Term.value_sign]
  have hpass := Bool.eq_iff_iff.mpr (factorPass_correct (f.shift aux) (.add (.lit aux) off) copy e (lookup v))
  rw [hpass, sign_total (f.shift aux) (.add (.lit aux) off) copy e (lookup v)]
  simp only [NatExpr.eval, Factor.observe_shift, updateObservation]

/-- The generator scans all repeated one-copy boxes while preserving their actual
order and signs. No expanded list of per-copy factor records is an input. -/
theorem factor_sweep (D : Directory) (aux : ℕ) (e : List ℕ) :
    Acts (sweep (factorBody aux) D.blocks 0) e (fun bank st =>
      D.occurrences.foldl (fun f o => updateObservation (o.factor.observe (data aux bank) o.offset o.copy) f) st) := by
  intro ops f v
  have h := sweep_acts (factorBody aux) D.blocks 0 e
    (fun bank st z => updateObservation (z.1.factor.observe (data aux bank) z.1.offset z.1.copy) st)
    (factor_acts aux) ops f v
  rw [D.blocks_visits] at h
  rw [h]
  congr 1
  conv_rhs => rw [← List.zipIdx_map_fst 0 D.occurrences]
  simp only [List.foldl_map]

/-- Read a particular gadget-position indicator on a physical occurrence. Missing
entries have no selected position and are separately rejected by the validity scan. -/
def selected (id : ℕ) (bank : ℕ → Bool) (o : Occurrence) : Bool :=
  ((o.factor.observe bank o.offset o.copy).bind Prod.snd) == some id

/-- The compiled indicator matches the original occurrence, on both passing and
malformed assignments. -/
theorem factorSelect_total (id aux : ℕ) (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool) :
    (factorSelect (.add (.lit aux) off) id (f.shift aux)).eval e bank =
      selected id (data aux bank) ⟨f, off.eval e, copy.eval e⟩ := by
  apply Bool.eq_iff_iff.mpr
  cases f with
  | gadget wires rows =>
    simp [selected, factorSelect, Factor.shift, Factor.observe, rowTest_correct, NatExpr.eval,
      tableWires_eval, word_offset]
    cases rows[word (data aux bank) (wires.map (off.eval e + ·))]? <;> simp
  | truth wires rows => simp [selected, factorSelect, Factor.shift, Factor.observe, Term.eval]; split <;> simp
  | sign wires rows =>
    simp [selected, factorSelect, Factor.shift, Factor.observe, Term.eval]
    cases rows[word (data aux bank) (wires.map (off.eval e + ·))]? <;> simp
  | unary i p => simp [selected, factorSelect, Factor.shift, Factor.observe, Term.eval]; split <;> simp

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseSignedResult
section
/-!
# Signed denotation of a compact cell directory

A scan of the factor occurrences preserves the incoming guard and sign. The selected gadget
positions are counted only by their identifiers. A separate range check rejects a position
outside the reported vector, even if every in-range count is correct.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

private abbrev readObservation (bank : ℕ → Bool) (o : Occurrence) :=
  o.factor.observe bank o.offset o.copy

private theorem map_read_some {α β : Type*} (read : α → Option β) (xs : List α) (ys : List β)
    (h : xs.mapM read = some ys) : xs.map read = ys.map some := by
  induction xs generalizing ys with
  | nil => simpa using congrArg (Option.map (List.map some)) h
  | cons x xs ih =>
    cases hx : read x <;> cases hs : xs.mapM read <;> simp [hx, hs] at h
    subst ys
    simp [hx, ih _ hs]

private theorem all_present_iff {α β : Type*} (read : α → Option β) (xs : List α) :
    xs.all (fun x => (read x).isSome) = (xs.mapM read).isSome := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : read x <;> cases hs : xs.mapM read <;> simp [hx, hs, ih]

/-- Accumulate the presence and sign of all private factors, in directory order. -/
def Directory.factorFlags (D : Directory) (bank : ℕ → Bool) (f : Flags) : Flags :=
  D.occurrences.foldl (fun flags o => updateObservation (readObservation bank o) flags) f

private theorem fold_ok {α : Type*} (read : α → Option (Bool × Option ℕ)) (xs : List α) (f : Flags) :
    (xs.foldl (fun flags o => updateObservation (read o) flags) f).ok =
      (f.ok && xs.all (fun x => (read x).isSome)) := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.all_cons]
    exact Bool.and_assoc ..

/-- After an absent factor the success flag stays false, regardless of the incoming flags. -/
theorem factorFlags_none (D : Directory) (bank : ℕ → Bool) (f : Flags)
    (hobs : D.observations bank = none) : (D.factorFlags bank f).ok = false := by
  unfold Directory.factorFlags
  rw [fold_ok, all_present_iff]
  change (f.ok && (D.observations bank).isSome) = false
  simp [hobs]

private theorem fold_present (obs : List (Bool × Option ℕ)) (f : Flags) :
    (obs.map some).foldl (fun flags z => updateObservation z flags) f =
      ⟨f.ok, (obs.map Prod.fst).foldl Bool.xor f.minus⟩ := by
  induction obs generalizing f with
  | nil => rfl
  | cons z zs ih => simpa [updateObservation] using ih (updateObservation (some z) f)

/-- Successful reads retain the input guard and accumulate exactly the recorded sign bits. -/
theorem factorFlags_some (D : Directory) (bank : ℕ → Bool) (f : Flags)
    (obs : List (Bool × Option ℕ)) (hobs : D.observations bank = some obs) :
    D.factorFlags bank f = ⟨f.ok, (obs.map Prod.fst).foldl Bool.xor f.minus⟩ := by
  have hm := map_read_some (readObservation bank) D.occurrences obs hobs
  change D.occurrences.foldl _ f = _
  have h := fold_present obs f
  rw [← hm, List.foldl_map] at h
  exact h

/-- A missing gadget identifier contributes no count. A selected identifier must belong to the
reported vector, including when the finite-field entry at that position equals zero. -/
def selectedInRange (limit : ℕ) (bank : ℕ → Bool) (o : Occurrence) : Bool :=
  ((readObservation bank o).bind Prod.snd).all fun a => decide (a < limit)

private theorem selected_in_list (obs : List (Bool × Option ℕ)) (id : ℕ) :
    (obs.map some).countP (fun z => (z.bind Prod.snd) == some id) =
      (obs.filterMap Prod.snd).count id := by
  induction obs with
  | nil => rfl
  | cons z zs ih =>
    rcases z with ⟨b, o⟩
    cases o <;> simp [List.countP_cons, List.count_cons, ih]

/-- Count each selected gadget exactly once per occurrence, with repetitions retained. -/
theorem selected_count (D : Directory) (bank : ℕ → Bool) (obs : List (Bool × Option ℕ))
    (hobs : D.observations bank = some obs) (id : ℕ) :
    D.occurrences.countP (selected id bank) = (obs.filterMap Prod.snd).count id := by
  have h := selected_in_list obs id
  rw [← map_read_some (readObservation bank) D.occurrences obs hobs, List.countP_map] at h
  exact h

private theorem range_in_list (obs : List (Bool × Option ℕ)) (limit : ℕ) :
    (obs.map some).all (fun z => (z.bind Prod.snd).all (fun a => decide (a < limit))) = true ↔
      ∀ a ∈ obs.filterMap Prod.snd, a < limit := by
  induction obs with
  | nil => simp
  | cons z zs ih =>
    rcases z with ⟨b, o⟩
    cases o with
    | none => exact ih
    | some a =>
      change (decide (a < limit) && _) = true ↔ ∀ x ∈ a :: zs.filterMap Prod.snd, x < limit
      rw [Bool.and_eq_true, decide_eq_true_eq, ih, List.forall_mem_cons]

/-- Scanning all selected identifiers detects precisely the out-of-range observations. -/
theorem selectedInRange_iff (D : Directory) (bank : ℕ → Bool) (obs : List (Bool × Option ℕ))
    (hobs : D.observations bank = some obs) (limit : ℕ) :
    D.occurrences.all (selectedInRange limit bank) = true ↔
      ∀ a ∈ obs.filterMap Prod.snd, a < limit := by
  have h := range_in_list obs limit
  rw [← map_read_some (readObservation bank) D.occurrences obs hobs, List.all_map] at h
  exact h

/-- The full range and per-position equality tests are exactly the directory's count predicate. -/
theorem countsValid_iff (D : Directory) (bank : ℕ → Bool) (obs : List (Bool × Option ℕ))
    (hobs : D.observations bank = some obs) :
    countsValid bank D.reportedCounts obs ↔
      D.occurrences.all (selectedInRange D.reportedCounts.length bank) = true ∧
        ∀ id : Fin D.reportedCounts.length,
          D.occurrences.countP (selected id.val bank) = word bank D.reportedCounts[id] := by
  simp only [countsValid, selectedInRange_iff D bank obs hobs, selected_count D bank obs hobs]

/-- Combine any implementations of the record, count and range tests with the actual factor
sweep. The signed output is the incoming multiplicity times the exact directory weight. -/
theorem Directory.weight_eq_signedGuards (D : Directory) (bank : ℕ → Bool) (f : Flags)
    (wires counts : Bool)
    (hw : wires = true ↔ ∀ r ∈ D.records, r.Valid D.boxes bank)
    (hc : counts = true ↔ D.occurrences.all (selectedInRange D.reportedCounts.length bank) = true ∧
      ∀ id : Fin D.reportedCounts.length,
        D.occurrences.countP (selected id.val bank) = word bank D.reportedCounts[id]) :
    let g := D.factorFlags bank ⟨f.ok && wires, f.minus⟩
    TeamTape.haltWeight (g.ok && counts) g.minus =
      TeamTape.haltWeight f.ok f.minus * D.weight bank := by
  dsimp only
  cases hobs : D.observations bank with
  | none => simp [factorFlags_none D bank _ hobs, Directory.weight, hobs, TeamTape.haltWeight]
  | some obs =>
    have hpass : wires = true ∧ counts = true ↔
        (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ countsValid bank D.reportedCounts obs :=
      and_congr hw (hc.trans (countsValid_iff D bank obs hobs).symm)
    rw [factorFlags_some D bank _ obs hobs]
    have hxor (b : Bool) : (obs.map Prod.fst).foldl Bool.xor b =
        (b ^^ (obs.map Prod.fst).foldl Bool.xor false) := by
      simpa only [Bool.xor_false] using
        (List.foldl_assoc (op := Bool.xor) (l := obs.map Prod.fst) (a₁ := b) (a₂ := false))
    simp only [Directory.weight, hobs, ← hpass, hxor f.minus, TeamTape.haltWeight]
    cases f.ok <;> cases f.minus <;> cases wires <;> cases counts <;>
      cases (obs.map Prod.fst).foldl Bool.xor false <;> decide

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellReportedWord
section
/-! # Verifying a binary subtotal against the final one-hot prefix row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)

private theorem word_cons (b : ℕ → Bool) (i : ℕ) (is : List ℕ) :
    word b (i::is) = Nat.bit (b i) (word b is) := by
  cases h : b i <;> simp [word, Nat.bit, h, Nat.add_comm]

/-- A binary subtotal fits in its declared number of bits. -/
theorem word_bound (b : ℕ → Bool) (is : List ℕ) : word b is < 2 ^ is.length := by
  induction is with
  | nil => simp [word]
  | cons i is ih =>
    simp only [List.length_cons, Nat.pow_succ, word]
    split <;> omega

/-- The digit at each valid index is exactly the named bit in the original bank. -/
theorem word_digit (b : ℕ → Bool) (is : List ℕ) (i : ℕ) (h : i < is.length) :
    (word b is).testBit i = b is[i] := by
  induction is generalizing i with
  | nil => simp at h
  | cons a is ih =>
    rw [word_cons]
    cases i with
    | zero => simp
    | succ i => simpa [Nat.testBit_bit_succ] using ih i (by simpa using h)

/-- Check every supplied digit against the corresponding bit of the candidate integer. -/
def digitChecks (off : ℕ) (bits : List ℕ) (k : NatExpr) : Term :=
  Term.all (bits.zipIdx.map fun bi =>
    (Term.wire (.lit (off+bi.1))).equal (.paramBit k (.lit bi.2)))

/-- Provided the candidate fits the binary field, the checks are equivalent to
equality with the proposed subtotal. -/
theorem digitChecks_correct (off : ℕ) (bits : List ℕ) (k : NatExpr) (e : List ℕ)
    (b : ℕ → Bool) (hk : k.eval e < 2 ^ bits.length) :
    (digitChecks off bits k).eval e b = true ↔ word (data off b) bits = k.eval e := by
  simp only [digitChecks, Term.eval_all, List.all_eq_true, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, Term.eval_equal, Term.eval, NatExpr.eval]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < bits.length
    · rw [word_digit _ _ _ hi]
      exact of_decide_eq_true (h (bits[i], i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)))
    · have hp : 2 ^ bits.length ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow ((word_bound ..).trans_le hp), Nat.testBit_lt_two_pow (hk.trans_le hp)]
  · intro h
    rintro ⟨a,i⟩ hm
    have hx := List.mem_zipIdx_iff_getElem?.mp hm
    have hi : i < bits.length := by
      by_contra! hg
      simp [List.getElem?_eq_none_iff.mpr hg] at hx
    have ha : bits[i] = a := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hx)
    apply decide_eq_true
    change b (off+a) = (k.eval e).testBit i
    rw [← h, word_digit _ _ _ hi, ha]
    rfl

/-- If candidate `k` is marked, the reported binary count must equal `k`.
Counts beyond the range of the reported field are rejected. -/
def finishCount (base off cap : ℕ) (bits : List ℕ) : Stmt :=
  let k := NatExpr.index 0
  let flag := Prefix.flagTerm base cap (.lit cap) k
  .loop (.lit (cap+1)) (.ifEq (.sub k (.lit (min cap (2^bits.length-1)))) (.lit 0)
    (flag.implies (digitChecks off bits k)).guard flag.not.guard)

/-- The final one-hot row can contain a true bit only at the reported count. -/
theorem finishCount_checks (base off cap : ℕ) (bits : List ℕ) (e : List ℕ) :
    Profile.Tests (finishCount base off cap bits) e (fun b =>
      ∀ k ≤ cap, b (Prefix.address base cap cap k) = true → word (data off b) bits = k) := by
  apply Prefix.checks_congr (loop_checks (.lit (cap+1)) _ e (fun k b =>
    decide (b (Prefix.address base cap cap k) = true → word (data off b) bits = k)) ?_)
  · intro b
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, NatExpr.eval, Nat.lt_succ_iff, decide_eq_true_eq]
  · intro k hk ops st v
    have hk' : k ≤ cap := Nat.le_of_lt_succ hk
    by_cases h : k < 2 ^ bits.length
    · have hle : k - min cap (2 ^ bits.length - 1) = 0 := by omega
      simp only [Stmt.expand, NatExpr.eval, List.getD_cons_zero, hle, ite_true, Term.value_guard]
      have hd := digitChecks_correct off bits (.index 0) (k::e) (lookup v) h
      have he : (Term.implies (Prefix.flagTerm base cap (.lit cap) (.index 0))
            (digitChecks off bits (.index 0))).eval (k::e) (lookup v) =
          decide (lookup v (Prefix.address base cap cap k) = true → word (data off (lookup v)) bits = k) := by
        apply Bool.eq_iff_iff.mpr
        cases hb : lookup v (Prefix.address base cap cap k) <;>
          simp [Term.implies, Term.eval, Prefix.flagTerm, Prefix.address, NatExpr.eval] at hb ⊢ <;>
          simp [hb, hd, NatExpr.eval]
      rw [he]
    · have hne : k - min cap (2 ^ bits.length - 1) ≠ 0 := by
        have : 0 < (2:ℕ)^bits.length := Nat.pow_pos (by decide)
        omega
      have hbad : word (data off (lookup v)) bits ≠ k := by
        have := word_bound (data off (lookup v)) bits
        omega
      simp only [Stmt.expand, NatExpr.eval, List.getD_cons_zero, hne, ite_false, Term.value_guard]
      simp [Term.eval, Prefix.flagTerm, Prefix.address, NatExpr.eval, hbad]

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellGadgetSteps
section
/-! # Traversing privately repeated boxes for gadget counts and range checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)
open scoped Classical

/-- Number of factor occurrences, computed by multiplying sparse multiplicities. -/
def Directory.visitCount (D : Directory) : ℕ :=
  (D.blocks.map fun b => b.copies * b.factors.length).sum

/-- The compact count agrees with the number of rows visited by the private scan. -/
theorem Directory.visitCount_eq (D : Directory) : D.visitCount = D.occurrences.length := by
  rw [visitCount, ← D.blocks_visits, List.length_flatMap]
  simp only [BoxBlock.length_visits]

private theorem foldl_checks {α : Type*} (xs : List α) (p : α → Bool) (f : Flags) :
    xs.foldl (fun s x => (⟨s.ok && p x, s.minus⟩ : Flags)) f =
      ⟨f.ok && xs.all p, f.minus⟩ := by
  induction xs generalizing f with
  | nil => simp
  | cons a xs ih => simp [ih, Bool.and_assoc]

/-- A compact box sweep checks every indexed occurrence and preserves its sign and bank. -/
theorem sweep_tests (body : FactorBody) (D : Directory) (e : List ℕ)
    (p : (ℕ → Bool) → Occurrence → ℕ → Prop)
    (h : ∀ f j off i env, Profile.Tests (body f j off i) env (fun b =>
      p b ⟨f,off.eval env,i.eval env⟩ (j.eval env))) :
    Profile.Tests (sweep body D.blocks 0) e (fun b => ∀ z ∈ D.occurrences.zipIdx, p b z.1 z.2) := by
  intro ops st v
  have hs := sweep_acts body D.blocks 0 e
    (fun b s z => (⟨s.ok && decide (p b z.1 z.2), s.minus⟩ : Flags)) h ops st v
  rw [D.blocks_visits] at hs
  rw [hs]
  simp only []
  rw [foldl_checks D.occurrences.zipIdx (fun z => decide (p (lookup v) z.1 z.2)) st]
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp

/-- A missing gadget entry has no identifier. A present one must lie in the
directory of announced counts. The ordinary factor scan also checks presence. -/
def rangeTerm (limit : ℕ) (off : NatExpr) : Factor → Term
  | .gadget ws rows => (rowTest (tableWires off ws) (fun id => decide (limit ≤ id)) rows).not
  | _ => .lit true

/-- A range guard only removes an assignment with an actually selected out-of-range identifier. -/
theorem rangeTerm_correct (limit : ℕ) (f : Factor) (off copy : NatExpr) (e : List ℕ) (b : ℕ → Bool) :
    (rangeTerm limit off f).eval e b =
      ((f.observe b (off.eval e) (copy.eval e)).bind Prod.snd).all (fun a => decide (a < limit)) := by
  cases f with
  | gadget ws rows =>
    have he : (rowTest (tableWires off ws) (fun id => decide (limit ≤ id)) rows).eval e b =
        (rows[word b (ws.map (off.eval e + ·))]?).any (fun id => decide (limit ≤ id)) := by
      apply Bool.eq_iff_iff.mpr
      rw [rowTest_correct, tableWires_eval]
      cases rows[word b (ws.map (off.eval e + ·))]? <;> simp
    simp only [rangeTerm, Term.eval, he, Factor.observe]
    cases rows[word b (ws.map (off.eval e + ·))]? <;> simp
    rename_i a
    by_cases h : limit ≤ a <;> simp [h, show a < limit ↔ ¬ limit ≤ a by omega]
  | truth ws rows => simp [rangeTerm, Term.eval, Factor.observe]; split <;> rfl
  | sign ws rows => simp [rangeTerm, Term.eval, Factor.observe]; cases rows[word b (ws.map (off.eval e + ·))]? <;> rfl
  | unary i p => simp [rangeTerm, Term.eval, Factor.observe]; split <;> rfl

/-- Scan the sparse boxes to reject every observed identifier outside the report list. -/
def Directory.rangeGuard (D : Directory) : Stmt :=
  sweep (fun f _ off _ => (rangeTerm D.reportedCounts.length off f).guard) D.blocks 0

/-- Exact semantics of the range check, including missing entries. -/
theorem Directory.rangeGuard_checks (D : Directory) (e : List ℕ) :
    Profile.Tests D.rangeGuard e (fun b => ∀ o ∈ D.occurrences,
      ((o.factor.observe b o.offset o.copy).bind Prod.snd).all (fun a => decide (a < D.reportedCounts.length)) = true) := by
  apply Prefix.checks_congr (sweep_tests _ D e (fun b o _ =>
    ((o.factor.observe b o.offset o.copy).bind Prod.snd).all (fun a => decide (a < D.reportedCounts.length)) = true) ?_)
  · intro b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h o ho
      have hm : o ∈ D.occurrences.zipIdx.map Prod.fst := by simpa using ho
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
      exact h z hz
    · intro h z hz
      have hm : z.1 ∈ D.occurrences.zipIdx.map Prod.fst := List.mem_map.mpr ⟨z,hz,rfl⟩
      exact h z.1 (by simpa using hm)
  · intro f j off copy env ops st v
    rw [Term.value_guard, rangeTerm_correct _ f off copy]
    simp

namespace Gadget

/-- One sparse body of the count traversal. The prefix index and physical bit
offset vary with the lexical copy counter. -/
def stepBody (cap aux id : ℕ) : FactorBody := fun f idx off _ =>
  Prefix.stepGen 0 cap idx (factorSelect (.add (.lit aux) off) id (f.shift aux))

/-- The sparse traversal generates each and every transition of the rectangular count table. -/
theorem steps_checks (D : Directory) (cap aux id : ℕ) (e : List ℕ) :
    Profile.Tests (sweep (stepBody cap aux id) D.blocks 0) e (fun bank =>
      ∀ i < D.occurrences.length, Prefix.Step cap i
        ((D.occurrences[i]?).any (selected id (data aux bank)))
        (fun j k => bank (Prefix.address 0 cap j k))) := by
  apply Prefix.checks_congr (sweep_tests _ D e (fun b o idx => Prefix.Step cap idx
    (selected id (data aux b) o) (fun j k => b (Prefix.address 0 cap j k))) ?_)
  · intro b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h i hi
      have hm : (D.occurrences[i], i) ∈ D.occurrences.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
      simpa [List.getElem?_eq_getElem hi] using h (D.occurrences[i],i) hm
    · intro h z hz
      have he := List.mem_zipIdx_iff_getElem?.mp hz
      have hi : z.2 < D.occurrences.length := by
        by_contra! hf
        simp [List.getElem?_eq_none_iff.mpr hf] at he
      simpa [he] using h z.2 hi
  · intro f j off copy env
    apply Prefix.checks_congr (Prefix.stepGen_checks 0 cap j (factorSelect (.add (.lit aux) off) id (f.shift aux)) env)
    intro b
    rw [factorSelect_total id aux f off copy]

end Gadget
end CellSparse

end BorderVNP
end Computability
end OAI
end
