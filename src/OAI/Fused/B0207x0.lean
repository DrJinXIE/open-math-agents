-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0193x1
import OAI.Fused.B0178x2
import OAI.Fused.B0193x0
import Mathlib.Data.List.TakeDrop
import OAI.Fused.B0194x2
import OAI.Fused.B0194x0

-- SOURCE OAI.Computability.BorderVNP.CellProfileAuxRow
section
/-!
# Private flag blocks with local scope

A sparse row guesses its own auxiliary block, checks the flags, then restores
the data bank before the next row. All following instructions, including
arbitrary further guesses, keep their original addressing convention.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro (Op)
open scoped Classical

/-- A local scratch block around a private checker, encoded using two loops.
The loop bodies have constant description length. -/
def localFlags (len : ℕ) (checker : Stmt) : Stmt :=
  .seq (.loop (.lit len) (.fixed .guess))
    (.seq checker (.loop (.lit len)
      (.seq (.fixed (.literal false)) (.seq (.fixed .nand) (.fixed .guard)))))

/-- The loops expand to the actual nondeterministic pushes and deterministic pops. -/
theorem expand_localFlags (len : ℕ) (checker : Stmt) (env : List ℕ) :
    (localFlags len checker).expand env =
      List.replicate len .guess ++ checker.expand env ++ CellMacro.discardBlock len := by
  simp [localFlags, Stmt.expand, NatExpr.eval, CellMacro.discardBlock,
    List.flatMap_def, List.map_const', List.append_assoc]

/-- Allocating and discharging `len` flags adds exactly thirteen binary
instruction symbols per slot to the private stream. -/
theorem work_localFlags (len : ℕ) (checker : Stmt) (env : List ℕ) :
    work (localFlags len checker) env = work checker env + 13 * len := by
  simp [localFlags, work_loop, NatExpr.eval, CellMacro.Op.bits, List.map_const']
  omega

/-- If passing flags imply validity, and a valid data bank has exactly one
passing finite flag vector, the scoped checker is an ordinary multiplicity-one
guard. It leaves both the sign and the original wire bank intact. -/
theorem localFlags_checks (len : ℕ) (checker : Stmt) (env : List ℕ)
    (aux pass : (ℕ → Bool) → Prop) (hchecker : Profile.Tests checker env aux)
    (hsound : ∀ (v : List Bool) (x : Fin len → Bool), aux (lookup (List.ofFn x ++ v)) → pass (lookup v))
    (hunique : ∀ v : List Bool, pass (lookup v) → ∃! x : Fin len → Bool, aux (lookup (List.ofFn x ++ v))) :
    Profile.Tests (localFlags len checker) env pass := by
  intro ops f v
  obtain ⟨canonical, he⟩ : ∃ canonical : Fin len → Bool, ∀ x : Fin len → Bool,
      aux (lookup (List.ofFn x ++ v)) ↔ pass (lookup v) ∧ x = canonical := by
    by_cases h : pass (lookup v)
    · obtain ⟨c, hc, hu⟩ := hunique v h
      exact ⟨c, fun x => ⟨fun hx => ⟨h, hu x hx⟩, fun ⟨_, hx⟩ => hx.symm ▸ hc⟩⟩
    · exact ⟨fun _ => false, fun x => by simp [h, mt (hsound v x) h]⟩
  rw [expand_localFlags, CellMacro.value_uniqueBlock len canonical (pass (lookup v))]
  · by_cases h : pass (lookup v)
    · cases f
      simp [h]
    · simp [h, CellMacro.value_failed]
  · intro x tail
    simpa only [he] using hchecker tail f (List.ofFn x ++ v)

/-- Compact scoped checker for a complete profile record. Auxiliary arrays
are never carried across a record boundary. -/
def profileRow (copies : ℕ) (selector : Port) (w : ℕ) (hist : List ℕ) (routes : List Route) : Stmt :=
  let len := Profile.auxSize copies hist.length
  localFlags len (Profile.profileGen 0 len copies selector w hist routes)

/-- Exact semantics of the scoped profile generator under arbitrary continuations. -/
theorem profileRow_checks (copies : ℕ) (selector : Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) (env : List ℕ) :
    Profile.Tests (profileRow copies selector w hist routes) env
      (fun bank => profileValid bank copies selector w hist routes) := by
  apply localFlags_checks _ _ _ _ _ (Profile.profileGen_checks 0 (Profile.auxSize copies hist.length) copies selector w hist routes env)
  · intro v x h
    exact ((Profile.accept_stack_iff copies selector w hist routes v x).mp h).1
  · intro v h
    let c := Profile.canonicalAux (lookup v) copies hist.length selector w
    refine ⟨c, (Profile.accept_stack_iff ..).mpr ⟨h, rfl⟩, ?_⟩
    intro x hx
    exact ((Profile.accept_stack_iff ..).mp hx).2

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellRecordGuards
section
/-! # Multiplicity-one validation of sparse public wiring records

Profiles allocate and discharge their flags locally. Every row is checked on
the original wire assignment, including zero pins, range equalities and the
presence of each privately referenced site box.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open scoped Classical

/-- One compact private guard for each kind of sparse public record. -/
def recordGuard (boxes : List (List Factor)) : Record → Stmt
  | .zero copies lanes p => zeroRow copies lanes p
  | .equal copies lanes p q => equalRow copies lanes p q
  | .profile copies s w hist routes => profileRow copies s w hist routes
  | .box id _ _ _ => (Term.lit (decide (id < boxes.length))).guard

/-- A sparse record contributes exactly its validity guard and restores all
data and sign slots before the following instruction stream. -/
theorem recordGuard_checks (boxes : List (List Factor)) (r : Record) (env : List ℕ) :
    Profile.Tests (recordGuard boxes r) env (fun bank => r.Valid boxes bank) := by
  cases r with
  | zero copies lanes p =>
    apply Prefix.checks_congr (zeroRow_correct copies lanes p env)
    intro bank
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact zero_checks_iff ..)
  | equal copies lanes p q =>
    apply Prefix.checks_congr (equalRow_correct copies lanes p q env)
    intro bank
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact equal_checks_iff ..)
  | profile copies s w hist routes => exact profileRow_checks copies s w hist routes env
  | box id base copies stride =>
    apply Prefix.checks_congr (term_checks (Term.lit (decide (id < boxes.length))) env)
    intro bank
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => decide_eq_true (of_decide_eq_true h : id < boxes.length),
      fun h => decide_eq_true (of_decide_eq_true h : (Record.box id base copies stride).Valid boxes bank)⟩

/-- The full descriptor stream for public record validity. -/
def Directory.recordGuards (D : Directory) := sequence (D.records.map (recordGuard D.boxes))

/-- Running all descriptor guards checks exactly the record clause in the
signed cell weight, preserving every subsequent continuation. -/
theorem Directory.recordGuards_checks (D : Directory) (env : List ℕ) :
    Profile.Tests D.recordGuards env (fun bank => ∀ r ∈ D.records, r.Valid D.boxes bank) := by
  apply Prefix.checks_congr (sequence_checks D.records (recordGuard D.boxes) env
    (fun r bank => decide (r.Valid D.boxes bank)) (fun r _ => recordGuard_checks D.boxes r env))
  intro bank
  exact Bool.eq_iff_iff.mpr (by simp)

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellRecordGuardsBudget
section
/-! # Private instruction budget for a sparse directory's public guards

The bound covers selector ranges, actual prefix-counter rows, compact route
comparisons, zero pins, equalities, box-presence tests, and the allocation and
disposal of local auxiliary bits. The dimension parameter bounds the public
record fields and number of records before expansion into private bytecode.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Numeric fields affecting work in one public record. A box presence test
only checks its directory index, independently of its eventual contents. -/
def Record.GuardBound (M : ℕ) : Record → Prop
  | .zero c l p => c ≤ M ∧ l ≤ M ∧ Profile.PortBound M p
  | .equal c l p q => c ≤ M ∧ l ≤ M ∧ Profile.PortBound M p ∧ Profile.PortBound M q
  | .box .. => True
  | .profile c s w h rs => c ≤ M ∧ w ≤ M ∧ h.length ≤ M ∧ rs.length ≤ M ∧ Profile.PortBound M s ∧
      ∀ r ∈ rs, r.term ≤ M ∧ r.lanes ≤ M ∧ Profile.PortBound M r.original ∧ Profile.PortBound M r.compact

private theorem port_read_le {M i k : ℕ} {p : CellSparse.Port} (hp : Profile.PortBound M p)
    (hi : i ≤ M) (hk : k ≤ M) : p.atBit i k ≤ M + M*M + M*M := by
  obtain ⟨_,_,_⟩ := hp
  unfold Port.atBit
  gcongr

/-- The length of the working binary stream is bounded by the physical
instruction clock, including every unary offset. -/
theorem work_le_budget (s : Stmt) (env : List ℕ) : work s env ≤ budget (s.expand env) := by
  have h (ops : List Op) : (stream ops).length ≤ (ops.map Op.ticks).sum := by
    induction ops with
    | nil => rfl
    | cons o ops ih =>
      have ho : o.bits.length ≤ o.ticks := by
        cases o <;> simp [Op.bits, Op.ticks]
        omega
      change (o.bits ++ stream ops).length ≤ o.ticks + (ops.map Op.ticks).sum
      rw [List.length_append]
      exact Nat.add_le_add ho ih
  exact (h _).trans (Nat.le_add_right _ _)

private theorem range_cost {M c l : ℕ} (hc : c ≤ M) (hl : l ≤ M) (t : Term) (env : List ℕ)
    (ht : t.nodes ≤ 9) (hread : ∀ i < c, ∀ k < l, t.Bounded (k::i::env) (M+M*M+M*M)) :
    work (.loop (.lit c) (.loop (.lit l) t.guard)) env ≤ 16000*(M+2)^9 := by
  let cost := 9*(M+M*M+M*M+9+20)+5
  have h := work_loop_le (.lit c) _ env (l*cost) (fun i hi =>
    work_loop_le (.lit l) _ (i::env) cost (fun k hk => Term.work_guard_le _ _ (hread i hi k hk) ht))
  change work _ env ≤ c*(l*cost) at h
  apply h.trans
  calc
    _ ≤ M*(M*cost) := by gcongr
    _ ≤ _ := by
      dsimp [cost]
      nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3), Nat.zero_le (M^4),
        Nat.zero_le (M^5), Nat.zero_le (M^6), Nat.zero_le (M^7), Nat.zero_le (M^8), Nat.zero_le (M^9)]

/-- A single bounded record uses at most degree-nine expanded bytecode length. -/
theorem recordGuard_work_le {M : ℕ} (boxes : List (List Factor)) (r : Record) (env : List ℕ)
    (hr : r.GuardBound M) : work (recordGuard boxes r) env ≤ 16000*(M+2)^9 := by
  cases r with
  | zero c l p =>
    obtain ⟨hc,hl,hp⟩ := hr
    apply range_cost hc hl _ env (by simp [Term.nodes])
    intro i hi k hk
    exact port_read_le hp (hi.le.trans hc) (hk.le.trans hl)
  | equal c l p q =>
    obtain ⟨hc,hl,hp,hq⟩ := hr
    apply range_cost hc hl _ env (by simp [Term.nodes])
    intro i hi k hk
    apply (Term.bounded_equal ..).mpr
    exact ⟨port_read_le hp (hi.le.trans hc) (hk.le.trans hl),
      port_read_le hq (hi.le.trans hc) (hk.le.trans hl)⟩
  | box id base c stride =>
    have h : work (recordGuard boxes (.box id base c stride)) env = 7 := rfl
    rw [h]
    have := Nat.one_le_pow 9 (M+2) (by omega)
    omega
  | profile c s w hist routes =>
    obtain ⟨hc, hw, hh, hr, hs, hroutes⟩ := hr
    let len := Profile.auxSize c hist.length
    have hlen : len ≤ (M+1)^3 := by
      change hist.length * ((c+1)*(c+1)) ≤ _
      calc
        _ ≤ (M+1)*((M+1)*(M+1)) := by gcongr; omega
        _ = _ := by ring
    have hb := Profile.budget_polynomial (base := 0) (off := len) env (Nat.zero_le _) hlen
      hc hw hh hr hs hroutes
    have hc' := (work_le_budget _ _).trans hb
    have hpow : (M+1)^3 ≤ (M+2)^9 :=
      (Nat.pow_le_pow_left (by omega : M+1 ≤ M+2) 3).trans (Nat.pow_le_pow_right (by omega) (by decide))
    change work (localFlags len _) env ≤ _
    rw [work_localFlags]
    change work (Profile.profileGen 0 len c s w hist routes) env + 13*len ≤ _
    omega

/-- The sum of the expanded binary lengths of all public record guards. -/
theorem Directory.recordGuards_work_le (D : Directory) (env : List ℕ) (M : ℕ)
    (h : ∀ r ∈ D.records, r.GuardBound M) :
    work D.recordGuards env ≤ D.records.length * (16000*(M+2)^9) := by
  rw [Directory.recordGuards, work_sequence, List.map_map]
  exact sum_map_le D.records _ _ (fun r hr => recordGuard_work_le D.boxes r env (h r hr))

/-- The physical stack decoder's clock for all public record checks is polynomial
of degree ten in the bound on record count and fields. -/
theorem Directory.recordGuards_budget (D : Directory) (env : List ℕ) (M : ℕ) (hn : D.records.length ≤ M)
    (h : ∀ r ∈ D.records, r.GuardBound M) :
    budget (D.recordGuards.expand env) ≤ 80000*(M+2)^10 + 2 := by
  calc
    _ ≤ 5 * work D.recordGuards env + 2 := budget_le _
    _ ≤ 5 * ((M+2) * (16000*(M+2)^9)) + 2 := by
      have he := D.recordGuards_work_le env M h
      gcongr
      apply he.trans
      gcongr; omega
    _ = _ := by ring

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellGadgetAux
section
/-!
# Exact private counts of selected gadget positions

The cell counts every selected gadget ID over all physical factor occurrences.
The tally uses one flag for every prefix and candidate count and checks the
reported binary count against the active final flag. All slots in the guessed
square are forced by the original factor assignments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Gadget

/-- The indicator of selecting this ID at an actual occurrence. -/
def matchAt (D : Directory) (id : ℕ) (bank : ℕ → Bool) (i : ℕ) : Bool :=
  (D.occurrences[i]?).any (selected id bank)

/-- A prefix of the tally is exactly the number of selected occurrences in the list prefix. -/
theorem count_prefix (D : Directory) (id : ℕ) (bank : ℕ → Bool) {n : ℕ} (hn : n ≤ D.occurrences.length) :
    Prefix.count (matchAt D id bank) n =
      ((D.occurrences.take n).map (selected id bank)).count true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n < D.occurrences.length := hn
    rw [Prefix.count, ih hn'.le, ← List.take_concat_get' D.occurrences n hn']
    simp only [List.map_append, List.map_singleton, List.count_append, matchAt, List.getElem?_eq_getElem hn',
      Option.any_some]
    cases selected id bank D.occurrences[n] <;> simp

/-- The final counter is the count in the original ordered occurrence scan. -/
theorem count_matches (D : Directory) (id : ℕ) (bank : ℕ → Bool) :
    Prefix.count (matchAt D id bank) D.occurrences.length =
      (D.occurrences.map (selected id bank)).count true := by
  simpa using count_prefix D id bank le_rfl

/-- Initialization, prefix transitions, and the reported multiplicity at the sole active final
flag. The data bank begins at `off` behind the allocated flags. -/
def Accept (cap off : ℕ) (bits : List ℕ) (id : ℕ) (D : Directory) (b : ℕ → Bool) : Prop :=
  Prefix.Valid cap cap (matchAt D id (Profile.data off b)) (fun i k => b (Prefix.address 0 cap i k)) ∧
    ∀ k ≤ cap, b (Prefix.address 0 cap cap k) = true → word (Profile.data off b) bits = k

/-- The tally checker fixes every flag and compares the supplied count to its true value. -/
theorem accept_iff (cap off : ℕ) (bits : List ℕ) (id : ℕ) (D : Directory) (b : ℕ → Bool) :
    Accept cap off bits id D b ↔
      word (Profile.data off b) bits = Prefix.count (matchAt D id (Profile.data off b)) cap ∧
      ∀ i ≤ cap, ∀ k ≤ cap, b (Prefix.address 0 cap i k) =
        decide (Prefix.count (matchAt D id (Profile.data off b)) i = k) := by
  let m := matchAt D id (Profile.data off b)
  rw [Accept, Prefix.valid_iff]
  constructor
  · rintro ⟨h, final⟩
    have hc := Prefix.count_le m cap
    exact ⟨final (Prefix.count m cap) hc (by rw [h cap le_rfl _ hc]; simp [m]), h⟩
  · rintro ⟨h, flags⟩
    refine ⟨flags, fun k hk hf => ?_⟩
    rw [flags cap le_rfl k hk, decide_eq_true_eq] at hf
    exact h.trans hf

/-- Physical row-major index of each flag in the square. -/
theorem flagAddress (cap : ℕ) (i k : Fin (cap+1)) :
    Prefix.address 0 cap i k = (finProdFinEquiv (i,k)).val := by
  change 0 + i.val * (cap+1) + k.val = k.val + (cap+1) * i.val
  ring

/-- The unique exhaustive physical bit vector of gadget-prefix flags. -/
def canonicalAux (D : Directory) (id : ℕ) (bank : ℕ → Bool)
    (q : Fin ((D.occurrences.length+1)*(D.occurrences.length+1))) : Bool :=
  let cap := D.occurrences.length
  let z := (finProdFinEquiv (m := cap+1) (n := cap+1)).symm q
  decide (Prefix.count (matchAt D id bank) z.1.val = z.2.val)

private theorem canonicalAux_at (D : Directory) (id : ℕ) (bank : ℕ → Bool)
    (i k : Fin (D.occurrences.length + 1)) :
    canonicalAux D id bank (finProdFinEquiv (i,k)) = decide (Prefix.count (matchAt D id bank) i = k) := by
  exact congrArg (fun z : Fin (D.occurrences.length+1) × Fin (D.occurrences.length+1) =>
    decide (Prefix.count (matchAt D id bank) z.1.val = z.2.val)) (finProdFinEquiv.symm_apply_apply (i,k))

/-- Reading the prepended square agrees with the original wire assignment after it.
The report passes precisely when it is the selected count, with exactly one full
auxiliary vector. -/
theorem accept_stack_iff (D : Directory) (id : ℕ) (bits : List ℕ) (v : List Bool)
    (x : Fin ((D.occurrences.length+1)*(D.occurrences.length+1)) → Bool) :
    let cap := D.occurrences.length
    Accept cap ((cap+1)*(cap+1)) bits id D (lookup (List.ofFn x ++ v)) ↔
      word (lookup v) bits = (D.occurrences.map (selected id (lookup v))).count true ∧
        x = canonicalAux D id (lookup v) := by
  let cap := D.occurrences.length
  let b := lookup (List.ofFn x ++ v)
  have hd : Profile.data ((cap+1)*(cap+1)) b = lookup v := funext (lookup_after_prefix x v)
  have hg (i k : Fin (cap+1)) : b (Prefix.address 0 cap i k) = x (finProdFinEquiv (i,k)) := by
    rw [flagAddress]
    exact lookup_prefix x v _
  change Accept cap ((cap+1)*(cap+1)) bits id D b ↔ _
  rw [accept_iff, hd, count_matches]
  apply and_congr_right
  intro _
  constructor
  · intro h
    funext q
    obtain ⟨⟨i,k⟩, rfl⟩ := (finProdFinEquiv (m := cap+1) (n := cap+1)).surjective q
    rw [canonicalAux_at, ← hg]
    exact h i (Nat.le_of_lt_succ i.isLt) k (Nat.le_of_lt_succ k.isLt)
  · rintro rfl i hi k hk
    let i' : Fin (cap+1) := ⟨i, Nat.lt_succ_of_le hi⟩
    let k' : Fin (cap+1) := ⟨k, Nat.lt_succ_of_le hk⟩
    exact (hg i' k').trans (canonicalAux_at ..)

end CellSparse.Gadget

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellGadgetRows
section
/-! # Exact multiplicity-one compilation of announced gadget subtotals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open scoped Classical

namespace Gadget

/-- Check a whole one-hot prefix table followed by the announced binary count. -/
def checker (D : Directory) (id : ℕ) (bits : List ℕ) : Stmt :=
  let cap := D.visitCount
  let aux := (cap+1)*(cap+1)
  .seq (Prefix.initGen 0 cap) (.seq (sweep (stepBody cap aux id) D.blocks 0) (finishCount 0 aux cap bits))

/-- The actual repeated-box traversal and binary comparison implement the auxiliary relation. -/
theorem checker_tests (D : Directory) (id : ℕ) (bits : List ℕ) (e : List ℕ) :
    let cap := D.occurrences.length
    Profile.Tests (checker D id bits) e (Accept cap ((cap+1)*(cap+1)) bits id D) := by
  unfold checker
  rw [D.visitCount_eq]
  apply Prefix.checks_congr (Prefix.seq_checks (Prefix.initGen_checks 0 _ e)
    (Prefix.seq_checks (steps_checks D _ _ id e) (finishCount_checks 0 _ _ bits e)))
  intro b
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Accept, Prefix.Valid, matchAt, and_assoc]

/-- The guessed scratch rectangle is local to one subtotal check. -/
def row (D : Directory) (id : ℕ) (bits : List ℕ) : Stmt :=
  localFlags ((D.visitCount+1)*(D.visitCount+1)) (checker D id bits)

/-- No multiplicative factor is introduced by the auxiliary flags, even in a
sum with arbitrary following guards, signs, and guesses. -/
theorem row_checks (D : Directory) (id : ℕ) (bits : List ℕ) (e : List ℕ) :
    Profile.Tests (row D id bits) e (fun b => word b bits = (D.occurrences.map (selected id b)).count true) := by
  unfold row
  rw [D.visitCount_eq]
  apply localFlags_checks _ _ _ _ _ (checker_tests D id bits e)
  · intro v x h
    exact ((accept_stack_iff D id bits v x).mp h).1
  · intro v h
    refine ⟨canonicalAux D id (lookup v), (accept_stack_iff D id bits v _).mpr ⟨h,rfl⟩, ?_⟩
    intro x hx
    exact ((accept_stack_iff D id bits v x).mp hx).2

end Gadget

/-- Reuse the original wire assignment for every reported gadget position. -/
def Directory.subtotalGuards (D : Directory) : Stmt :=
  sequence (D.reportedCounts.zipIdx.map fun z => Gadget.row D z.2 z.1)

private theorem map_count_true {α : Type*} (xs : List α) (p : α → Bool) :
    (xs.map p).count true = xs.countP p := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases h : p a <;> simp [h, ih]

/-- Every announced count equals the number of actually selected positions. -/
theorem Directory.subtotalGuards_checks (D : Directory) (e : List ℕ) :
    Profile.Tests D.subtotalGuards e (fun b => ∀ a : Fin D.reportedCounts.length,
      D.occurrences.countP (selected a.val b) = word b D.reportedCounts[a]) := by
  apply Prefix.checks_congr (sequence_checks D.reportedCounts.zipIdx
    (fun z => Gadget.row D z.2 z.1) e (fun z b => decide (word b z.1 = (D.occurrences.map (selected z.2 b)).count true))
    (fun z _ => Prefix.checks_congr (Gadget.row_checks D z.2 z.1 e) (fun _ => by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq])))
  intro b
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq, map_count_true]
  constructor
  · intro h a
    have hm : (D.reportedCounts[a],a.val) ∈ D.reportedCounts.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem a.isLt)
    exact (h _ hm).symm
  · intro h z hz
    have he := List.mem_zipIdx_iff_getElem?.mp hz
    have hi : z.2 < D.reportedCounts.length := by
      by_contra! hf
      simp [List.getElem?_eq_none_iff.mpr hf] at he
    have hfield := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans he)
    simpa [← hfield] using (h ⟨z.2,hi⟩).symm

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellGadgetBudget
section
/-! # Native bytecode clocks for announced gadget subtotals

A separate local flag square checks each announced count against the full
occurrence scan. These bounds charge its allocation and disposal, every prefix
candidate, all digit checks, and the unary offsets of reads into the physical bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

private theorem all_nodes (ts : List Term) : (Term.all ts).nodes = (ts.map Term.nodes).sum + ts.length + 1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.all,Term.nodes] at ih ⊢; omega

private theorem all_bounded (ts : List Term) (e : List ℕ) (A : ℕ) (h : ∀ t ∈ ts, t.Bounded e A) :
    (Term.all ts).Bounded e A := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨h _ List.mem_cons_self, ih (fun t ht => h _ (.tail _ ht))⟩

/-- Each binary digit requires nine nodes in an equality and one conjunction. -/
theorem digitChecks_nodes (off : ℕ) (bits : List ℕ) (k : NatExpr) :
    (digitChecks off bits k).nodes = 10*bits.length+1 := by
  simp [digitChecks,all_nodes,List.map_map,Function.comp_def,Term.nodes,List.map_const']
  omega

/-- The digit comparisons read exactly the reported bit addresses behind the scratch bank. -/
theorem digitChecks_bounded (off : ℕ) (bits : List ℕ) (k : NatExpr) (e : List ℕ) {A : ℕ}
    (hb : ∀ b ∈ bits, off+b ≤ A) : (digitChecks off bits k).Bounded e A := by
  apply all_bounded
  intro t ht
  obtain ⟨bi,hbi,rfl⟩ := List.mem_map.mp ht
  exact (Term.bounded_equal ..).mpr ⟨hb _ (List.fst_mem_of_mem_zipIdx hbi),trivial⟩

/-- Charge the final announced-word comparison once per possible subtotal. -/
theorem finishCount_work_le (base off cap : ℕ) (bits : List ℕ) (e : List ℕ) {A N : ℕ}
    (hN : 10*bits.length+4 ≤ N) (hb : ∀ b ∈ bits, off+b ≤ A)
    (hf : ∀ k ≤ cap, Prefix.address base cap cap k ≤ A) :
    work (finishCount base off cap bits) e ≤ (cap+1)*guardCost A N := by
  apply work_loop_le
  intro k hk
  change k < cap+1 at hk
  change (stream (if _ = _ then _ else _)).length ≤ _
  have hflag := hf k (by omega)
  split <;> apply Term.work_guard_le
  · exact ⟨hflag,digitChecks_bounded off bits _ (k::e) hb⟩
  · simp only [Term.implies,Term.nodes,Prefix.nodes_flagTerm,digitChecks_nodes]; omega
  · exact hflag
  · simp [Term.nodes]; omega

private theorem cost_mono {A N N' : ℕ} (h : N ≤ N') : guardCost A N ≤ guardCost A N' := by
  unfold guardCost; gcongr

namespace Gadget

/-- A node cap covering both the occurrence transition test and final reported digits. -/
def nodeCap (M B : ℕ) := 4*factorNodeBound M+19 + (10*B+4)

/-- The scratch square contains every row/candidate address from zero to the final prefix. -/
theorem address_le_square {cap i k : ℕ} (hi : i ≤ cap) (hk : k ≤ cap) :
    Prefix.address 0 cap i k ≤ (cap+1)*(cap+1) := by
  calc
    _ ≤ cap*(cap+1)+cap := by unfold Prefix.address; rw [Nat.zero_add]; gcongr
    _ ≤ _ := by rw [Nat.succ_mul]; omega

/-- All initialization, occurrence transition and final-report guards for one ID. -/
theorem checker_work_le (D : Directory) (id : ℕ) (bits : List ℕ) (e : List ℕ) {M A B : ℕ}
    (h : D.BoxBounds M A) (hlen : bits.length ≤ B) (hbits : ∀ b ∈ bits, b ≤ A) :
    let c := D.visitCount
    let s := (c+1)*(c+1)
    work (checker D id bits) e ≤ (c+2)*((c+1)*guardCost (s+A) (nodeCap M B)) := by
  let c := D.visitCount
  let s := (c+1)*(c+1)
  let n := nodeCap M B
  have hf (i k : ℕ) (hi : i ≤ c) (hk : k ≤ c) : Prefix.address 0 c i k ≤ s+A :=
    (address_le_square hi hk).trans (Nat.le_add_right _ _)
  have h₀ := Prefix.initGen_work_le 0 c (s+A) n e (by dsimp [n,nodeCap]; omega) (fun k hk => hf 0 k (by omega) hk)
  have hs := steps_work_le D c s id e h (fun i hi k hk => hf i k hi hk)
  have hn : 4*factorNodeBound M+19 ≤ n := Nat.le_add_right _ _
  have h₁ := hs.trans (Nat.mul_le_mul_left c (Nat.mul_le_mul_left (c+1) (cost_mono hn)))
  have h₂ := finishCount_work_le 0 s c bits e (N := n) (A := s+A)
    (by dsimp [n,nodeCap]; omega) (fun b hb => Nat.add_le_add_left (hbits _ hb) _) (fun k hk => hf c k le_rfl hk)
  simp only [checker,work_seq]
  apply (Nat.add_le_add h₀ (Nat.add_le_add h₁ h₂)).trans
  change _ ≤ (c+2)*((c+1)*guardCost (s+A) n)
  rw [Nat.add_mul c 2, Nat.two_mul]
  omega

/-- Cost per ID, including both loops that allocate and discard the scratch flags. -/
def rowWork (cap M A B : ℕ) :=
  let s := (cap+1)*(cap+1)
  (cap+2)*((cap+1)*guardCost (s+A) (nodeCap M B))+13*s

theorem row_work_le (D : Directory) (id : ℕ) (bits : List ℕ) (e : List ℕ) {M A B : ℕ}
    (h : D.BoxBounds M A) (hlen : bits.length ≤ B) (hbits : ∀ b ∈ bits, b ≤ A) :
    work (row D id bits) e ≤ rowWork D.visitCount M A B := by
  rw [row,work_localFlags]
  exact Nat.add_le_add_right (checker_work_le D id bits e h hlen hbits) _

end Gadget

/-- Sum every reported gadget ID, charging the actual static list and the maximal digit width. -/
theorem Directory.subtotalGuards_work_le (D : Directory) (e : List ℕ) {M A B : ℕ} (h : D.BoxBounds M A)
    (hbits : ∀ bits ∈ D.reportedCounts, bits.length ≤ B ∧ ∀ b ∈ bits, b ≤ A) :
    work D.subtotalGuards e ≤ D.reportedCounts.length*Gadget.rowWork D.visitCount M A B := by
  rw [subtotalGuards,work_sequence,List.map_map]
  apply (sum_map_le D.reportedCounts.zipIdx _ _ ?_).trans_eq (by rw [List.length_zipIdx])
  intro z hz
  obtain ⟨hl,ha⟩ := hbits z.1 (List.fst_mem_of_mem_zipIdx hz)
  exact Gadget.row_work_le D z.2 z.1 e h hl ha

/-- A fixed degree-eight work bound allowing cubic physical bank addresses. -/
theorem Directory.subtotalGuards_work_polynomial (D : Directory) (e : List ℕ) {M A : ℕ}
    (h : D.BoxBounds M A) (hc : D.visitCount ≤ M) (hr : D.reportedCounts.length ≤ M) (ha : A ≤ 4*(M+1)^3)
    (hbits : ∀ bits ∈ D.reportedCounts, bits.length ≤ M ∧ ∀ b ∈ bits, b ≤ A) :
    work D.subtotalGuards e ≤ 5000*(M+2)^8 := by
  apply (D.subtotalGuards_work_le e h hbits).trans
  calc
    _ ≤ M*Gadget.rowWork M M (4*(M+1)^3) M := by dsimp [Gadget.rowWork,guardCost]; gcongr
    _ ≤ _ := by
      unfold Gadget.rowWork Gadget.nodeCap guardCost factorNodeBound
      nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3), Nat.zero_le (M^4),
        Nat.zero_le (M^5), Nat.zero_le (M^6), Nat.zero_le (M^7), Nat.zero_le (M^8)]

/-- Private bytecode interpreter clock for every announced gadget subtotal combined. -/
theorem Directory.subtotalGuards_budget_polynomial (D : Directory) (e : List ℕ) {M A : ℕ}
    (h : D.BoxBounds M A) (hc : D.visitCount ≤ M) (hr : D.reportedCounts.length ≤ M) (ha : A ≤ 4*(M+1)^3)
    (hbits : ∀ bits ∈ D.reportedCounts, bits.length ≤ M ∧ ∀ b ∈ bits, b ≤ A) :
    budget (D.subtotalGuards.expand e) ≤ 25000*(M+2)^8+2 := by
  apply (budget_le _).trans
  change 5*work D.subtotalGuards e+2 ≤ _
  rw [show 25000 = 5*5000 by decide, Nat.mul_assoc]
  gcongr
  exact D.subtotalGuards_work_polynomial e h hc hr ha hbits

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseCompiled
section
/-! # Compiling a sparse private cell validator

The generated program guesses the private wire bank once. It checks each copy
of each site box, validates the advertised subtotals in binary, and returns
the signed sum of the passing assignments. Temporary one-hot banks contribute
exactly one extension of each passing assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open scoped Classical

/-- Both conditions on the list of advertised gadget counts. -/
def Directory.countGuards (D : Directory) : Stmt := .seq D.rangeGuard D.subtotalGuards

/-- The combined count check rejects unrecognized identifiers and verifies every announced subtotal. -/
theorem Directory.countGuards_checks (D : Directory) (e : List ℕ) :
    Profile.Tests D.countGuards e (fun b =>
      D.occurrences.all (selectedInRange D.reportedCounts.length b) = true ∧
        ∀ id : Fin D.reportedCounts.length, D.occurrences.countP (selected id.val b) = word b D.reportedCounts[id]) := by
  apply Prefix.checks_congr (Prefix.seq_checks (D.rangeGuard_checks e) (D.subtotalGuards_checks e))
  intro b
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, selectedInRange]

/-- Check an assignment to the cell's private and external wires. -/
def Directory.checkAssignment (D : Directory) : Stmt :=
  .seq D.recordGuards (.seq (sweep (factorBody 0) D.blocks 0) D.countGuards)

/-- For an arbitrary physical wire assignment and incoming sign and guard, the
compiled sparse checker evaluates to the exact signed weight of the cell. -/
theorem Directory.value_checkAssignment (D : Directory) (e : List ℕ) (f : Flags) (v : List Bool) :
    value (D.checkAssignment.expand e) f v = TeamTape.haltWeight f.ok f.minus * D.weight (lookup v) := by
  let wires := @decide (∀ r ∈ D.records, r.Valid D.boxes (lookup v)) (Classical.propDecidable _)
  let counts := @decide (D.occurrences.all (selectedInRange D.reportedCounts.length (lookup v)) = true ∧
    ∀ id : Fin D.reportedCounts.length,
      D.occurrences.countP (selected id.val (lookup v)) = word (lookup v) D.reportedCounts[id]) (Classical.propDecidable _)
  let g := D.factorFlags (lookup v) ⟨f.ok && wires, f.minus⟩
  have hdata : Profile.data 0 (lookup v) = lookup v := funext fun i => by simp [Profile.data]
  calc
    value (D.checkAssignment.expand e) f v =
        value ((sweep (factorBody 0) D.blocks 0).expand e ++ D.countGuards.expand e)
          ⟨f.ok && wires, f.minus⟩ v := by
      simpa only [checkAssignment, Stmt.expand, wires] using D.recordGuards_checks e
        ((sweep (factorBody 0) D.blocks 0).expand e ++ D.countGuards.expand e) f v
    _ = value (D.countGuards.expand e) g v := by
      simpa only [hdata, g, factorFlags] using factor_sweep D 0 e (D.countGuards.expand e) ⟨f.ok && wires,f.minus⟩ v
    _ = TeamTape.haltWeight (g.ok && counts) g.minus := by
      simpa only [List.append_nil, value, counts] using D.countGuards_checks e [] g v
    _ = TeamTape.haltWeight f.ok f.minus * D.weight (lookup v) :=
      D.weight_eq_signedGuards (lookup v) f wires counts (by simp [wires]) (by simp [counts])

/-- The sole private-wire guessing block followed by the complete sparse validator. -/
def Directory.program (D : Directory) (privateWires : ℕ) : Stmt :=
  .seq (.loop (.lit privateWires) (.fixed .guess)) D.checkAssignment

/-- Complete signed cell multiplicity, including every private wire exactly once. -/
theorem Directory.value_program (D : Directory) (privateWires : ℕ) (e : List ℕ) (external : List Bool) :
    value ((D.program privateWires).expand e) ⟨true,false⟩ external =
      ∑ x : Fin privateWires → Bool, D.weight (lookup (List.ofFn x ++ external)) := by
  have h : ((D.program privateWires).expand e) =
      List.replicate privateWires .guess ++ D.checkAssignment.expand e := by
    simp [program, Stmt.expand, NatExpr.eval, List.flatMap_def, List.map_const']
  rw [h, value_guessBlock]
  apply Finset.sum_congr rfl
  intro x _
  simp [D.value_checkAssignment, TeamTape.haltWeight]

/-- The finite stack instruction interpreter gives the same signed count when
supplied with the privately expanded stream and its verified execution budget. -/
theorem Directory.execute_program (D : Directory) (privateWires : ℕ) (external : List Bool) (t : ℕ)
    (h : budget ((D.program privateWires).expand []) ≤ t) :
    let ops := (D.program privateWires).expand []
    let start := ((⟨true,false⟩ : Flags), (.fetch : CellMacro.Phase))
    let input := bank (stream ops) external []
    VPVNP.RAMTape.StopsWithin code t start input ∧
      TeamStack.paths code negative t start input =
        ∑ x : Fin privateWires → Bool, D.weight (lookup (List.ofFn x ++ external)) := by
  obtain ⟨hs,hv⟩ := execute ((D.program privateWires).expand []) ⟨true,false⟩ external t h
  exact ⟨hs,hv.trans (D.value_program privateWires [] external)⟩

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCellAddressExecution
section
/-! # Private wire guessing with uniquely forced site staging words

The actual sparse bytecode guesses one flat vector. Splitting that vector at
the private wire end realizes a pair of compact vectors. Whenever all the
staging checks force one word at each site, the bytecode therefore sums the
original local table product once for each wire assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing CellSparse CellMacro
open scoped Classical

private def splitGuess (m n : ℕ) : (Fin m → Bool) × (Fin n → Bool) ≃ (Fin (m+n) → Bool) where
  toFun p := Fin.append p.1 p.2
  invFun f := (fun i => f (Fin.castAdd n i),fun i => f (Fin.natAdd m i))
  left_inv p := by ext i <;> simp
  right_inv f := by
    funext i
    cases i using Fin.addCases <;> simp

variable {D m n s : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (aux : N.Site → ℕ)

/-- Local sparse bytecode sums precisely the product on the true shared wires, provided
its records check the site staging values and evaluate the constituent site tables. -/
theorem program_factor (dir : Directory) (table : N.Tables ℤ)
    (x : Fin (suppliedSize N cell c) → Bool)
    (expected : (Fin (guessedSize N cell c) → Bool) → ∀ v : {v : N.Site // cell v = c}, Fin (aux v.val) → Bool)
    (check : ∀ g a, dir.weight (lookup (bank N cell c aux g a x)) =
      if siteWords N cell c siteID aux a = expected g then factor N cell c edgeID portID table g x else 0)
    (env : List ℕ) :
    value ((dir.program (externalBase N cell c aux)).expand env) ⟨true,false⟩ (List.ofFn x) =
      ∑ g, factor N cell c edgeID portID table g x := by
  rw [Directory.value_program,externalBase,
    ← (splitGuess (guessedSize N cell c) (siteSize N cell c aux)).sum_comp,
    Fintype.sum_prod_type]
  change (∑ g, ∑ a, dir.weight (lookup (List.ofFn (Fin.append g a) ++ List.ofFn x))) = _
  simp only [List.ofFn_fin_append,List.append_assoc]
  change (∑ g, ∑ a, dir.weight (lookup (bank N cell c aux g a x))) = _
  simp only [check]
  exact sum_staged N cell c siteID aux expected _

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileCompact
section
/-! # Public size of the serialized private profile generator

The descriptor stores syntax for each term and route. Its number of tags is independent
of the number of copies and of the number of lanes on a route. Numeric fields contribute
their binary lengths. Copy, candidate and lane repetitions are generated privately.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

@[simp] theorem NatExpr.mass_weaken (a : NatExpr) : a.weaken.mass = a.mass := by
  induction a <;> simp [weaken,mass, *]

@[simp] theorem Term.mass_weaken (a : Term) : a.weaken.mass = a.mass := by
  induction a <;> simp [weaken,mass, *]

@[simp] theorem Term.mass_equal (a b : Term) : (a.equal b).mass = 2*a.mass+2*b.mass+5 := by
  simp [equal,mass]; omega

@[simp] theorem Term.mass_any (xs : List Term) : (Term.any xs).mass = (xs.map Term.mass).sum+xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons t ts ih => simp [Term.any,Term.mass] at ih ⊢; omega

namespace Prefix

@[simp] theorem mass_flagTerm (base cap : ℕ) (i k : NatExpr) :
    (flagTerm base cap i k).mass = 6+i.mass+k.mass := by
  simp [flagTerm,Term.mass,NatExpr.mass]; omega

/-- All rows reuse the same initialization program. -/
theorem initGen_mass_le (base cap : ℕ) : (initGen base cap).mass ≤ 300 := by
  let f := flagTerm base cap (.lit 0) (.index 0)
  have h := f.guard_mass_le
  have h' := f.not.guard_mass_le
  change 2+(3+f.guard.mass+f.not.guard.mass) ≤ 300
  simp [f,Term.mass,NatExpr.mass] at h h' ⊢
  omega

/-- A symbolic single-row check has fixed syntax outside the two copies of the
compiled match test. The size bound includes all gate expansion and temporary reads. -/
theorem stepGen_mass_le (base cap : ℕ) (i : NatExpr) (m : Term) :
    (stepGen base cap i m).mass ≤ 2000+160*i.mass+120*m.mass := by
  let k := NatExpr.index 0
  let a := rowTest base cap i.weaken k m.weaken (.lit false)
  let b := rowTest base cap i.weaken k m.weaken (flagTerm base cap i.weaken (.sub k (.lit 1)))
  have ha := a.guard_mass_le
  have hb := b.guard_mass_le
  change 2+(3+a.guard.mass+b.guard.mass) ≤ _
  simp only [a,b,k,rowTest,Term.mass_equal,Term.mass,mass_flagTerm,NatExpr.mass,
    Term.mass_weaken,NatExpr.mass_weaken] at ha hb ⊢
  omega

/-- Prefix initialization and all transitions occupy a single compact program even
when the number of prefix flags grows quadratically. -/
theorem generator_mass_le (base copies cap : ℕ) (m : NatExpr → Term) :
    (generator base copies cap m).mass ≤ 2500+120*(m (.index 0)).mass := by
  have h := initGen_mass_le base cap
  have h' := stepGen_mass_le base cap (.index 0) (m (.index 0))
  simp only [NatExpr.mass] at h'
  simp only [generator,Stmt.mass,NatExpr.mass]; omega

end Prefix

namespace Profile

open Prefix

private theorem mass_wordIs (as : List NatExpr) (j D : ℕ) (h : ∀ a ∈ as, a.mass ≤ D) :
    (wordIs as j).mass ≤ (10+2*D)*as.length+1 := by
  induction as generalizing j with
  | nil => simp [wordIs,Term.mass]
  | cons a as ih =>
    have he := ih (j/2) (fun b hb => h _ (.tail _ hb))
    have hf := h a List.mem_cons_self
    simp only [wordIs,Term.mass,Term.mass_equal,List.length_cons,Nat.mul_succ]; omega

private theorem mass_selector (off : ℕ) (p : Port) (w t depth : ℕ) :
    (selectTerm off p w t (.index depth)).mass ≤ 40*w+1 := by
  apply (mass_wordIs _ t 15 ?_).trans
  · simp
  · intro a ha; obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    simp [portExpr,Port.expr,NatExpr.mass]

private theorem mass_range (off copies : ℕ) (s : Port) (w terms : ℕ) :
    (rangeGen off copies s w terms).mass ≤ 600*(w+1)*(terms+1) := by
  let ts := (List.range terms).map fun t => selectTerm off s w t (.index 0)
  have h := (Term.any ts).guard_mass_le
  have ht := sum_map_le ts Term.mass (40*w+1) (fun x hx => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx; exact mass_selector ..)
  have hl : ts.length = terms := by simp [ts]
  rw [Term.mass_any,hl] at h
  rw [hl] at ht
  change 2+(Term.any ts).guard.mass ≤ _
  nlinarith

private theorem mass_term (base off copies : ℕ) (s : Port) (w t adv : ℕ) :
    (termGen base off copies s w t adv).mass ≤ 6000*(w+1) := by
  let origin := termBase base copies t
  have h := generator_mass_le origin copies copies (selectTerm off s w t)
  have hs := mass_selector off s w t 0
  have hfin : ((if adv ≤ copies then flagTerm origin copies (.lit copies) (.lit adv)
      else .lit false).guard).mass ≤ 114 := by
    split <;> apply (Term.guard_mass_le _).trans <;> simp [Term.mass,NatExpr.mass]
  change 1+_+_ ≤ _
  dsimp only [origin] at h hfin
  omega

private theorem mass_route (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) :
    (routeGen base off copies s w terms r).mass ≤ 2000*(w+1) := by
  have h := (laneTest base off copies s w r).guard_mass_le
  have hs := mass_selector off s w r.term 2
  simp only [laneTest,Term.implies,Term.mass,Term.mass_equal,mass_flagTerm,NatExpr.mass,
    portExpr,Port.expr] at h
  have ht := (Term.lit (decide (r.term < terms))).guard_mass_le
  simp only [Term.mass] at ht
  simp only [routeGen,Stmt.mass,NatExpr.mass,laneTest,Term.implies,portExpr,Port.expr]; omega

/-- Static syntax is linear in the selector bit width and in the number of term
and route records, independently of copies, histogram counts and route lane counts. -/
theorem profileGen_mass_le (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (routes : List Route) :
    (profileGen base off copies s w hist routes).mass ≤ 10000*(w+1)*(hist.length+routes.length+1) := by
  have h₀ := mass_range off copies s w hist.length
  have h₁ := sum_map_le hist.zipIdx (fun p => (termGen base off copies s w p.2 p.1).mass)
    (6000*(w+1)) (fun p _ => mass_term ..)
  have h₂ := sum_map_le routes (fun r => (routeGen base off copies s w hist.length r).mass)
    (2000*(w+1)) (fun r _ => mass_route ..)
  simp only [List.length_zipIdx] at h₁
  simp only [profileGen,Stmt.mass,mass_sequence,List.map_map,Function.comp_def,List.length_map,List.length_zipIdx]
  nlinarith

/-- The actual public serialization has only logarithmic dependence on its largest
numeric field. The iteration counts themselves appear once in binary. -/
theorem profileGen_code_le (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (routes : List Route) :
    let P := profileGen base off copies s w hist routes
    P.code.length ≤ 10000*(w+1)*(hist.length+routes.length+1)*(2*P.field.size+10) :=
  (Stmt.code_length_le _).trans (Nat.mul_le_mul_right _ (profileGen_mass_le ..))

end Profile
end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellCompactFields
section
/-! # Bounding numeric fields in a compact profile descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Every literal and lexical counter embedded in the Boolean test fits in the
given numerical bound. This measures syntax before private expansion. -/
def Term.Fields (M : ℕ) : Term → Prop
  | .lit _ => True
  | .wire a => a.field ≤ M
  | .paramBit a b => a.field ≤ M ∧ b.field ≤ M
  | .not a => a.Fields M
  | .and a b | .or a b => a.Fields M ∧ b.Fields M

theorem field_sequence_le (l : List Stmt) {M : ℕ} (hl : ∀ s ∈ l, s.field ≤ M) : (sequence l).field ≤ M := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons s l ih => exact max_le (hl s List.mem_cons_self) (ih fun t ht => hl _ (.tail _ ht))

@[simp] theorem Term.fields_equal (a b : Term) (M : ℕ) : (a.equal b).Fields M ↔ a.Fields M ∧ b.Fields M := by
  simp [equal,Fields]

theorem Term.fields_any (ts : List Term) (M : ℕ) (h : ∀ a ∈ ts, a.Fields M) : (Term.any ts).Fields M := by
  induction ts with
  | nil => trivial
  | cons a ts ih => exact ⟨h a List.mem_cons_self,ih (fun t ht => h _ (.tail _ ht))⟩

theorem NatExpr.field_weaken_le (a : NatExpr) : a.weaken.field ≤ a.field + 1 := by
  induction a <;> simp [weaken,field] <;> omega

/-- Shift to the candidate-count scope, reserving one extra unit for its lexical
counter depth. -/
theorem Term.fields_weaken (a : Term) {M : ℕ} (ha : a.Fields M) : a.weaken.Fields (M+1) := by
  induction a with
  | lit _ => trivial
  | wire v => exact v.field_weaken_le.trans (Nat.succ_le_succ ha)
  | paramBit v i => exact ⟨v.field_weaken_le.trans (Nat.succ_le_succ ha.1),i.field_weaken_le.trans (Nat.succ_le_succ ha.2)⟩
  | not a ih => exact ih ha
  | and a b ih ih' | or a b ih ih' => exact ⟨ih ha.1,ih' ha.2⟩

/-- Compiler-generated temporary depths do not exceed the starting depth plus
the Boolean node count. All other numeric fields come from the test itself. -/
theorem Term.emit_field_le (t : Term) {d M : ℕ} (hm : t.Fields M) (hd : d+t.nodes ≤ M) :
    (t.emit d).field ≤ M := by
  induction t generalizing d with
  | lit _ => exact Nat.zero_le _
  | wire a => exact max_le (show d ≤ M by omega) hm
  | paramBit a b => exact max_le hm.1 hm.2
  | not a ih =>
    simp only [nodes] at hd
    exact max_le (ih hm (by omega)) (Nat.zero_le _)
  | and a b ha hb | or a b ha hb =>
    simp only [nodes] at hd
    have he := ha hm.1 (show d+a.nodes ≤ M by omega)
    have hf := hb hm.2 (show d+1+b.nodes ≤ M by omega)
    simp [emit,sequence,Stmt.field,flip,he,hf]

theorem Term.guard_field_le (t : Term) {M : ℕ} (hm : t.Fields M) (hn : t.nodes ≤ M) : t.guard.field ≤ M :=
  max_le (t.emit_field_le hm (by simpa using hn)) (Nat.zero_le _)

namespace Prefix

private theorem flag_fields (base cap : ℕ) (i k : NatExpr) {M : ℕ} (hb : base ≤ M) (hc : cap+1 ≤ M)
    (hi : i.field ≤ M) (hk : k.field ≤ M) : (flagTerm base cap i k).Fields M := by
  simp [flagTerm,Term.Fields,NatExpr.field,hb,hc,hi,hk]

/-- Numeric fields in the prefix generator are bounded by its explicit origin,
dimension, selector fields and the selector's bounded temporary depth. -/
theorem generator_field_le (base copies cap : ℕ) (m : NatExpr → Term) (M : ℕ)
    (hb : base ≤ M+1) (hc : cap+1 ≤ M+1) (hj : copies ≤ M+1)
    (hm : (m (.index 0)).Fields M) (hn : 4*(m (.index 0)).nodes+19 ≤ M+1) :
    (generator base copies cap m).field ≤ M+1 := by
  have hz : (flagTerm base cap (.lit 0) (.index 0)).Fields (M+1) := flag_fields _ _ _ _ hb hc (Nat.zero_le _) (Nat.zero_le _)
  have hinit : (initGen base cap).field ≤ M+1 := by
    simp only [initGen,Stmt.field,NatExpr.field,max_le_iff]
    exact ⟨hc,⟨Nat.zero_le _,Nat.zero_le _⟩,
      (Term.guard_field_le _ hz (by simp)),
      (Term.guard_field_le _ hz (by simp [Term.nodes]; omega))⟩
  have test (prior : Term) (hp : prior.Fields (M+1)) (hs : prior.nodes = 1) :
      (rowTest base cap (.index 1) (.index 0) (m (.index 0)).weaken prior).guard.field ≤ M+1 := by
    apply Term.guard_field_le
    · simp only [rowTest, Term.fields_equal, Term.Fields]
      refine ⟨flag_fields _ _ _ _ hb hc ?_ (Nat.zero_le _),
        ⟨Term.fields_weaken _ hm,flag_fields _ _ _ _ hb hc (by change 1 ≤ M+1; omega) (Nat.zero_le _)⟩,
        Term.fields_weaken _ hm,hp⟩
      simp [NatExpr.field]
    · simp [rowTest,Term.nodes,hs]; omega
  have h₀ := test (.lit false) trivial rfl
  have h₁ := test (flagTerm base cap (.index 1) (NatExpr.sub (.index 0) (.lit 1))) (flag_fields _ _ _ _ hb hc
    (by change 1 ≤ M+1; omega) (by simp [NatExpr.field])) rfl
  simp only [generator,Stmt.field,max_le_iff,NatExpr.field,stepGen,NatExpr.weaken]
  exact ⟨hinit,hj,hc,⟨Nat.zero_le _,Nat.zero_le _⟩,h₀,h₁⟩

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileBinarySize
section
/-! # Logarithmic numeric fields of the sparse profile descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix

private theorem wordIs_fields (as : List NatExpr) (j B : ℕ) (h : ∀ a ∈ as, a.field ≤ B) :
    (wordIs as j).Fields B := by
  induction as generalizing j with
  | nil => trivial
  | cons a as ih =>
    exact ⟨(Term.fields_equal ..).mpr ⟨h _ List.mem_cons_self,trivial⟩,ih _ (fun j hj => h _ (.tail _ hj))⟩

private theorem port_fields (off : ℕ) (p : Port) (i k : NatExpr) {B : ℕ} (ho : off ≤ B)
    (hp : PortBound B p) (hi : i.field ≤ B) (hk : k.field ≤ B) : (portExpr off p i k).field ≤ B := by
  simp [portExpr,Port.expr,NatExpr.field,ho,hp.1,hp.2.1,hp.2.2,hi,hk]

private theorem selectTerm_fields (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) {B : ℕ}
    (ho : off ≤ B) (hp : PortBound B p) (hw : w ≤ B) (hi : i.field ≤ B) :
    (selectTerm off p w t i).Fields B := by
  apply wordIs_fields
  intro a ha
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
  exact port_fields _ _ _ _ ho hp hi ((List.mem_range.mp hk).le.trans hw)

private theorem flag_fields' (base cap : ℕ) (i k : NatExpr) {B : ℕ} (hb : base ≤ B) (hc : cap+1 ≤ B)
    (hi : i.field ≤ B) (hk : k.field ≤ B) : (flagTerm base cap i k).Fields B := by
  simp [flagTerm,Term.Fields,NatExpr.field,hb,hc,hi,hk]

private theorem portBound_mono {M B : ℕ} {p : Port} (h : PortBound M p) (hle : M ≤ B) : PortBound B p :=
  ⟨h.1.trans hle,h.2.1.trans hle,h.2.2.trans hle⟩

private theorem nodes_range (off : ℕ) (s : Port) (w terms : ℕ) :
    (Term.any ((List.range terms).map fun t => selectTerm off s w t (.index 0))).nodes ≤ maxNodes w terms := by
  rw [Term.nodes_any, List.length_map, List.length_range]
  have hh := sum_map_le ((List.range terms).map fun t => selectTerm off s w t (.index 0)) Term.nodes
    (10*w+1) (fun v hv => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv; simp)
  simp only [List.length_map,List.length_range] at hh
  unfold maxNodes
  nlinarith

/-- The largest literal in the descriptor is bounded cubically by the numeric
cell scale. Scratch offsets are charged alongside original wire and flag offsets. -/
theorem profileGen_field_le {base off copies w M : ℕ} {s : Port} {hist : List ℕ} {routes : List Route}
    (hbase : base ≤ (M+1)^3) (hoff : off ≤ (M+1)^3) (hc : copies ≤ M) (hw : w ≤ M)
    (hh : hist.length ≤ M) (hs : PortBound M s)
    (hroute : ∀ r ∈ routes, r.term ≤ M ∧ r.lanes ≤ M ∧ PortBound M r.original ∧ PortBound M r.compact) :
    (profileGen base off copies s w hist routes).field ≤ 100*(M+2)^3+1 := by
  let B := 100*(M+2)^3
  have hMB : M+3 ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have ho : off ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hs' : PortBound B s := portBound_mono hs (by omega)
  have horig (t : ℕ) (ht : t ≤ M) : termBase base copies t ≤ B := by
    unfold termBase
    calc
      _ ≤ (M+1)^3+M*((M+1)*(M+1)) := by gcongr
      _ ≤ _ := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hmax : maxNodes w hist.length ≤ B := by
    unfold maxNodes
    calc
      _ ≤ (40*M+40)*(M+1) := by gcongr
      _ ≤ _ := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hrow : 4*(10*w+1)+19 ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  change _ ≤ B+1
  refine max_le ?_ (max_le (field_sequence_le _ ?_) (field_sequence_le _ ?_))
  · apply Nat.le_succ_of_le
    apply max_le (hc.trans (by omega))
    apply Term.guard_field_le
    · apply Term.fields_any
      intro a ha
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
      exact selectTerm_fields _ _ _ _ _ ho hs' (by omega) (Nat.zero_le _)
    · exact (nodes_range off s w hist.length).trans hmax
  · intro st hst
    obtain ⟨⟨adv,t⟩,hp,rfl⟩ := List.mem_map.mp hst
    have ht : t < hist.length := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)).1
    have hb := horig t (ht.le.trans hh)
    apply max_le
    · exact generator_field_le _ _ _ _ B hb.step (by omega) (by omega)
        (selectTerm_fields _ _ _ _ _ ho hs' (by omega) (Nat.zero_le _))
        (by simp [selectTerm_nodes]; omega)
    · apply Nat.le_succ_of_le
      split <;> rename_i h <;> apply Term.guard_field_le
      · exact flag_fields' _ _ _ _ hb (by omega) (by change copies ≤ B; omega) (by change adv ≤ B; omega)
      · simp; omega
      · trivial
      · change 1 ≤ B; omega
  · intro st hst
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hst
    obtain ⟨ht,hl,hpo,hpc⟩ := hroute r hr
    have hb := horig r.term ht
    apply Nat.le_succ_of_le
    apply max_le (Term.guard_field_le (.lit _) trivial (by change 1 ≤ B; omega))
    refine max_le (show copies ≤ B by omega) (max_le (show copies+1 ≤ B by omega)
      (max_le (show r.lanes ≤ B by omega) (Term.guard_field_le _ ?_ ?_)))
    · simp only [laneTest,Term.implies,Term.Fields,Term.fields_equal]
      refine ⟨⟨selectTerm_fields _ _ _ _ _ ho hs' (by omega) (by change 2 ≤ B; omega),
        flag_fields' _ _ _ _ hb (by omega) (by change 2 ≤ B; omega) (by change 1 ≤ B; omega)⟩,?_,?_⟩
      · exact port_fields _ _ _ _ ho (portBound_mono hpo (by omega)) (by change 2 ≤ B; omega) (Nat.zero_le _)
      · exact port_fields _ _ _ _ ho (portBound_mono hpc (by omega)) (by change 1 ≤ B; omega) (Nat.zero_le _)
    · simp [laneTest,Term.implies,Term.nodes]; omega

/-- The public descriptor length is linear in its list of local terms and routes and
in the selector width, with only a binary-length factor for the potentially large
repeat counts and addresses. -/
theorem profileGen_binary_length_le {base off copies w M : ℕ} {s : Port} {hist : List ℕ} {routes : List Route}
    (hbase : base ≤ (M+1)^3) (hoff : off ≤ (M+1)^3) (hc : copies ≤ M) (hw : w ≤ M)
    (hh : hist.length ≤ M) (hs : PortBound M s)
    (hroute : ∀ r ∈ routes, r.term ≤ M ∧ r.lanes ≤ M ∧ PortBound M r.original ∧ PortBound M r.compact) :
    (profileGen base off copies s w hist routes).code.length ≤
      10000*(w+1)*(hist.length+routes.length+1)*(2*(100*(M+2)^3+1).size+10) := by
  apply (profileGen_code_le ..).trans
  gcongr
  exact Nat.size_le_size (profileGen_field_le hbase hoff hc hw hh hs hroute)

end CellSparse.Profile

end BorderVNP
end Computability
end OAI
end
