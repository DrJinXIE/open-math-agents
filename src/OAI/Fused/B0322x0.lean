-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0307x3
import OAI.Fused.B0258x11

-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCellTracePositive
section
/-! # Exact cardinality of field-only checker traces

The repeated field directory contains only gadget factors. Each signed factor
pass therefore pushes a literal false before the sign instruction. All
successful native residual tapes have positive sign. Hence the signed value
zero or one is their actual cardinality.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Copied

open Crossing CellSparse CellMacro FieldDirectory

private inductive PreservesSign : List Op → Prop where
  | nil : PreservesSign []
  | cons {o ops} (safe : o ≠ .sign) (tail : PreservesSign ops) : PreservesSign (o :: ops)
  | signFalse {ops} (tail : PreservesSign ops) : PreservesSign (.literal false :: .sign :: ops)

private theorem appendSafe {a b : List Op} (ha : PreservesSign a) (hb : PreservesSign b) : PreservesSign (a++b) := by
  induction ha with
  | nil => exact hb
  | cons safe _ ih => exact .cons safe ih
  | signFalse _ ih => exact .signFalse ih

private theorem flatSafe {A : Type*} (xs : List A) (f : A → List Op) (h : ∀ x ∈ xs, PreservesSign (f x)) :
    PreservesSign (xs.flatMap f) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact appendSafe (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem preserves {ops : List Op} (h : PreservesSign ops) (f : Flags) (v bs : List Bool) (sg : Bool)
    (run : (bs,sg) ∈ Compact.instructionTraces ops f v) : sg = f.minus := by
  induction h generalizing f v bs with
  | nil =>
    cases h : f.ok <;> simp [Compact.instructionTraces,budget,stream,FieldReplay.leaves,code,CellMacro.bank,CellMacro.negative,h] at run
    exact run.2
  | cons safe tail ih =>
    rename_i o ops
    by_cases h : o = .guess
    · subst o
      obtain ⟨bit,rest,_,hr⟩ := (Compact.guess ops f v bs sg).mp run
      exact ih _ _ _ hr
    · rw [Compact.deterministic o h] at run
      have hi := ih _ _ _ run
      cases o <;> first | exact hi | contradiction
  | signFalse tail ih =>
    rw [Compact.deterministic (.literal false) (by decide),Compact.deterministic .sign (by decide)] at run
    simpa [Op.effect] using ih _ _ _ run

private def SafeStmt (s : Stmt) := ∀ e, PreservesSign (s.expand e)

private theorem fixed (o : Op) (h : o ≠ .sign) : SafeStmt (.fixed o) := fun _ => .cons h .nil

private theorem seq {a b : Stmt} (ha : SafeStmt a) (hb : SafeStmt b) : SafeStmt (.seq a b) :=
  fun e => appendSafe (ha e) (hb e)

private theorem loop {s : Stmt} (n : NatExpr) (hs : SafeStmt s) : SafeStmt (.loop n s) :=
  fun e => flatSafe _ _ (fun i _ => hs (i::e))

private theorem cond {s t : Stmt} (a b : NatExpr) (hs : SafeStmt s) (ht : SafeStmt t) : SafeStmt (.ifEq a b s t) := by
  intro e
  simp only [Stmt.expand]
  split <;> first | exact hs e | exact ht e

private theorem list (xs : List Stmt) (h : ∀ s ∈ xs, SafeStmt s) : SafeStmt (sequence xs) := by
  intro e
  rw [expand_sequence]
  exact flatSafe _ _ (fun i hi => h i hi e)

private theorem emitSafe (t : Term) (depth : ℕ) : SafeStmt (t.emit depth) := by
  have flipSafe : SafeStmt flip := seq (fixed _ (by decide)) (fixed _ (by decide))
  induction t generalizing depth with
  | lit b => exact fixed _ (by intro h; cases h)
  | wire a => exact fun e => .cons (by intro h; cases h) .nil
  | paramBit a i => exact fun e => .cons (by intro h; cases h) .nil
  | not t ih => exact seq (ih depth) flipSafe
  | and a b ha hb =>
    exact seq (ha depth) (seq (hb (depth+1)) (seq (fixed _ (by decide)) (seq flipSafe (fun _ => .nil))))
  | or a b ha hb =>
    exact seq (ha depth) (seq flipSafe (seq (hb (depth+1)) (seq flipSafe (seq (fixed _ (by decide)) (fun _ => .nil)))))

private theorem guardSafe (t : Term) : SafeStmt t.guard := seq (emitSafe t 0) (fixed _ (by decide))

private theorem signFalseSafe : SafeStmt (Term.lit false).sign := fun _ => .signFalse .nil

private theorem sweepSafe (body : FactorBody) (bs : List BoxBlock) (start : ℕ)
    (h : ∀ b ∈ bs, ∀ f ∈ b.factors, ∀ ix off copy, SafeStmt (body f ix off copy)) :
    SafeStmt (sweep body bs start) := by
  induction bs generalizing start with
  | nil => exact fun _ => .nil
  | cons b bs ih =>
    apply seq _ (ih _ (fun u hu => h u (List.mem_cons_of_mem _ hu)))
    apply loop
    apply list
    intro s hs
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
    exact h b List.mem_cons_self z.1 (List.fst_mem_of_mem_zipIdx hz) _ _ _

private theorem totalsSafe (D : Directory) : SafeStmt D.countGuards := by
  apply seq (sweepSafe _ _ _ (fun _ _ f _ _ off _ => guardSafe _)) _
  apply list
  intro s hs
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hs
  apply seq (loop _ (fixed .guess (by decide))) _
  apply seq _ (loop _ (seq (fixed _ (by decide)) (seq (fixed _ (by decide)) (fixed _ (by decide)))))
  apply seq (loop _ (cond _ _ (guardSafe _) (guardSafe _))) _
  apply seq (sweepSafe _ _ _ (fun _ _ _ _ _ _ _ => loop _ (cond _ _ (guardSafe _) (guardSafe _)))) _
  exact loop _ (cond _ _ (guardSafe _) (guardSafe _))

variable {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network d P bits) {F : Type*} [Fintype F]

private theorem fieldSafe {copies w : ℕ} (sites : List N.Site) (table : N.Tables F) :
    SafeStmt (directory N sites table copies w).checkAssignment := by
  let D := directory N sites table copies w
  apply seq _ (seq _ (totalsSafe D))
  · exact seq (loop _ (loop _ (guardSafe _))) (seq (guardSafe _) (fun _ => .nil))
  · apply sweepSafe
    intro b hb f hf ix off copy
    change b ∈ [⟨0,copies,Fintype.card (Wire N),sites.map (FieldDirectory.factor N table)⟩] at hb
    obtain rfl := List.mem_singleton.mp hb
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hf
    exact seq (guardSafe _) signFalseSafe

/-- Every successfully consumed residual checker tape for the actual repeated
finite field directory has positive terminal sign. -/
theorem residual_positive {copies w : ℕ} (sites : List N.Site) (table : N.Tables F)
    (g : Fin (Copies.width N copies) → Bool) (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool)
    (tail : List Bool) (sg : Bool)
    (run : (tail,sg) ∈ Compact.assignmentTails (directory N sites table copies w) [] (List.ofFn g) (external x c)) :
    sg = false := preserves (fieldSafe N sites table []) ⟨true,false⟩ _ tail sg run

/-- The number of residual tapes is exactly the integer entry. Thus the
physical checker has no cancelling or multiplicity-bearing auxiliary choices. -/
theorem residual_card {copies w : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (y x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    let traces := Compact.assignmentTails (directory N sites table copies w) []
      (List.ofFn (guessedEquiv N copies (a,y))) (external x c)
    (traces.card : ℤ) = if y = x then (Copies.directory N sites table copies w).weight
      (Copies.bank N a x (Copies.claimBits w c)) else 0 := by
  intro traces
  rw [← residual_sum N sites table a y x c]
  change (traces.card : ℤ) = ∑ p ∈ traces, TeamTape.haltWeight true p.2
  calc (traces.card : ℤ) = ∑ _ ∈ traces, (1 : ℤ) := by simp
       _ = _ := by
         apply Finset.sum_congr rfl
         rintro ⟨tail,sg⟩ h
         rw [residual_positive N sites table _ x c tail sg h]
         rfl

end FiniteDiagonal.CellTrace.Copied

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCellTraceUnique
section
/-! # Unique returning native field-cell choices and scalar product

For every interior assignment, the returning typed validator has one genuine
private residual tape and one joint count report. The bit-major scalar burst
on this report returns exactly the product of all original local entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Copied

open Crossing CellSparse CellMacro FieldDirectory RoutingISA RoutingISA.CompactMachine
open scoped Classical BigOperators
open private idFacts from OAI.Fused.B0225x0

variable {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network d P bits) {F : Type*} [Fintype F]

/-- The charged clock of the actual typed private generator, decoder,
interpreter and burst load. -/
def FitsClock (D : Directory) (w n k : ℕ) (ext : List Bool) : Prop :=
  let ops := (withExternal ext (D.program k)).expand []
  2*(3*((CompactFrame.pack w (Packet.input D k ext)).length*w)+
    CompactPacket.generationCost 8 (Packet.bits D k) ext (D.program k) (CellPrivate.translateClock D k)+
    (2*(stream ops).length+1)+budget ops) ≤ n^25

/-- Actual membership of a prefixed returning choice tape in the fixed typed
cell macro, with the indicated terminal sign. -/
def Accepted {k : ℕ} (D : Directory) (w n : ℕ) (g : Fin k → Bool) (ext tail : List Bool) (sg : Bool) : Prop :=
  ((List.ofFn g).reverse ++ tail,TeamPrivateCall.sign (some sg)) ∈
    choices (CompactPacket.driver CellPrivate.translate 8 3) n (CompactFrame.pack w (Packet.input D k ext))

private theorem widths {copies w : ℕ} (sites : List N.Site) (table : N.Tables F) :
    (directory N sites table copies w).ProfileWidths := by
  simp [Directory.ProfileWidths,directory,Copies.directory,Record.ProfileWidthOK]

/-- Check the actual count word for every scalar ID, across all copies. -/
def CorrectReport {copies w : ℕ} (sites : List N.Site) (table : N.Tables F) (a : Fin copies → N.Assignment)
    (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) : Prop :=
  countsValid (Copies.bank N a x (Copies.claimBits w c)) (Copies.directory N sites table copies w).reportedCounts
    ((Copies.ids N sites table a x).map fun j => (false,some j))

private theorem entry {copies w : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    (Copies.directory N sites table copies w).weight (Copies.bank N a x (Copies.claimBits w c)) =
      if CorrectReport N sites table a x c then 1 else 0 := by
  let D := Copies.directory N sites table copies w
  let b := Copies.bank N a x (Copies.claimBits w c)
  have hr : ∀ r ∈ D.records, r.Valid D.boxes b := by simp [D,Copies.directory,Record.Valid]
  rw [Directory.weight,Copies.observations]
  change (if (∀ r ∈ D.records, r.Valid D.boxes b) ∧ CorrectReport N sites table a x c then _ else 0) = _
  simp only [and_iff_right hr,(idFacts _).2,Bool.false_eq_true,ite_false]

/-- A complete per-report classification of the true physical native outcomes.
An aligned wire prefix and correct report have a single returning tape, with
positive sign. Every other prefix/report pair has no returning tape. -/
theorem classify {copies width w n : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (y x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin width → Bool)
    (hw : 0 < w) (time : FitsClock (directory N sites table copies width) w n (Copies.width N copies) (external x c)) :
    let D := directory N sites table copies width
    let g := guessedEquiv N copies (a,y)
    let ext := external x c
    if y = x ∧ CorrectReport N sites table a x c then
      ∃! p : List Bool × Bool, Accepted D w n g ext p.1 p.2 ∧ p.2 = false
    else ∀ tail sg, ¬ Accepted D w n g ext tail sg := by
  intro D g ext
  let T := Compact.assignmentTails D [] (List.ofFn g) ext
  have iffMem (p : List Bool × Bool) : Accepted D w n g ext p.1 p.2 ↔ p ∈ T :=
    Compact.typed_native_assignment D _ ext hw (widths N sites table) time g p.1 p.2
  have count := residual_card N sites table a y x c
  change (T.card : ℤ) = _ at count
  rw [entry] at count
  split
  · rename_i good
    rw [ite_eq_left good.1,ite_eq_left good.2] at count
    have one : T.card = 1 := by exact_mod_cast count
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp one
    have hmem : p ∈ T := hp ▸ Finset.mem_singleton_self _
    refine ⟨p,⟨(iffMem p).mpr hmem,residual_positive N sites table g x c p.1 p.2 hmem⟩,?_⟩
    intro u hu
    simpa only [hp,Finset.mem_singleton] using (iffMem u).mp hu.1
  · rename_i bad
    have empty : T = ∅ := by
      apply Finset.card_eq_zero.mp
      by_cases hy : y = x
      · rw [ite_eq_left hy,ite_eq_right (fun h => bad ⟨hy,h⟩)] at count
        exact_mod_cast count
      · rw [ite_eq_right hy] at count
        exact_mod_cast count
    intro tail sg ha
    have h := (iffMem (tail,sg)).mp ha
    simp [empty] at h

/-- For each fixed true wire assignment there is precisely one joint count
report and one genuine auxiliary native tape. The scalar macro reads the
same report bits and returns the original product on every actual fetched event. -/
theorem unique_native {copies width w n : ℕ} [Field F] (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (hw : 0 < w) (fits : copies*sites.length < 2^width)
    (time : ∀ c : Fin (Fintype.card F) → Fin width → Bool,
      FitsClock (directory N sites table copies width) w n (Copies.width N copies) (external x c)) :
    let D := directory N sites table copies width
    let g := guessedEquiv N copies (a,x)
    ∃! pair : (Fin (Fintype.card F) → Fin width → Bool) × List Bool,
      Accepted D w n g (external x pair.1) pair.2 false ∧
      ∀ (ev : TeamRAM.Event w) fuel, 2*((2*Fintype.card F+1)*width+2) ≤ fuel →
        ev.old = CompactFrame.pack w (reportBits pair.1) →
        ∀ z : F, FieldProcessor.returned (Burst.macroFor (Fintype.equivFin F).symm)
          (terminalOutput Burst.result) fuel ev = some z ↔
          ev.choices = [] ∧ z = ∏ i : Fin copies, (sites.map (N.read table (a i) (x i))).prod := by
  intro D g
  obtain ⟨c,hc,uc⟩ := unique_report_native N sites table a x hw fits
  have good : CorrectReport N sites table a x c := hc.1
  have cl := classify N sites table a x x c hw (time c)
  rw [ite_eq_left (And.intro rfl good)] at cl
  obtain ⟨⟨tail,sg⟩,ht,ut⟩ := cl
  obtain rfl : sg = false := ht.2
  refine ⟨(c,tail),⟨ht.1,hc.2⟩,?_⟩
  rintro ⟨c',tail'⟩ h
  have good' : CorrectReport N sites table a x c' := by
    by_contra hn
    have absent := classify N sites table a x x c' hw (time c')
    rw [ite_eq_right (fun hg => hn hg.2)] at absent
    exact absent tail' false h.1
  have ce : c' = c := uc c' ⟨good',h.2⟩
  subst c'
  exact congrArg (fun p : List Bool × Bool => (c,p.1)) (ut (tail',false) ⟨h.1,rfl⟩)

end FiniteDiagonal.CellTrace.Copied

end BorderVNP
end Computability
end OAI
end
