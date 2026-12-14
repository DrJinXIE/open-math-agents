-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0236x3
import OAI.Fused.B0197x1
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.Logic.Equiv.Fin.Basic
import OAI.Fused.B0240
import OAI.Fused.B0239
import OAI.Fused.B0233x0

-- SOURCE OAI.Computability.BorderVNP.CubeISALengthScan
section
/-! # Executing the read-only scans at finite word width -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Reflect a fitted read-only guard, using its real execution and exact register image. -/
theorem readTest (c : Code) (s : Bank w) (m : Memory w)
    (ok : Prop) (P : NatState → Prop) (det : c.deterministic = true)
    (fit : c.relaxReject.safeReadOnly w (readings pub) (readings m) (readings s))
    (guard : c.safeReadOnly w (readings pub) (readings m) (readings s) ↔ ok)
    (out : P ⟨c.evalNat (readings pub) (readings m) (readings s), readings m⟩) :
    TestRun pub mac c s m c.slots ok P := by
  have run (good : ok) : BoundedRun pub mac c s m c.slots P := by
    obtain ⟨es,t,r,cap,eq⟩ := c.runReadOnly pub mac m s (guard.mpr good)
    exact ⟨es,t,m,r,cap,show P ⟨readings t,readings m⟩ by rw [eq]; exact out⟩
  refine ⟨run,fun r => ?_⟩
  have pass := guard.mp (r.checked det fit)
  exact ⟨pass,((run pass).asTest det).sound r |>.2⟩

/-- The cursor, exclusive bound, two loop operands, increment and pivot, together with
the caller-visible values retained after each visited position. -/
structure ScanState (regs : Reg → ℕ) (mem : ℕ → ℕ) (N A B V i : ℕ) (z : NatState) : Prop where
  /-- All words and low registers survive. -/
  kept : Kept regs mem z
  /-- Current flat ordinal or coordinate. -/
  cursor : z.reg 56 = i
  /-- The loop's exclusive bound. -/
  limit : z.reg 57 = N
  /-- Computed row or column-total base. -/
  left : z.reg 58 = A
  /-- Declared row base or candidate coordinate. -/
  right : z.reg 59 = B
  /-- Increment operand. -/
  one : z.reg 60 = 1
  /-- Width of the candidate, or zero during row verification. -/
  value : z.reg 61 = V

private theorem frameSafe (d : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w p m s ↔ p 0+f.val < 2^w := by
  simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

/-- Both address additions of a secondary field read fit the runtime word. -/
theorem fieldSafe (d : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ)
    (hf : p 0+63 < 2^w) (hh : frameField p m 63+f.val < 2^w) :
    (field d f).safeReadOnly w p m s := by
  simp (config := {decide := true}) [field,Code.block,Code.safeReadOnly,frameSafe,readFrameFixed,
    Code.evalNat,addressOpFits,hf,hh]
  omega

/-- Natural register image of a secondary field read. -/
theorem fieldValue (d : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (field d f).evalNat p m s =
      Function.update (Function.update (Function.update s 63 f.val) 62 (frameField p m 63 + f.val)) d
        (m (frameField p m 63 + f.val)) := by
  simp (config := {decide := true}) [field,Code.block,Code.evalNat,readFrameFixed,addressOp,
    Function.update_comm (by decide : (63 : Reg) ≠ 62)]

/-- Read-only execution preserves caller-visible state if all destinations are scratch. -/
theorem keptEval {regs : Reg → ℕ} {mem : ℕ → ℕ} {s : Bank w} {m : Memory w}
    (c : Code) (p : Arg → ℕ) (hc : c.protects 56 = true) (hk : Kept regs mem (.ofWords s m)) :
    Kept regs mem ⟨c.evalNat p (readings m) (readings s),readings m⟩ :=
  ⟨hk.1,fun j hj => (c.evalNat_protected _ _ _ hc j hj).trans (hk.2 j hj)⟩

private theorem setup (forRows : Bool) (s : Bank w) (m : Memory w)
    (h : Fits w (readings pub) (readings m)) :
    let l := layout (readings pub) (readings m)
    let c := if forRows then rowSetup else minSetup
    TestRun pub mac c s m c.slots True (ScanState (readings s) (readings m)
      (if forRows then l.entries else l.coordinates)
      (if forRows then l.actual else l.totals) (if forRows then l.claimed else l.chosen) 0 0) := by
  have ok (d : Reg) (f : Word 8) (hf : f.val ≤ 5) (z : Reg → ℕ) :=
    fieldSafe d f (readings pub) (readings m) z h.primary (by have := h.header; omega)
  have hw : 1 < 2^w := by have := h.primary; omega
  have zero : 0 < 2^w := Nat.two_pow_pos _
  have init : Kept (readings s) (readings m) (.ofWords s m) := ⟨rfl, fun _ _ => rfl⟩
  have fits0 := ok 58 0 (by decide)
  have fits1 := ok 59 1 (by decide)
  have fits2 := ok 57 2 (by decide)
  have fits3 := ok 58 3 (by decide)
  have fits4 := ok 57 4 (by decide)
  have fits5 := ok 59 5 (by decide)
  cases forRows <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    apply readTest _ s m True _ (by decide)
  all_goals first
    | change rowSetup.safeReadOnly w (readings pub) (readings m) (readings s)
    | change minSetup.safeReadOnly w (readings pub) (readings m) (readings s)
    | skip
  all_goals first
    | solve | simp (config := {decide := true}) [minSetup,rowSetup,Code.block,Code.safeReadOnly,
          fits0,fits1,fits2,fits3,fits4,fits5,hw,zero]
    | refine ⟨keptEval _ _ (by decide) init,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [layout,minSetup,rowSetup,Code.block,Code.evalNat,fieldValue]

private theorem evalReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).evalNat p m s = s := by simp [requireEq,Code.evalNat]

private theorem safeReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).safeReadOnly w p m s ↔ s x = s y := by simp [requireEq,Code.safeReadOnly]

private theorem fitReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).relaxReject.safeReadOnly w p m s := by
  simp [requireEq,Code.relaxReject,Code.safeReadOnly]

/-- Native row-equality scan, starting at the beginning of both arrays. -/
theorem rows_run (s : Bank w) (m : Memory w) (fit : Fits w (readings pub) (readings m)) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac rows s m (rowSetup.slots + l.entries*(rowBody.slots+1)+1)
      (RowsAgree l (readings m)) (Kept (readings s) (readings m)) := by
  let p := readings pub
  let mem := readings m
  let l := layout p mem
  let I := ScanState (readings s) mem l.entries l.actual l.claimed 0
  let good i := mem (l.actual+i) = mem (l.claimed+i)
  have step (i : ℕ) (hi : i < l.entries) (t : Bank w) (mt : Memory w) (hs : I i (.ofWords t mt)) :
      TestRun pub mac rowBody t mt rowBody.slots (good i) (I (i+1)) := by
    have a : l.actual+i < 2^w := by have := fit.actual; change l.actual + l.entries ≤ _ at this; omega
    have b : l.claimed+i < 2^w := by have := fit.claimed; change l.claimed + l.entries ≤ _ at this; omega
    have count : l.entries < 2^w := (m (frameField p mem 63+2)).isLt
    have inc : i+1 < 2^w := by omega
    have h56 : readings t 56 = i := hs.cursor
    have h58 : readings t 58 = l.actual := hs.left
    have h59 : readings t 59 = l.claimed := hs.right
    have h60 : readings t 60 = 1 := hs.one
    have hm : readings mt = mem := hs.kept.1
    apply readTest _ t mt _ _ (by decide)
    · change (Code.block [.binary .add 62 58 56, .load 62 62, .binary .add 63 59 56,
        .load 63 63, (requireEq 62 63).relaxReject, .binary .add 56 56 60]).safeReadOnly _ _ _ _
      simp (config := {decide := true}) [Code.block,Code.safeReadOnly,Code.evalNat_relaxReject,
        evalReqEq,fitReqEq,Code.evalNat,addressOp,addressOpFits,h56,h58,h59,h60,a,b,inc]
    · simp (config := {decide := true}) [rowBody,Code.block,safeReqEq,Code.safeReadOnly,evalReqEq,
        Code.evalNat,addressOp,addressOpFits,h56,h58,h59,h60,hm,a,b,inc,good]
    · refine ⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [rowBody,Code.block,evalReqEq,Code.evalNat,addressOp,
          h56,h58,h59,h60] <;> first | exact hs.limit | exact hs.value
  have init := setup (mac := mac) true s m fit
  apply (init.seq fun t mt hz => test_counted_loop 56 57 rowBody l.entries (fun _ => rowBody.slots)
      good I (fun _ _ hz => ⟨hz.cursor,hz.limit⟩) step 0 (Nat.zero_le _) t mt hz).mono
  · simp [Finset.sum_const,Nat.add_assoc,l,mem,p]
  · simp [RowsAgree,good,l,mem,p]
  · exact fun _ hz => hz.kept

private theorem minGuard_eval (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    minGuard.evalNat p m s = s := by simp [minGuard,requireLt,Code.evalNat]

private theorem minGuard_safe (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    minGuard.safeReadOnly w p m s ↔ if s 56 < s 59 then s 61 < s 62 else s 61 ≤ s 62 := by
  by_cases h : s 56 < s 59 <;> simp [minGuard,requireLt,Code.safeReadOnly,h]

private theorem minGuard_fit (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    minGuard.relaxReject.safeReadOnly w p m s := by
  simp [minGuard,requireLt,Code.relaxReject,Code.safeReadOnly]

private theorem ifLtReject {x y : Reg} {body : Code} {s : Bank w} {m : Memory w}
    {good : Prop} {P : NatState → Prop} {cost : ℕ}
    (next : s x < s y → TestRun pub mac body s m cost good P) :
    TestRun pub mac (.ifLt x y body .reject) s m (cost+1) (s x < s y ∧ good) P := by
  constructor
  · rintro ⟨lt,g⟩
    obtain ⟨es,t,mt,r,cap,post⟩ := (next lt).complete g
    exact ⟨_,t,mt,Runs.ifLt (by simpa [lt] using r),
      show 1+traceCost es ≤ cost+1 by omega,post⟩
  · intro es t mt r
    cases r with
    | atom atomic _ _ => cases atomic
    | ifLt run =>
      by_cases lt : s x < s y
      · rw [ite_eq_left lt] at run
        obtain ⟨ok,post⟩ := (next lt).sound run
        exact ⟨⟨lt,ok⟩,post⟩
      · rw [ite_eq_right lt] at run
        cases run with | atom ha _ _ => cases ha

/-- Range-check the raw coordinate and certify its least-minimizer property against
the actual loaded totals. A bad tie or a surplus coordinate has no returning path. -/
theorem minimum_run (s : Bank w) (m : Memory w) (fit : Fits w (readings pub) (readings m)) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac minimum s m (minSetup.slots+pivot.slots+l.coordinates*(minBody.slots+1)+2)
      (Least l (readings m)) (Kept (readings s) (readings m)) := by
  let mem := readings m
  let p := readings pub
  let l := layout p mem
  let V := mem (l.totals+l.chosen)
  let I := ScanState (readings s) mem l.coordinates l.totals l.chosen V
  let good j := if j < l.chosen then V < mem (l.totals+j) else V ≤ mem (l.totals+j)
  have step (i : ℕ) (hi : i < l.coordinates) (t : Bank w) (mt : Memory w) (hs : I i (.ofWords t mt)) :
      TestRun pub mac minBody t mt minBody.slots (good i) (I (i+1)) := by
    have a : l.totals+i < 2^w := by have := fit.totals; change l.totals+l.coordinates ≤ _ at this; omega
    have count : l.coordinates < 2^w := (m (frameField p mem 63+4)).isLt
    have inc : i+1 < 2^w := by omega
    have h56 : readings t 56 = i := hs.cursor
    have h58 : readings t 58 = l.totals := hs.left
    have h59 : readings t 59 = l.chosen := hs.right
    have h60 : readings t 60 = 1 := hs.one
    have h61 : readings t 61 = V := hs.value
    have hm : readings mt = mem := hs.kept.1
    apply readTest _ t mt _ _ (by decide)
    · change (Code.block [.binary .add 62 58 56, .load 62 62, minGuard.relaxReject,
        .binary .add 56 56 60]).safeReadOnly _ _ _ _
      simp (config := {decide := true}) [Code.block,Code.safeReadOnly,Code.evalNat_relaxReject,
        minGuard_eval,minGuard_fit,Code.evalNat,addressOp,addressOpFits,h56,h58,h60,a,inc]
    · simp (config := {decide := true}) [minBody,Code.block,minGuard_safe,Code.safeReadOnly,minGuard_eval,
        Code.evalNat,addressOp,addressOpFits,h56,h58,h59,h60,h61,hm,a,inc,good]
    · refine ⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [minBody,Code.block,minGuard_eval,Code.evalNat,addressOp,
          h56,h58,h59,h60,h61]
      exact hs.limit
  have init := setup (mac := mac) false s m fit
  have tail (t : Bank w) (mt : Memory w)
      (hs : ScanState (readings s) mem l.coordinates l.totals l.chosen 0 0 (.ofWords t mt)) :
      TestRun pub mac (.ifLt 59 57 (.seq pivot (.whileLt 56 57 minBody)) .reject) t mt
        (pivot.slots+l.coordinates*(minBody.slots+1)+2)
        (Least l mem) (Kept (readings s) mem) := by
    have guard : t 59 < t 57 ↔ l.chosen < l.coordinates := by
      change readings t 59 < readings t 57 ↔ _
      rw [show readings t 59 = l.chosen from hs.right, show readings t 57 = l.coordinates from hs.limit]
    have next (valid : t 59 < t 57) :
        TestRun pub mac (.seq pivot (.whileLt 56 57 minBody)) t mt
          (pivot.slots + (l.coordinates*(minBody.slots+1)+1)) (∀ j < l.coordinates, good j)
          (Kept (readings s) mem) := by
      have range := guard.mp valid
      have a : l.totals+l.chosen < 2^w := by have := fit.totals; change l.totals+l.coordinates ≤ _ at this; omega
      have h58 : readings t 58 = l.totals := hs.left
      have h59 : readings t 59 = l.chosen := hs.right
      have hm : readings mt = mem := hs.kept.1
      have loadPivot : TestRun pub mac pivot t mt pivot.slots True (I 0) := by
        apply readTest _ t mt _ _ (by decide)
        · change pivot.safeReadOnly _ _ _ _
          simp [pivot,Code.block,Code.safeReadOnly,addressOpFits,h58,h59,a]
        · simp [pivot,Code.block,Code.safeReadOnly,addressOpFits,h58,h59,a]
        · refine ⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_,?_,?_⟩ <;>
            simp (config := {decide := true}) [pivot,Code.block,Code.evalNat,addressOp,h58,h59,hm,V] <;>
              first | exact hs.cursor | exact hs.limit | exact hs.one
      apply (loadPivot.seq fun z mz hz => test_counted_loop 56 57 minBody l.coordinates
          (fun _ => minBody.slots) good I (fun _ _ hz => ⟨hz.cursor,hz.limit⟩) step 0 (Nat.zero_le _)
          z mz hz).mono
      · simp
      · simp
      · exact fun _ hz => hz.kept
    exact (ifLtReject next).mono (by omega) (by rw [guard]; rfl) (fun _ hz => hz)
  apply (init.seq tail).mono (by simp [l,p,mem,Nat.add_assoc]) (by simp [l,p,mem]) (fun _ hz => hz)

/-- The fixed code returns exactly on matching row declarations and a correctly
tie-broken minimizing coordinate. Its cost is linear in the two scan lengths. -/
theorem check_run (s : Bank w) (m : Memory w) (fit : Fits w (readings pub) (readings m)) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac check s m
      (rowSetup.slots + l.entries*(rowBody.slots+1)+1 +
       (minSetup.slots+pivot.slots+l.coordinates*(minBody.slots+1)+2))
      (RowsAgree l (readings m) ∧ Least l (readings m)) (Kept (readings s) (readings m)) := by
  have rowsPass := rows_run (mac := mac) s m fit
  apply rowsPass.seq
  intro t mt kept
  have hm : readings mt = readings m := kept.1
  have room : Fits w (readings pub) (readings mt) := hm ▸ fit
  have run := minimum_run (mac := mac) t mt room
  apply run.mono (by simp only [hm]; rfl) (by simp only [hm]) ?_
  intro z hz
  exact ⟨hz.1.trans hm,fun j hj => (hz.2 j hj).trans (kept.2 j hj)⟩

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALengthImage
section
/-! # The row-array and coordinate checks on physical cube declarations

Unordered pairs use their smaller symbol first. A full array has one row
at each square-grid position and a zero row at every unused position below
the diagonal. A single local row can also be checked separately by the same code.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM VPVNP.MotifBase Cube Cube.Physical

variable {n d : ℕ}

/-- Row-major ordinal, with the coordinate varying fastest. -/
def entryOrder (d a : ℕ) : (Fin d × Fin d) × Fin a ≃ Fin (d*d*a) :=
  (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- Ordinary word offset of the entry in the square symbol-pair table. -/
theorem entryOrder_val (s t : Fin d) (j : Fin (n+1)) :
    (entryOrder d (n+1) ((s,t),j)).val = (s.val*d+t.val)*(n+1)+j.val := by
  change j.val+(n+1)*(t.val+d*s.val) = _
  ac_rfl

/-- Image of an unordered-pair row array, including its zero padding. -/
def StoredRows (mem : ℕ → ℕ) (base : ℕ) (rows : Sym2 (Fin d) → Fin (n+1) → ℕ) : Prop :=
  ∀ (s t : Fin d) (j : Fin (n+1)), mem (base + (entryOrder d (n+1) ((s,t),j)).val) =
    if s ≤ t then rows (Sym2.mk s t) j else 0

/-- A word-by-word scan of the two dense arrays agrees precisely on the finite
unordered-pair declarations, including diagonal pairs and an empty alphabet. -/
theorem rowsAgree_iff (l : Layout) (mem : ℕ → ℕ) {actual claimed : Sym2 (Fin d) → Fin (n+1) → ℕ}
    (count : l.entries = d*d*(n+1)) (left : StoredRows mem l.actual actual)
    (right : StoredRows mem l.claimed claimed) :
    RowsAgree l mem ↔ ∀ r j, claimed r j = actual r j := by
  constructor
  · intro eq r j
    let p := Sym2.sortEquiv r
    let k := entryOrder d (n+1) (p.val,j)
    have hk : k.val < l.entries := by rw [count]; exact k.isLt
    have h := eq k.val hk
    have hr : Sym2.mk p.val.1 p.val.2 = r := Sym2.sortEquiv.symm_apply_apply r
    have a := left p.val.1 p.val.2 j
    have b := right p.val.1 p.val.2 j
    rw [ite_eq_left p.property,hr] at a b
    exact b.symm.trans (h.symm.trans a)
  · intro eq i hi
    have range : i < d*d*(n+1) := count ▸ hi
    obtain ⟨⟨⟨s,t⟩,j⟩,h⟩ := (entryOrder d (n+1)).surjective ⟨i,range⟩
    have e : (entryOrder d (n+1) ((s,t),j)).val = i := congrArg Fin.val h
    rw [← e,left,right,eq]

/-- On a single symbol row the local scan checks exactly its coordinate entries. -/
theorem localRowsAgree_iff (l : Layout) (mem : ℕ → ℕ) (actual claimed : Fin (n+1) → ℕ)
    (count : l.entries = n+1) (left : ∀ j : Fin (n+1), mem (l.actual+j.val) = actual j)
    (right : ∀ j : Fin (n+1), mem (l.claimed+j.val) = claimed j) :
    RowsAgree l mem ↔ ∀ j, claimed j = actual j := by
  constructor
  · intro h j
    simpa [left,right] using (h j.val (by rw [count]; exact j.isLt)).symm
  · intro h j hj
    let k : Fin (n+1) := ⟨j,count ▸ hj⟩
    exact (left k).trans ((h k).symm.trans (right k).symm)

variable {blocks K h : ℕ}

/-- The physical table stores the actual selector subtotals, the claimed rows and
the crossing counts of the selected packets and singleton wires. -/
structure PhysicalImage (l : Layout) (mem : ℕ → ℕ) (b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (D : LengthDeclaration n d) : Prop where
  /-- Number of entries in the full padded array. -/
  count : l.entries = d*d*(n+1)
  /-- Number of coordinates. -/
  dimension : l.coordinates = n+1
  /-- Coordinate word carried by the public declaration. -/
  coordinate : l.chosen = D.1.val
  /-- Row values recomputed from the actual packet and singleton contributions. -/
  actual : StoredRows mem l.actual (Cube.subtotals itemRow (crossCount b s select) D.1)
  /-- Advertised pair rows as addressed by the scan. -/
  claimed : StoredRows mem l.claimed D.2
  /-- Actual directional crossing counts. -/
  totals : ∀ j : Fin (n+1), mem (l.totals+j.val) = cutWidth b s select j

/-- The native equality and minimum tests are precisely the paper's passing
declaration predicate on its concrete physical table. -/
theorem PhysicalImage.passes {l : Layout} {mem : ℕ → ℕ} {b s : ℕ}
    {select : Packet n d blocks → Selector n K h} {D : LengthDeclaration n d}
    (image : PhysicalImage l mem b s select D) :
    RowsAgree l mem ∧ Least l mem ↔ passesLengths b s select D := by
  rw [rowsAgree_iff l mem image.count image.actual image.claimed,least_iff_first l mem image.dimension,
    image.coordinate, show (fun i : Fin (n+1) => mem (l.totals+i.val)) = cutWidth b s select from
      funext image.totals, Fin.val_inj]
  change _ ↔ (∀ r j, D.2 r j = Cube.subtotals itemRow (crossCount b s select) D.1 r j) ∧ _
  constructor <;> rintro ⟨row,minimal⟩ <;> refine ⟨row,?_⟩
  · simpa only [row,sum_pair_lengths] using minimal
  · simpa only [row,sum_pair_lengths] using minimal

/-- Full native verification of the physical declaration, with measured word
ticks, preservation of memory, and rejection of every incorrect declaration. -/
theorem physical_check_run {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (regs : Bank w) (m : Memory w) (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (fit : Fits w (readings pub) (readings m))
    (image : PhysicalImage (layout (readings pub) (readings m)) (readings m) b s select D) :
    TestRun pub mac check regs m
      (rowSetup.slots + (d*d*(n+1))*(rowBody.slots+1)+1 +
       (minSetup.slots+pivot.slots+(n+1)*(minBody.slots+1)+2))
      (passesLengths b s select D) (Kept (readings regs) (readings m)) :=
  (check_run regs m fit).mono (by rw [image.count,image.dimension]) image.passes (fun _ hp => hp)

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALengthColumns
section
/-! # Reading every public column sum without modular overflow

A checked column starts with the supplied total as its residual. Each row
deducts its actual declared word, rejecting an underflow before subtraction.
At the end the residual must be zero. This checks even adversarial declarations
whose mathematical column sums exceed the representable word range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM Finset

/-- Load the declared-row base and derive the number of rows from the table shape. -/
def columnSetup : Code := .block [field 58 1, field 59 2, field 57 4,
  .binary .div 59 59 57, .constant 56 0]

/-- Initialize the current row and read the claimed total for this column. -/
def columnStart : Code := .block [field 62 3, .binary .add 62 62 56, .load 61 62,
  .constant 60 0, .constant 63 1]

/-- Deduct a row word from the residual only after checking underflow. -/
def debit : Code := .ifLt 61 62 (.seq (.constant 61 0) .reject) (.binary .sub 61 61 62)

/-- Load a row-major entry and decrement the residual. -/
def columnEntry : Code := .block [.binary .mul 62 60 57, .binary .add 62 62 56,
  .binary .add 62 58 62, .load 62 62, debit, .binary .add 60 60 63]

/-- Require the final residual to vanish, then proceed to the next column. -/
def columnEnd : Code := .block [.constant 62 0, requireEq 61 62, .binary .add 56 56 63]

/-- Check one column from the public declaration. -/
def columnBody : Code := .seq columnStart (.seq (.whileLt 60 59 columnEntry) columnEnd)

/-- Check the public totals against all the declared row entries. -/
def columns : Code := .seq columnSetup (.whileLt 56 57 columnBody)

/-- Sum of the first rows in one column of a physical row-major array. -/
def columnPrefix (l : Layout) (mem : ℕ → ℕ) (j k : ℕ) : ℕ :=
  ∑ r ∈ range k, mem (l.claimed + (r*l.coordinates+j))

/-- Each supplied total is the ordinary natural sum of the declared column. -/
def ColumnsAgree (l : Layout) (mem : ℕ → ℕ) (R : ℕ) : Prop :=
  ∀ j < l.coordinates, mem (l.totals+j) = columnPrefix l mem j R

/-- Register values retained while checking successive columns. -/
structure ColumnState (regs : Reg → ℕ) (mem : ℕ → ℕ) (l : Layout) (R j : ℕ) (z : NatState) : Prop where
  /-- Input memory and caller registers survive. -/
  kept : Kept regs mem z
  /-- Column counter. -/
  column : z.reg 56 = j
  /-- Number of columns. -/
  dim : z.reg 57 = l.coordinates
  /-- Beginning of the declared row array. -/
  base : z.reg 58 = l.claimed
  /-- Number of rows. -/
  rows : z.reg 59 = R

private structure Residual (regs : Reg → ℕ) (mem : ℕ → ℕ) (l : Layout) (R j k : ℕ) (z : NatState) : Prop where
  state : ColumnState regs mem l R j z
  row : z.reg 60 = k
  remaining : z.reg 61 = mem (l.totals+j) - columnPrefix l mem j k
  one : z.reg 63 = 1

private theorem debit_eval (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ) :
    debit.evalNat p mem reg = Function.update reg 61 (reg 61-reg 62) := by
  by_cases h : reg 61 < reg 62
  · simp [debit,Code.evalNat,h,Nat.sub_eq_zero_of_le h.le]
  · simp [debit,Code.evalNat,addressOp,h]

private theorem debit_safe {w : ℕ} (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ) :
    debit.safeReadOnly w p mem reg ↔ reg 62 ≤ reg 61 := by
  by_cases h : reg 61 < reg 62 <;> simp [debit,Code.safeReadOnly,addressOpFits,h]

private theorem debit_fit {w : ℕ} (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ) :
    debit.relaxReject.safeReadOnly w p mem reg := by
  by_cases h : reg 61 < reg 62 <;> simp [debit,Code.relaxReject,Code.safeReadOnly,addressOpFits,h]
  omega

private theorem columnPrefix_succ (l : Layout) (mem : ℕ → ℕ) (j k : ℕ) :
    columnPrefix l mem j (k+1) = columnPrefix l mem j k + mem (l.claimed+(k*l.coordinates+j)) :=
  sum_range_succ ..

private theorem residual_exact (l : Layout) (mem : ℕ → ℕ) (j R : ℕ) :
    ((∀ k < R, mem (l.claimed+(k*l.coordinates+j)) ≤ mem (l.totals+j)-columnPrefix l mem j k) ∧
     mem (l.totals+j)-columnPrefix l mem j R = 0) ↔
    mem (l.totals+j) = columnPrefix l mem j R := by
  have mono {k r : ℕ} (h : k ≤ r) : columnPrefix l mem j k ≤ columnPrefix l mem j r :=
    Finset.sum_le_sum_of_subset (range_mono h)
  constructor
  · rintro ⟨ok,zero⟩
    have bound (k : ℕ) (hk : k ≤ R) : columnPrefix l mem j k ≤ mem (l.totals+j) := by
      induction k with
      | zero => simp [columnPrefix]
      | succ k ih =>
        have b := ih (by omega)
        have e := ok k (by omega)
        rw [columnPrefix_succ]
        omega
    have := bound R le_rfl
    omega
  · intro eq
    refine ⟨fun k hk => ?_, by omega⟩
    have b := mono (show k+1 ≤ R from hk)
    rw [columnPrefix_succ] at b
    omega

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem column_entry_test (regs : Reg → ℕ) (mem : ℕ → ℕ) (l : Layout) (R j k : ℕ)
    (t : Bank w) (mt : Memory w) (hs : Residual regs mem l R j k (.ofWords t mt))
    (hj : j < l.coordinates) (hk : k < R) (area : l.claimed+R*l.coordinates ≤ 2^w) :
    TestRun pub mac columnEntry t mt columnEntry.slots
      (mem (l.claimed+(k*l.coordinates+j)) ≤ mem (l.totals+j)-columnPrefix l mem j k)
      (Residual regs mem l R j (k+1)) := by
  have indexLt : k*l.coordinates+j < R*l.coordinates := by
    calc _ < (k+1)*l.coordinates := by rw [Nat.add_mul]; omega
         _ ≤ _ := Nat.mul_le_mul_right _ hk
  have ptr : l.claimed+(k*l.coordinates+j) < 2^w := by omega
  have key : k*l.coordinates+j < 2^w := by omega
  have mul : k*l.coordinates < 2^w := by omega
  have h56 : readings t 56 = j := hs.state.column
  have h57 : readings t 57 = l.coordinates := hs.state.dim
  have h58 : readings t 58 = l.claimed := hs.state.base
  have h59 : readings t 59 = R := hs.state.rows
  have h60 : readings t 60 = k := hs.row
  have h61 : readings t 61 = mem (l.totals+j)-columnPrefix l mem j k := hs.remaining
  have h63 : readings t 63 = 1 := hs.one
  have hm : readings mt = mem := hs.state.kept.1
  have inc : k+1 < 2^w := lt_of_le_of_lt hk (by rw [← h59]; exact (t 59).isLt)
  apply readTest _ t mt _ _ (by decide)
  · change (Code.block [.binary .mul 62 60 57, .binary .add 62 62 56, .binary .add 62 58 62,
      .load 62 62, debit.relaxReject, .binary .add 60 60 63]).safeReadOnly _ _ _ _
    simp (config := {decide := true}) [Code.block,Code.safeReadOnly,Code.evalNat_relaxReject,debit_fit,
      debit_eval,Code.evalNat,addressOp,addressOpFits,h56,h57,h58,h60,h63,ptr,key,mul,inc]
  · simp (config := {decide := true}) [columnEntry,Code.block,Code.safeReadOnly,debit_safe,debit_eval,
      Code.evalNat,addressOp,addressOpFits,h56,h57,h58,h60,h61,h63,hm,ptr,key,mul,inc]
  · refine ⟨⟨keptEval _ _ (by decide) hs.state.kept,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
      simp (config := {decide := true}) [columnEntry,Code.block,debit_eval,Code.evalNat,addressOp,
        h56,h57,h58,h59,h60,h61,h63,hm,columnPrefix_succ,Nat.sub_sub]

/-- Physical ticks allowed for the setup, entry loop and final comparison of one column. -/
def columnCost (R : ℕ) := columnStart.slots + (R*(columnEntry.slots+1)+1) + columnEnd.slots

private theorem column_test (regs : Reg → ℕ) (mem : ℕ → ℕ) (l : Layout) (R j : ℕ)
    (t : Bank w) (mt : Memory w) (hs : ColumnState regs mem l R j (.ofWords t mt))
    (hf : Fits w (readings pub) mem) (layoutEq : l = layout (readings pub) mem)
    (shape : l.entries = R*l.coordinates) (hj : j < l.coordinates) :
    TestRun pub mac columnBody t mt (columnCost R)
      (mem (l.totals+j) = columnPrefix l mem j R) (ColumnState regs mem l R (j+1)) := by
  let I := Residual regs mem l R j
  let good k := mem (l.claimed+(k*l.coordinates+j)) ≤ mem (l.totals+j)-columnPrefix l mem j k
  have hm : readings mt = mem := hs.kept.1
  have h56 : readings t 56 = j := hs.column
  have h57 : readings t 57 = l.coordinates := hs.dim
  have h58 : readings t 58 = l.claimed := hs.base
  have h59 : readings t 59 = R := hs.rows
  have fw := hf.primary
  have hw : 1 < 2^w := by omega
  have fitTotal := hf.totals
  rw [← layoutEq] at fitTotal
  have addr : l.totals+j < 2^w := by omega
  have ptr : mem (frameField (readings pub) mem 63+3) = l.totals := by rw [layoutEq]; rfl
  have read (z : Reg → ℕ) := fieldSafe 62 (3 : Word 8) (readings pub) mem z hf.primary
    (by change frameField (readings pub) mem 63+3 < 2^w; have := hf.header; omega)
  have start : TestRun pub mac columnStart t mt columnStart.slots True (I 0) := by
    apply readTest _ t mt _ _ (by decide)
    · change columnStart.safeReadOnly _ _ _ _
      simp (config := {decide := true}) [columnStart,Code.block,Code.safeReadOnly,fieldValue,
        hm,read,addressOpFits,ptr,h56,addr,hw]
    · simp (config := {decide := true}) [columnStart,Code.block,Code.safeReadOnly,fieldValue,
        hm,read,addressOpFits,ptr,h56,addr,hw]
    · refine ⟨⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [columnStart,Code.block,Code.evalNat,fieldValue,hm,ptr,addressOp,
          h56,h57,h58,h59,columnPrefix]
  have area := hf.claimed
  rw [← layoutEq,shape] at area
  have loop (u : Bank w) (mu : Memory w) (hi : I 0 (.ofWords u mu)) :
      TestRun pub mac (.whileLt 60 59 columnEntry) u mu (R*(columnEntry.slots+1)+1)
        (∀ k < R, good k) (I R) := by
    apply (test_counted_loop 60 59 columnEntry R (fun _ => columnEntry.slots) good I
      (fun _ _ hz => ⟨hz.row,hz.state.rows⟩)
      (fun k hk u mu h => column_entry_test regs mem l R j k u mu h hj hk area) 0 (Nat.zero_le _)
      u mu hi).mono (by simp) (by simp) (fun _ hz => hz)
  have finish (u : Bank w) (mu : Memory w) (hi : I R (.ofWords u mu)) :
      TestRun pub mac columnEnd u mu columnEnd.slots (mem (l.totals+j)-columnPrefix l mem j R = 0)
        (ColumnState regs mem l R (j+1)) := by
    have q56 : readings u 56 = j := hi.state.column
    have q61 : readings u 61 = mem (l.totals+j)-columnPrefix l mem j R := hi.remaining
    have q63 : readings u 63 = 1 := hi.one
    have inc : j+1 < 2^w := lt_of_le_of_lt hj (by rw [← h57]; exact (t 57).isLt)
    have ev (z : Reg → ℕ) : (requireEq 61 62).evalNat (readings pub) (readings mu) z = z := by
      simp [requireEq,Code.evalNat]
    have req (z : Reg → ℕ) :
        (requireEq 61 62).safeReadOnly w (readings pub) (readings mu) z ↔ z 61 = z 62 := by
      simp [requireEq,Code.safeReadOnly]
    have relax (z : Reg → ℕ) : (requireEq 61 62).relaxReject.safeReadOnly w (readings pub) (readings mu) z := by
      simp [requireEq,Code.relaxReject,Code.safeReadOnly]
    apply readTest _ u mu _ _ (by decide)
    · change (Code.block [.constant 62 0, (requireEq 61 62).relaxReject, .binary .add 56 56 63]).safeReadOnly _ _ _ _
      simp (config := {decide := true}) [Code.block,Code.safeReadOnly,relax,Code.evalNat_relaxReject,ev,
        Code.evalNat,addressOpFits,q56,q63,inc]
    · simp (config := {decide := true}) [columnEnd,Code.block,Code.safeReadOnly,req,ev,Code.evalNat,
        addressOpFits,q56,q61,q63,inc]
    · refine ⟨keptEval _ _ (by decide) hi.state.kept,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [columnEnd,Code.block,ev,Code.evalNat,addressOp,q56,q63] <;>
          first | exact hi.state.dim | exact hi.state.base | exact hi.state.rows
  apply (start.seq fun u mu hi => (loop u mu hi).seq finish).mono
  · simp [columnCost,Nat.add_assoc]
  · simpa only [true_and] using residual_exact l mem j R
  · exact fun _ hp => hp

/-- The actual nested native loop recomputes and verifies every declared column
total. The address and shape hypotheses concern public lengths only. No fit bound
is assumed on the natural sum of adversarial row words. -/
theorem columns_run (s : Bank w) (m : Memory w) (fit : Fits w (readings pub) (readings m)) (R : ℕ)
    (shape : (layout (readings pub) (readings m)).entries = R*(layout (readings pub) (readings m)).coordinates)
    (positive : 0 < (layout (readings pub) (readings m)).coordinates) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac columns s m (columnSetup.slots+l.coordinates*(columnCost R+1)+1)
      (ColumnsAgree l (readings m) R) (Kept (readings s) (readings m)) := by
  let p := readings pub
  let mem := readings m
  let l := layout p mem
  let I := ColumnState (readings s) mem l R
  let ok j := mem (l.totals+j) = columnPrefix l mem j R
  have fieldOk (d : Reg) (f : Word 8) (hf : f.val ≤ 5) (z : Reg → ℕ) :=
    fieldSafe d f p mem z fit.primary (by have := fit.header; change frameField p mem 63+5 < _ at this; omega)
  have f1 := fieldOk 58 1 (by decide)
  have f2 := fieldOk 59 2 (by decide)
  have f4 := fieldOk 57 4 (by decide)
  have p1 : mem (frameField p mem 63+1) = l.claimed := rfl
  have p2 : mem (frameField p mem 63+2) = l.entries := rfl
  have p4 : mem (frameField p mem 63+4) = l.coordinates := rfl
  have pos : 0 < l.coordinates := positive
  have div : l.entries/l.coordinates = R := by rw [shape]; exact Nat.mul_div_left _ pos
  have keep : Kept (readings s) mem (.ofWords s m) := ⟨rfl,fun _ _ => rfl⟩
  have setup : TestRun pub mac columnSetup s m columnSetup.slots True (I 0) := by
    apply readTest _ s m _ _ (by decide)
    · change columnSetup.safeReadOnly w p mem (readings s)
      simp (config := {decide := true}) [columnSetup,Code.block,Code.safeReadOnly,f1,f2,f4,fieldValue,p4,
        addressOpFits,pos]
    · change columnSetup.safeReadOnly w p mem (readings s) ↔ True
      simp (config := {decide := true}) [columnSetup,Code.block,Code.safeReadOnly,f1,f2,f4,fieldValue,p4,
        addressOpFits,pos]
    · change I 0 ⟨columnSetup.evalNat p mem (readings s), mem⟩
      refine ⟨keptEval _ _ (by decide) keep,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [columnSetup,Code.block,Code.evalNat,fieldValue,p1,p2,p4,addressOp,div]
  apply (setup.seq fun t mt hi => test_counted_loop 56 57 columnBody l.coordinates (fun _ => columnCost R)
    ok I (fun _ _ h => ⟨h.column,h.dim⟩)
    (fun j hj t mt h => column_test (readings s) mem l R j t mt h fit rfl shape hj)
    0 (Nat.zero_le _) t mt hi).mono
  · simp [l,p,mem,Nat.add_assoc]
  · simp [ColumnsAgree,l,p,mem,ok]
  · exact fun _ hz => hz.kept

/-- Public global checks used independently of a team's local row comparisons. -/
def publicMinimum : Code := .seq columns minimum

/-- Both loops run on arbitrary declaration words, checking exact natural totals
and the least minimizing coordinate without trusting any supplied total. -/
theorem publicMinimum_run (s : Bank w) (m : Memory w) (fit : Fits w (readings pub) (readings m)) (R : ℕ)
    (shape : (layout (readings pub) (readings m)).entries = R*(layout (readings pub) (readings m)).coordinates)
    (positive : 0 < (layout (readings pub) (readings m)).coordinates) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac publicMinimum s m
      (columnSetup.slots+l.coordinates*(columnCost R+1)+1 +
       (minSetup.slots+pivot.slots+l.coordinates*(minBody.slots+1)+2))
      (ColumnsAgree l (readings m) R ∧ Least l (readings m)) (Kept (readings s) (readings m)) := by
  apply (columns_run s m fit R shape positive).seq
  intro t mt kept
  have hm : readings mt = readings m := kept.1
  apply (minimum_run (mac := mac) t mt (hm ▸ fit)).mono (by rw [hm]) (by rw [hm]) ?_
  intro z hz
  exact ⟨hz.1.trans hm,fun j hj => (hz.2 j hj).trans (kept.2 j hj)⟩

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALengthVerified
section
/-! # Distributed declaration checks with untrusted public totals

Each pair can verify its own row. The common public scan checks the natural
column sums of all advertised rows, including padding, before it checks the
minimum. Therefore any tuple of passing local checks and any passing public
check force the unique physical declaration and every auxiliary total word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM VPVNP.MotifBase Cube Cube.Physical Finset

variable {n d blocks K h : ℕ}

/-- The physical row-major column sum counts each unordered row exactly once. -/
theorem StoredRows.column_sum {l : Layout} {mem : ℕ → ℕ} {rows : Sym2 (Fin d) → Fin (n+1) → ℕ}
    (image : StoredRows mem l.claimed rows) (dim : l.coordinates = n+1) (j : Fin (n+1)) :
    columnPrefix l mem j.val (d*d) = ∑ r, rows r j := by
  classical
  let sorted (p : Fin d × Fin d) := p.1 ≤ p.2
  let value (p : Fin d × Fin d) := rows (Sym2.mk p.1 p.2) j
  let rowValue (k : Fin (d*d)) := mem (l.claimed+(k.val*l.coordinates+j.val))
  have hit (p : Fin d × Fin d) : rowValue (finProdFinEquiv p) =
      if sorted p then value p else 0 := by
    have offset : (entryOrder d (n+1) (p,j)).val = (finProdFinEquiv p).val*l.coordinates+j.val := by
      rw [dim]
      change j.val + (n+1)*(finProdFinEquiv p).val = (finProdFinEquiv p).val*(n+1)+j.val
      ac_rfl
    simpa only [rowValue,← offset] using image p.1 p.2 j
  calc
    columnPrefix l mem j.val (d*d) = ∑ k, rowValue k :=
      (Fin.sum_univ_eq_sum_range (fun k => mem (l.claimed+(k*l.coordinates+j.val))) (d*d)).symm
    _ = ∑ p, rowValue (finProdFinEquiv p) := (Equiv.sum_comp finProdFinEquiv rowValue).symm
    _ = ∑ p, if sorted p then value p else 0 := sum_congr rfl (fun p _ => hit p)
    _ = ∑ p : {p // sorted p}, value p.val := by
      rw [← sum_filter, sum_subtype (p := sorted) (univ.filter sorted) (fun _ => by simp) value]
    _ = ∑ r, rows r j := Fintype.sum_equiv Sym2.sortEquiv.symm _ _ fun _ => rfl

/-- Public acceptance pins every auxiliary total word to the actual declared
column sum, and selects the exact first minimum of these mathematical sums. -/
theorem public_iff {l : Layout} {mem : ℕ → ℕ} {D : LengthDeclaration n d}
    (stored : StoredRows mem l.claimed D.2) (dim : l.coordinates = n+1) (index : l.chosen = D.1.val) :
    ColumnsAgree l mem (d*d) ∧ Least l mem ↔
      (∀ j : Fin (n+1), mem (l.totals+j.val) = ∑ r, D.2 r j) ∧
      D.1 = firstMinimum (fun j => ∑ r, D.2 r j) := by
  have col : ColumnsAgree l mem (d*d) ↔ ∀ j : Fin (n+1), mem (l.totals+j.val) = ∑ r, D.2 r j := by
    constructor
    · intro ok j
      exact (ok j.val (by rw [dim]; exact j.isLt)).trans (stored.column_sum dim j)
    · intro ok j hj
      let k : Fin (n+1) := ⟨j,dim ▸ hj⟩
      exact (ok k).trans (stored.column_sum dim k).symm
  rw [col,least_iff_first l mem dim,index,Fin.val_inj]
  constructor <;> rintro ⟨table,i⟩ <;> refine ⟨table,?_⟩ <;>
    simpa only [table] using i

/-- Check the columns and minimum on the common declaration, and the actual
pair rows on the recomputed selector data. -/
def verified : RoutingISA.Code := .seq rows publicMinimum

/-- All local rows and the global declaration pass precisely when the paper's
predicate passes and the auxiliary totals equal its forced column sums. This
statement imposes no assumption on the values of the supplied total words. -/
theorem verified_run {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (regs : Bank w) (m : Memory w) (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (fit : Fits w (readings pub) (readings m))
    (shape : (layout (readings pub) (readings m)).entries = d*d*(n+1))
    (dim : (layout (readings pub) (readings m)).coordinates = n+1)
    (index : (layout (readings pub) (readings m)).chosen = D.1.val)
    (actual : StoredRows (readings m) (layout (readings pub) (readings m)).actual
      (Cube.subtotals itemRow (crossCount b s select) D.1))
    (declared : StoredRows (readings m) (layout (readings pub) (readings m)).claimed D.2) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac verified regs m
      (rowSetup.slots + d*d*(n+1)*(rowBody.slots+1)+1 +
        (columnSetup.slots+(n+1)*(columnCost (d*d)+1)+1 +
          (minSetup.slots+pivot.slots+(n+1)*(minBody.slots+1)+2)))
      (passesLengths b s select D ∧ ∀ j : Fin (n+1), readings m (l.totals+j.val) = ∑ r, D.2 r j)
      (Kept (readings regs) (readings m)) := by
  let l := layout (readings pub) (readings m)
  have row : RowsAgree l (readings m) ↔ ∀ r j, D.2 r j = Cube.subtotals itemRow (crossCount b s select) D.1 r j :=
    rowsAgree_iff l (readings m) shape actual declared
  have stage (t : Bank w) (mt : Memory w) (kept : Kept (readings regs) (readings m) (.ofWords t mt)) := by
    have hm : readings mt = readings m := kept.1
    have shape' : (layout (readings pub) (readings mt)).entries =
        d*d*(layout (readings pub) (readings mt)).coordinates := by rw [hm,shape,dim]
    have pos : 0 < (layout (readings pub) (readings mt)).coordinates := by rw [hm,dim]; omega
    have run := publicMinimum_run (mac := mac) t mt (hm ▸ fit) (d*d) shape' pos
    refine run.mono (ok' := ColumnsAgree l (readings m) (d*d) ∧ Least l (readings m))
      (Q := Kept (readings regs) (readings m))
      (cost' := columnSetup.slots+(n+1)*(columnCost (d*d)+1)+1 +
          (minSetup.slots+pivot.slots+(n+1)*(minBody.slots+1)+2))
      (by rw [hm,dim]) (by rw [hm]) ?_
    intro z hz
    exact ⟨hz.1.trans hm,fun j hj => (hz.2 j hj).trans (kept.2 j hj)⟩
  apply ((rows_run regs m fit).seq stage).mono (by rw [shape]) ?_ (fun _ hp => hp)
  rw [row,public_iff declared dim index]
  change (_ ∧ (_ ∧ _)) ↔ (_ ∧ _) ∧ _
  tauto

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderOffsets
section
/-! # Compact offsets of the cube declaration in the common header

The coordinate word comes first. The remaining words visit sorted symbol
pairs in row-major order with candidate cuts varying fastest. The native
dense row table includes a zero lower triangle, but this triangle consumes
no input bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open RoutingISA.CubeLengths

/-- Whether dense row-major field `k` belongs to the unordered-pair triangle. -/
def upper (d a k : ℕ) : Prop := k/a/d ≤ k/a%d

instance (d a k : ℕ) : Decidable (upper d a k) := inferInstanceAs (Decidable (_ ≤ _ : Prop))

/-- The number of actual declaration fields preceding the dense table cursor. -/
def fieldsBefore (d a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => fieldsBefore d a k + (decide (upper d a k)).toNat

/-- Address of the next actual field at this dense cursor. -/
def fieldStart (source d a cw rw k : ℕ) : ℕ := source+cw+fieldsBefore d a k*rw

/-- Division and remainder in the native loop test exactly the ordered pair
used by the square table's finite enumeration. -/
theorem upper_iff {d a : ℕ} (k : Fin (d*d*a)) :
    upper d a k.val ↔ ((entryOrder d a).symm k).1.1 ≤ ((entryOrder d a).symm k).1.2 := Iff.rfl

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamPublicMinimumReturn
section
/-! # Recovering the advertised minimum and every total from a public return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CubeLengths Cube.Physical VPVNP.BurstRAM

/-- A returned public verifier forces the advertised first minimum and the exact sum
in each physical totals cell, including when the incoming totals were untrusted. -/
theorem publicMinimum_return {w n d : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r : Bank w} {m : Memory w} {es t mt} (decl : LengthDeclaration n d)
    (run : Runs pub mac publicMinimum r m es t mt) (fit : Fits w (readings pub) (readings m))
    (shape : (layout (readings pub) (readings m)).entries = d*d*(n+1))
    (dim : (layout (readings pub) (readings m)).coordinates = n+1)
    (index : (layout (readings pub) (readings m)).chosen = decl.1.val)
    (table : StoredRows (readings m) (layout (readings pub) (readings m)).claimed decl.2) :
    decl.1 = firstMinimum (fun j => ∑ row, decl.2 row j) ∧
      ∀ j : Fin (n+1), readings m ((layout (readings pub) (readings m)).totals+j.val) = ∑ row, decl.2 row j := by
  have checked := ((publicMinimum_run (mac := mac) r m fit (d*d) (by rw [dim,shape])
    (by rw [dim]; omega)).sound run).1
  exact ((public_iff table dim index).mp checked).symm

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamNativeFrame
section
/-! # Native frame loading and team-total initialization -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Read the group count and its three arrays from fields 74–77.
Field 1 is the common physical team count. -/
def loadTeamLayout : Code := .block [
  .constant 0 0, .constant 1 1, readFrame 3 62 63 1, readFrame 4 62 63 74,
  readFrame 5 62 63 75, readFrame 6 62 63 76, readFrame 7 62 63 77]

/-- Numeric contents of the group-assignment frame. -/
structure Layout.Frame (l : Layout) (frame : ℕ) (mem : ℕ → ℕ) : Prop where
  teamCount : mem (frame+1) = l.r+1
  groupCount : mem (frame+74) = l.groups
  weightBase : mem (frame+75) = l.weights
  totalBase : mem (frame+76) = l.totals
  ownerBase : mem (frame+77) = l.owners

/-- Every parameter used by the scheduler is read from its physical frame. -/
theorem run_loadTeamLayout {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout)
    (fit : readings pub 0+77 < 2^w) (h : l.Frame (readings pub 0) (readings m)) :
    BoundedRun pub macros loadTeamLayout s m loadTeamLayout.slots
      (fun z => l.Ready z ∧ z.mem = readings m) := by
  have safe (d : Reg) (f : Word 8) (z : NatState) (hf : f.val ≤ 77) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by omega)
  apply (loadTeamLayout.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
      simp (config := {decide := true}) [loadTeamLayout,Code.block,Code.fixedEval,
        readFrame_fixedEval,Code.evalNat,NatState.ofWords,h.teamCount,h.groupCount,
        h.weightBase,h.totalBase,h.ownerBase]
  · simp (config := {decide := true}) [loadTeamLayout,Code.block,Code.fixedSafe,Code.safeReadOnly,
      safe _ _ _ (by decide : (1 : Word 8).val ≤ 77), safe _ _ _ (by decide : (74 : Word 8).val ≤ 77),
      safe _ _ _ (by decide : (75 : Word 8).val ≤ 77), safe _ _ _ (by decide : (76 : Word 8).val ≤ 77),
      safe _ _ _ (by decide : (77 : Word 8).val ≤ 77)]
    by_contra he; subst w; simp at fit

/-- Initialize all team totals before the public traversal of the group table. -/
def clearTotals : Code := .seq (.copy 9 0) (.whileLt 9 3 (.block [
  .binary .add 12 6 9, .store 12 0, .binary .add 9 9 1]))

/-- Initialization produces precisely the empty group prefix, preserving all
addresses outside the team-total array. -/
theorem run_clearTotals {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (ws : ℕ → ℕ) (al : l.Allocated w)
    (ready : l.Ready (.ofWords s m)) :
    BoundedRun pub macros clearTotals s m (4*(l.r+1)+2)
      (fun z => l.Ready z ∧ Tables l ws (readings m) 0 z.mem) := by
  let b := Code.block [.binary .add 12 6 9, .store 12 0, .binary .add 9 9 1]
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 9 = i ∧
    z.mem = zeroPrefix l.totals i (readings m)
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 9 = i ∧ z.reg 3 = l.r+1 :=
    ⟨h.2.1,h.1.teamCount⟩
  have step (i : ℕ) (hi : i < l.r+1) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros b u mu 3 (P (i+1)) := by
    let z := NatState.ofWords u mu
    have h0 : z.reg 0 = 0 := h.1.zeroReg
    have h1 : z.reg 1 = 1 := h.1.oneReg
    have h6 : z.reg 6 = l.totals := h.1.totalBase
    have h9 : z.reg 9 = i := h.2.1
    have hf : l.totals+i < 2^w := al.totalsFit ⟨i,hi⟩
    have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi (h.1.teamCount ▸ (u 3).isLt)
    have safe : b.fixedSafe w (readings pub) z := by
      simp (config := {decide := true}) [b,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
        Code.safeReadOnly,addressOpFits,h6,h9,h1,hf,inc]
    apply (b.runFixed pub macros u mu safe).mono (by decide)
    rintro y rfl
    refine ⟨h.1.congr (fun j hj => b.fixedEval_protected _ _ (by decide) j hj),?_,?_⟩
    · change (b.fixedEval _ z).reg 9 = i+1
      simp (config := {decide := true}) [b,Code.block,Code.fixedEval,Code.evalNat,addressOp,h9,h1]
    · change (b.fixedEval _ z).mem = _
      simp (config := {decide := true}) [b,Code.block,Code.fixedEval,Code.evalNat,addressOp,h6,h9,h0]
      rw [show z.mem = _ from h.2.2,extend_zeroPrefix]
  have run := ((Code.copy 9 0).runFixed pub macros s m trivial).seq (b := .whileLt 9 3 b)
    (t := (l.r+1-0)*(3+1)+1) (Q := P (l.r+1)) (fun u mu hu =>
    run_counted_loop pub macros 9 3 b (l.r+1) 3 P regs step 0 (by omega) u mu (by
      rw [hu]
      refine ⟨ready.congr (fun j hj => Code.fixedEval_protected _ _ _ (by decide) j hj),?_,?_⟩
      · simpa [Code.fixedEval,Code.evalNat] using ready.zeroReg
      · funext a
        simp [zeroPrefix,Code.fixedEval,NatState.ofWords]))
  apply run.mono (by change 1+(l.r+1-0)*(3+1)+1 ≤ 4*(l.r+1)+2; omega)
  rintro z ⟨hz,_,hm⟩
  rw [hm]
  refine ⟨hz,⟨?_,fun i hi => False.elim (Nat.not_lt_zero i hi),?_⟩⟩
  · intro j
    simp [zeroPrefix,loads,j.isLt]
  · intro a ht _
    have hn : ¬ (l.totals ≤ a ∧ a < l.totals+(l.r+1)) := by
      rintro ⟨hlo,hhi⟩
      exact ht ⟨a-l.totals,by omega⟩ (by dsimp; omega)
    simp [zeroPrefix,hn]

end Cube.TeamNative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderInstallWriter
section
/-! # Writing the thirteen static fields into physical memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM Packing.Directory.ISA

/-- Registers in the order used by the decoder of the secondary header. -/
def columns : List Reg := [21,22,23,24,25,26,27,28,29,30,31,32,33]

/-- All thirteen stores give exactly the specified secondary memory image. -/
theorem write_run {w n bits : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Inputs) (fit : l.Fits w n bits (readings pub 0))
    (st : Static l (readings s)) (vol : readings s 27 = l.volume n bits)
    (cw : readings s 31 = Nat.clog 2 l.a) (rw : readings s 32 = Nat.clog 2 (l.cap+1)) :
    BoundedRun pub mac (pushWords columns) s m 27 (fun z => z.mem = l.image n bits (readings m)) := by
  have room : l.header+13 < 2^w := by have h := fit.bank; unfold Inputs.packetBase at h; omega
  have h20 : s 20 = DiagonalResidueRAM.word w l.header := Fin.ext <| st.header.trans
    (DiagonalResidueRAM.word_val _ _ (by omega)).symm
  have hw : 1 < 2^w := by omega
  have h1 : s 1 = 1 := Fin.ext <| st.one.trans (by simp [Nat.mod_eq_of_lt hw])
  obtain ⟨es,run,cost⟩ := pushWords_runs pub mac columns s m l.header h20 h1 room (by decide)
  refine ⟨es,_,_,run,cost.le,?_⟩
  change readings (putWords m l.header (columns.map s)) = _
  funext addr
  by_cases h : l.header ≤ addr ∧ addr < l.header+13
  · simp only [Inputs.image, h]
    let i : Fin (columns.map s).length := ⟨addr-l.header,by change _ < 13; omega⟩
    have hi : l.header+i.val = addr := by dsimp [i]; omega
    have read := putWords_read m l.header (columns.map s) i
    rw [hi] at read
    change (putWords m l.header (columns.map s) addr).val = _
    rw [read]
    change ((columns.map s)[i.val]).val = l.value n bits i.val
    generalize i = k
    obtain ⟨k,hk⟩ := k
    change k < 13 at hk
    rcases st with ⟨_,_,h21,h22,h23,h24,h25,h26,h28,h29,h30,h33⟩
    change (s _).val = _ at h21 h22 h23 h24 h25 h26 h28 h29 h30 h33 vol cw rw
    interval_cases k <;> simp [columns,Inputs.value, *]
  · simp only [Inputs.image, h, ite_false,readings]
    rw [putWords_outside _ _ _ _ (by change addr < l.header ∨ l.header+13 ≤ addr; omega)]

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI
end
