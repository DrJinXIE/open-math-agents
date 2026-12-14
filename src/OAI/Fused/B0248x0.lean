-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0232
import Mathlib.Algebra.BigOperators.Intervals
import OAI.Fused.B0208
import OAI.Fused.B0222
import OAI.Fused.B0083

-- SOURCE OAI.Computability.BorderVNP.TransmissionStraight
section
/-! # Cost and register invariants for straight transmission paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A bounded single-bit fragment may branch and probe shared words, but has no loops
and no private burst. -/
def Code.unitCostPath : Code → Bool
  | .whileLt .. | .call .. => false
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => a.unitCostPath && b.unitCostPath
  | _ => true

/-- The fixed opcode slot count bounds the charged ticks of every successful loop-free,
burst-free path. -/
theorem Runs.cost_le_slots {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t m mt es c} (run : Runs pub macros c s m es t mt) (hc : c.unitCostPath = true) :
    traceCost es ≤ c.slots := by
  induction run with
  | @atom c s m a t z bits atomic ha hb =>
    cases c <;> simp only [Code.isAtom,Code.unitCostPath] at atomic hc <;> try contradiction
    case binary op d x y =>
      simp only [Code.atom] at ha
      split at ha <;> simp [TeamRAM.Instr.action] at ha
      subst a; rfl
    all_goals simp [Code.atom, TeamRAM.Instr.action] at ha
    all_goals subst a; rfl
  | seq _ _ ih ih' =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    rw [Transmission.cost_append,Code.slots]
    exact Nat.add_le_add (ih h) (ih' j)
  | ifEq hr ih | ifLt hr ih | choose _ hr ih =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    have e := ih (by split <;> assumption)
    change 1 + _ ≤ 1 + _ + _
    unfold traceCost at e
    split at e <;> omega
  | whileDone | whileStep => contradiction

/-- Syntactic protection of the low registers, also allowing stores and binary choices. -/
def Code.preservesRange : Code → Bool
  | .constant d _ | .publicWord d _ | .copy d _ | .binary _ d _ _ | .load d _ => decide (16 < d.val)
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b | .choose a b => a.preservesRange && b.preservesRange
  | .whileLt _ _ a => a.preservesRange
  | .call .. => false
  | _ => true

/-- A path whose only destinations are scratch registers preserves the range state,
including on a path with arbitrary loads, stores and private guesses. -/
theorem Runs.sameRange {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t m mt es c} (run : Runs pub macros c s m es t mt) (hc : c.preservesRange = true) :
    Transmission.sameRange s t := by
  induction run with
  | @atom c s m a t z bits atomic ha hb =>
    cases c <;> simp only [Code.isAtom,Code.preservesRange] at atomic hc <;> try contradiction
    case binary op d x y =>
      simp only [Code.atom] at ha hb
      split at ha <;> rename_i he
      · simp [TeamRAM.Instr.action] at ha
      · simp [TeamRAM.Instr.action] at ha; subst a
        cases bits <;> simp [he,TeamRAM.Instr.advance,TeamRAM.previous] at hb
        rw [← hb.1]
        intro i hi
        exact Function.update_of_ne (by have hh : 16 < d.val := of_decide_eq_true hc; intro e; subst i; omega) ..
    all_goals simp [Code.atom,TeamRAM.Instr.action] at ha
    all_goals subst a
    all_goals cases bits <;> simp [Code.atom,TeamRAM.Instr.advance,TeamRAM.previous] at hb
    all_goals try (rw [← hb.1]; exact fun _ _ => rfl)
    all_goals rw [← hb.1]; intro i hi
    all_goals exact Function.update_of_ne (by have hh := of_decide_eq_true hc; intro e; subst i; omega) ..
  | seq _ _ ih jh =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    exact fun i hi => (jh j i hi).trans (ih h i hi)
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    exact ih (by split <;> assumption)
  | whileDone => exact fun _ _ => rfl
  | whileStep _ _ _ ih jh => exact fun i hi => (jh hc i hi).trans (ih hc i hi)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionCost
section
/-! # Sparse iteration cost for the physical interval directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- Charge each successful iteration separately. In the public directory an unrelated
range has constant cost, even if its width is large. -/
theorem loop_runs {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (cursor bound : Reg) (body : Code) (hi : ℕ) (cost : ℕ → ℕ) (Inv : ℕ → Bank w → Memory w → Prop)
    (fields : ∀ i s m, Inv i s m → (s cursor).val = i ∧ (s bound).val = hi)
    (step : ∀ i < hi, ∀ s m, Inv i s m → ∃ es t mt, Runs pub macros body s m es t mt ∧
      Inv (i+1) t mt ∧ traceCost es ≤ cost i)
    (i : ℕ) (start : i ≤ hi) (s : Bank w) (m : Memory w) (init : Inv i s m) :
    ∃ es t mt, Runs pub macros (.whileLt cursor bound body) s m es t mt ∧
      Inv hi t mt ∧ traceCost es ≤ (∑ j ∈ Finset.Ico i hi, (cost j+1)) + 1 := by
  obtain ⟨hx,hy⟩ := fields i s m init
  by_cases he : i = hi
  · rw [he] at init ⊢
    exact ⟨_,s,m,.whileDone (show ¬ (s cursor).val < (s bound).val by omega),init,by simp [traceCost,tick,
      VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]⟩
  · have hlt : i < hi := by omega
    obtain ⟨es,t,mt,r,inv,hc⟩ := step i hlt s m init
    obtain ⟨fs,z,mz,rest,last,hc'⟩ := loop_runs cursor bound body hi cost Inv fields step (i+1) hlt t mt inv
    refine ⟨_,z,mz,.whileStep (show (s cursor).val < (s bound).val by omega) r rest,last,?_⟩
    change 1 + traceCost (es ++ fs) ≤ _
    rw [cost_append, Finset.sum_eq_sum_Ico_succ_bot hlt]
    omega
termination_by hi-i

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionScan
section
/-! # Executing one whole physical bit interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ}

/-- The five nonempty roles for a team in a range. -/
inductive Role where
  | sharedHere | dataHere | sendData | receiveA | receiveB
  deriving DecidableEq

/-- Fixed bit code selected for each role. -/
def Role.bitCode : Role → Code
  | .sharedHere => localShared
  | .dataHere => localData
  | .sendData => send
  | .receiveA => receive 10 13
  | .receiveB => receive 9 14

/-- The expected memory update for one physical bit. Only the co-located shared case
takes a free bit; sendData is a check and changes no memory. -/
def Role.output (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) (b : Bool) : Memory w :=
  match mode with
  | .sharedHere => let v := if b then s 1 else s 2; write s (write s m 13 v) 14 v
  | .dataHere => write s m 14 (m (s 12+s 16).val)
  | .sendData => m
  | .receiveA => write s m 13 (m (endpointNat 10 pub s m))
  | .receiveB => write s m 14 (m (endpointNat 9 pub s m))

/-- Numeric safety of endpoint arithmetic and, for a data sender, agreement of the live
link bit with the actual prescribed source. -/
def Role.permits (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) : Prop :=
  let safe := fun peer => (endpoint peer).safeReadOnly w (readings pub) (readings m) (readings s)
  match mode with
  | .sharedHere | .dataHere => True
  | .sendData => safe 10 ∧ m (s 12+s 16).val = m (endpointNat 10 pub s m)
  | .receiveA => safe 10
  | .receiveB => safe 9

/-- The endpoint formula depends only on the indicated peer, ordinal, current offset, and
the true memory frame and address directory. Scratch words never select a physical wire. -/
theorem endpointNat_eq (peer : Reg) (pub : Arg → Word w) (s : Bank w) (m : Memory w) :
    endpointNat peer pub s m =
      let p := readings pub
      let a := readings m
      let self := frameField p a 0
      let R := frameField p a 1
      let ordinal := (s 15).val + (s 16).val
      routedAddress p a self (endpointRelay R self (s peer).val ordinal)
        (s peer).val (ordinal / (R-2)) := by
  simp [endpointNat,endpoint,Code.block,Code.evalNat,readings,endpointAddress_evalNat,addressOp]

private theorem output_sameRange (mode : Role) (pub : Arg → Word w) {s t : Bank w}
    (m : Memory w) (b : Bool) (h : sameRange s t) : mode.output pub t m b = mode.output pub s m b := by
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h9 := h 9 (by decide)
  have h10 := h 10 (by decide)
  have h12 := h 12 (by decide)
  have h13 := h 13 (by decide)
  have h14 := h 14 (by decide)
  have h15 := h 15 (by decide)
  have h16 := h 16 (by decide)
  cases mode <;> simp_all only [Role.output,write,endpointNat_eq]

/-- A selected bit handler realizes exactly the memory update at constant cost. -/
theorem role_runs (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) (ok : mode.permits pub s m) :
    ∃ es t, Runs pub macros mode.bitCode s m es t (mode.output pub s m b) ∧
      traceCost es ≤ mode.bitCode.slots ∧ sameRange s t := by
  have get {es t mt} (h : Runs pub macros mode.bitCode s m es t mt) :
      traceCost es ≤ mode.bitCode.slots ∧ sameRange s t := by
    exact ⟨h.cost_le_slots (by cases mode <;> decide), h.sameRange (by cases mode <;> decide)⟩
  cases mode with
  | sharedHere =>
    obtain ⟨es,t,r,_⟩ := localShared_runs pub macros s m b
    exact ⟨es,t,r,get r⟩
  | dataHere =>
    obtain ⟨es,t,r,_⟩ := localData_runs pub macros s m
    exact ⟨es,t,r,get r⟩
  | receiveA =>
    obtain ⟨es,t,r,_⟩ := receive_runs pub macros 10 13 (by decide) s m ok
    exact ⟨es,t,r,get r⟩
  | receiveB =>
    obtain ⟨es,t,r,_⟩ := receive_runs pub macros 9 14 (by decide) s m ok
    exact ⟨es,t,r,get r⟩
  | sendData =>
    obtain ⟨es,t,r⟩ := (send_runs_iff pub macros s m ok.1).mpr ok.2
    exact ⟨es,t,r,get r⟩

/-- Expected memory states while processing a range, with the independent local-wire
bits specified by their offset. -/
def rangeMemory (mode : Role) (pub : Arg → Word w) (s : Bank w) (initial : Memory w)
    (bits : ℕ → Bool) : ℕ → Memory w
  | 0 => initial
  | j+1 => mode.output pub (Function.update s 16 (Fin.ofNat _ j)) (rangeMemory mode pub s initial bits j) (bits j)

/-- Scanning an incident range realizes its ordered sequence of updates with one comparison
and one increment per bit, plus its constant-cost bit handler. -/
theorem scan_runs (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bits : ℕ → Bool) (hone : s 1 = 1) (hzero : s 16 = 0)
    (ok : ∀ j < (s 11).val, ∀ t, sameRange (Function.update s 16 (Fin.ofNat _ j)) t →
      mode.permits pub t (rangeMemory mode pub s m bits j)) :
    ∃ es t, Runs pub macros (scan mode.bitCode) s m es t
        (rangeMemory mode pub s m bits (s 11).val) ∧
      sameRange (Function.update s 16 (s 11)) t ∧
      traceCost es ≤ (s 11).val * (mode.bitCode.slots+2)+1 := by
  let Inv := fun j (t : Bank w) mt =>
    sameRange (Function.update s 16 (Fin.ofNat _ j)) t ∧ mt = rangeMemory mode pub s m bits j ∧ j ≤ (s 11).val
  have fields j t mt (h : Inv j t mt) : (t 16).val = j ∧ (t 11).val = (s 11).val := by
    have hfit := h.2.2.trans_lt (s 11).isLt
    simp only [h.1 16 (by decide),h.1 11 (by decide), Function.update_self, Function.update_of_ne (by decide : (11 : Reg) ≠ 16),
      Fin.val_ofNat,Nat.mod_eq_of_lt hfit,and_self]
  have step j (hj : j < (s 11).val) t mt (h : Inv j t mt) :
      ∃ es z mz, Runs pub macros (.seq mode.bitCode (.binary .add 16 16 1)) t mt es z mz ∧
        Inv (j+1) z mz ∧ traceCost es ≤ mode.bitCode.slots + 1 := by
    rcases h with ⟨ht,rfl,hj'⟩
    obtain ⟨es,u,ru,cost,low⟩ := role_runs mode pub macros t _ (bits j) (ok j hj t ht)
    let mz := mode.output pub t (rangeMemory mode pub s m bits j) (bits j)
    let z := Function.update u 16 (u 16 + u 1)
    have inc : Runs pub macros (.binary .add 16 16 1) u mz [tick w] z mz := Runs.localStep _ rfl rfl
    refine ⟨_,z,mz,.seq ru inc, ⟨?_,?_,hj⟩,?_⟩
    · intro i hi
      by_cases he : i = 16
      · subst i
        simp only [z, Function.update_self, low 1 (by decide), low 16 (by decide), ht 1 (by decide), ht 16 (by decide),Function.update_of_ne (by decide : (1 : Reg) ≠ 16),hone]
        exact Fin.ext (Nat.add_mod ..).symm
      · simp [z,he,low i hi,ht i hi]
    · exact output_sameRange _ _ _ _ ht
    · rw [cost_append]; exact Nat.add_le_add_right cost 1
  have init : Inv 0 s m := ⟨fun i _ => by by_cases e : i=16 <;> simp [e,hzero],rfl,Nat.zero_le _⟩
  obtain ⟨es,t,mt,r,ht,cost⟩ := loop_runs 16 11 _ _ (fun _ => mode.bitCode.slots+1) Inv fields step 0 (Nat.zero_le _) s m init
  refine ⟨es,t,ht.2.1 ▸ r,?_,?_⟩
  · simpa using ht.1
  · simpa [Nat.mul_comm] using cost

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPinsIdentityStep
section
/-! # The native one-bit equality test on the identity branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem afterDet {c d s m es t mt fs u mu}
    (first : Runs pub macros c s m es t mt) (det : c.deterministic = true)
    (both : Runs pub macros (.seq c d) s m fs u mu) :
    ∃ gs, Runs pub macros d t mt gs u mu := by
  cases both with
  | atom h => cases h
  | seq r tail =>
    obtain ⟨_, rfl, rfl⟩ := first.unique_of_deterministic det r
    exact ⟨_, tail⟩

private theorem requireEq_sound {i j s m es t mt} (r : Runs pub macros (requireEq i j) s m es t mt) :
    s i = s j := by
  by_contra hn
  cases r with
  | atom h => cases h
  | ifEq h =>
    rw [ite_eq_right hn] at h
    cases h with | atom h => cases h

/-- The physical comparison has the same truth value as the equality of the two
addressed memory words. On success the sole persistent register change is the increment. -/
private theorem compareOne (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (h : Ready L x s)
    (hl : 0 < L.literal) (ha : livePinAddress L.teams L.literal L.link x < 2^w)
    (hb : L.starbase+x < 2^w) (hx : x+1 < 2^w) :
    ((∃ es t mt, Runs pub macros identityPinStep s m es t mt) →
      m (livePinAddress L.teams L.literal L.link x) = m (L.starbase+x)) ∧
    (m (livePinAddress L.teams L.literal L.link x) = m (L.starbase+x) →
      ∃ es t, Runs pub macros identityPinStep s m es t m ∧ Ready L (x+1) t) := by
  obtain ⟨es, a, first, _, ready, read⟩ := fetchLivePin_run L x pub macros m s h hl ha
  let b := Function.update a (16 : Reg) (a 11 + a 6)
  let c := Function.update b (15 : Reg) (m (b 16).val)
  have add : Runs pub macros (.binary .add 16 11 6) a m [tick w] b m :=
    Runs.localStep m rfl rfl
  have load := Runs.load pub macros 15 16 b m
  have addr : (b 16).val = L.starbase + x := by
    change (Function.update a (16 : Reg) _ 16).val = _
    rw [Function.update_self, Fin.val_add]
    change (readings a 11 + readings a 6) % (2^w) = _
    rw [ready.starbase, ready.cursor, Nat.mod_eq_of_lt hb]
  have actual : c 14 = m (livePinAddress L.teams L.literal L.link x) := by
    simpa (config := { decide := true }) [c, b] using (Fin.ext read : a 14 = _)
  have refVal : c 15 = m (L.starbase+x) := by simp [c, addr]
  constructor
  · rintro ⟨fs, u, mu, both⟩
    obtain ⟨gs, tail⟩ := afterDet first (by decide) both
    obtain ⟨ks, tail⟩ := afterDet add (by decide) tail
    obtain ⟨js, tail⟩ := afterDet load (by decide) tail
    change Runs _ _ (.seq (requireEq 14 15) (.binary .add 6 6 1)) c m _ _ _ at tail
    cases tail with
    | atom hc => cases hc
    | seq chk _ => exact actual.symm.trans ((requireEq_sound chk).trans refVal)
  · intro eqWord
    have same : c 14 = c 15 := actual.trans (eqWord.trans refVal.symm)
    have chk : Runs pub macros (requireEq 14 15) c m [tick w, tick w] c m :=
      .ifEq (by rw [ite_eq_left same]; exact Runs.localStep _ rfl rfl)
    let t := Function.update c (6 : Reg) (c 6 + c 1)
    have inc : Runs pub macros (.binary .add 6 6 1) c m [tick w] t m := Runs.localStep _ rfl rfl
    refine ⟨_, t, first.seq (add.seq (load.seq (chk.seq inc))), ?_⟩
    have hcursor : (a 6).val = x := ready.cursor
    have hone : (a 1).val = 1 := ready.one
    cases ready
    constructor <;> simp_all (config := { decide := true }) [t, c, b, readings,
      Fin.val_add, Nat.mod_eq_of_lt hx]

/-- If the actual live pin equals the advised reference word, the native step returns
with the cursor advanced and its tick cost bounded by the fixed code size. -/
theorem identityPinStep_run (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (h : Ready L x s)
    (hl : 0 < L.literal) (ha : livePinAddress L.teams L.literal L.link x < 2^w)
    (hb : L.starbase+x < 2^w) (hx : x+1 < 2^w)
    (he : m (livePinAddress L.teams L.literal L.link x) = m (L.starbase+x)) :
    ∃ es t, Runs pub macros identityPinStep s m es t m ∧
      traceCost es ≤ identityPinStep.slots ∧ Ready L (x+1) t := by
  obtain ⟨es,t,r,post⟩ := (compareOne L x pub macros m s h hl ha hb hx).2 he
  exact ⟨es,t,r,r.cost_le_slots (by decide),post⟩

/-- Every returning comparison confirms equality at the actual addresses, preserves
all memory and advances the cursor exactly once within the same fixed tick bound. -/
theorem identityPinStep_sound (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (h : Ready L x s)
    (hl : 0 < L.literal) (ha : livePinAddress L.teams L.literal L.link x < 2^w)
    (hb : L.starbase+x < 2^w) (hx : x+1 < 2^w) {es t mt}
    (r : Runs pub macros identityPinStep s m es t mt) :
    m (livePinAddress L.teams L.literal L.link x) = m (L.starbase+x) ∧
      mt = m ∧ Ready L (x+1) t ∧ traceCost es ≤ identityPinStep.slots := by
  obtain ⟨necessity, sufficient⟩ := compareOne L x pub macros m s h hl ha hb hx
  have same := necessity ⟨_, _, _, r⟩
  obtain ⟨fs,u,rr,post⟩ := sufficient same
  obtain ⟨_,rfl,rfl⟩ := rr.unique_of_deterministic (by decide) r
  exact ⟨same, rfl, post, r.cost_le_slots (by decide)⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentBucketLayout
section
/-! # Physical arrays of the per-cell sparse input interval directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA

/-- Bases of the source quadruples, two-word cell headers, output triples and
one writable cursor per cell. All counts are in words or records as indicated. -/
structure Layout where
  /-- Base address of the four-word input records, each carrying a cell index and three payload words. -/
  quads : ℕ
  /-- Number of input records to distribute among the cells. -/
  rows : ℕ
  /-- Number of cell buckets in the directory. -/
  cells : ℕ
  /-- Base address of the two-word headers holding each cell’s start and record count. -/
  pairs : ℕ
  /-- Base address of the three-word payload records after stable grouping by cell. -/
  triples : ℕ
  /-- Base address of the writable cursor for each cell during the distribution pass. -/
  cursors : ℕ

/-- Half-open disjoint address ranges, allowing either physical order. -/
def apart (a width b size : ℕ) : Prop := a+width ≤ b ∨ b+size ≤ a

/-- Exact allocated extents, including the zero-row and zero-cell cases. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  literals : 4 < 2^w
  rowCount : l.rows < 2^w
  cellCount : l.cells < 2^w
  quadEnd : l.quads+4*l.rows ≤ 2^w
  pairEnd : l.pairs+2*l.cells ≤ 2^w
  tripleEnd : l.triples+3*l.rows ≤ 2^w
  cursorEnd : l.cursors+l.cells ≤ 2^w
  qp : apart l.quads (4*l.rows) l.pairs (2*l.cells)
  qt : apart l.quads (4*l.rows) l.triples (3*l.rows)
  qc : apart l.quads (4*l.rows) l.cursors l.cells
  pt : apart l.pairs (2*l.cells) l.triples (3*l.rows)
  pc : apart l.pairs (2*l.cells) l.cursors l.cells
  tc : apart l.triples (3*l.rows) l.cursors l.cells

/-- Six persistent register values for all three stable counting-sort passes. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  z.reg 2 = l.quads ∧ z.reg 3 = l.rows ∧ z.reg 4 = l.cells ∧
    z.reg 5 = l.pairs ∧ z.reg 6 = l.triples ∧ z.reg 7 = l.cursors

/-- The input emission has produced these sparse positive intervals, in public
occurrence order. Positivity of their lengths is checked by the producer. -/
structure Layout.Input (l : Layout) (tag : Fin l.rows → Fin l.cells)
    (payload : Fin l.rows → Fin 3 → ℕ) (mem : ℕ → ℕ) : Prop where
  cell : ∀ i, mem (l.quads+4*i.val) = (tag i).val
  field : ∀ i j, mem (l.quads+4*i.val+1+j.val) = payload i j

/-- Writes within disjoint half-open arrays cannot alter the same address. -/
theorem apart_ne {a b w v i j : ℕ} (h : apart a w b v) (hi : i < w) (hj : j < v) : a+i ≠ b+j := by
  rcases h with h|h <;> omega

end FragmentBucket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentBucketPrefixSteps
section
/-! # Native histogram and prefix-scan instructions for sparse interval rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The count field in the header is one word after the start field. -/
def Layout.countAddr (l : Layout) (c : ℕ) := l.pairs + (c+c) + 1

/-- The first word of a cell header holds its exclusive prefix. -/
def Layout.startAddr (l : Layout) (c : ℕ) := l.pairs + (c+c)

/-- All caller-visible register values and all memory outside the two writable arrays survive. -/
structure Layout.Preserved (l : Layout) (before z : NatState) : Prop where
  ready : l.Ready z
  root : z.reg 0 = before.reg 0
  frame : ∀ a, (a < l.pairs ∨ l.pairs+2*l.cells ≤ a) →
    (a < l.cursors ∨ l.cursors+l.cells ≤ a) → z.mem a = before.mem a

/-- Postcondition after counting and exclusive prefixing, before stable scatter. -/
structure Layout.PrefixReady (l : Layout) (tag : Fin l.rows → Fin l.cells)
    (before z : NatState) : Prop extends l.Preserved before z where
  counts : ∀ c : Fin l.cells, z.mem (l.countAddr c.val) = count tag c
  starts : ∀ c : Fin l.cells, z.mem (l.startAddr c.val) = start tag c.val
  cursors : ∀ c : Fin l.cells, z.mem (l.cursors+c.val) = start tag c.val

/-- One cell's histogram entry is zeroed before the input scan. -/
def clearStep : Code := .block [
  .constant 11 1, .constant 12 0, .binary .add 13 10 10, .binary .add 13 5 13,
  .binary .add 13 13 11, .store 13 12, .binary .add 10 10 11]

/-- Read the cell from a four-word row and increment the selected histogram word. -/
def countStep : Code := .block [
  .constant 11 1, .constant 12 4, .binary .mul 13 12 10, .binary .add 13 2 13, .load 14 13,
  .binary .add 13 14 14, .binary .add 13 5 13, .binary .add 13 13 11, .load 14 13,
  .binary .add 14 14 11, .store 13 14, .binary .add 10 10 11]

/-- Install the exclusive prefix in the header and cursor, then add this cell's count. -/
def scanStep : Code := .block [
  .constant 11 1, .binary .add 12 10 10, .binary .add 12 5 12, .binary .add 13 12 11,
  .load 13 13, .store 12 15, .binary .add 14 7 10, .store 14 15,
  .binary .add 15 15 13, .binary .add 10 10 11]

private theorem ready_fixed (l : Layout) {z : NatState} (h : l.Ready z) (c : Code)
    (pub : Arg → ℕ) (keep : c.protects 8 = true) : l.Ready (c.fixedEval pub z) := by
  obtain ⟨h2,h3,h4,h5,h6,h7⟩ := h
  exact ⟨(c.fixedEval_protected pub z keep 2 (by decide)).trans h2,
    (c.fixedEval_protected pub z keep 3 (by decide)).trans h3,
    (c.fixedEval_protected pub z keep 4 (by decide)).trans h4,
    (c.fixedEval_protected pub z keep 5 (by decide)).trans h5,
    (c.fixedEval_protected pub z keep 6 (by decide)).trans h6,
    (c.fixedEval_protected pub z keep 7 (by decide)).trans h7⟩

/-- A protected fragment whose writes stay in the two working arrays preserves the caller. -/
theorem preserved_fixed {l : Layout} {before z : NatState} (p : l.Preserved before z)
    (c : Code) (pub : Arg → ℕ) (keep : c.protects 8 = true)
    (unchanged : ∀ a, (a < l.pairs ∨ l.pairs+2*l.cells ≤ a) →
      (a < l.cursors ∨ l.cursors+l.cells ≤ a) → (c.fixedEval pub z).mem a = z.mem a) :
    l.Preserved before (c.fixedEval pub z) := by
  exact ⟨ready_fixed _ p.ready c pub keep, (c.fixedEval_protected pub z keep 0 (by decide)).trans p.root,
    fun a hp hc => (unchanged a hp hc).trans (p.frame a hp hc)⟩

/-- Clearing a cell executes within its straight-line slot bound, with exactly one memory write. -/
theorem clearStep_run {l : Layout} {w : ℕ} (fit : l.Fits w) (c : Fin l.cells)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {before : NatState} (p : l.Preserved before (.ofWords s m)) (idx : (s 10).val = c.val) :
    BoundedRun pub mac clearStep s m clearStep.slots (fun z =>
      l.Preserved before z ∧ z.reg 10 = c.val+1 ∧
      z.mem = Function.update (readings m) (l.countAddr c.val) 0) := by
  let z := NatState.ofWords s m
  change z.reg 10 = c.val at idx
  have pair : z.reg 5 = l.pairs := p.ready.2.2.2.1
  have bounds := fit.pairEnd
  have cap := fit.cellCount
  have hi := c.isLt
  have safe : clearStep.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [clearStep, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, pair, idx]
    have nz : w ≠ 0 := fun h => by have := fit.literals; simp [h] at this
    omega
  apply (clearStep.runFixed pub mac s m safe).mono le_rfl
  rintro u rfl
  have mem : (clearStep.fixedEval (readings pub) z).mem =
      Function.update z.mem (l.countAddr c.val) 0 := by
    simp (config := {decide := true}) [clearStep, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, pair, idx, Layout.countAddr]
  refine ⟨preserved_fixed p _ _ (by decide) (fun a hp _ => ?_), ?_, mem⟩
  · rw [mem, Function.update_of_ne (show a ≠ l.countAddr c.val by unfold Layout.countAddr; omega)]
  · change (clearStep.fixedEval (readings pub) z).reg 10 = _
    simp (config := {decide := true}) [clearStep, Code.block, Code.fixedEval, Code.evalNat, addressOp, idx]

/-- A prefix cursor cannot exceed the total number of input records. -/
theorem prior_le_rows {n cells : ℕ} (tag : Fin n → Fin cells) (i : ℕ) (c : Fin cells) :
    prior tag i c ≤ n := by
  simpa only [prior, Crossing.Profile.prefixCount, Fintype.card_fin] using ((Crossing.Profile.positions tag c).filter (fun j => j.val < i)).card_le_univ

/-- Each input step increments its cell in place, preserving the source quadruples. -/
theorem countStep_run {l : Layout} {w : ℕ} (fit : l.Fits w) (tag : Fin l.rows → Fin l.cells)
    (i : Fin l.rows) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {before : NatState} (p : l.Preserved before (.ofWords s m)) (idx : (s 10).val = i.val)
    (cell : readings m (l.quads+4*i.val) = (tag i).val)
    (seen : readings m (l.countAddr (tag i).val) = prior tag i.val (tag i)) :
    BoundedRun pub mac countStep s m countStep.slots (fun z =>
      l.Preserved before z ∧ z.reg 10 = i.val+1 ∧
      z.mem = Function.update (readings m) (l.countAddr (tag i).val) (prior tag i.val (tag i)+1)) := by
  let z := NatState.ofWords s m
  change z.reg 10 = i.val at idx
  have quad : z.reg 2 = l.quads := p.ready.1
  have pair : z.reg 5 = l.pairs := p.ready.2.2.2.1
  change z.mem (l.quads+4*i.val) = (tag i).val at cell
  change z.mem (l.pairs+((tag i).val+(tag i).val)+1) = _ at seen
  have bQ := fit.quadEnd
  have bP := fit.pairEnd
  have bR := fit.rowCount
  have bL := fit.literals
  have hi := i.isLt
  have hc := (tag i).isLt
  have lim := prior_le_rows tag (i.val+1) (tag i)
  rw [prior_step, ite_eq_left rfl] at lim
  have safe : countStep.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [countStep, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, quad, pair, idx, cell, seen]
    have nz : w ≠ 0 := fun h => by have := fit.literals; simp [h] at this
    omega
  apply (countStep.runFixed pub mac s m safe).mono le_rfl
  rintro u rfl
  have mem : (countStep.fixedEval (readings pub) z).mem =
      Function.update z.mem (l.countAddr (tag i).val) (prior tag i.val (tag i)+1) := by
    simp (config := {decide := true}) [countStep, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, quad, pair, idx, cell, seen, Layout.countAddr]
  refine ⟨preserved_fixed p _ _ (by decide) (fun a hp _ => ?_), ?_, mem⟩
  · rw [mem, Function.update_of_ne (show a ≠ l.countAddr (tag i).val by unfold Layout.countAddr; omega)]
  · change (countStep.fixedEval (readings pub) z).reg 10 = _
    simp (config := {decide := true}) [countStep, Code.block, Code.fixedEval, Code.evalNat, addressOp, idx]

/-- Every cell prefix is bounded by the total histogram. -/
theorem start_le_rows {n cells : ℕ} (tag : Fin n → Fin cells) {k : ℕ} (hk : k ≤ cells) :
    start tag k ≤ n := by
  apply le_trans (b := start tag cells) _ (le_of_eq (start_end tag))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hk) (fun _ _ _ => Nat.zero_le _)

/-- A prefix step publishes both starting addresses and advances the accumulator. -/
theorem scanStep_run {l : Layout} {w : ℕ} (fit : l.Fits w) (tag : Fin l.rows → Fin l.cells)
    (c : Fin l.cells) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {before : NatState} (p : l.Preserved before (.ofWords s m)) (idx : (s 10).val = c.val)
    (acc : (s 15).val = start tag c.val) (seen : readings m (l.countAddr c.val) = count tag c) :
    BoundedRun pub mac scanStep s m scanStep.slots (fun z =>
      l.Preserved before z ∧ z.reg 10 = c.val+1 ∧ z.reg 15 = start tag (c.val+1) ∧
      z.mem = Function.update (Function.update (readings m) (l.startAddr c.val) (start tag c.val))
        (l.cursors+c.val) (start tag c.val)) := by
  let z := NatState.ofWords s m
  change z.reg 10 = c.val at idx
  change z.reg 15 = start tag c.val at acc
  have pair : z.reg 5 = l.pairs := p.ready.2.2.2.1
  have curs : z.reg 7 = l.cursors := p.ready.2.2.2.2.2
  change z.mem (l.pairs+(c.val+c.val)+1) = _ at seen
  have bP := fit.pairEnd
  have bC := fit.cursorEnd
  have bN := fit.cellCount
  have bR := fit.rowCount
  have hi := c.isLt
  have sumFits := start_le_rows tag (k := c.val+1) c.isLt
  rw [start_step tag c] at sumFits
  have safe : scanStep.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [scanStep, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, pair, curs, idx, seen, acc]
    have nz : w ≠ 0 := fun h => by have := fit.literals; simp [h] at this
    omega
  apply (scanStep.runFixed pub mac s m safe).mono le_rfl
  rintro u rfl
  have mem : (scanStep.fixedEval (readings pub) z).mem =
      Function.update (Function.update z.mem (l.startAddr c.val) (start tag c.val))
        (l.cursors+c.val) (start tag c.val) := by
    simp (config := {decide := true}) [scanStep, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, pair, curs, idx, acc, Layout.startAddr]
  refine ⟨preserved_fixed p _ _ (by decide) (fun a hp hcur => ?_), ?_, ?_, mem⟩
  · rw [mem, Function.update_of_ne (show a ≠ l.cursors+c.val by omega),
      Function.update_of_ne (show a ≠ l.startAddr c.val by unfold Layout.startAddr; omega)]
  · change (scanStep.fixedEval (readings pub) z).reg 10 = _
    simp (config := {decide := true}) [scanStep, Code.block, Code.fixedEval, Code.evalNat, addressOp, idx]
  · change (scanStep.fixedEval (readings pub) z).reg 15 = _
    simp (config := {decide := true}) [scanStep, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, pair, idx, seen, acc, start_step tag c]

end FragmentBucket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentBucketLoop
section
/-! # Running a native counting-sort pass over its actual finite input bound -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Start the actual loop index at zero; the pass body advances it by one. -/
def forEach (idx limit : Reg) (step : Code) : Code :=
  (Code.constant idx 0).seq (.whileLt idx limit step)

/-- Execute a complete bounded native pass with a common constant row charge. -/
theorem forEach_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (idx limit : Reg) (step : Code) (n ticks : ℕ) (I : ℕ → NatState → Prop)
    (s : Bank w) (m : Memory w)
    (init : I 0 ((Code.constant idx 0).fixedEval (readings pub) (.ofWords s m)))
    (fields : ∀ i z, I i z → z.reg idx = i ∧ z.reg limit = n)
    (advance : ∀ i : Fin n, ∀ t : Bank w, ∀ mt : Memory w, I i.val (.ofWords t mt) →
      BoundedRun pub macros step t mt ticks (I (i.val+1))) :
    BoundedRun pub macros (forEach idx limit step) s m (2+n*(ticks+1)) (I n) := by
  have zero := (Code.constant idx 0).runFixed pub macros s m (by
    simp [Code.fixedSafe,Code.safeReadOnly])
  obtain ⟨es,t,mt,first,hcost,eq⟩ := zero
  obtain ⟨fs,u,mu,rest,done,sc⟩ := Transmission.loop_runs idx limit step n (fun _ => ticks)
    (fun i t mt => I i (.ofWords t mt)) (fun i t mt => fields i (.ofWords t mt))
    (fun i hi t mt h => by obtain ⟨fs,u,mu,hr,ht,hp⟩ := advance ⟨i,hi⟩ t mt h; exact ⟨fs,u,mu,hr,hp,ht⟩)
    0 (Nat.zero_le _) t mt (eq ▸ init)
  refine ⟨es++fs,u,mu,.seq first rest,?_,done⟩
  change traceCost es ≤ 1 at hcost
  rw [Transmission.cost_append]
  simp only [Nat.Ico_zero_eq_range,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id] at sc
  omega

end FragmentBucket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentBucketScatterStep
section
/-! # The fixed ordinary word-RAM scatter of one sparse interval triple -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Load the four source words before storing the three payload words. The cell
cursor is the next record index inside its stable bucket. -/
def scatterStep : Code := .block [
  .constant 24 4,.binary .mul 14 24 13,.binary .add 14 2 14,.load 15 14,
  .binary .add 16 7 15,.load 17 16,.constant 24 3,.binary .mul 18 24 17,.binary .add 18 6 18,
  .constant 11 1,.binary .add 14 14 11,.load 19 14,.binary .add 14 14 11,.load 20 14,
  .binary .add 14 14 11,.load 21 14,
  .store 18 19,.binary .add 18 18 11,.store 18 20,.binary .add 18 18 11,.store 18 21,
  .binary .add 17 17 11,.store 16 17,.binary .add 13 13 11]

/-- The complete shared memory image of one iteration. -/
def scatterWrites (mem : ℕ → ℕ) (base cursor next : ℕ) (p : Fin 3 → ℕ) : ℕ → ℕ :=
  Function.update (Function.update (Function.update (Function.update mem base (p 0))
    (base+1) (p 1)) (base+2) (p 2)) cursor next

private theorem fit_addresses {l : Layout} {w : ℕ} (fit : l.Fits w) (i next : Fin l.rows) (c : Fin l.cells) :
    l.quads+4*i.val+3 < 2^w ∧ l.triples+3*next.val+2 < 2^w ∧ l.cursors+c.val < 2^w := by
  have hi := i.isLt; have hn := next.isLt; have hc := c.isLt
  obtain ⟨_,_,_,q,_,t,u,_⟩ := fit
  omega

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
variable (l : Layout) (tag : Fin l.rows → Fin l.cells) (payload : Fin l.rows → Fin 3 → ℕ)

/-- Actual bounded native execution of one scatter row. All persistent registers
and all memory outside its four stores retain their previous values. -/
theorem scatterStep_run (fit : l.Fits w) (i : Fin l.rows) (s : Bank w) (m : Memory w)
    (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i.val)
    (input : l.Input tag payload (readings m))
    (cursor : readings m (l.cursors+(tag i).val) = (dest tag i).val) :
    BoundedRun pub macros scatterStep s m scatterStep.slots (fun z =>
      z.reg 13 = i.val+1 ∧ (∀ j : Reg, j.val < 10 → z.reg j = (s j).val) ∧
      z.mem = scatterWrites (readings m) (l.triples+3*(dest tag i).val) (l.cursors+(tag i).val)
        ((dest tag i).val+1) (payload i)) := by
  obtain ⟨hq,_,_,_,ht,hc⟩ := ready
  change readings s 2 = l.quads at hq
  change readings s 6 = l.triples at ht
  change readings s 7 = l.cursors at hc
  change readings s 13 = i.val at idx
  have tagRead := input.cell i
  have f0 : readings m (l.quads+(4*i.val+1)) = payload i 0 := by simpa [Nat.add_assoc] using input.field i 0
  have f1 : readings m (l.quads+(4*i.val+2)) = payload i 1 := by simpa [Nat.add_assoc] using input.field i 1
  have f2 : readings m (l.quads+(4*i.val+3)) = payload i 2 := by simpa [Nat.add_assoc] using input.field i 2
  obtain ⟨qin,tin,cin⟩ := fit_addresses fit i (dest tag i) (tag i)
  have rowFit := fit.rowCount
  have dw := (dest tag i).isLt
  have iw := i.isLt
  have cw := fit.literals
  have hw : w ≠ 0 := by rintro rfl; norm_num at cw
  have safe : scatterStep.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [scatterStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,NatState.ofWords,addressOp,addressOpFits,hq,ht,hc,idx,tagRead,cursor,hw]
    repeat' apply And.intro <;> omega
  apply (scatterStep.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨?_,fun j hj => scatterStep.fixedEval_protected (readings pub) (.ofWords s m) (by decide : scatterStep.protects 10 = true) j hj,?_⟩
  · simp (config := {decide := true}) [scatterStep,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,
      addressOp,idx]
  · simp (config := {decide := true}) [scatterStep,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,
      addressOp,hq,ht,hc,idx,tagRead,cursor,f0,f1,f2,scatterWrites,Nat.add_assoc]

end FragmentBucket

end BorderVNP
end Computability
end OAI
end
