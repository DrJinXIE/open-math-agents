-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0251x0
import OAI.Fused.B0236x3
import OAI.Fused.B0233x0
import OAI.Fused.B0222
import OAI.Fused.B0241
import OAI.Fused.B0208

-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryOccupiedRun
section
/-! # Native publication using the occupied private and live placement words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM
open private limitedSizes from OAI.Fused.B0251x0

/-- Publish the compact seven-word directory starting from the actual native frame and
occupied placements. Word fit is needed only for meaningful entries. The unused terminal
live slices can read any word at all. -/
theorem occupied_program_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (d : Layout) (base pb lb extent : ℕ) (bound : d.DestinationBounds)
    (teams : 0 < d.teams) (fields : 0 < d.fields) (sites : d.processors ≤ d.sites)
    (originals : d.entries ≤ d.teams*d.sites)
    (shape : frameLayout (readings pub) (readings m) = d)
    (starts : frameField (readings pub) (readings m) 8 = base ∧
      frameField (readings pub) (readings m) 64 = pb ∧ frameField (readings pub) (readings m) 65 = lb)
    (privateRoom : ∀ j < d.entries, (placement (readings m) pb j).2 ≤ extent)
    (liveRoom : ∀ a < d.teams*d.sites, (placement (readings m) lb a).2 ≤ extent)
    (room : wordBound (placementBound d pb lb extent) < 2^w)
    (before : (pub 0).val+70 < base) (arrays : base+7*d.candidates ≤ pb ∧ base+7*d.candidates ≤ lb) :
    let pp := placement (readings m) pb
    let lp := placement (readings m) lb
    let rows := d.directory pp lp
    ∃ es t, Runs pub mac program s m es t (publish m (pub 0).val base rows) ∧
      traceCost es ≤ setup.slots+(candidate.slots+19)*(8*(d.teams*d.sites))+8 := by
  intro pp lp rows
  let B := placementBound d pb lb extent
  have ss := limitedSizes d pb lb extent pp lp privateRoom liveRoom
  have scale : B ≤ wordBound B := by unfold wordBound; nlinarith [Nat.zero_le (B^4),Nat.zero_le (B^3),Nat.zero_le (B^2)]
  have fits := occupied_candidates_fit pp lp bound fields privateRoom liveRoom
    (fun a => (m (lb+a*2+1)).isLt) room
  have begin := program_runs pub mac s m
  dsimp only at begin
  rw [shape,starts.1,starts.2.1,starts.2.2] at begin
  have slots : d.processors*d.literal ≤ d.sites*d.block :=
    (Nat.mul_le_mul_left _ (by
      change d.literal ≤ d.fields*d.literal+(d.teams-1)*d.link
      exact (Nat.le_mul_of_pos_left _ fields).trans (Nat.le_add_right ..))).trans bound.room
  obtain ⟨es,t,run,ticks⟩ := begin teams bound.processors bound.block before (ss.stride.trans_lt (scale.trans_lt room))
    (arrays.1.trans_lt (ss.bases.1.trans_lt (scale.trans_lt room))) arrays.1 arrays.2 fits
  have nc := d.candidates_le bound.block bound.fields slots sites originals
  exact ⟨es,t,run,ticks.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ nc) _) _)⟩

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedTrace
section
/-! # Bounded positive executions with the exact chronological private bits

A row's physical scatter contributes private choices only in its accepted
callbacks. Counting loops and address calculation contribute ordinary ticks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM DiagonalResidueRAM Finset

/-- Bounded native return with the indicated flattened private choice stream
and positive event signs. -/
def TraceRun {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (c : Code)
    (s : Bank w) (m : Memory w) (bits : List Bool) (budget : ℕ) (post : Bank w → Memory w → Prop) : Prop :=
  ∃ es t mt, Runs pub macros c s m es t mt ∧ TraceOK es bits es.length ∧ traceCost es ≤ budget ∧ post t mt

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
variable {a b c : Code} {s : Bank w} {m : Memory w} {bs cs : List Bool} {l k : ℕ}
variable {P Q : Bank w → Memory w → Prop}

/-- Append two actual executions, retaining all their choice bits. -/
theorem TraceRun.seq (r : TraceRun pub macros a s m bs l P)
    (next : ∀ t mt, P t mt → TraceRun pub macros b t mt cs k Q) :
    TraceRun pub macros (.seq a b) s m (bs++cs) (l+k) Q := by
  obtain ⟨es,t,mt,ra,ta,ca,hp⟩ := r
  obtain ⟨fs,z,mz,rb,tb,cb,hq⟩ := next t mt hp
  exact ⟨_,z,mz,ra.seq rb,by simpa only [List.length_append] using ta.append tb,
    (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add ca cb),hq⟩

/-- Enlarge a tick budget and weaken the output condition. -/
theorem TraceRun.mono {v : ℕ} (r : TraceRun pub macros c s m bs k P) (h : k ≤ v)
    (post : ∀ t mt, P t mt → Q t mt) : TraceRun pub macros c s m bs v Q := by
  obtain ⟨es,t,mt,run,tr,cap,hp⟩ := r
  exact ⟨es,t,mt,run,tr,cap.trans h,post _ _ hp⟩

/-- An actual unsigned bounded execution contributes no private choices. -/
theorem traceRun_unsigned {post : NatState → Prop} (r : BoundedRun pub macros c s m k post)
    (h : c.unsigned = true) :
    TraceRun pub macros c s m [] k (fun t mt => post (.ofWords t mt)) := by
  obtain ⟨es,t,mt,run,cap,hp⟩ := r
  have fields := run.unsigned_events h
  refine ⟨es,t,mt,run,⟨rfl,?_,fun e he => (fields e he).2⟩,cap,hp⟩
  exact List.flatMap_eq_nil_iff.mpr fun e he => (fields e he).1

/-- A counted native loop concatenates exactly the per-iteration private words;
its physical time is the sum of the local bounds and the actual guard ticks. -/
theorem trace_counted (x y : Reg) (body : Code) (N : ℕ) (cost : ℕ → ℕ)
    (choices : ℕ → List Bool) (I : ℕ → Bank w → Memory w → Prop)
    (regs : ∀ i s m, I i s m → readings s x = i ∧ readings s y = N)
    (step : ∀ i < N, ∀ s m, I i s m → TraceRun pub macros body s m (choices i) (cost i) (I (i+1)))
    (i : ℕ) (hi : i ≤ N) (s : Bank w) (m : Memory w) (start : I i s m) :
    TraceRun pub macros (.whileLt x y body) s m ((List.range' i (N-i)).flatMap choices)
      ((∑ j ∈ Ico i N, (cost j+1))+1) (I N) := by
  obtain ⟨hx,hy⟩ := regs i s m start
  change (s x).val = i at hx
  change (s y).val = N at hy
  by_cases eqn : i = N
  · rw [eqn] at start ⊢
    refine ⟨_,s,m,Runs.whileDone (show ¬(s x).val < (s y).val by omega),?_,?_,start⟩
    · simp [TraceOK,tick]
    · simp [traceCost,tick,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]
  · have lt : i < N := by omega
    obtain ⟨es,t,mt,r,tr,cap,hp⟩ := step i lt s m start
    obtain ⟨fs,z,mz,next,tr',cap',done⟩ := trace_counted x y body N cost choices I regs step
      (i+1) lt t mt hp
    refine ⟨_,z,mz,Runs.whileStep (show (s x).val < (s y).val by omega) r next,?_,?_,done⟩
    · rw [show N-i = (N-(i+1))+1 by omega, List.range'_succ]
      simpa only [List.flatMap_cons,List.length_cons,List.length_append] using (tr.append tr').cons_tick
    · change 1+traceCost (es++fs) ≤ _
      rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..,
        sum_eq_sum_Ico_succ_bot lt]
      omega
termination_by N-i

/-- The guard at a chosen or skipped candidate adds one tick and no bit. -/
theorem TraceRun.branch {a b : Code} {x y : Reg}
    (h : TraceRun pub macros (if s x = s y then a else b) s m bs k P) :
    TraceRun pub macros (.ifEq x y a b) s m bs (1+k) P := by
  obtain ⟨es,t,mt,r,tr,cap,hp⟩ := h
  exact ⟨_,t,mt,Runs.ifEq r,tr.cons_tick,show 1+traceCost es ≤ _ from Nat.add_le_add_left cap _,hp⟩

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedTraceScan
section
/-! # Chronological private words of the owned-row scanner

This version records every callback's actual private bits. Rejected digit
candidates fall through without consuming a bit. The native counter, fixed
preparation, and branch guards are included in the tick bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM DiagonalResidueRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Raw physical state after advancing a word-sized cursor using its unit register. -/
def bumpBank (s : Bank w) (cursor : Reg) : Bank w :=
  Function.update s cursor (s cursor + s 1)

private theorem bump_run (cursor : Reg) (s : Bank w) (m : Memory w) :
    TraceRun pub mac (.binary .add cursor cursor 1) s m [] 1 (fun t mt => t = bumpBank s cursor ∧ mt = m) := by
  have r : Runs pub mac (.binary .add cursor cursor 1) s m [tick w] (bumpBank s cursor) m :=
    Runs.localStep m rfl rfl
  exact ⟨_,_,_,r,by simp [TraceOK,tick],le_rfl,rfl,rfl⟩

/-- The chronological concatenation of private bits from the selected row
candidates, as a list indexed by the finite local counter. -/
def rowChoices {N : ℕ} (select : Fin N → Prop) [DecidablePred select] (bs : Fin N → List Bool) :=
  (List.ofFn fun t => if select t then bs t else []).flatten

/-- A full native row for prescribed local private bits. Preparation preserves
the actual word bank invariants needed by the physical scatter callback. -/
theorem traceRow_run {N : ℕ} (candidate body : Code) (prep : ℕ)
    (select : Fin N → Prop) [DecidablePred select] (bs : Fin N → List Bool) (cost : Fin N → ℕ)
    (I : ℕ → Bank w → Memory w → Prop) (P : Fin N → Bank w → Memory w → Prop)
    (regs : ∀ k s m, I k s m → readings s 18 = k ∧ readings s 19 = N)
    (prepare : ∀ (t : Fin N) s m, I t.val s m → TraceRun pub mac candidate s m [] prep (P t))
    (flag : ∀ t s m, P t s m → (s 40 = s 1 ↔ select t))
    (visit : ∀ t, select t → ∀ s m, P t s m → TraceRun pub mac body s m (bs t) (cost t)
      (fun u mu => I (t.val+1) (bumpBank u 18) mu))
    (skip : ∀ t, ¬select t → ∀ s m, P t s m → I (t.val+1) (bumpBank s 18) m)
    (s : Bank w) (m : Memory w) (start : I 0 s m) :
    TraceRun pub mac (rowLoop candidate body) s m (rowChoices select bs)
      ((∑ t : Fin N, (prep+3 + if select t then cost t else 1))+1) (I N) := by
  let b (k : ℕ) := if h : k < N then (if select ⟨k,h⟩ then bs ⟨k,h⟩ else []) else []
  let v (k : ℕ) := if h : k < N then (if select ⟨k,h⟩ then cost ⟨k,h⟩ else 1) else 1
  have step k (hk : k < N) s m (hi : I k s m) :
      TraceRun pub mac (.seq candidate (.seq (.ifEq 40 1 body .nop) (.binary .add 18 18 1))) s m
        (b k) (prep+(1+v k+1)) (I (k+1)) := by
    let t : Fin N := ⟨k,hk⟩
    have selectRun u mu (hu : P t u mu) :
        TraceRun pub mac (.ifEq 40 1 body .nop) u mu (b k) (1+v k)
          (fun a ma => I (k+1) (bumpBank a 18) ma) := by
      apply TraceRun.branch
      by_cases valid : select t
      · have he := (flag t u mu hu).mpr valid
        have ht : select ⟨k,hk⟩ := valid
        simpa [he,b,v,hk,t,ht] using visit t valid u mu hu
      · have he := (flag t u mu hu).not.mpr valid
        have no : Runs pub mac .nop u mu [tick w] u mu := Runs.localStep mu rfl rfl
        have eqn : b k = [] := by simp [b,hk,← show t = ⟨k,hk⟩ from rfl,valid]
        rw [ite_eq_right he,eqn,show v k = 1 by simp [v,hk,← show t = ⟨k,hk⟩ from rfl,valid]]
        exact ⟨_,_,_,no,by simp [TraceOK,tick],le_rfl,skip t valid u mu hu⟩
    have step' := (prepare t s m hi).seq (fun u mu hu =>
      (selectRun u mu hu).seq (fun a ma ha => (bump_run 18 a ma).mono le_rfl
        (fun z mz ⟨hz,hm⟩ => hz ▸ hm ▸ ha)))
    simpa only [List.nil_append,List.append_nil] using step'
  have run := trace_counted 18 19 _ N (fun k => prep+(1+v k+1)) b I regs step 0 (Nat.zero_le _) s m start
  have same : (List.range' 0 (N-0)).flatMap b = rowChoices select bs := by
    simp only [Nat.sub_zero,← List.range_eq_range',rowChoices, List.flatMap_def]
    apply congrArg List.flatten
    apply List.ext_getElem (by simp)
    intro i h _
    have hi : i < N := by simpa using h
    simp [b,hi]
  rw [same] at run
  apply run.mono ?_ (fun _ _ h => h)
  rw [Nat.Ico_zero_eq_range,← Fin.sum_univ_eq_sum_range]
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro t _
  have eqn : v t.val = if select t then cost t else 1 := by
    unfold v; rw [dite_eq_left t.isLt]
  rw [eqn]
  omega

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedSingleFrame
section
/-! # Routed cursors through the singleton address and validity test -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

/-- Even an unsuccessful label trial consumes no private choices and preserves both routed
stream cursors. The validity scan only examines the other-coordinate digits. -/
theorem singleCandidate_frame (n : ℕ) :
    (singleCandidate n).unsigned = true ∧ (singleCandidate n).keeps 36 = true ∧
      (singleCandidate n).keeps 37 = true := by
  induction n with
  | zero => decide
  | succ n ih => exact ih

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end
