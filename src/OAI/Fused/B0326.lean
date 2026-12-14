-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0278x0
import OAI.Fused.B0208
import OAI.Fused.B0313
import Mathlib.Algebra.BigOperators.Intervals
import OAI.Fused.B0272x0
import OAI.Fused.B0304a
import OAI.Computability.BorderVNP.TransmissionJointLiteral
import OAI.Computability.BorderVNP.FiniteProcessorInstallation
import OAI.Computability.BorderVNP.TeamProcessorUniform
import OAI.Fused.B0294x7
import OAI.Computability.BorderVNP.TransmissionJointPrivate
import OAI.Fused.B0076x4
import OAI.Computability.BorderVNP.TeamProcessorLiteralScale
import OAI.Fused.B0293x0
import OAI.Fused.B0018
import OAI.Fused.B0316
import OAI.Computability.BorderVNP.FinitePrewireOuter
import OAI.Fused.B0227
import OAI.Fused.B0245
import OAI.Fused.B0211
import OAI.Fused.B0243x0
import OAI.Fused.B0226x0
import OAI.Computability.BorderVNP.CellPacketInputSize

-- SOURCE OAI.Computability.BorderVNP.RoutingISAFiniteScalarBatch
section
/-! # Chronological finite-field scalar calls after the owned cell validators

The fixed stage reloads the prepared compact task table, obtains each actual
tail width by its global call-row number, and executes one field routine.
Its sole successful chronology includes all ordinary packing stores and one
field-returning burst per owned cell, with no new choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM CellDispatch Finset

/-- Reload the concrete frame and task-directory operands after the signed validators. -/
def setup : Code := .block [readFrame 40 62 63 30,readFrame 41 62 63 89,readFrame 42 62 63 90,
  readFrame 50 62 63 14,readFrame 51 62 63 92,.constant 52 7,.binary .add 51 51 52,.load 51 51,
  .constant 52 3,.constant 43 0,.constant 44 7,.constant 47 1]

/-- Fixed scalar suffix entry with one loop iteration per owned typed task. -/
def code : Code := .seq setup (.whileLt 43 42 body)

/-- The scalar suffix writes only packed count words into the existing cell scratch arenas. -/
def written {w : ℕ} (m : Memory w) (rows : ℕ → Row) : ℕ → Memory w
  | 0 => m
  | i+1 => (rows i).image (written m rows i)

/-- Recognize a native private call, including a call on a zero-length interval. -/
def isBurst {w : ℕ} (e : TeamRAM.Event w) : Bool := match e.action with
  | .burst .. => true
  | .ordinary .. => false

/-- Every private call in the scalar suffix, in instruction order. -/
def bursts {w : ℕ} (es : List (TeamRAM.Event w)) := es.filter isBurst

/-- The one genuine scalar return at the indicated owned cell. -/
def Row.event (r : Row) (w : ℕ) := FiniteScalarCall.event r.task.cell.scratchBase (r.words w)

private theorem noBursts {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c s m es t mt} (run : Runs pub mac c s m es t mt) (h : c.deterministic=true) : bursts es=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro e he
  obtain ⟨p,action⟩ := FiniteDiagonal.ordinary_of_deterministic run h e he
  simp [isBurst,action]

private theorem rowBursts {w : ℕ} (r : Row) : bursts [r.event w,tick w] = [r.event w] := rfl

private theorem setup_run {w table count calls tails : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame : (pub 0).val+92 < 2^w)
    (width : (m ((pub 0).val+30)).val=w) (tableWord : (m ((pub 0).val+89)).val=table)
    (len : (m ((pub 0).val+90)).val=count) (callWord : (m ((pub 0).val+14)).val=calls)
    (control : (m ((pub 0).val+92)).val+7 < 2^w) (tailWord : (m ((m ((pub 0).val+92)).val+7)).val=tails) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧ Ready table count calls tails 0 t := by
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide:=true}) [setup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,readings]
    have nz : w ≠ 0 := by rintro rfl; simp at frame
    omega
  obtain ⟨es,t,r,c,hr⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨_,t,r,c,?_⟩
  change (readings t 40=w ∧ readings t 41=table ∧ readings t 42=count ∧ readings t 43=0 ∧
    readings t 44=7 ∧ readings t 47=1) ∧ readings t 50=calls ∧ readings t 51=tails ∧ readings t 52=3
  rw [hr]
  simp (config := {decide:=true}) [setup,readFrame,Code.block,Code.evalNat,addressOp,readings,width,tableWord,len,callWord,tailWord]

private theorem loop {w table count calls tails : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (m : Memory w) (rows : ℕ → Row) (hw : 0 < w) (space : table+7*count ≤ 2^w)
    (source : ∀ i < count, Stored (rows i) (written m rows i) table calls tails i)
    (fit : ∀ i < count, Fits (rows i) w tails)
    (scalar : ∀ i < count, ∀ bs, mac 1 ((rows i).words w) bs = if bs.isEmpty then some .plus else none)
    (i : ℕ) (hi : i ≤ count) (s : Bank w) (ready : Ready table count calls tails i s) :
    ∃ es t, Runs pub mac (.whileLt 43 42 body) s (written m rows i) es t (written m rows count) ∧
      traceCost es ≤ (∑ j ∈ Ico i count, ((rows j).cost w+1))+1 ∧
      bursts es = (List.range' i (count-i)).map (fun j => (rows j).event w) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ fs v mv, Runs pub mac (.whileLt 43 42 body) s (written m rows i) fs v mv →
        fs=es ∧ v=t ∧ mv=written m rows count := by
  have hindex := ready.1.2.2.2.1
  have hcount := ready.1.2.2.1
  by_cases endRow : i=count
  · rw [endRow]
    have guard : ¬ s 43 < s 42 := show ¬ (s 43).val < (s 42).val by omega
    refine ⟨[tick w],s,.whileDone guard,?_,?_,?_,fun _ _ _ r => while_last r guard⟩
    · change 1 ≤ _; omega
    · simp [bursts,isBurst,tick]
    · simp [tick]
  · have lt : i<count := by omega
    have guard : s 43 < s 42 := show (s 43).val < (s 42).val by omega
    obtain ⟨pre,u,v,ordinary,first,cost,next,unique⟩ := body_run (pub:=pub) (mac:=mac) (rows i) s
      (written m rows i) hw ready (source i lt) (fit i lt) lt space (scalar i lt)
    let one := pre++[(rows i).event w,tick w]
    change Runs pub mac body s (written m rows i) one v (written m rows (i+1)) at first
    obtain ⟨ys,t,rest,cy,byes,clean,only⟩ := loop pub mac m rows hw space source fit scalar (i+1) lt v next
    refine ⟨_,t,.whileStep guard first rest,?_,?_,?_,?_⟩
    · change 1+traceCost (one++ys) ≤ _
      rw [show traceCost (one++ys) = traceCost one+traceCost ys from VPVNP.RAMBuckets.cost_append ..,sum_eq_sum_Ico_succ_bot lt]
      change traceCost one ≤ (rows i).cost w at cost
      omega
    · have bp := noBursts ordinary (by decide)
      have br := rowBursts (w:=w) (rows i)
      have hr : count-i = (count-(i+1))+1 := by omega
      simp only [bursts] at bp br byes ⊢
      have firstFalse : isBurst (tick w) = false := rfl
      simp only [List.filter_cons,firstFalse,Bool.false_eq_true,ite_false,one,List.filter_append,bp,br,byes,List.nil_append,hr,
        List.range'_succ,List.map_cons,List.singleton_append]
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨rfl,rfl⟩
      · rcases List.mem_append.mp he with h | h
        · rcases List.mem_append.mp h with h | h
          · exact ordinary.unsigned_events (by decide) _ h
          · rcases List.mem_cons.mp h with rfl | h
            · exact ⟨rfl,rfl⟩
            · obtain rfl := List.mem_singleton.mp h; exact ⟨rfl,rfl⟩
        · exact clean _ h
    · intro fs b mb r
      obtain ⟨gs,a,ma,zs,rfl,step,ending⟩ := while_next r guard
      obtain ⟨rfl,rfl,rfl⟩ := unique _ _ _ step
      obtain ⟨rfl,rfl,rfl⟩ := only _ _ _ ending
      exact ⟨rfl,rfl,rfl⟩
termination_by count-i

/-- The actual native suffix has one returning chronology. The private calls are
exactly the ordered fixed-macro events on the bit-major reports, with no further
private guesses and with total RAM charge linear in the true supplied tail sizes. -/
theorem run {w table count calls tails : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (rows : ℕ → Row) (frame : (pub 0).val+92 < 2^w)
    (width : (m ((pub 0).val+30)).val=w) (tableWord : (m ((pub 0).val+89)).val=table)
    (len : (m ((pub 0).val+90)).val=count) (callWord : (m ((pub 0).val+14)).val=calls)
    (control : (m ((pub 0).val+92)).val+7 < 2^w) (tailWord : (m ((m ((pub 0).val+92)).val+7)).val=tails)
    (space : table+7*count ≤ 2^w)
    (source : ∀ i < count, Stored (rows i) (written m rows i) table calls tails i)
    (fit : ∀ i < count, Fits (rows i) w tails)
    (scalar : ∀ i < count, ∀ bs, mac 1 ((rows i).words w) bs = if bs.isEmpty then some .plus else none) :
    ∃ es t, Runs pub mac code s m es t (written m rows count) ∧
      traceCost es ≤ setup.slots+(∑ j ∈ Finset.range count, ((rows j).cost w+1))+1 ∧
      bursts es = (List.range count).map (fun j => (rows j).event w) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ fs v mv, Runs pub mac code s m fs v mv → fs=es ∧ v=t ∧ mv=written m rows count := by
  obtain ⟨gs,u,init,cs,ready⟩ := setup_run pub mac s m frame width tableWord len callWord control tailWord
  have hw : 0 < w := by cases w with
    | zero => simp at frame
    | succ w => exact Nat.zero_lt_succ w
  obtain ⟨ys,t,rest,cy,bs,cl,only⟩ := loop pub mac m rows hw space source fit scalar 0 (Nat.zero_le _) u ready
  refine ⟨_,t,init.seq rest,?_,?_,?_,?_⟩
  · rw [show traceCost (gs++ys)=traceCost gs+traceCost ys from VPVNP.RAMBuckets.cost_append ..]
    rw [Nat.Ico_zero_eq_range] at cy
    omega
  · have zero := noBursts init (by decide)
    change bursts (gs++ys) = _
    rw [show bursts (gs++ys) = bursts gs++bursts ys from List.filter_append ..,zero,List.nil_append,bs]
    simp [List.range_eq_range']
  · exact fun e he => (List.mem_append.mp he).elim (init.unsigned_events (by decide) e) (cl e)
  · intro fs v mv r
    obtain ⟨zs,a,ma,ss,rfl,first,ending⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := init.unique_of_deterministic (by decide) first
    obtain ⟨rfl,rfl,rfl⟩ := only _ _ _ ending
    exact ⟨rfl,rfl,rfl⟩

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAFiniteScalarPhysical
section
/-! # The native scalar suffix with the actual finite-field routine installed

The ordinal for each scalar is fixed in the finite control. A cell supplies
only its bit-major digit bank, as physically addressed in the task table.
All extracted private events and their finite-field outputs agree with
the original cell subtotals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM TeamSite FiniteScalarRounds FiniteScalarLibrary

/-- On a well-formed finite-field row the fixed library at slot one has only the
empty successful choice string. Its unique native return is the row's field multiplier. -/
theorem Row.scalar {Q : Type} {m d w fuel : ℕ} (F : Type*) [Field F] [Fintype F]
    (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth) (old : FieldProcessor.Returns Q (Option Bool) F m 8)
    (r : Row) (c : Index F → Fin d → Bool) (hw : 0 < w) (claims : r.claims=stream F c)
    (clock : 2*d*Fintype.card F < fuel) :
    (∀ bs, TeamSiteEvents.macros (combine F lib) fuel 1 (r.words w) bs =
      if bs.isEmpty then some .plus else none) ∧
    FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel (r.event w) =
      some (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (c i))) := by
  constructor
  · intro bs
    rw [Row.words,claims]
    exact macro_one F lib c hw fuel clock bs
  · have oldWords : (r.event w).old=CompactFrame.pack w (stream F c) := congrArg (CompactFrame.pack w) claims
    rw [scalar_return F lib old c hw (r.event w) fuel oldWords clock]
    rfl

/-- The checked digit suffix is physically present whenever the real task's external
bank is the supplied-port prefix followed by that digit bank. -/
theorem Row.source {w : ℕ} (r : Row) (m : Memory w) (bank : r.task.cell.external = r.supplied ++ r.claims)
    (actual : CompactWrite.Source m r.task.cell.externalBase r.task.cell.external) :
    CompactWrite.Source m r.src r.claims := by
  rw [bank] at actual
  intro i hi
  have h := actual (r.supplied.length+i) (by simp;omega)
  simpa only [Row.src,Nat.add_assoc,List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left] using h

/-- Every private event of the true scalar-stage chronology receives its original
field product. Retaining the event itself also distinguishes a zero field return
from a failing count validation at the preceding signed cell. -/
theorem field_run {Q : Type} {w m table count calls tails fuel : ℕ} (F : Type*) [Field F] [Fintype F]
    (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth) (old : FieldProcessor.Returns Q (Option Bool) F m 8)
    (pub : Arg → Word w) (s : Bank w) (mem : Memory w) (rows : ℕ → Row)
    (d : ℕ → ℕ) (claim : (i : ℕ) → Index F → Fin (d i) → Bool)
    (frame : (pub 0).val+92 < 2^w) (width : (mem ((pub 0).val+30)).val=w)
    (tableWord : (mem ((pub 0).val+89)).val=table) (len : (mem ((pub 0).val+90)).val=count)
    (callWord : (mem ((pub 0).val+14)).val=calls) (control : (mem ((pub 0).val+92)).val+7 < 2^w)
    (tailWord : (mem ((mem ((pub 0).val+92)).val+7)).val=tails) (space : table+7*count ≤ 2^w)
    (source : ∀ i < count, Stored (rows i) (written mem rows i) table calls tails i)
    (fit : ∀ i < count, Fits (rows i) w tails)
    (streamAt : ∀ i < count, (rows i).claims=stream F (claim i))
    (clock : ∀ i < count, 2*d i*Fintype.card F < fuel) :
    let mac := TeamSiteEvents.macros (combine F lib) fuel
    ∃ es t, Runs pub mac code s mem es t (written mem rows count) ∧
      traceCost es ≤ setup.slots+(∑ j ∈ Finset.range count, ((rows j).cost w+1))+1 ∧
      bursts es = (List.range count).map (fun j => (rows j).event w) ∧
      (bursts es).map (FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel) =
        (List.range count).map (fun j => some (∏ i, (Fintype.equivFin F).symm i ^
          FieldPowers.digits (List.ofFn (claim j i)))) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ gs v mu, Runs pub mac code s mem gs v mu → gs=es ∧ v=t ∧ mu=written mem rows count := by
  intro mac
  have hw : 0 < w := by cases w with
    | zero => simp at frame
    | succ w => exact Nat.zero_lt_succ w
  have h (i : ℕ) (hi : i < count) := (rows i).scalar F lib old (claim i) hw (streamAt i hi) (clock i hi)
  obtain ⟨es,t,r,cost,events,clean,unique⟩ := run pub mac s mem rows frame width tableWord len callWord
    control tailWord space source fit (fun i hi => (h i hi).1)
  refine ⟨es,t,r,cost,events,?_,clean,unique⟩
  rw [events,List.map_map]
  exact List.map_congr_left (fun i hi => (h i (List.mem_range.mp hi)).2)

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteWideBootScale
section
/-! # Uniform cost and literal space for the finite-field boot

All 81 extended-frame fields are stored after the physical startup prefix
and before the geometry stripe. The team-size exponent precedes the fixed
program and constant word-growth bound. The same estimates cover the full
interval from one processor to the stretched-exponential batch bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteBoot

open GeometryAdvice RoutingISA TeamContraction VPVNP Filter

/-- Start of the independent bootstrap advice after the program, ordinary
public arguments, handoff fields, and the older one-bit advice slot. -/
def offset (p : UniversalMachine.Program) (args regs r W n : ℕ) :=
  entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1)

/-- The actual proven native boot bound at the 81-word finite-field frame. -/
def bootTicks (W : ℕ) := setup.slots + (81*W)*(copyStripeBit.slots+1)+1 +
  (ExtendedFrame.setup.slots+8*81*(W+1)+8)

private theorem ticks_bound (W : ℕ) (hW : 0 < W) : bootTicks W ≤ 4096*W := by
  have h₁ : setup.slots ≤ 100 := by decide
  have h₂ : ExtendedFrame.setup.slots ≤ 100 := by decide
  have h₃ : copyStripeBit.slots+1 = 10 := by decide
  unfold bootTicks
  rw [h₃]
  omega

/-- For every sufficiently large length, every positive batch up to the
chosen upper bound fits both the real processor prefix and the entire
multi-bit boot stripe in the first quarter of the literal. -/
theorem eventually_fits (E : ℕ) {α : ℝ} (hα : (95/100:ℝ) < 1-α/3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ B : ℝ, 0 ≤ B → ∀ (p : UniversalMachine.Program) (args regs : ℕ),
      ∀ᶠ n : ℕ in atTop, ∀ r W : ℕ, 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ W →
      (W:ℝ) ≤ B*(TeamScales.logWidth r n:ℝ)^E →
      bootTicks W ≤ r*TeamScales.width n (95/100:ℝ) ∧
      offset p args regs r W n + width (81*W) r < TeamScales.literal α n/4 := by
  obtain ⟨ω,hω,all⟩ := GeometryAdviceRate.eventually_fits 0 E hα
  refine ⟨ω,hω,fun B hB p args regs => ?_⟩
  filter_upwards [all 4096 B (by norm_num) hB p (args+81) regs,eventually_ge_atTop 1] with n hn npos
  intro r W hr hbatch hW hword
  have hnreal : (1:ℝ) ≤ n := by exact_mod_cast npos
  have hrreal : (1:ℝ) ≤ r := by exact_mod_cast hr
  have cost : ((0+4096+0*1:ℕ):ℝ) ≤ 4096*r*(n:ℝ)^(93/100:ℝ)*(TeamScales.logWidth r n:ℝ)^0 := by
    simp only [pow_zero,mul_one]
    norm_num
    have one := Real.one_le_rpow hnreal (by norm_num : (0:ℝ) ≤ 93/100)
    nlinarith [mul_le_mul hrreal one (by norm_num : (0:ℝ) ≤ 1) (by positivity : (0:ℝ) ≤ r)]
  have h := hn r 0 0 4096 0 1 W hr hbatch le_rfl (by simp) cost hword
  have charge := h.1
  have room := h.2.1
  have packet : GeometryAdviceRate.packetWords 0 4096 0 1 ≥ 4096 := by decide
  have tw := ticks_bound W hW
  have bits := Nat.mul_le_mul_right W packet
  have stripe : width (81*W) r ≤ 81*W := width_le (by omega) hr (Nat.le_mul_of_pos_left _ hr)
  have hoff : offset p args regs r W n + 81*W =
      entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r (args+81) regs W n+1) := by
    unfold offset entryLiteral ProcessorSlots.prefixCapacity
    ring
  exact ⟨tw.trans (bits.trans ((Nat.le_add_left ..).trans charge)),(Nat.add_le_add_left stripe _).trans_lt (hoff ▸ room)⟩

end FiniteBoot

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteLiteral
section
/-! # The free literal field at a field-valued processor

The literal address uses the encoded size of the program that actually runs.
After that program, the public decoder, role and handoff fields, and the first
advice bit, every following free position reads exactly its assigned bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA.Pins

variable {pc reg k routines R r w a d : ℕ}

/-- Absolute offset of the first free bit, using the actual field-program length. -/
abbrev freeStartWith (physical : Program) (r k reg w n : ℕ) :=
  FiniteBoot.offset physical k reg r w n

/-- The free literal follows the distributed reference bit of this same physical program. -/
theorem freeStartWith_eq_adviceOffsetWith_succ (physical : Program) (r k reg w n : ℕ) :
    freeStartWith physical r k reg w n = adviceOffsetWith physical r k reg w n + 1 := by
  simp only [freeStartWith,FiniteBoot.offset,adviceOffsetWith,entryLiteral,Nat.add_assoc]

/-- The whole free suffix on the true literal, in its original order. -/
theorem literal_splitWith (physical : Program) (P : TeamOpcode.Program pc reg k routines)
    (S : SiteData R r reg k w a) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    ∃ pref : List Bool, pref.length = freeStartWith physical r k reg w n ∧ F.literal j = pref ++ List.ofFn (S.free u j) := by
  intro G F
  let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
  let interior := Wires.innerWidth r reg w e (w+1)
  let control := sitePrefix (S.publicWords u) S.block S.limit S.burst (S.start P u) j e n
  let first := programPrefix physical ++ TeamTapeInput.parameters (TeamTapeInput.digits n stride)
    (TeamTapeInput.digits n interior) ++ TeamTapeInput.Entry.setupBits (w+1) n (j.val*stride) (2^e)
  let cap := prefixCapacity r k reg w n
  refine ⟨first ++ control ++ List.replicate (cap-control.length) false ++ [S.advice u j],?_,?_⟩
  · have hc : control.length ≤ cap := sitePrefix_length_le ..
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,first,
      TeamTapeInput.length_parameters,length_setupBits,freeStartWith,FiniteBoot.offset,entryLiteral]
    dsimp only [cap] at *
    unfold cutWidth
    omega
  · change programPrefix physical ++ List.ofFn (cutTail n stride interior
      (entryTail (w+1) n (j.val*stride) (2^e) (S.siteBits P n e u j))) = _
    rw [ofFn_cutTail,ofFn_entryTail,SiteData.siteBits,ofFn_payloadBits]
    simp only [first,control,cap,payload,List.append_assoc]

/-- Read a supplied free bit on the same raw input that reaches the field
accumulator and its native row checker. -/
theorem literal_free_getWith (physical : Program) (P : TeamOpcode.Program pc reg k routines)
    (S : SiteData R r reg k w a) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (ibase hbase starbase : ℕ) (z : Fin a) :
    let G := wiringWith physical P S d link n e fit
    ((G.processorFields u pin ext ibase hbase starbase).literal j)[freeStartWith physical r k reg w n+z.val]? =
      some (S.free u j z) := by
  intro G
  obtain ⟨pref,hl,eq⟩ := literal_splitWith physical P S link n e fit u j pin ext ibase hbase starbase
  rw [eq,←hl,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  simp

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProcessorScale
section
/-! # Finite-field team simulation uniformly over all admissible team sizes

The admissible team exponent precedes the program and field. Each fixed
field processor has a common length threshold for all team counts, exterior
wiring, advice, private input pins and physical interior assignments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP BurstRAM UniversalMachine TeamContraction TeamContraction.ProcessorSlots TeamSite
open TeamSiteConsistency TeamSiteEvents TeamTapeHandoff TeamScales Filter
open scoped BigOperators Classical
open private log_dominates from OAI.Computability.BorderVNP.TeamProcessorLiteralScale

/-- Number of freely supplied literal bits after the actual field program and its
physical register and handoff metadata. -/
noncomputable def freeWidth (physical : Program) (α : ℝ) (args regs teams w n : ℕ) :=
  literal α n - freeStartWith physical teams args regs w n

private theorem start_le (physical : Program) (args regs teams w n : ℕ) (hr : 0 < teams)
    (hn : 0 < n) (wide : logWidth teams n ≤ w) :
    freeStartWith physical teams args regs w n ≤ ((programPrefix physical).length+args+regs+48)*w := by
  obtain ⟨hL,hnlog,htlog⟩ := log_dominates hr hn
  have h₁ : Nat.clog 2 (n+1) ≤ w := hnlog.trans wide
  have h₂ : Nat.clog 2 teams ≤ w := htlog.trans wide
  have hw : 1 ≤ w := hL.trans wide
  let len := (programPrefix physical).length
  have hp : len ≤ len*w := Nat.le_mul_of_pos_right _ hw
  unfold freeStartWith FiniteBoot.offset entryLiteral cutWidth setupWidth prefixCapacity
  change len + (4*Nat.clog 2 (n+1)+2 + ((2*(w+1)+1+(2*Nat.clog 2 (n+1)+1))+
    ((args+8)*w+2+(1+(regs+2)*w)+(2*Nat.clog 2 (n+1)+1)+2*(2*Nat.clog 2 teams+1)+1+1))) ≤ (len+args+regs+48)*w
  nlinarith

/-- The charged word geometry, exact length and free suffix of the true field literal. -/
structure Scale (physical : Program) (pc regs args : ℕ) (α ξ : ℝ) (teams n other w e : ℕ) : Prop where
  /-- Real RAM, sorter and chronological cutoff. -/
  baseline : Geometry teams n pc w (block ξ n) (width n (1/2)) (ticks ξ teams n) e
  /-- Decodability of virtual owners and layers. -/
  dimensions : 2+e+Nat.clog 2 teams ≤ n
  /-- Space for the widened memory records. -/
  widened : w+1 ≤ n
  /-- Size of the actual sorter-message slice. -/
  comparators : TeamTapeInputRoute.comparisonSize (Nat.clog 2 teams) e (w+1) ≤ n
  /-- At least half the literal remains available after the true field prefix. -/
  reserved : 2*freeStartWith physical teams args regs w n ≤ literal α n
  /-- Length of the true field literal. -/
  literalSize : entryLiteral physical (w+1) n (prefixCapacity teams args regs w n+1+freeWidth physical α args regs teams w n) = literal α n
  /-- Per-site input capacity. -/
  localInput : 2*literal α n+other*link ξ (other+1) n ≤ 3*block ξ n
  /-- The true word strides and the prescribed shared interior edges fit. -/
  fits : fitsWith physical regs args teams w (freeWidth physical α args regs teams w n) other (link ξ (other+1) n) n e

variable {pc reg k a m g teams n other w e : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F] {α ξ : ℝ}
variable (P : TeamOpcode.Program pc reg k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)

/-- Replace the fixed finite processor description while retaining the same RAM and
sorter geometry. The new description and its complete startup header fit the literal. -/
theorem Scale.of_reserved (physical : Program) (geo : SiteGeometry P lib α ξ teams n other w e)
    (reserved : 2*freeStartWith physical teams k reg w n ≤ literal α n) :
    Scale physical pc reg k α ξ teams n other w e := by
  let free := freeWidth physical α k reg teams w n
  have litEq : entryLiteral physical (w+1) n (prefixCapacity teams k reg w n+1+free) = literal α n := by
    unfold freeWidth freeStartWith FiniteBoot.offset entryLiteral at *
    dsimp only [free,freeWidth,freeStartWith,FiniteBoot.offset,entryLiteral]
    omega
  have fit := geo.fits
  unfold Fits at fit
  rw [geo.stride] at fit
  refine ⟨geo.baseline,geo.dimensions,geo.widened,geo.comparators,reserved,litEq,geo.localInput,?_⟩
  unfold fitsWith entryStride
  rw [litEq]
  exact fit

variable (geo : Scale (machine P lib weights) pc reg k α ξ teams n other w e)

/-- Install arbitrary data after the true field processor's fixed prefix. -/
noncomputable def Scale.data (publicWords : Fin (other+1) → Fin k → Word w)
    (registers : Fin (other+1) → Fin reg → Word w) (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (freeWidth (machine P lib weights) α k reg teams w n) → Bool) :
    SiteData other teams reg k w (freeWidth (machine P lib weights) α k reg teams w n) :=
  ⟨publicWords,⟨block ξ n,geo.baseline.blockWord⟩,⟨ticks ξ teams n,geo.baseline.tickWord⟩,
    ⟨width n (1/2),geo.baseline.capWord⟩,registers,advice,free⟩

/-- All legal fields of the exact fixed-width site geometry admit the field-valued
native execution and its physical path correspondence, with arbitrary constants. -/
def AtScale (hr : 0 < teams) : Prop :=
  ∀ (pub : Fin (other+1) → Fin k → Word w) (regs : Fin (other+1) → Fin reg → Word w)
    (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (freeWidth (machine P lib weights) α k reg teams w n) → Bool),
    (∀ j vs, vs.length ≤ width n (1/2) → (lib j).bounded (n^25+1) (vs : List (Word w))) →
    ∀ {d : ℕ} (u : Fin (other+1)) (pin : Fin d → Bool) (ext : Exterior other teams (link ξ (other+1) n) → Bool)
      (ib hb sb : ℕ),
      let S := Scale.data P lib weights geo pub regs advice free
      let G := wiringWith (machine P lib weights) P S d (link ξ (other+1) n) n e geo.fits
      let rows := (G.processorFields u pin ext ib hb sb).row
      ∃ own : ∀ j, (rows j).length ≤ 3*S.block.val,
        let M := geo.baseline.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩ (n^25) rows own
        FieldTeam.fieldValue G F pin ext u = nativeSum M lib weights (n^25+1) ∧
          SpellingBijection M G lib pin ext u ∧ CheckedDictionary M G lib pin u ext ∧ RowValues M lib weights G pin ext u (n^25+1)

set_option maxHeartbeats 1000000 in
/-- Finite-field form of the team simulation of Lemma 7.1. The team-size exponent
is chosen before the finite field, RAM, private routines and all field return values.
The interior-bit budget is sublinear uniformly over these positive team sizes. -/
theorem lemma7_1 (D logDegree : ℕ) {α ξ γ : ℝ} (hα : α < 3) (hξ : 0 < ξ)
    (hsmall : ξ < 3/2) (horder : ξ ≤ α) (hγ : 0 < γ) :
    ∃ ω : ℝ, 0 < ω ∧
      (∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        (logWidth teams n:ℝ)^logDegree ≤ (n:ℝ)^γ) ∧
      (∀ reg c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        let w := logWidth teams n^(D+1)
        c*Wires.innerWidth teams reg w (Wires.sortExponent (block ξ n)) (w+1) ≤ n) ∧
      (∀ {pc reg k a m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F]
        (P : TeamOpcode.Program pc reg k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a),
        ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, ∀ hr : 0 < teams, (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        ∀ other : ℕ, ∃ geo : Scale (machine P lib weights) pc reg k α ξ teams n other (logWidth teams n^(D+1))
          (Wires.sortExponent (block ξ n)), AtScale P lib weights geo hr) := by
  obtain ⟨v,hv,logs,ports,sites⟩ := uniform_installation D logDegree hα hξ hsmall horder hγ
  obtain ⟨u,hu,cap⟩ := exists_common_exponent (D+1) hα hξ
  refine ⟨min u v,lt_min hu hv,?_,?_,?_⟩
  · filter_upwards [logs,eventually_ge_atTop 1] with n h hn
    exact fun r hr hh => h r hr (admissible_smaller hn (min_le_right ..) hh)
  · intro reg c
    filter_upwards [ports reg c,eventually_ge_atTop 1] with n h hn
    exact fun r hr hh => h r hr (admissible_smaller hn (min_le_right ..) hh)
  · intro pc reg k a m g Q Γ _ F _ _ P lib weights
    let physical := machine P lib weights
    let C := 2*((programPrefix physical).length+k+reg+48)
    filter_upwards [sites P lib,cap C,eventually_installed P lib weights,eventually_ge_atTop 1] with n atSite room installed hn
    intro teams hr batch other
    let W := logWidth teams n^(D+1)
    let E := Wires.sortExponent (block ξ n)
    obtain ⟨orig,_⟩ := atSite teams hr (admissible_smaller hn (min_le_right ..) batch) other
    have budget := (room teams hr (admissible_smaller hn (min_le_left ..) batch)).1
    have hL := (log_dominates hr hn).1
    have hwide : logWidth teams n ≤ W := by simpa only [pow_one] using Nat.pow_le_pow_right hL (show 1 ≤ D+1 by omega)
    have hpre := Nat.mul_le_mul_left 2 (start_le physical k reg teams W n hr hn hwide)
    have hreserved : 2*freeStartWith physical teams k reg W n ≤ literal α n := hpre.trans (by rwa [← Nat.mul_assoc])
    let geo := Scale.of_reserved P lib physical orig hreserved
    refine ⟨geo,?_⟩
    intro pub regs advice free bounded d team pin ext ib hb sb S G rows
    have own (j : Fin teams) : (rows j).length ≤ 3*S.block.val := by
      have size := (G.processorFields team pin ext ib hb sb).row_length j
      let lit := entryLiteral physical (W+1) n (prefixCapacity teams k reg W n+1+freeWidth physical α k reg teams W n)
      change (rows j).length = lit+((other+1)-1)*link ξ (other+1) n+lit at size
      have he : lit = literal α n := geo.literalSize
      rw [size,he,Nat.add_sub_cancel]
      exact (show literal α n+other*link ξ (other+1) n+literal α n = 2*literal α n+other*link ξ (other+1) n by ring) ▸ geo.localInput
    refine ⟨own,?_⟩
    have hH : block ξ n ≤ n := by have h1 := geo.baseline.rowCapacity; have h2 := geo.baseline.localSort; omega
    exact installed other teams W _ d _ E S geo.fits hr geo.baseline geo.widened geo.dimensions geo.comparators hH
      bounded team pin ext ib hb sb own

end FieldProcessor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionJointProgram
section
/-! # Joint advice for the actual selected field or signed processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine RoutingISA RoutingISA.Pins
open private literalRow_eq from OAI.Computability.BorderVNP.TransmissionJointPrivate

variable {pc reg k routines R r w a d link n e : ℕ}
variable (physical : Program) (P : TeamOpcode.Program pc reg k routines) (S : SiteData R r reg k w a)
variable (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
variable (fit : fitsWith physical reg k r w a R link n e)
variable (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ib hb sb : ℕ)

local notation "start" => freeStartWith physical r k reg w n
local notation "sites" => S.joint D start pack boot geom bootBits geomBits strings
local notation "wired" => wiringWith physical P sites d link n e fit
local notation "fields" => Wiring.processorFields (wired) u pin ext ib hb sb

/-- The real field-valued, or signed, processor with its own program prefix obtains
the same canonical joint image. Its physical prefix length is computed from that program. -/
theorem joint_image_with (room : JointRoom D start a boot geom) :
    JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val (fields) := by
  refine ⟨room, fun j {addr} lo hi => ?_⟩
  have len := room.literal
  let z : Fin a := ⟨addr-start,by omega⟩
  have off : start+z.val = addr := by dsimp only [z]; omega
  have bit := literal_free_getWith physical P sites link n e fit u j pin ext ib hb sb z
  change ((fields).literal j)[start+z.val]? = some (D.literalBit (fun _ =>
    jointHead boot geom (bootBits u) (geomBits u)) strings u.val j.val (start+z.val)) at bit
  rwa [off] at bit

/-- A field processor's private-data directory reads the same literal that contains
the actual weighted program and its signed/field-specific startup parameters. -/
theorem joint_literal_with (room : JointRoom D start a boot geom) (j : Fin r) :
    (fields).literal j = List.ofFn (fun i : Fin D.literal => D.literalBit (wired).literalHead strings u j i) := by
  obtain ⟨pref,len,eq⟩ := literal_splitWith physical P sites link n e fit u j pin ext ib hb sb
  have lf : ((fields).literal j).length = D.literal :=
    (congrArg List.length eq).trans (by rw [List.length_append,List.length_ofFn,len,room.literal])
  apply literalRow_eq (wired) D u j pin ext ib hb sb strings (fields) rfl lf
  intro i hi
  have bs := room.bootStart
  have be := room.bootEnd
  have ge := room.geomEnd
  have im := joint_image_with physical P S D pack boot geom bootBits geomBits strings fit u pin ext ib hb sb room
  exact (im.free j (by omega : start ≤ i.val) i.isLt).trans
    (congrArg some (literalBit_tail D _ _ _ _ _ _ hi))

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionJointGeometry
section
/-! # Fitting the joint signed processor, wide geometry and private half-tail -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM TeamScales Filter Packing
open GeometryAdviceRate (stripeWidth packetWords)

/-- The large batch reads the small scalar packet from the single designated bit in
each processor. It needs no second wide boot stripe. -/
def emptyBoot (offset : ℕ) : GeometryAdvice.Stripe := ⟨offset,0,0,0⟩

/-- The shared geometry occupies at most one eighth of the literal starting at one
quarter. The dense pointer is independent of the bit positions in the input. -/
def geometryStripe (literal bits r dense words : ℕ) : GeometryAdvice.Stripe :=
  ⟨literal/4,stripeWidth bits r,dense,words⟩

/-- The source and destination capacities hold together for the actual physical
program, all its native interior slots, the serialized geometry and every private
site description. A single choice of the growth exponent works for arbitrary fixed
description and runtime constants. -/
theorem eventually_joint_geometry (E D : ℕ) {α τ ξ : ℝ}
    (ha : 0 < α) (hsmall : α < 1/1000) (ht : 0 < τ) (hts : τ < α/100) (hx : 0 < ξ) (hxa : ξ ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ (A B : ℝ), 0 ≤ A → 0 ≤ B →
      ∀ {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
        (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g),
      ∀ᶠ n : ℕ in atTop, ∀ (r other K V dB original gates u o b dense : ℕ)
        (L : Packing.Directory.Layout),
        1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → gates ≤ 4*original →
        ((original+u+o*b:ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^D →
        ((V*dB:ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^D →
        (dB:ℝ) ≤ B*(logWidth r n:ℝ)^D → L.literal = literal α n →
        let W := logWidth r n^(E+1)
        let start := freeStart P lib r W n
        let words := packetWords gates u o b
        let bits := words*W
        let stripe := geometryStripe L.literal bits r dense words
        SiteGeometry P lib α ξ r n other W (Wires.sortExponent (block ξ n)) ∧
          JointRoom L start (siteFree P lib α r W n) (emptyBoot start) stripe ∧
          bits ≤ r*stripe.width ∧ GeometryAdviceRate.ticks gates u o b W + bits ≤ r*width n (95/100:ℝ) ∧
          dB ≤ L.literal/2 ∧ K^epochs τ n*V*dB ≤ teams α τ K n*r*(L.literal/2) := by
  obtain ⟨ωs,hs,site⟩ := eventually_siteGeometry E (by linarith : α < 3) hx (by linarith) hxa
  obtain ⟨ωg,hg,geom⟩ := GeometryAdviceRate.eventually_fits D (E+1) (by linarith : (95/100:ℝ) < 1-α/3)
  obtain ⟨ωt,ht',tails⟩ := eventually_private_directory_fits ha hsmall ht hts D
  obtain ⟨ωd,hd,desc⟩ := exists_polylog_budget D (by norm_num : (0:ℝ) < 1/2)
  let ω := min (min ωs ωg) (min ωt ωd)
  refine ⟨ω, lt_min (lt_min hs hg) (lt_min ht' hd), fun A B hA hB pc reg k routines m g Q Γ _ P lib => ?_⟩
  have grow := eventually_le_rounded_width (by linarith : (1/2:ℝ) < 1-α/3) (by linarith : 0 < 1-α/3)
    (by norm_num : (0:ℝ) < 1/2) B
  filter_upwards [site P lib,geom A 1 hA (by norm_num) (TeamSite.Processor.machine P lib) k reg,
    tails B hB,desc,grow,eventually_ge_atTop 1] with n ns ng nt nd nc hn
  intro r other K V dB original gates u o b dense L hr up hb hgate size data single lit W start words bits stripe
  have bound {z : ℝ} (hz : ω ≤ z) := admissible_smaller hn hz up
  have hw : (W:ℝ) ≤ 1*(logWidth r n:ℝ)^(E+1) := by dsimp [W]; norm_cast; omega
  have s := ns r hr (bound ((min_le_left ..).trans (min_le_left ..))) other
  obtain ⟨time,head,cap,_,ends⟩ := ng r original gates u o b W hr (bound ((min_le_left ..).trans (min_le_right ..)))
    hb hgate size hw
  have priv := nt r K V dB hr (bound ((min_le_right ..).trans (min_le_left ..))) data
  have hdB := single.trans ((mul_le_mul_of_nonneg_left
    (nd r hr (bound ((min_le_right ..).trans (min_le_right ..)))) hB).trans nc)
  have twice : 2*dB ≤ L.literal := by
    rw [lit]
    change 2*dB ≤ width n (1-α/3)
    exact_mod_cast (show 2*(dB:ℝ) ≤ (width n (1-α/3):ℝ) by linarith)
  have hstart : start < L.literal/4 := lit ▸ ((freeStart_eq P lib n).trans_lt head)
  have last : stripe.offset+stripe.width ≤ L.literal-L.literal/2 := by
    dsimp [stripe,geometryStripe,bits,words]; rwa [lit]
  refine ⟨s,⟨?_,le_rfl,?_,last⟩,cap,time,by omega,lit ▸ priv⟩
  · change start+(literal α n-start) = L.literal
    rw [← lit]; omega
  · change start+0 ≤ L.literal/4
    omega

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalScheduleMachineBudget
section
/-! # A common admissible batch exponent for the private packet and finite field processor

The packet word and transition allowances refer to the physical packed burst
and the generated sparse validator. The team installation uses the exact
register, argument and routine counts of the fixed diagonal machine. The
batch exponent is chosen before the field, processor code and private returns.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction TeamSite VPVNP BurstRAM
open RoutingISA CellSparse CellMacro CellMacro.Generator
universe u

/-- The manuscript's packed-word and native step allowances for each actual compact
packet at this length and batch count, with the separate physical translation clock. -/
def PacketBudgetAt (A B j n r : ℕ) : Prop :=
  ∀ M E w p t : ℕ, M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
    ∀ (D : Directory) (ext : List Bool), ext.length ≤ E →
    D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
    D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
    Packet.storedMass D ≤ A*(M+1)^2 → (∀ v ∈ Packet.words D p, v.size ≤ B*(logWidth r n+1)^j) →
    t ≤ B*(M+E+1)^96*(logWidth r n+1)^j →
    (CompactFrame.pack w (Packet.input D p ext)).length ≤ width n (1/2) ∧
    let s := D.program p
    let ops := (CompactMachine.withExternal ext s).expand []
    2*(3*((CompactFrame.pack w (Packet.input D p ext)).length*w)+
      CompactPacket.generationCost 8 (Packet.bits D p) ext s t+(2*(stream ops).length+1)+budget ops) ≤ n^25

/-- The actual finite-field installation and path/weight correspondence, at every exterior
team count, on the physical word and Batcher-sort geometry for this diagonal schedule. -/
def FieldBudgetAt (α τ : ℝ) (E : ℕ) {pc m g : ℕ} {Q Γ : Type} [Fintype Q]
    {F : Type u} [Field F] [Fintype F] (P : TeamOpcode.Program pc 64 32 8)
    (lib : Fin 8 → Macro Q Γ m g) (weights : FieldProcessor.Returns Q Γ F m 8) (n r : ℕ) : Prop :=
  ∀ hr : 0 < r, ∀ other : ℕ,
    ∃ geo : FieldProcessor.Scale (FieldProcessor.machine P lib weights) pc 64 32 α (τ/5) r n other
      ((logWidth r n)^(E+1)) (Wires.sortExponent (block (τ/5) n)),
      FieldProcessor.AtScale P lib weights geo hr

/-- A single admissible batch exponent simultaneously bounds the validator, word-width
logarithms, interior port count, and the actual installations over all finite fields. -/
structure MachineBudget (α τ : ℝ) (E d A B j : ℕ) (ω : ℝ) : Prop where
  packet : AdmissibleRange ω (PacketBudgetAt A B j)
  log : AdmissibleRange ω (fun n r => (logWidth r n : ℝ)^d ≤ (n : ℝ)^(τ/2000))
  ports : ∀ c : ℕ, AdmissibleRange ω (fun n r =>
    let w := (logWidth r n)^(E+1)
    c*Wires.innerWidth r 64 w (Wires.sortExponent (block (τ/5) n)) (w+1) ≤ n)
  field : ∀ {pc m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type u} [Field F] [Fintype F]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → Macro Q Γ m g)
    (weights : FieldProcessor.Returns Q Γ F m 8), AdmissibleRange ω (FieldBudgetAt α τ E P lib weights)

/-- Any smaller batch exponent preserves the same four uniform machine guarantees. -/
theorem MachineBudget.shrink {α τ u' v : ℝ} {E d A B j : ℕ} (h : MachineBudget.{u} α τ E d A B j v)
    (huv : u' ≤ v) : MachineBudget.{u} α τ E d A B j u' where
  packet := h.packet.shrink huv
  log := h.log.shrink huv
  ports c := (h.ports c).shrink huv
  field P lib weights := (h.field P lib weights).shrink huv

/-- Choose a common strictly positive exponent before fixing a field, processor,
private library, or return weights. Thresholds for their installations may depend on
these subsequently fixed data. -/
theorem exists_machineBudget {α τ : ℝ} (hα : 0 < α) (ha : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) (E d A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ MachineBudget.{u} α τ E d A B j ω := by
  obtain ⟨v,hv,packet⟩ := CompactPacket.eventually_global_clock A B j
  obtain ⟨w,hw,log,ports,field⟩ := FieldProcessor.lemma7_1.{u} E d (α := α) (ξ := τ/5) (γ := τ/2000)
    (by linarith only [ha]) (by positivity) (by linarith only [ha,ht])
    (by linarith only [hα,ht]) (by positivity)
  have packet' : AdmissibleRange v (PacketBudgetAt A B j) := by
    filter_upwards [packet] with n atPacket
    intro r hr room M E' w' p t hm he hpos hlen
    exact atPacket r M E' w' p t hr room hm he hpos hlen
  refine ⟨min v w,lt_min hv hw,packet'.shrink (min_le_left ..),?_,?_,?_⟩
  · exact (show AdmissibleRange w (fun n r => (logWidth r n : ℝ)^d ≤ (n : ℝ)^(τ/2000)) from log).shrink
      (min_le_right ..)
  · intro c
    exact (show AdmissibleRange w _ from ports 64 c).shrink (min_le_right ..)
  · intro pc m g Q Γ instQ F instF fintypeF P lib weights
    apply AdmissibleRange.shrink (v := w) _ (min_le_right ..)
    filter_upwards [field P lib weights] with n atField
    intro r hr room positive other
    exact atField r positive room other

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalScheduleGeometry
section
/-! # Geometry, packet stream and tail estimates on the same processor range -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction TeamContraction.ProcessorSlots VPVNP.BurstRAM
open GeometryAdviceRate (packetWords)

variable {pc m g : ℕ} {Q Γ : Type} [Fintype Q]

/-- Physical geometry and stream for the 64-register, 32-argument evaluator. -/
def jointGeometryAt (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
    (E d copies : ℕ) (α τ A B : ℝ) (n r : ℕ) : Prop :=
  ∀ V dB original gates u o b dense : ℕ, ∀ L : Packing.Directory.Layout,
    1 ≤ b → gates ≤ 4*original →
    ((original+u+o*b:ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^d →
    ((V*dB:ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^d →
    (dB:ℝ) ≤ B*(logWidth r n:ℝ)^d → L.literal = literal α n →
    let W := logWidth r n^(E+1)
    let R := teams α τ copies n
    let start := freeStart P lib r W n
    let words := packetWords gates u o b
    let bits := words*W
    let stripe := geometryStripe L.literal bits r dense words
    SiteGeometry P lib α (τ/5) r n (R-1) W (Wires.sortExponent (block (τ/5) n)) ∧
      JointRoom L start (siteFree P lib α r W n) (emptyBoot start) stripe ∧
      bits ≤ r*stripe.width ∧ GeometryAdviceRate.ticks gates u o b W + bits ≤ r*width n (95/100:ℝ) ∧
      dB ≤ L.literal/2 ∧ copies^epochs τ n*V*dB ≤ R*r*(L.literal/2)

/-- Uniformity in fixed program and library, with both chosen ahead of the input length. -/
def GeometryBudget (E d copies : ℕ) (α τ ω : ℝ) : Prop :=
  ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    ∀ {pc m g : ℕ} {Q Γ : Type} [Fintype Q]
      (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Q Γ m g),
      AdmissibleRange ω (jointGeometryAt P lib E d copies α τ A B)

theorem GeometryBudget.shrink {E d copies : ℕ} {α τ u v : ℝ}
    (b : GeometryBudget E d copies α τ v) (huv : u ≤ v) :
    GeometryBudget E d copies α τ u :=
  fun A B ha hb _ _ _ _ _ _ P lib => (b A B ha hb P lib).shrink huv

theorem exists_geometryBudget {α τ : ℝ} (ha : 0 < α) (has : α < 1/1000)
    (ht : 0 < τ) (hts : τ < α/100) (E d copies : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ GeometryBudget E d copies α τ ω := by
  obtain ⟨ω,hω,fit⟩ := eventually_joint_geometry E d ha has ht hts
    (show 0 < τ/5 by positivity) (show τ/5 ≤ α by linarith)
  refine ⟨ω,hω,?_⟩
  intro A B hA hB pc m g Q Γ fq P lib
  filter_upwards [fit A B hA hB P lib] with n hn
  intro r hr room V dB original gates u o b dense L
  exact hn r (teams α τ copies n-1) copies V dB original gates u o b dense L hr room

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FinitePrewireGeometry
section
/-! # Sewing two trivalent one-bit networks at their matching ports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (O : Network D (Y ⊕ X) (fun _ => 1)) (N : Network D X (fun _ => 1))

/-- The free and the glued terminals are both single-bit ports. -/
private abbrev joinBits : Y ⊕ X → ℕ := Sum.elim (fun _ => 1) (fun _ => 1)

/-- Identical sites, edges, widths and attachments, with the port family
expressed in the two cases consumed by the sewing constructor. -/
abbrev splitOuter : Network D (Y ⊕ X) (joinBits (X := X) (Y := Y)) where
  Site := O.Site
  Edge := O.Edge
  finiteSite := O.finiteSite
  finiteEdge := O.finiteEdge
  src := O.src
  dst := O.dst
  width := O.width
  attach := O.attach
  position := O.position
  in_ball := O.in_ball

omit [Fintype X] [Fintype Y] in
private theorem joinWidth (p : Y ⊕ X) : joinBits p = 1 := by cases p <;> rfl

/-- The outer factors consume the same bit at each public and joining terminal. -/
def splitTables {A : Type*} (table : O.Tables A) : (splitOuter O).Tables A :=
  fun v a y => table v a (fun p i => y p (i.cast (joinWidth p.val).symm))

/-- The network on the remaining free field slots. Each joining cable
replaces one port on either side. -/
abbrev sewn := (splitOuter O).sew N

/-- The actual local factor attached to each old site after sewing. -/
def sewnTables {A : Type*} (ot : O.Tables A) (nt : N.Tables A) : (sewn O N).Tables A :=
  (splitOuter O).sewTables N (splitTables O ot) nt

omit [Fintype Y] in
/-- Matching old and new ports gives the exact pointwise tensor contraction
over one shared choice of each join bit. -/
theorem value_sewn {A : Type*} [CommSemiring A] (ot : O.Tables A) (nt : N.Tables A)
    (y : Y → Bool) :
    (sewn O N).value (sewnTables O N ot nt) (fun p _ => y p) =
    ∑ x : X → Bool, O.value ot (fun p _ => p.elim y x) * N.value nt (fun p _ => x p) := by
  rw [sewnTables, Network.value_sew]
  let eqv : Ports (fun _ : X => 1) ≃ (X → Bool) :=
    Equiv.piCongrRight fun _ => Equiv.funUnique (Fin 1) Bool
  apply Finset.sum_equiv eqv (fun _ => by simp)
  intro z _
  have hz (i : X) (j : Fin 1) : z i j = eqv z i := congrArg (z i) (Subsingleton.elim _ _)
  apply congrArg₂ (· * ·)
  · unfold Network.value
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro a _
    apply Finset.prod_congr (Finset.ext fun _ => by simp)
    intro v _
    apply congrArg (ot v (fun e => a e.val))
    funext p j
    rcases p with ⟨q | i,hp⟩
    · rfl
    · exact hz i _
  · apply congrArg (N.value nt)
    funext i j
    exact hz i j

open private degree_eq from OAI.Fused.B0316

omit [Fintype Y] in
private theorem sewn_edges_sum (f : (sewn O N).Edge → ℕ) :
    (∑ e, f e) = (∑ i : X, f (.inl i)) + (∑ o : O.Edge, f (.inr (.inl o))) +
      (∑ n : N.Edge, f (.inr (.inr n))) := by
  rw [Nat.add_assoc]
  exact (Fintype.sum_sum_type f).trans (congrArg _ (Fintype.sum_sum_type (fun e => f (.inr e))))

private theorem sewn_degree (v : (sewn O N).Site) :
    (sewn O N).bitDegree v = v.elim O.bitDegree N.bitDegree := by
  rcases v with o | n
  · change (sewn O N).bitDegree (.inl o) = O.bitDegree o
    rw [degree_eq (sewn O N) (.inl o), degree_eq O o]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [sewn_edges_sum O N, sewn_edges_sum O N]
    dsimp only [sewn, Network.sew, splitOuter]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
      Sum.inr_ne_inl, ite_false, Finset.sum_const_zero, Nat.zero_add, Nat.add_zero]
    omega
  · change (sewn O N).bitDegree (.inr n) = N.bitDegree n
    rw [degree_eq (sewn O N) (.inr n), degree_eq N n]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [sewn_edges_sum O N, sewn_edges_sum O N]
    dsimp only [sewn, Network.sew, splitOuter]
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.inr.injEq, Sum.inl_ne_inr,
      ite_false, Finset.sum_const_zero, Nat.zero_add, Nat.add_zero]
    omega

/-- Trivalence is preserved at every site, including sites with several joining ports. -/
theorem trivalent_sewn (ho : O.Trivalent) (hn : N.Trivalent) : (sewn O N).Trivalent := by
  refine ⟨?_,?_⟩
  · rintro (i | e | e)
    · rfl
    · exact ho.1 e
    · exact hn.1 e
  · intro v
    rw [sewn_degree]
    cases v with
    | inl o => exact ho.2 o
    | inr n => exact hn.2 n

omit [Fintype Y] in
/-- Joining preserves distinct free input leaves when the outer leaves are distinct. -/
theorem sewn_attach_injective (h : Function.Injective O.attach) : Function.Injective (sewn O N).attach :=
  fun _ _ he => Sum.inl.inj (h (Sum.inl.inj he))

/-- Each join becomes one cable and the two consumed ports disappear from the count. -/
theorem sewn_volume : (sewn O N).bitVolume + Fintype.card X = O.bitVolume + N.bitVolume := by
  change Fintype.card (O.Site ⊕ N.Site) + Fintype.card (X ⊕ O.Edge ⊕ N.Edge) +
    Fintype.card Y + Fintype.card X = (Fintype.card O.Site + Fintype.card O.Edge +
    Fintype.card (Y ⊕ X)) + (Fintype.card N.Site + Fintype.card N.Edge + Fintype.card X)
  simp only [Fintype.card_sum]
  omega

end FinitePrewire

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FinitePrewireNetwork
section
/-! # Prewiring the terminals of any trivalent finite-field input network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing ParseBatch
open scoped BigOperators Classical

variable {D : ℕ} {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
    (f : X → (Y ⊕ I) ⊕ Bool) (B : Network D X (fun _ => 1))

/-- The freely visible Y bits are leaves. All original X terminals have become
internal join cables, with I variables summed by the bounded-degree fanout component. -/
noncomputable abbrev wired := sewn ((outer f).network.inDimension D) B

/-- Install the equality/clamp tests along with the *given* tensor tables of B. -/
noncomputable def wiredTables {A : Type*} [CommSemiring A] (table : B.Tables A) : (wired f B).Tables A :=
  sewnTables ((outer f).network.inDimension D) B ((outer f).tables (test f)) table

/-- Even if many old terminals share one private variable, this contraction
sums that variable once and pins every literal zero before routing. -/
theorem wired_value {A : Type*} [CommSemiring A] (table : B.Tables A) (y : Y → Bool) :
    (wired f B).value (wiredTables f B table) (fun p _ => y p) =
    ∑ h : I → Bool, B.value table (fun x _ => Prewire.readInput f y h x) := by
  refine (value_sewn ((outer f).network.inDimension D) B ((outer f).tables (test f)) table y).trans ?_
  have hv (x : X → Bool) :
      ((outer f).network.inDimension D).value ((outer f).tables (test (A := A) f))
        (fun p _ => p.elim y x) = ∑ h : I → Bool, if x = Prewire.readInput f y h then 1 else 0 :=
    outer_value f y x
  simp_rw [hv,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro h _
  simp [ite_mul]

/-- No local table of the proposed network increases in degree when its ports
become join edges. Several ports may originally be attached at the same site. -/
theorem wired_trivalent (hb : B.Trivalent) : (wired f B).Trivalent :=
  trivalent_sewn _ B (outer_trivalent f) hb

/-- The retained public field bits have distinct physical input leaves. -/
theorem wired_attach_injective : Function.Injective (wired f B).attach :=
  sewn_attach_injective _ B (outer f).distinct_input_leaves

/-- The full prewiring costs at most fifteen sites, edges and terminals per
old visible input bit, in addition to the proposed network's original volume. -/
theorem wired_volume (h : Fintype.card Y + Fintype.card I ≤ Fintype.card X) :
    (wired f B).bitVolume ≤ B.bitVolume + 15*Fintype.card X := by
  have hv := sewn_volume ((outer f).network.inDimension D) B
  have ho : ((outer f).network.inDimension D).bitVolume ≤ 15*Fintype.card X := outer_volume f h
  change (sewn ((outer f).network.inDimension D) B).bitVolume ≤ _
  omega

end FinitePrewire

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FinitePrewireGrid
section
/-! # Public deck-grid placement of an arbitrary proposed finite-field batch

All interior assignments are summed by the fine network before its routes
are chosen. Its public leaves follow the live field ordering and the full
processor-word address stride. Each padded channel's table is the actual
local aggregation of the routed, subdivided input factors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing ParseBatch Prewire Packing Packing.GridPlacement Cover TeamContraction
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {G : Type} [Group G] [Fintype G] {J : Type} [Fintype J]
    {place : N.Site → G} {step : J → G} {invStep : ∀ j, ∃ j', step j' = (step j)⁻¹} {load h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (route : Routed N place step invStep load h) (unit : ∀ e, N.width e ≤ 1)

/-- Concrete polynomial or field table formed by local equality subdivision,
private cell contraction and padded packing on the certified ordered routes. -/
noncomputable def routedTables {A : Type*} [CommSemiring A] (table : N.Tables A) :
    (N.cayleyGrid place position step (cableWidth G load h)).Tables A :=
  (routedPacking position route unit).tables ((N.subdivide (wireRoutes position route)).cellTables
    (GridPlacement.cell position route) position (N.subdivideTables (wireRoutes position route) table))

omit [Fintype P] in
/-- The concrete routed grid computes the fine tensor on every retained port assignment. -/
theorem routed_value {A : Type*} [CommSemiring A] (table : N.Tables A) (x : Ports bits) :
    (N.cayleyGrid place position step (cableWidth G load h)).value (routedTables position route unit table) x =
      N.value table x := by
  exact ((routedPacking position route unit).value_uniformGrid _ x).trans
    (((N.subdivide (wireRoutes position route)).value_cellNetwork (GridPlacement.cell position route) position
      (N.subdivideTables (wireRoutes position route) table) x).trans (N.value_subdivide _ _ x))

/-- Each public padded grid entry reads its private boundary slices, then
runs the finite-field scan of the *local* routed component. The assignment
type below contains only the cables wholly inside the named cell. -/
theorem routedTables_scan {F : Type*} [Field F] [Fintype F] (table : N.Tables F) :
    let B := N.subdivide (wireRoutes position route)
    let cell := GridPlacement.cell position route
    let T := N.subdivideTables (wireRoutes position route) table
    routedTables position route unit table = (routedPacking position route unit).tables (fun c a x =>
      let L := FiniteLocalCell.network B cell c
      let sites := FiniteLocalCell.siteList B cell c
      let w := Nat.clog 2 (sites.length+1)
      ∑ z : L.Assignment, ∑ report : Fin (Fintype.card F) → Fin w → Bool,
        FieldDirectory.scan L sites (FiniteLocalCell.tables B cell c T) w z
          (FiniteLocalCell.ports B cell c a x) report) := by
  intro B cell T
  apply congrArg (routedPacking position route unit).tables
  funext c a x
  exact (FiniteLocalCell.sum_scan_cellTables B cell c position T a x).symm

open private degree_eq from OAI.Fused.B0316

private theorem internal_degree_of_trivalent {S : Type} [Fintype S]
    (M : Network D S (fun _ => 1)) (hm : M.Trivalent) (v : M.Site) :
    (Finset.univ.filter fun e => M.src e = v).card +
      (Finset.univ.filter fun e => M.dst e = v).card ≤ 3 := by
  apply le_trans _ (hm.2 v)
  rw [degree_eq M v]
  exact Nat.le_add_right _ _

section Actual
variable {R r t d link inner n : ℕ} {Edge : Type} [Fintype Edge]
    (T : Wiring R r t d link inner n Edge)
    (B : Network D (Fin r × Fin n) (fun _ => 1))
    (q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (pos : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The visible fields use their processor-major addresses in the full r*n
leaf capacity; the private tensor realization has at most the proposed
volume plus the linear sewing overhead. -/
noncomputable def fieldGrid (volume : ℕ) :
    Network D (Fin r × Fin (publicWidth T)) (fun _ => 1) :=
  publicGridSlots pos (DeckGrid.step q (depth+2)) finProdFinEquiv order (fun _ => 1)
    (r*n) (Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth T) inner).trans T.fits))
    (volume + 15*(r*n)) (q*(1+3*depth^3))

/-- The routed physical tables are chosen before all visible field values
and recover the interior-summed tensor on every possible public assignment. -/
theorem field_grid_queries {A : Type*} [CommSemiring A]
    (volume : ℕ) (hV : B.bitVolume ≤ volume) (tri : B.Trivalent)
    (hedge : Fintype.card Edge ≤ r*inner) (table : B.Tables A) :
    ∃ gridTable : (fieldGrid T q depth order pos volume).Tables A,
      ∀ y : (Fin r × Fin (publicWidth T)) → Bool,
        (fieldGrid T q depth order pos volume).value gridTable (fun p _ => y p) =
          ∑ int : Edge → Bool, B.value table
            (fun p _ => readInput (Function.uncurry (source T)) y int p) := by
  let f := Function.uncurry (source T)
  let M := wired f B
  have hm : M.Trivalent := wired_trivalent f B tri
  have hi := wired_attach_injective f B
  have hs : Fintype.card M.Site ≤ volume + 15*(r*n) := by
    have hv := wired_volume f B (card_public_private_le T hedge)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hv
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (hv.trans (Nat.add_le_add_right hV _)))
  have fit := Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth T) inner).trans T.fits)
  obtain ⟨rt⟩ := routed_public_slots (DeckGrid.step q (depth+2)) finProdFinEquiv order M hi (r*n) fit
    (DeckGrid.inverse_letter q (depth+2)) hs (internal_degree_of_trivalent M hm) (DeckGrid.short_words q depth)
  unfold fieldGrid
  rw [← grid_eq_public_slots pos (DeckGrid.step q (depth+2)) finProdFinEquiv order M hi (r*n) fit]
  let unit : ∀ e, M.width e ≤ 1 := fun e => (hm.1 e).le
  refine ⟨routedTables pos rt unit (wiredTables f B table),?_⟩
  intro y
  exact (routed_value pos rt unit _ (fun p _ => y p)).trans (wired_value f B table y)

/-- The section's proposed arbitrary trivalent finite-field tensor is first
internally wired, then placed on the correct common grid. Every team reads
the same private tables, with its literal, exterior and pin values at the
actual public positions. -/
theorem field_grid_value {F : Type*} [Field F] [Fintype F]
    (volume : ℕ) (hV : B.bitVolume ≤ volume) (tri : B.Trivalent)
    (hedge : Fintype.card Edge ≤ r*inner) (table : B.Tables F)
    (computes : ∀ x, B.value table x = FiniteDiagonal.tensorPower F n r x) :
    ∃ gridTable : (fieldGrid T q depth order pos volume).Tables F,
      ∀ (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (team : Fin (R+1)),
      (fieldGrid T q depth order pos volume).value gridTable (fun p _ => publicBits T team pin ext p) =
        FieldTeam.fieldValue T F pin ext team := by
  obtain ⟨gridTable, hv⟩ := field_grid_queries T B q depth order pos volume hV tri hedge table
  refine ⟨gridTable,?_⟩
  intro pin ext team
  rw [hv]
  unfold FieldTeam.fieldValue
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro int _
  rw [computes, FiniteDiagonal.tensorPower]
  apply Finset.prod_congr (Finset.ext fun _ => by simp)
  intro j _
  exact congrArg (FPath.U F) (funext (source_read T team pin ext int j))

end Actual
end FinitePrewire

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FinitePrewireAssigned
section
/-! # Assigned terms after the interior-wired finite-field substitution

Only the exterior bits are independent of the packed history. All original
within-team variables already occur inside the private cells. The remaining
indices of a shortened term are its actual history and its internal wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing Packing Shortening ParseBatch.Prewire TeamContraction FieldTeam FiniteDiagonal
open scoped BigOperators Classical

variable {D R r t d link inner n b K h : ℕ} {Edge : Type} [Fintype Edge]
    (T : Wiring R r t d link inner n Edge) {F : Type*} [Field F] [Fintype F]
    (e : PackPorts Unit b K h ≃ Fin (R+1))

/-- The visible inputs of each assigned term are supplied by the shared
exterior assignment and the processor fields at the fixed pin. -/
def historyPorts (pin : Fin d → Bool) (ext : Exterior R r link → Bool) :
    Ports (packWidth (fun _ : Fin r × Fin (publicWidth T) => 1) b K h) :=
  packInputs b K h (fun u p _ => publicBits T (e u) pin ext p)

/-- The public exterior assignment, the selected actual packed history and its
internal cables. The initial private edge assignments have already been summed. -/
abbrev GridAssignedTerm (R r link : ℕ) {P : Type} {bits : P → ℕ}
    (H : ProfileSum (ValuedPack F D bits)) :=
  (Exterior R r link → Bool) × (i : H.Index) × (H.term i).1.Assignment

variable (H : ProfileSum (ValuedPack F D (packWidth (fun _ : Fin r × Fin (publicWidth T) => 1) b K h)))

/-- The product of the actual local tables at the selected private assignment. -/
noncomputable def gridAssignedWeight (pin : Fin d → Bool) (a : GridAssignedTerm R r link H) : F :=
  let p := H.term a.2.1
  ∏ v, p.1.read p.2 a.2.2 (historyPorts T e pin a.1) v

/-- The full live field contraction equals the sum of the assigned adaptive
terms of the prewired grid. Exterior links are counted once and no separate
interior assignment appears outside the contracted team tables. -/
theorem field_contraction_eq_grid_assignments
    (M : ValuedPack F D (fun _ : Fin r × Fin (publicWidth T) => 1))
    (pin : Fin d → Bool)
    (computes : ∀ ext team, M.tensor (fun p _ => publicBits T team pin ext p) = fieldValue T F pin ext team)
    (expand : ∀ ports, (unshortened M b K h).tensor ports = ∑ i, (H.term i).tensor ports) :
    fieldContraction T F pin = ∑ a : GridAssignedTerm R r link H, gridAssignedWeight T e H pin a := by
  rw [fieldContraction_eq,Fintype.sum_prod_type]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  trans (unshortened M b K h).tensor (historyPorts T e pin ext)
  · rw [unshortened_copies,historyPorts]
    simp only [copyPorts_packInputs, computes]
    exact (e.prod_comp (fieldValue T F pin ext)).symm
  · rw [expand,Fintype.sum_sigma]
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro i _
    unfold Pack.tensor Network.value gridAssignedWeight
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro a _
    exact Finset.prod_congr (Finset.ext fun _ => by simp) fun _ _ => rfl

end FinitePrewire

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCubeGrid
section
/-! # Fully assigned cube terms of the prewired finite-field grid

Within-team physical wires are contracted when the batch is prewired. The
independent indices left after packet substitution are the exterior links,
the actual adaptive history, and a private, singleton, and cube assignment
for that history's real network and slot directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing Packing ParseBatch.Prewire TeamContraction FieldTeam FiniteDiagonal
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

variable {D R r t d link inner n b K h : ℕ} {Edge : Type} [Fintype Edge]
  {F : Type*} [Field F] [Fintype F]
  (T : Wiring R r t d link inner n Edge)
  (e : PackPorts Unit b K h ≃ Fin (R+1))
  (H : ProfileSum (ValuedPack F D (packWidth (fun _ : Fin r × Fin (publicWidth T) => 1) b K h)))
  (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)

/-- One complete term after the section 8.2 replacement, with the copied
input bits supplied by its own shared exterior assignment. -/
abbrev GridCubeTerm (R r link : ℕ) {P : Type} {bits : P → ℕ}
    (H : ProfileSum (ValuedPack F D bits)) (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F) :=
  (Exterior R r link → Bool) × (i : H.Index) × (plans i).Path

/-- Actual host and selected cube factors of a term with its true public input. -/
noncomputable def gridCubeWeight (pin : Fin d → Bool) (a : GridCubeTerm R r link H plans) : F :=
  (plans a.2.1).weight (H.term a.2.1).2 (historyPorts T e pin a.1) a.2.2

omit [Fintype Edge] [Fintype F] in
/-- Section 8.2 gives an equality of sums between the independent packet
assignments and the original wires of all selected histories. -/
theorem sum_gridCubeWeight (pin : Fin d → Bool) :
    (∑ a : GridCubeTerm R r link H plans, gridCubeWeight T e H plans pin a) =
      ∑ a : GridAssignedTerm R r link H, gridAssignedWeight T e H pin a := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun ext _ => ?_
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun i _ => ?_
  exact ((plans i).value_eq_sum (H.term i).2 (historyPorts T e pin ext)).symm

/-- The field contraction equals the sum of the *post*-cube terms, each with
its real choices of selector and its own private and cube wire assignments. -/
theorem field_contraction_eq_grid_cube_terms
    (B : ValuedPack F D (fun _ : Fin r × Fin (publicWidth T) => 1))
    (pin : Fin d → Bool)
    (computes : ∀ ext team, B.tensor (fun p _ => publicBits T team pin ext p) = fieldValue T F pin ext team)
    (expand : ∀ ports, (unshortened B b K h).tensor ports = ∑ i, (H.term i).tensor ports) :
    fieldContraction T F pin = ∑ a : GridCubeTerm R r link H plans, gridCubeWeight T e H plans pin a :=
  (field_contraction_eq_grid_assignments T e H B pin computes expand).trans
    (sum_gridCubeWeight T e H plans pin).symm

end FinitePrewire

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridBoxBudget
section
/-! # Stored metadata and expanded visits of an initial private cell

The Boolean table at a trivalent site has at most eight rows and three arguments.
A unary source uses one wire address and one external report port. The actual sparse
packet stores the one-copy factors once and the repeated physical box as one record.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Finset
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) {m n s : ℕ}
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (rules : ∀ v : {v : N.Site // cell v = c}, Rule N v.val)

/-- Bounding the three actual fields of a reported-use port is sufficient for a unary
descriptor. Boolean truth tables have no named report fields. -/
def Rule.reportBound {N : Network D P bits} {v : N.Site} (U : ℕ) : Rule N v → Prop
  | .truth _ => True
  | .unary _ p => p.base ≤ U ∧ p.copyStride ≤ U ∧ p.laneStride ≤ U

/-- At degree three the one-copy comparison matrix has at most `(3+1)*(8+1)` entries. -/
theorem rule_staticMass_le (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (degree : Fintype.card (CellBox.Lane N v.val) ≤ 3) (a : Rule N v.val) :
    (ruleFactor N cell c edgeID portID v order a).staticMass ≤ 36 := by
  cases a with
  | unary => change 1 ≤ 36; decide
  | truth =>
    simp only [ruleFactor,Factor.staticMass,boolRows,List.length_ofFn]
    exact Nat.mul_le_mul (Nat.succ_le_succ degree)
      (Nat.succ_le_succ (Nat.pow_le_pow_right (by decide : 0 < 2) degree))

/-- Every transported field of one stored factor is bounded by the actual cell stride,
the bounds on its report port and the constant eight for table row counts. -/
theorem rule_factorFields (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (degree : Fintype.card (CellBox.Lane N v.val) ≤ 3) {U : ℕ}
    (h8 : 8 ≤ U) (hs : stride N cell c ≤ U) (a : Rule N v.val) (hp : a.reportBound U) :
    Packet.FactorFields (ruleFactor N cell c edgeID portID v order a) U := by
  cases a with
  | unary l p =>
    exact ⟨⟨trivial,(lane N cell c edgeID portID v l).isLt.le.trans hs,hp⟩,trivial⟩
  | truth f =>
    have hr := Nat.pow_le_pow_right (by decide : 0 < 2) degree
    refine ⟨⟨⟨?_,?_⟩,?_⟩,trivial⟩
    · simpa only [List.length_ofFn] using degree.trans (by omega : 3 ≤ U)
    · simpa only [boolRows,List.length_ofFn] using hr.trans h8
    · intro i hi
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
      exact (lane N cell c edgeID portID v (order.symm j)).isLt.le.trans hs

/-- The sole box block has its original base, copy count, full cell stride and stored
factor list. Its expanded visit count is copies times the number of fine sites. -/
theorem directory_blocks (b : ℕ) :
    (directory N cell c siteID edgeID portID rules b).blocks =
      [⟨0,b,stride N cell c,factors N cell c siteID edgeID portID rules⟩] := rfl

/-- Number of expanded visits is exact for every copy count, including zero. -/
theorem directory_visitCount (b : ℕ) :
    (directory N cell c siteID edgeID portID rules b).visitCount =
      b*Fintype.card {v : N.Site // cell v = c} := by
  simp only [Directory.visitCount,directory_blocks,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero,factors,List.length_map,siteList_length]

set_option maxRecDepth 8000 in
/-- Static sweep size charges the one-copy factors only; copy repetition remains a
single public record. -/
theorem directory_boxMass (b : ℕ)
    (deg : ∀ v : {v : N.Site // cell v = c}, Fintype.card (CellBox.Lane N v.val) ≤ 3) :
    (directory N cell c siteID edgeID portID rules b).boxMass ≤
      5 + 360001*Fintype.card {v : N.Site // cell v = c} := by
  let vs := siteList N cell c siteID
  let fs := factors N cell c siteID edgeID portID rules
  have hh : (fs.map (fun f => 10000*f.staticMass)).sum ≤ 360000 * vs.length := by
    unfold fs factors
    rw [List.map_map]
    have hi := List.sum_le_sum (l := vs) (g := Function.const _ 360000)
      (fun v _ => Nat.mul_le_mul_left 10000 (rule_staticMass_le N cell c edgeID portID v
        (Fintype.equivFin _) (deg v) (rules v)))
    simp only [List.map_const,List.sum_replicate,nsmul_eq_mul,Nat.cast_id] at hi
    rw [Nat.mul_comm 360000]
    exact hi
  simp only [Directory.boxMass,sweepMass,directory_blocks,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero]
  change 4 + fs.length + (fs.map (fun f => 10000*f.staticMass)).sum + 1 ≤ _
  have hf : fs.length = vs.length := List.length_map _
  have hv : vs.length = Fintype.card {v : N.Site // cell v = c} := siteList_length N cell c siteID
  omega

/-- All original natural fields in the serialized directory, including headers of
empty boxes, meet the bound. -/
theorem directory_rawFields (b wires U : ℕ) (h8 : 8 ≤ U) (hb : b ≤ U) (hw : wires ≤ U)
    (hs : stride N cell c ≤ U) (hv : Fintype.card {v : N.Site // cell v = c} ≤ U)
    (deg : ∀ v : {v : N.Site // cell v = c}, Fintype.card (CellBox.Lane N v.val) ≤ 3)
    (hr : ∀ v, (rules v).reportBound U) :
    Packet.RawFields (directory N cell c siteID edgeID portID rules b) wires U := by
  refine ⟨hw,by simp [directory]; omega,?_,?_,?_⟩
  · intro fs hfs
    simp only [directory,List.mem_singleton] at hfs
    subst fs
    refine ⟨by simpa only [factors,List.length_map,siteList_length] using hv,?_⟩
    intro f hf
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hf
    exact rule_factorFields N cell c edgeID portID v (Fintype.equivFin _) (deg v) h8 hs (rules v) (hr v)
  · intro rec hrec
    simp only [directory,List.mem_singleton] at hrec
    subst rec
    exact ⟨trivial,Nat.zero_le _,Nat.zero_le _,hb,hs⟩
  · simp [directory]

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridBoxRead
section
/-! # Exact contraction of the sparse one-copy private box

The supplied bank places all guessed and boundary bits at their canonical offsets.
Bits for the unary reports can follow them or be supplied elsewhere by the enclosing
bundle. A passing assignment contributes one in the guard contraction, including
characteristic two. Summing all private wire assignments computes the actual cell entry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse CellAddresses
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} [Fintype C] (cell : N.Site → C) (c : C)
variable {m n s : ℕ} (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (rules : ∀ v : N.Site, Rule N v)
variable {R : Type*} [CommSemiring R]

omit [Fintype C] in
/-- On the exact physical cell bank, the Boolean success of the sparse directory
is the semiring-valued product of all the actual local guards. -/
theorem oneCopy_product (use : Port → Bool) (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (bank : ℕ → Bool)
    (hread : ∀ i : Fin (stride N cell c), bank i.val = copyBits N cell c g x i)
    (huse : ∀ v : {v : N.Site // cell v = c}, ∀ l p, rules v.val = .unary l p →
      bank (p.atBit 0 0) = use p) :
    (if ((directory N cell c siteID edgeID portID (fun v => rules v.val) 1).observations bank).isSome
      then (1:R) else 0) =
      CellAddresses.factor N cell c edgeID portID (guardedTable N rules use) g x := by
  unfold CellAddresses.factor guardedTable
  rw [Fintype.prod_boole]
  apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
  apply propext
  rw [directory_accepts]
  have atSite (v : {v : N.Site // cell v = c}) :
      accepts N cell c edgeID portID v bank 0 0 (rules v.val) =
      (rules v.val).passes (fun
        | .inl ⟨e,k⟩ => (wire N cell c edgeID portID v e k).elim g x
        | .inr ⟨p,k⟩ => x (port N cell c edgeID portID v p k)) use := by
    rw [accepts_passes]
    have hl : (fun l => bank (0+(lane N cell c edgeID portID v l).val)) = (fun
        | .inl ⟨e,k⟩ => (wire N cell c edgeID portID v e k).elim g x
        | .inr ⟨p,k⟩ => x (port N cell c edgeID portID v p k)) := by
      funext l
      rw [Nat.zero_add, hread]
      rcases l with ⟨e,k⟩ | ⟨p,k⟩ <;> simp only [lane,copyBits,Equiv.symm_apply_apply,Sum.elim_inr]
    rw [hl]
    cases hv : rules v.val with
    | truth => rfl
    | unary l p => rw [Rule.passes,Rule.passes,huse v l p hv]
  constructor
  · intro h v
    convert! (atSite v).symm.trans (by simpa using h 0 (by decide) v) using 2
    funext l
    rcases l with ⟨e,k⟩ | ⟨p,k⟩ <;> rfl
  · intro h i hi v
    have he : i = 0 := by omega
    subst i
    simp only [Nat.zero_mul]
    apply (atSite v).trans
    convert! h v using 2
    funext l
    rcases l with ⟨e,k⟩ | ⟨p,k⟩ <;> rfl

/-- The private directory with one guessed vector per cell gives exactly the
`cellTables` entry on the exposed cable and external words, for any commutative semiring. -/
theorem sum_privateBox (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (use : Port → Bool) (w : ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (args : ∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool)
    (bank : (Fin (guessedSize N cell c) → Bool) → ℕ → Bool)
    (hread : ∀ g i, bank g i.val = copyBits N cell c g
      ((suppliedWords N cell c edgeID portID).symm (fun u =>
        match u with | .inl e => w e | .inr p => args p)) i)
    (huse : ∀ g (v : {v : N.Site // cell v = c}) l p,
      rules v.val = .unary l p → bank g (p.atBit 0 0) = use p) :
    (∑ g, if ((directory N cell c siteID edgeID portID (fun v => rules v.val) 1).observations (bank g)).isSome
      then (1:R) else 0) =
      N.cellTables cell position (guardedTable N rules use) c w args := by
  rw [← CellAddresses.sum_factor N cell c edgeID portID position (guardedTable N rules use) w args]
  exact Finset.sum_congr rfl fun g _ => oneCopy_product N cell c siteID edgeID portID rules
    use g _ (bank g) (hread g) (huse g)

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end
