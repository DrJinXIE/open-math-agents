-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0179
import Mathlib.Tactic.FinCases
import OAI.Fused.B0135
import OAI.Fused.B0176
import OAI.Fused.B0032
import OAI.Fused.B0028
import OAI.Fused.B0076x4

-- SOURCE OAI.Computability.BorderVNP.TeamProbeStage
section
/-! # Staging and appending one physical half of a team memory probe -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP BurstRAM RAMTape RAMSerialization

/-- The four words carried by a logical memory probe. -/
inductive Operand where
  | address | tick | before | after
  deriving DecidableEq

instance : Fintype Operand where
  elems := {.address, .tick, .before, .after}
  complete k := by cases k <;> decide

/-- Original inputs, widened copies, the record buffer and a scratch port. -/
inductive Port where
  | operand (k : Operand)
  | lifted (k : Operand)
  | buffer (p : RecordBuffer.Port)
  | temp
  deriving DecidableEq, Fintype

/-- A single read or write half of the probe in the sorting word format. -/
def half {W : ℕ} (z : Operand → Word W) (phase : Bool) : WordRecord W :=
  ⟨if phase then .write else .read, z .address, if phase then z .after else z .before,
   z .tick, Fin.ofNat (2^W) (2*(z .address).val+phase.toNat)⟩

/-- The staged fields have bounded widths, and the widened operands remain available. -/
structure Ready {W : ℕ} (hw : 2 ≤ W) (H : ℕ) (z : Operand → Word W)
    (rs : List (WordRecord W)) (s : Stacks Port) : Prop where
  lifted : ∀ k, s (.lifted k) = BurstRAM.wordBits (z k)
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.buffer)
  fields : ∀ j, (s (.buffer (.field j))).length ≤ W

private def source (phase : Bool) : Fin 5 → Operand :=
  ![.address, .address, if phase then .after else .before, .tick, .address]

private def operation (phase : Bool) : Fin 5 → TeamTapeInputEmit.Op :=
  ![.literal (if phase then 3 else 2), .copy, .copy, .copy, .double phase]

private def ports (k : Operand) : TeamTapeInputEmit.Port → Port
  | .bits => .temp
  | .cursor => .lifted k
  | .buffer p => .buffer p

private theorem ports_inj (k : Operand) : Function.Injective (ports k) := by
  intro a b he
  cases a <;> cases b <;> simp_all [ports]

variable {W H : ℕ} {hw : 2 ≤ W} {z : Operand → Word W}
variable {rs : List (WordRecord W)} {s : Stacks Port} {phase : Bool}

private theorem field_value (ha : 2*(z .address).val+phase.toNat < 2^W) (j : Fin 5) :
    Fin.ofNat (2^W) ((operation phase j).eval (z (source phase j)).val) =
      (recordFormat hw).words (some (half z phase)) j := by
  have small : 4 ≤ 2^W := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have hz (k : Operand) : (z k).val < 2^W := (z k).isLt
  have haddr : (z .address).val < 2^W := by omega
  fin_cases j <;> cases phase <;> apply Fin.ext <;>
    first | rfl | (change (_ % (2^W)) = _; simp [operation, source, TeamTapeInputEmit.Op.eval,
      half, recordFormat, Nat.mod_eq_of_lt (show 2 < 2^W by omega),
      Nat.mod_eq_of_lt (show 3 < 2^W by omega)]; first | rfl | exact Nat.mod_eq_of_lt haddr | exact Nat.mod_eq_of_lt (hz _))

private def load (phase : Bool) (j : Fin 5) : FiniteRoutine Port :=
  (TeamTapeInputEmit.load (.stage j) (operation phase j)).onPorts (ports (source phase j))

private theorem load_runs (ready : Ready hw H z rs s) (ha : 2*(z .address).val+phase.toNat < 2^W)
    (j : Fin 5) :
    (load phase j).Runs ((s (.buffer (.field j))).length+7*W+3) s
      (Function.update s (.buffer (.field j)) (BurstRAM.wordBits ((recordFormat hw).words (some (half z phase)) j))) := by
  let p := ports (source phase j)
  have h := TeamTapeInputEmit.load_runs (.stage j) (operation phase j) (s ∘ p)
    (z (source phase j)) (ready.lifted _) ready.buffer.scratch ready.buffer.output
  simp only [TeamTapeInputEmit.Move.dst] at h
  rw [field_value (hw := hw) ha j] at h
  apply FiniteRoutine.runs_onPorts_framed _ (ports_inj _) h (fun _ => rfl)
  · intro k
    cases k with
    | bits | cursor => simp [ports, p]
    | buffer i =>
      by_cases hi : i = .field j <;> simp [ports, p, hi]
  · intro k hk
    exact Function.update_of_ne (Ne.symm (hk (.buffer (.field j)))) ..

private theorem updateField (ready : Ready hw H z rs s) (j : Fin 5) (v : Word W) :
    Ready hw H z rs (Function.update s (.buffer (.field j)) (BurstRAM.wordBits v)) := by
  refine ⟨fun k => by simpa using ready.lifted k, ?_, ?_⟩
  · obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ready.buffer
    exact ⟨h1, by simpa using h2, by simpa using h3, by simpa using h4,
      by simpa using h5, by simpa using h6⟩
  · intro i
    by_cases hij : i = j
    · subst i; simp
    · simpa [hij] using ready.fields i

private def stage (phase : Bool) : List (Fin 5) → FiniteRoutine Port
  | [] => .ret
  | j :: js => (load phase j).followedBy (stage phase js)

private theorem stage_runs (ready : Ready hw H z rs s) (ha : 2*(z .address).val+phase.toNat < 2^W)
    (js : List (Fin 5)) :
    ∃ t out, t ≤ js.length*(8*W+3)+1 ∧ (stage phase js).Runs t s out ∧
      Ready hw H z rs out ∧ (∀ k, out (.operand k) = s (.operand k)) ∧ out .temp = s .temp ∧
      ∀ j, out (.buffer (.field j)) =
        if j ∈ js then BurstRAM.wordBits ((recordFormat hw).words (some (half z phase)) j)
        else s (.buffer (.field j)) := by
  induction js generalizing s with
  | nil => exact ⟨1,s,by simp,Routine.runs_ret s,ready,fun _ => rfl,rfl,by simp⟩
  | cons j js ih =>
    let v := (recordFormat hw).words (some (half z phase)) j
    let mid := Function.update s (.buffer (.field j)) (BurstRAM.wordBits v)
    obtain ⟨t,out,ht,hr,hs,hk,htmp,hf⟩ := ih (s := mid) (updateField ready j v)
    refine ⟨_,out,?_,(load_runs ready ha j).followedBy hr, hs,
      fun k => by simpa [mid] using hk k, by simpa [mid] using htmp, ?_⟩
    · rw [List.length_cons, Nat.succ_mul js.length (8*W+3)]; have := ready.fields j; omega
    · intro i
      rw [hf]
      by_cases hi : i ∈ js <;> by_cases hj : i = j <;> simp_all [mid, v]

/-- Stage the five fields of one probe half and append their serialized slot. -/
def emitHalf (phase : Bool) : FiniteRoutine Port :=
  (stage phase (List.finRange 5)).followedBy (RecordBuffer.appendRecord.onPorts Port.buffer)

/-- Emitting a physical probe half uses one free slot and preserves the input operands
and scratch port. The tick and phase ordinal are the ones used by the physical sorter. -/
theorem emitHalf_runs (ready : Ready hw H z rs s) (ha : 2*(z .address).val+phase.toNat < 2^W)
    (free : rs.length < 4*H) :
    ∃ t out, t ≤ 65*W+28 ∧ (emitHalf phase).Runs t s out ∧
      Ready hw H z (rs ++ [half z phase]) out ∧
      (∀ k, out (.operand k) = s (.operand k)) ∧ out .temp = s .temp := by
  obtain ⟨t,mid,ht,hr,hm,hk,htmp,hfields⟩ := stage_runs ready ha (List.finRange 5)
  let r := half z phase
  have hf (j : Fin 5) : mid (.buffer (.field j)) = BurstRAM.wordBits ((recordFormat hw).words (some r) j) :=
    by simpa only [List.mem_finRange, ite_true] using hfields j
  obtain ⟨em, holds⟩ := hm.buffer.emit free r hf
  let small := RecordBuffer.emitted (mid ∘ Port.buffer) (List.replicate (4*H-(rs.length+1)) true)
    (List.ofFn ((recordFormat hw).encode (some r)))
  let out := installStacks Port.buffer mid small
  have hu (k : RecordBuffer.Port) : out (.buffer k) = small k :=
    installStacks_at (fun _ _ he => Port.buffer.inj he) ..
  have ho {k : Port} (hk' : ∀ p, Port.buffer p ≠ k) : out k = mid k := installStacks_outside _ _ hk'
  have he : (RecordBuffer.appendRecord.onPorts Port.buffer).Runs (25*W+12) mid out :=
    RecordBuffer.appendRecord.runs_onPorts_framed (fun _ _ hh => Port.buffer.inj hh) em
      (fun _ => rfl) hu (fun _ h => ho h)
  refine ⟨_,out,?_,hr.followedBy he,?_,fun k => (ho (by simp)).trans (hk k), (ho (by simp)).trans htmp⟩
  · rw [List.length_finRange] at ht; omega
  · refine ⟨fun k => (ho (by simp)).trans (hm.lifted k), ?_, ?_⟩
    · have eq : out ∘ Port.buffer = small := funext hu
      rw [eq]; exact holds
    · intro j
      rw [hu]
      simpa [small, RecordBuffer.emitted] using hm.fields j

end TeamProbeEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamProbeEmit
section
/-! # Appending an arbitrary ordinary or burst probe to the physical sorter

The four source ports contain the full logical RAM words. The fixed callback preserves
them, zero-extends them into one-bit-wider work registers, then emits the read half
and write half of the probe at the common tick. This supports every logical RAM address
and every previous and resulting word, including values at the top of the word range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP BurstRAM RAMTape RAMSerialization

variable {w H : ℕ}

/-- Companion-paper record prescribed by the four current RAM registers. -/
def probe (z : Operand → Word w) : TeamRecords.Record (Word w) :=
  ⟨(z .address).val, (z .tick).val, z .before, z .after⟩

/-- Extra width gives an unused phase bit at both ends of the whole address space. -/
theorem probeFits (z : Operand → Word w) : TeamTapeSorting.ProbeFits (widenRecord (probe z)) :=
  probeFits_widenRecord (probe z) (z .address).isLt (z .tick).isLt

/-- Both physical emissions are exactly the old read/write pair of the widened logical probe. -/
theorem halves_eq_pair (z : Operand → Word w) :
    [half (widen ∘ z) false, half (widen ∘ z) true] =
      TeamTapeSorting.wordPair (widenRecord (probe z)) (probeFits z) := by
  have hf := (probeFits z).1
  change 2*(z .address).val+1 < 2^(w+1) at hf
  simp only [TeamTapeSorting.wordPair, List.cons.injEq, and_true]
  constructor <;> apply WordRecord.record_injective <;>
    simp [half, probe, widenRecord, widen, WordRecord.record, WordRecord.ofRecord,
      TeamRecords.inputRecord, TeamRecords.outputRecord,
      Nat.mod_eq_of_lt (show 2*(z .address).val < 2^(w+1) by omega), Nat.mod_eq_of_lt hf]

private def widenedBank (ks : List Operand) (z : Operand → Word w) (s : Stacks Port) : Stacks Port
  | .lifted i => if i ∈ ks then BurstRAM.wordBits (widen (z i)) else s (.lifted i)
  | k => s k

private theorem widenAll_runs (ks : List Operand) (z : Operand → Word w) (s : Stacks Port)
    (hz : ∀ k, s (.operand k) = BurstRAM.wordBits (z k)) (ht : s .temp = [])
    (hold : ∀ k, (s (.lifted k)).length ≤ w+1) :
    ∃ t ≤ ks.length*(6*w+5)+1, (extendAll .temp Port.operand Port.lifted ks).Runs t s (widenedBank ks z s) := by
  induction ks generalizing s with
  | nil =>
    have he : widenedBank [] z s = s := by funext k; cases k <;> simp [widenedBank]
    exact ⟨1, by simp, he.symm ▸ Routine.runs_ret s⟩
  | cons k ks ih =>
    let u := Function.update s (.lifted k) (BurstRAM.wordBits (widen (z k)))
    have head := extendWord_runs (.operand k) (.lifted k) .temp (by simp) (by simp) (by simp) s ht
    rw [hz, length_wordBits, ← wordBits_widen] at head
    have hu (i) : u (.operand i) = BurstRAM.wordBits (z i) := by simpa [u] using hz i
    have hlen (i) : (u (.lifted i)).length ≤ w+1 := by
      by_cases hi : i = k
      · simp [u, hi]
      · simpa [u, hi] using hold i
    obtain ⟨t, htime, tail⟩ := ih u hu (by simpa [u] using ht) hlen
    have hbank : widenedBank ks z u = widenedBank (k::ks) z s := by
      funext p
      cases p with
      | lifted i => by_cases hi : i=k <;> simp [widenedBank, u, hi]
      | _ => simp [widenedBank, u]
    rw [hbank] at tail
    refine ⟨_, ?_, head.followedBy tail⟩
    rw [List.length_cons, Nat.succ_mul ks.length (6*w+5)]; have := hold k; omega

private def operands : List Operand := [.address, .tick, .before, .after]

private theorem mem_operands (k : Operand) : k ∈ operands := by cases k <;> decide

/-- One reusable fixed stack table. Scratch copies from the last probe may still be present. -/
def program : FiniteRoutine Port :=
  (extendAll .temp Port.operand Port.lifted operands).followedBy
    ((emitHalf false).followedBy (emitHalf true))

/-- Interface at the four arbitrary word operands and the current physical sorter buffer. -/
structure Staged (hw : 2 ≤ w+1) (H : ℕ) (z : Operand → Word w)
    (rs : List (WordRecord (w+1))) (s : Stacks Port) : Prop where
  operands : ∀ k, s (.operand k) = BurstRAM.wordBits (z k)
  scratch : s .temp = []
  work : ∀ k, (s (.lifted k)).length ≤ w+1
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.buffer)
  fields : ∀ j, (s (.buffer (.field j))).length ≤ w+1

/-- Explicit deterministic bound and postcondition for appending the read of the old word
and write of the new word. The same four RAM inputs remain available on return. -/
theorem runs {hw : 2 ≤ w+1} {z : Operand → Word w} {rs : List (WordRecord (w+1))}
    {s : Stacks Port} (hs : Staged hw H z rs s) (free : rs.length+2 ≤ 4*H) :
    ∃ t out, t ≤ 154*w+207 ∧ program.Runs t s out ∧
      Staged hw H z (rs ++ TeamTapeSorting.wordPair (widenRecord (probe z)) (probeFits z)) out := by
  obtain ⟨t, htime, lift⟩ := widenAll_runs operands z s hs.operands hs.scratch hs.work
  let u := widenedBank operands z s
  have ready : Ready hw H (widen ∘ z) rs u :=
    ⟨fun k => by simp [u, widenedBank, mem_operands], hs.buffer, hs.fields⟩
  have hbound := (probeFits z).1
  change 2*(z .address).val+1 < 2^(w+1) at hbound
  obtain ⟨n, mid, hn, one, hm, preserved, htmp⟩ :=
    emitHalf_runs (phase := false) ready (by change 2*(z .address).val+0 < 2^(w+1); omega) (by omega)
  obtain ⟨m, out, hm', two, hend, hsaved, htmp'⟩ :=
    emitHalf_runs (phase := true) hm hbound (by simp; omega)
  have he : (rs ++ [half (widen ∘ z) false]) ++ [half (widen ∘ z) true] =
      rs ++ TeamTapeSorting.wordPair (widenRecord (probe z)) (probeFits z) := by
    rw [← halves_eq_pair, List.append_assoc]; rfl
  rw [he] at hend
  refine ⟨_, out, ?_, lift.followedBy (one.followedBy two), ?_⟩
  · change t ≤ 4*(6*w+5)+1 at htime; omega
  · exact ⟨fun k => (hsaved k).trans ((preserved k).trans (hs.operands k)),
      htmp'.trans (htmp.trans hs.scratch), fun k => by rw [hend.lifted k, length_wordBits],
      hend.buffer, hend.fields⟩

end TeamProbeEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalPaddingBalance
section
/-! # Translating balanced bit loads to the public interval capacities

The finite bit indicators in Lemma 8.2 count the exact live integer width
in the corresponding interval, including the bin with equal labels.
Rounding to the paper's next multiple of the fixed cube block width gives
a common capacity for every bin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

variable {E C L : Type*} {m : ℕ}

/-- Public ordered pair of labels of a numbered cable. -/
def cablePair (ord : E ≃ Fin m) (src dst : E → C) (label : C → L) (i : Fin m) : L × L :=
  (label (src (ord.symm i)), label (dst (ord.symm i)))

/-- The balancing scan counts precisely the occupied interval positions. -/
theorem load_eq_balancing [Fintype E] [Fintype C] [DecidableEq C] [DecidableEq L]
    (ord : E ≃ Fin m) (src dst : E → C) (width : E → ℕ) (label : C → L)
    (distinct : ∀ e, src e ≠ dst e) (u v : L) :
    (load (cablePair ord src dst label) (width ∘ ord.symm) (u,v) : ℝ) =
      Balancing.load (Balancing.cable (fun b : Balancing.Bits width => src b.1)
        (fun b : Balancing.Bits width => dst b.1) u v) label := by
  let f (e : E) : ℝ := if label (src e) = u ∧ label (dst e) = v then 1 else 0
  have hh (b : Balancing.Bits width) :
      Balancing.hit (Balancing.cable (fun b : Balancing.Bits width => src b.1)
        (fun b : Balancing.Bits width => dst b.1) u v b) label = f b.1 := by
    simp [Balancing.hit, Balancing.cable, f, (distinct b.1).symm]
  rw [Balancing.load]
  simp only [hh]
  rw [Balancing.sum_bits width f]
  unfold load
  rw [Nat.cast_sum]
  apply Fintype.sum_equiv ord.symm
  intro i
  by_cases h : label (src (ord.symm i)) = u ∧ label (dst (ord.symm i)) = v <;>
    simp [binWidth, cablePair, f, h]

/-- Number of consecutive blocks in each ordered pair as in §8.2. -/
noncomputable def blocksFor (W : ℝ) (bc Z : ℕ) : ℕ := ⌈4*W/(bc*Z^2 : ℕ)⌉₊

/-- Rounding the public upper bound on the count provides the exact common
physical capacity needed by the interval embedding. -/
theorem load_le_blocks [Fintype E] [Fintype C] [DecidableEq C] [DecidableEq L]
    (ord : E ≃ Fin m) (src dst : E → C) (width : E → ℕ) (label : C → L)
    (distinct : ∀ e, src e ≠ dst e) {W : ℝ} (hW : 0 ≤ W) {bc Z : ℕ}
    (hb : 0 < bc) (hZ : 0 < Z)
    (balanced : ∀ u v, Balancing.load (Balancing.cable
      (fun b : Balancing.Bits width => src b.1) (fun b : Balancing.Bits width => dst b.1) u v)
      label ≤ 4*W/(Z : ℝ)^2) (p : L × L) :
    load (cablePair ord src dst label) (width ∘ ord.symm) p ≤ blocksFor W bc Z * bc := by
  rcases p with ⟨u,v⟩
  have hcap : 4*W/(Z:ℝ)^2 ≤ (pairWidth W bc Z : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (pairWidth_bounds hW hb hZ).1
  have h := (load_eq_balancing ord src dst width label distinct u v).le.trans ((balanced u v).trans hcap)
  rw [pairWidth, Nat.mul_comm bc] at h
  exact_mod_cast h

/-- The load bound survives decoding integer label codes into their product
alphabet. Distinctness is required of the cells, not of their assigned labels. -/
theorem balanced_decode [Fintype E] [Fintype C] [DecidableEq C] [DecidableEq L]
    {A : Type*} [DecidableEq A] (decode : A ≃ L) (src dst : E → C) (width : E → ℕ)
    (code : C → A) (distinct : ∀ e, src e ≠ dst e) (bound : ℝ)
    (balanced : ∀ u v, Balancing.load (Balancing.cable
      (fun b : Balancing.Bits width => src b.1) (fun b : Balancing.Bits width => dst b.1) u v)
      code ≤ bound) (u v : L) :
    Balancing.load (Balancing.cable (fun b : Balancing.Bits width => src b.1)
      (fun b : Balancing.Bits width => dst b.1) u v) (decode ∘ code) ≤ bound := by
  have ord := Fintype.equivFin E
  rw [← load_eq_balancing ord _ _ _ _ distinct]
  have h := balanced (decode.symm u) (decode.symm v)
  rw [← load_eq_balancing ord _ _ _ _ distinct] at h
  simpa only [load, binWidth, cablePair, Function.comp_apply, Prod.mk.injEq,
    ← Equiv.eq_symm_apply] using h

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupChargeRoom
section
/-! # Room for group communication at the rounded team scales

Rounding the packet capacity costs at most one block per ordered label pair.
The alphabet absorbs the fixed per-packet expansion and the number of teams,
while the exterior width absorbs the private description and the two possible literal fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Filter TeamScales

/-- One processor on one team already supplies half the real exterior scale. -/
theorem eventually_exterior_volume_lower {ξ : ℝ} (hξ : 0 < 1 - ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r → 1 ≤ R →
      (k : ℝ) ^ (1 - ξ) / 2 ≤ (exterior ξ r k * R : ℕ) := by
  filter_upwards [eventually_rpow_gap hξ 2] with k hk
  rw [Real.rpow_zero, mul_one] at hk
  have hfloor := Nat.lt_floor_add_one ((k : ℝ) ^ (1 - ξ))
  change _ < (width k (1 - ξ) : ℝ) + 1 at hfloor
  intro r R hr hR
  have hwidth : width k (1 - ξ) ≤ exterior ξ r k * R :=
    (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_mul_of_pos_right _ hR)
  exact le_trans (by linarith only [hk, hfloor] : (k : ℝ) ^ (1 - ξ) / 2 ≤ width k (1 - ξ))
    (by exact_mod_cast hwidth)

/-- The sum of the rounded physical capacities is at most five volume budgets. -/
theorem eventually_padded_charge {α ξ : ℝ} (hα : 0 < α) (a bc : ℕ) (hbc : 0 < bc)
    (hgap : 8 * α * a < 1 - ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ W : ℝ, (k : ℝ) ^ (1 - ξ) / 2 ≤ W →
      let Z := (alphabet α k) ^ a
      ((blocksFor W bc Z * bc * Z ^ 2 : ℕ) : ℝ) ≤ 5 * W := by
  filter_upwards [eventually_labelCount_power hα a 2,
    eventually_rpow_gap hgap (2 * bc), eventually_ge_atTop 1] with k hZ hgapk hk
  intro W hW Z
  have hpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd : 0 < alphabet α k := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hpos _)
  have hZpos : 0 < Z := pow_pos hd a
  have hWpos : 0 ≤ W := (by positivity : 0 ≤ (k : ℝ) ^ (1 - ξ) / 2).trans hW
  have hZ' : (Z : ℝ) ^ 2 ≤ (k : ℝ) ^ (8 * α * a) := by
    have he : 4 * α * a * (2 : ℕ) = 8 * α * a := by push_cast; ring
    rw [he] at hZ
    exact hZ
  have hround : (bc : ℝ) * Z ^ 2 ≤ W := by
    have h := (mul_le_mul_of_nonneg_left hZ' (by positivity : 0 ≤ 2 * (bc : ℝ))).trans hgapk
    linarith only [h, hW]
  have hp := (pairWidth_bounds hWpos hbc hZpos).2
  rw [pairWidth, Nat.mul_comm bc] at hp
  change ((blocksFor W bc Z * bc : ℕ) : ℝ) * Z ^ 2 < _ at hp
  rw [Nat.cast_mul, Nat.cast_pow]
  linarith only [hp, hround]

/-- Uniform thresholds for the coordinate fraction, single-group load, padded
volume and incoming data of a physical team schedule. -/
theorem eventually_group_charge_room {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < α / 3)
    (a bc M : ℕ) (hbc : 0 < bc) (hgap : 8 * α * a < 1 - ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r → 1 ≤ R → (R : ℝ) ≤ (k : ℝ) ^ (2 * α) →
      let d := alphabet α k
      let W := exterior ξ r k * R
      (a : ℝ) / d ≤ 1 / 10 ^ 6 ∧ 1024 * (10 * (M + 1) + 4) * R ≤ d ∧
        blocksFor W bc (d ^ a) * bc * (d ^ a) ^ 2 ≤ 5 * W ∧
        ∀ width : ℕ, width ≤ 3 * R * r * literal α k → 4096 * width ≤ W := by
  have hext : 0 < 1 - ξ := lt_of_le_of_lt (by positivity) hgap
  let C : ℕ := 1024 * (10 * (M + 1) + 4)
  filter_upwards [eventually_rpow_gap (show 0 < 3 * α by positivity) (10 ^ 6 * (a : ℝ)),
    eventually_rpow_gap (show 2 * α < 3 * α by linarith) C,
    eventually_padded_charge hα a bc hbc hgap, eventually_exterior_volume_lower hext,
    eventually_literals_le hξ 12288, eventually_ge_atTop 1] with k ha hC hpad hW hdata hk
  intro r R hr hR hRmax d W
  have hceil : (k : ℝ) ^ (3 * α) ≤ d := Nat.le_ceil _
  have hd : 0 < (d : ℝ) := (Real.rpow_pos_of_pos (by exact_mod_cast hk) _).trans_le hceil
  rw [Real.rpow_zero, mul_one] at ha
  refine ⟨(div_le_iff₀ hd).mpr (by linarith only [ha, hceil]), ?_, ?_, ?_⟩
  · have h := (mul_le_mul_of_nonneg_left hRmax (Nat.cast_nonneg C)).trans (hC.trans hceil)
    exact_mod_cast h
  · exact_mod_cast hpad W (hW r R hr hR)
  · intro width hwidth
    calc
      4096 * width ≤ 4096 * (3 * R * r * literal α k) := Nat.mul_le_mul_left _ hwidth
      _ = (12288 * r * literal α k) * R := by ring
      _ ≤ W := Nat.mul_le_mul_right R (hdata r)

end Cube.Physical

end BorderVNP
end Computability
end OAI
end
