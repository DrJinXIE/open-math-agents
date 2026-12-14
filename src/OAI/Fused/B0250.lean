-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0239
import OAI.Fused.B0236x3
import OAI.Fused.B0238
import OAI.Fused.B0223
import OAI.Fused.B0222
import OAI.Fused.B0076x4
import OAI.Fused.B0241

-- SOURCE OAI.Computability.BorderVNP.RoutingISAOffsetControl
section
/-! # Native cursor operations and the terminal store of an oriented leg -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {l : TableLayout} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

private theorem ready_update (st : NatState) (hd : l.ready st) {d : Reg} (h : 12 < d.val)
    (v : ℕ) (mem : ℕ → ℕ) : l.ready ⟨Function.update st.reg d v, mem⟩ := by
  intro j hj
  have hne : j ≠ d := fun he => by subst j; omega
  exact (Function.update_of_ne hne ..).trans (hd j hj)

/-- Reset a loop cursor using the protected zero register. -/
theorem reset_cursor (d : Reg) (hd : 12 < d.val) (s : Bank w) (m : Memory w)
    (h : l.ready (.ofWords s m)) :
    BoundedRun pub macros (.copy d 0) s m 1 (fun z =>
      l.ready z ∧ z.reg d = 0 ∧ (∀ i, i ≠ d → z.reg i = (readings s) i) ∧ z.mem = readings m) := by
  let st := NatState.ofWords s m
  have h₀ : st.reg 0 = 0 := h 0 (by decide)
  apply ((Code.copy d 0).runFixed pub macros s m trivial).mono le_rfl
  intro z hz
  rw [hz]
  exact ⟨ready_update st h hd _ _, (Function.update_self ..).trans h₀,
    fun i hi => Function.update_of_ne hi .., rfl⟩

/-- Increment a loop cursor using the protected one register. -/
theorem advance_cursor (d : Reg) (hd : 12 < d.val) (s : Bank w) (m : Memory w) (i : ℕ)
    (h : l.ready (.ofWords s m)) (hi : (readings s) d = i) (hfit : i+1 < 2^w) :
    BoundedRun pub macros (.binary .add d d 1) s m 1 (fun z =>
      l.ready z ∧ z.reg d = i+1 ∧ (∀ j, j ≠ d → z.reg j = (readings s) j) ∧ z.mem = readings m) := by
  let st := NatState.ofWords s m
  have h₁ : st.reg 1 = 1 := h 1 (by decide)
  have hreg : st.reg d = i := hi
  have val : addressOp .add (st.reg d) (st.reg 1) = i+1 := by rw [hreg,h₁]; rfl
  have safe : (Code.binary .add d d 1).fixedSafe w (readings pub) st := by
    change st.reg d + st.reg 1 < 2^w
    simpa only [hreg,h₁] using hfit
  apply ((Code.binary .add d d 1).runFixed pub macros s m safe).mono le_rfl
  intro z hz
  rw [hz]
  exact ⟨ready_update st h hd _ _, (Function.update_self ..).trans val,
    fun j hj => Function.update_of_ne hj .., rfl⟩

/-- Compute the pair address, write the terminal prefix, and advance the relay cursor. -/
def legTail : Code := .block [pairAddress 25 21 22 3 10, .store 25 20, .binary .add 22 22 1]

/-- The terminal pair store of one complete partner scan. -/
theorem legTail_image (s : Bank w) (m : Memory w) {u v sum : ℕ}
    (h : l.ready (.ofWords s m)) (alloc : l.Allocated w) (hu : u < l.teams) (hv : v < l.teams)
    (h21 : (readings s) 21 = u) (h22 : (readings s) 22 = v) (h20 : (readings s) 20 = sum) :
    BoundedRun pub macros legTail s m legTail.slots (fun z =>
      l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v+1 ∧
        z.mem = Function.update (readings m) (pairIndex l.used l.teams u v) sum) := by
  let st := NatState.ofWords s m
  have h3 : st.reg 3 = l.teams := h 3 (by decide)
  have h10 : st.reg 10 = l.used := h 10 (by decide)
  have h1 : st.reg 1 = 1 := h 1 (by decide)
  have h₂₁ : st.reg 21 = u := h21
  have h₂₂ : st.reg 22 = v := h22
  have h₂₀ : st.reg 20 = sum := h20
  have hp := alloc.address (used_contains hu hv)
  change u*l.teams+v+l.used < 2^w at hp
  have hs : v+1 < 2^w := (show v+1 ≤ l.teams from hv).trans_lt alloc.teamsFit
  have safe : legTail.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [legTail, Code.block, pairAddress, Code.fixedSafe,
      Code.fixedEval, Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp,
      h₂₁,h₂₂,h3,h10,h1]
    omega
  apply (legTail.runFixed pub macros s m safe).mono le_rfl
  intro z hz
  rw [hz]
  constructor
  · intro j hj
    have h₂₅ : j ≠ 25 := fun he => by subst j; norm_num at hj
    have h₂₂' : j ≠ 22 := fun he => by subst j; norm_num at hj
    simpa (config := {decide := true}) only [legTail, Code.block, pairAddress, Code.fixedEval, Code.evalNat,
      Function.update_of_ne h₂₅, Function.update_of_ne h₂₂'] using h j hj
  · change (legTail.fixedEval (readings pub) st).reg 21 = _ ∧
      (legTail.fixedEval (readings pub) st).reg 22 = _ ∧ (legTail.fixedEval (readings pub) st).mem = _
    simp (config := {decide := true}) [legTail, Code.block, pairAddress, pairIndex, Code.fixedEval,
      Code.evalNat, addressOp, h₂₁,h₂₂,h₂₀,h3,h10,h1,st]
    rfl

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAOffsetLoops
section
/-! # Iterating the partner-prefix calculation over all three team coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The single-partner instruction fragment returns the next prefix and cursor and
writes precisely the prefix at the current triple address. -/
def PartnerKernel {w : ℕ} (l : TableLayout) (row : ℕ → TableRow)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) : Prop :=
  ∀ (u v j : ℕ), u < l.teams → v < l.teams → j < l.teams → ∀ (s : Bank w) (m : Memory w),
    l.ready (.ofWords s m) → (∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i) →
    readings s 21 = u → readings s 22 = v → readings s 23 = j →
    readings s 20 = l.legPrefix row u v j →
    BoundedRun pub macros tabulatePartner s m tabulatePartner.slots (fun z =>
      l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v ∧ z.reg 23 = j+1 ∧
        z.reg 20 = l.legPrefix row u v (j+1) ∧
        z.mem = Function.update (readings m) (tripleIndex l.offsets l.teams u v j) (l.legPrefix row u v j))

variable {w : ℕ} {l : TableLayout} {row : ℕ → TableRow} {old : ℕ → ℕ}
  {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private def Inner (l : TableLayout) (row : ℕ → TableRow) (old : ℕ → ℕ) (u v j : ℕ) (z : NatState) : Prop :=
  l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v ∧ z.reg 23 = j ∧ z.reg 20 = l.legPrefix row u v j ∧
    OffsetMemory l row old z.mem ((u*l.teams+v)*l.teams+j) (u*l.teams+v)

private def Middle (l : TableLayout) (row : ℕ → TableRow) (old : ℕ → ℕ) (u v : ℕ) (z : NatState) : Prop :=
  l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v ∧
    OffsetMemory l row old z.mem ((u*l.teams+v)*l.teams) (u*l.teams+v)

private def Outer (l : TableLayout) (row : ℕ → TableRow) (old : ℕ → ℕ) (u : ℕ) (z : NatState) : Prop :=
  l.ready z ∧ z.reg 21 = u ∧ OffsetMemory l row old z.mem (u*l.teams*l.teams) (u*l.teams)

private theorem inner_run (ha : l.Allocated w)
    (hwidth : ∀ i < l.teams^2, old (l.widths+i) = l.pairWidth row l.count i)
    (step : PartnerKernel l row pub macros) {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams)
    (s : Bank w) (m : Memory w) (h : Inner l row old u v 0 (.ofWords s m)) :
    BoundedRun pub macros (.whileLt 23 3 tabulatePartner) s m
      (l.teams*(tabulatePartner.slots+1)+1) (Inner l row old u v l.teams) := by
  have inc (j : ℕ) (hj : j < l.teams) (t : Bank w) (mt : Memory w)
      (inv : Inner l row old u v j (.ofWords t mt)) :
      BoundedRun pub macros tabulatePartner t mt tabulatePartner.slots (Inner l row old u v (j+1)) := by
    obtain ⟨hr,hr21,hr22,hr23,hr20,hm⟩ := inv
    have hw i hi := (hm.width ha hi).trans (hwidth i hi)
    apply (step u v j hu hv hj t mt hr hw hr21 hr22 hr23 hr20).mono le_rfl
    rintro z ⟨hready,h21,h22,h23,h20,hmem⟩
    refine ⟨hready,h21,h22,h23,h20,?_⟩
    rw [hmem]
    simpa only [NatState.ofWords, Nat.add_assoc] using hm.store_front hu hv hj ha
  exact run_counted_loop pub macros 23 3 _ l.teams tabulatePartner.slots (Inner l row old u v)
    (fun _ _ hi => ⟨hi.2.2.2.1, hi.1 3 (by decide)⟩) inc 0 (Nat.zero_le _) s m h

/-- Time allowance for processing one oriented pair of teams, including both loop resets. -/
def legCost (R : ℕ) := 1+(1+((R*(tabulatePartner.slots+1)+1)+legTail.slots))

private theorem leg_run (ha : l.Allocated w)
    (hwidth : ∀ i < l.teams^2, old (l.widths+i) = l.pairWidth row l.count i)
    (step : PartnerKernel l row pub macros) {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams)
    (s : Bank w) (m : Memory w) (h : Middle l row old u v (.ofWords s m)) :
    BoundedRun pub macros tabulateLeg s m (legCost l.teams) (Middle l row old u (v+1)) := by
  obtain ⟨hr,h21,h22,hm⟩ := h
  apply (reset_cursor pub macros 20 (by decide) s m hr).seq
  rintro t mt ⟨hr',h20,p₁,m₁⟩
  apply (reset_cursor pub macros 23 (by decide) t mt hr').seq
  rintro t' mt' ⟨hr'',h23,p₂,m₂⟩
  have i21 := (p₂ 21 (by decide)).trans ((p₁ 21 (by decide)).trans h21)
  have i22 := (p₂ 22 (by decide)).trans ((p₁ 22 (by decide)).trans h22)
  have start : Inner l row old u v 0 (.ofWords t' mt') := by
    refine ⟨hr'',i21,i22,h23,?_,?_⟩
    · simpa [TableLayout.legPrefix] using (p₂ 20 (by decide)).trans h20
    · change OffsetMemory l row old (readings mt') _ _
      change readings mt' = readings mt at m₂
      change readings mt = readings m at m₁
      rw [Nat.add_zero, m₂, m₁]
      exact hm
  apply (inner_run ha hwidth step hu hv t' mt' start).seq
  rintro t₁ m₃ ⟨hr₁,h₂₁,h₂₂,_,h₂₀,hm₁⟩
  apply (legTail_image pub macros t₁ m₃ hr₁ ha hu hv h₂₁ h₂₂ h₂₀).mono le_rfl
  rintro z ⟨hrz,rz21,rz22,mz⟩
  refine ⟨hrz,rz21,rz22,?_⟩
  rw [mz, ← Nat.add_assoc, Nat.add_mul, Nat.one_mul]
  exact hm₁.store_total hu hv ha

private def oneEndpoint : Code := .block [.copy 22 0, .whileLt 22 3 tabulateLeg, .binary .add 21 21 1]

/-- Tick allowance for completing all relays of one endpoint. -/
def endpointCost (R : ℕ) := 1+((R*(legCost R+1)+1)+1)

private theorem endpoint_run (ha : l.Allocated w)
    (hwidth : ∀ i < l.teams^2, old (l.widths+i) = l.pairWidth row l.count i)
    (step : PartnerKernel l row pub macros) {u : ℕ} (hu : u < l.teams)
    (s : Bank w) (m : Memory w) (h : Outer l row old u (.ofWords s m)) :
    BoundedRun pub macros oneEndpoint s m (endpointCost l.teams) (Outer l row old (u+1)) := by
  obtain ⟨hr,h21,hm⟩ := h
  apply (reset_cursor pub macros 22 (by decide) s m hr).seq
  rintro t mt ⟨hr',h22,p₁,m₁⟩
  have start : Middle l row old u 0 (.ofWords t mt) := by
    refine ⟨hr', (p₁ 21 (by decide)).trans h21, h22, ?_⟩
    change OffsetMemory l row old (readings mt) _ _
    change readings mt = readings m at m₁
    rw [m₁]
    simpa only [Nat.add_zero,NatState.ofWords] using hm
  have loop := run_counted_loop pub macros 22 3 tabulateLeg l.teams (legCost l.teams)
    (Middle l row old u) (fun _ _ z => ⟨z.2.2.1,z.1 3 (by decide)⟩)
    (fun _ hv _ _ z => leg_run ha hwidth step hu hv _ _ z) 0 (Nat.zero_le _) t mt start
  apply loop.seq
  rintro t' mt' ⟨hr'',h₂₁,_,hm'⟩
  apply (advance_cursor pub macros 21 (by decide) t' mt' u hr'' h₂₁
    (lt_of_le_of_lt (show u+1 ≤ l.teams from hu) ha.teamsFit)).mono le_rfl
  rintro z ⟨hrz,rz,_,mz⟩
  refine ⟨hrz,rz,?_⟩
  rw [mz,Nat.add_mul,Nat.one_mul]
  exact hm'

/-- End-to-end native iteration of the certified one-partner instruction block,
with both output tables complete and all other words preserved. -/
theorem offsetPass_of_partnerKernel (s : Bank w) (m : Memory w) (ha : l.Allocated w)
    (hready : l.ready (.ofWords s m))
    (hwidth : ∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i)
    (step : PartnerKernel l row pub macros) :
    BoundedRun pub macros offsetPass s m (128*(l.teams+1)^3) (fun z =>
      l.ready z ∧ (∀ u < l.teams, ∀ v < l.teams, ∀ j < l.teams,
        z.mem (tripleIndex l.offsets l.teams u v j) = l.legPrefix row u v j) ∧
      (∀ u < l.teams, ∀ v < l.teams,
        z.mem (pairIndex l.used l.teams u v) = l.legPrefix row u v l.teams) ∧
      ∀ i, ¬l.contains .offsets i → ¬l.contains .used i → z.mem i = readings m i) := by
  let old := readings m
  have r := (reset_cursor pub macros 21 (by decide) s m hready).seq (Q := Outer l row old l.teams)
    (b := Code.whileLt 21 3 oneEndpoint) (t := l.teams*(endpointCost l.teams+1)+1) (by
      rintro t mt ⟨hr,h21,_,hm⟩
      have start : Outer l row old 0 (.ofWords t mt) := by
        refine ⟨hr,h21,?_⟩
        change OffsetMemory l row old (readings mt) _ _
        change readings mt = readings m at hm
        simpa [hm,old] using (OffsetMemory.empty (l := l) (row := row) (old := readings m))
      exact run_counted_loop pub macros 21 3 oneEndpoint l.teams (endpointCost l.teams)
        (Outer l row old) (fun _ _ z => ⟨z.2.1,z.1 3 (by decide)⟩)
        (fun _ hu _ _ z => endpoint_run ha hwidth step hu _ _ z) 0 (Nat.zero_le _) t mt start)
  apply r.mono
  · have hp : tabulatePartner.slots ≤ 100 := by decide
    have ht : legTail.slots ≤ 10 := by decide
    dsimp only [endpointCost,legCost]
    nlinarith only [Nat.mul_le_mul_left (l.teams^3) hp, Nat.mul_le_mul_left (l.teams^2) ht]
  · rintro z ⟨hr,_,hm⟩
    refine ⟨hr,fun u hu v hv j hj => hm.front u hu v hv j hj ?_,
      fun u hu v hv => hm.total u hu v hv ?_,hm.other⟩
    · simpa [pow_succ] using tripleKey_bound hu hv hj
    · simpa [pow_two] using pairKey_bound hu hv

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISARelayLoops
section
/-! # The triangular enumeration of the physical relay program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM Finset

/-- Registers and memory retained between adjacent endpoint pairs. -/
def RelayState (l : TableLayout) (mem : ℕ → ℕ) (relay u : ℕ) (z : NatState) : Prop :=
  l.ready z ∧ z.mem = mem ∧ z.reg 21 = u ∧ z.reg 22 = relay

/-- The positive natural length used for each local quotient loop is computed
by the fixed scheduler code on the caller's own public width table. -/
def RelayLengthRuns {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (l : TableLayout)
    (mem : ℕ → ℕ) (relay : ℕ) (len : ℕ → ℕ → ℕ) : Prop :=
  ∀ u < l.teams, ∀ y < l.teams, ∀ s m, RelayState l mem relay u (.ofWords s m) → readings s 23 = y →
    BoundedRun pub macros scheduledLengthWord s m scheduledLengthWord.slots
      (fun z => RelayState l mem relay u z ∧ z.reg 23 = y ∧ z.reg 28 = len u y)

/-- Cost of one iteration at a pair of endpoints. -/
def relayPairCost (n : ℕ) : ℕ := scheduledLengthWord.slots + (n * (relayBody.slots+1) + 2) + 1

/-- Cost of processing all upper-triangular pairs with the same first endpoint. -/
def relayRowCost (R : ℕ) (len : ℕ → ℕ → ℕ) (u : ℕ) : ℕ :=
  1 + ((∑ y ∈ Ico (u+1) R, (relayPairCost (len u y) + 1)) + 1) + 1

/-- Physical trace allowance including setup, both endpoint counters, all loop
guards and the actual quotient comparisons. -/
def relayCheckCost (R : ℕ) (len : ℕ → ℕ → ℕ) : ℕ :=
  tableSetup.slots + 4 + 1 + ((∑ u ∈ Ico 0 R, (relayRowCost R len u + 1)) + 1)

/-- Occupied physical leg words of every unordered pair agree at this relay. -/
def RelayChecks (R : ℕ) (len : ℕ → ℕ → ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) (v : ℕ) : Prop :=
  ∀ u < R, ∀ y, u < y → y < R → ∀ q < len u y, RelayWordAgrees pub mem u v y q

/-- Space for the two addresses actually accessed at each occupied quotient. -/
def RelayRooms (w R : ℕ) (len : ℕ → ℕ → ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) (v : ℕ) : Prop :=
  ∀ u < R, ∀ y, u < y → y < R → ∀ q < len u y,
    LegRoom w pub mem u v y q ∧ LegRoom w pub mem y v u q

private def pairCheck : Code := .block [scheduledLengthWord,compareRelayPositions,.binary .add 23 23 1]
private def rowCheck : Code := .block [.binary .add 23 21 1,.whileLt 23 3 pairCheck,.binary .add 21 21 1]

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    {l : TableLayout} (al : l.Allocated w) {mem : ℕ → ℕ} {v : ℕ} {len : ℕ → ℕ → ℕ}
    (lengths : RelayLengthRuns pub macros l mem v len) (room : RelayRooms w l.teams len (readings pub) mem v)

include al lengths room

private theorem pair_test {u y : ℕ} (hu : u < l.teams) (hy : y < l.teams) (huy : u < y)
    (s : Bank w) (m : Memory w) (h : RelayState l mem v u (.ofWords s m)) (cur : readings s 23 = y) :
    TestRun pub macros pairCheck s m (relayPairCost (len u y))
      (∀ q < len u y, RelayWordAgrees (readings pub) mem u v y q)
      (fun z => RelayState l mem v u z ∧ z.reg 23 = y+1) := by
  let Q z := RelayState l mem v u z ∧ z.reg 23 = y ∧ z.reg 28 = len u y
  have first := (lengths u hu y hy s m h cur).asTest (by decide)
  have next (t : Bank w) (mt : Memory w) (hs : Q (.ofWords t mt)) := by
    have r21 : (t 21).val = u := hs.1.2.2.1
    have r22 : (t 22).val = v := hs.1.2.2.2
    have r23 : (t 23).val = y := hs.2.1
    have r28 : (t 28).val = len u y := hs.2.2
    have mm : readings mt = mem := hs.1.2.1
    have fit : ∀ q < (t 28).val,
        LegRoom w (readings pub) (readings mt) (t 21).val (t 22).val (t 23).val q ∧
        LegRoom w (readings pub) (readings mt) (t 23).val (t 22).val (t 21).val q := by
      rw [r21,r22,r23,r28,mm]; exact room u hu y huy hy
    have test := compareRelayPositions_test pub macros t mt (hs.1.1 0 (by decide))
      (hs.1.1 1 (by decide)) (hs.1.1 2 (by decide)) fit
    refine test.mono (cost' := len u y * (relayBody.slots+1)+2)
      (ok' := ∀ q < len u y, RelayWordAgrees (readings pub) mem u v y q)
      (Q := fun z => RelayState l mem v u z ∧ z.reg 23 = y) (by rw [r28]) (by rw [r28,r21,r22,r23,mm]) ?_
    intro z hz
    have unchanged (i : Reg) (hi : i.val ≤ 12) : z.reg i = readings t i := by
      apply hz.keep i (by omega) <;> rintro rfl <;> norm_num at hi
    exact ⟨⟨fun i hi => (unchanged i hi).trans (hs.1.1 i hi), hz.memory.trans mm,
      (hz.keep 21 (by decide) (by decide) (by decide) (by decide)).trans r21,
      (hz.keep 22 (by decide) (by decide) (by decide) (by decide)).trans r22⟩,
      (hz.keep 23 (by decide) (by decide) (by decide) (by decide)).trans r23⟩
  have inc (t : Bank w) (mt : Memory w) (hs : RelayState l mem v u (.ofWords t mt) ∧ readings t 23 = y) := by
    have step := (advance_cursor pub macros 23 (by decide) t mt y hs.1.1 hs.2 (Nat.lt_of_le_of_lt hy al.teamsFit)).asTest rfl
    refine step.mono (Q := fun z => RelayState l mem v u z ∧ z.reg 23 = y+1) le_rfl Iff.rfl ?_
    rintro z ⟨ready,cur,kept,hm⟩
    exact ⟨⟨ready,hm.trans hs.1.2.1,(kept 21 (by decide)).trans hs.1.2.2.1,
      (kept 22 (by decide)).trans hs.1.2.2.2⟩,cur⟩
  apply (first.seq fun t mt hp => (next t mt hp).seq inc).mono
  · simp [relayPairCost, Nat.add_assoc]
  · simp
  · exact fun _ hp => hp

private theorem row_test {u : ℕ} (hu : u < l.teams) (s : Bank w) (m : Memory w)
    (h : RelayState l mem v u (.ofWords s m)) :
    TestRun pub macros rowCheck s m (relayRowCost l.teams len u)
      (∀ y, u < y → y < l.teams → ∀ q < len u y, RelayWordAgrees (readings pub) mem u v y q)
      (RelayState l mem v (u+1)) := by
  let I (i : ℕ) (z : NatState) := (RelayState l mem v u z ∧ z.reg 23 = i) ∧ u < i
  let a := Code.binary .add 23 21 1
  have r21 : readings s 21 = u := h.2.2.1
  have r1 : readings s 1 = 1 := h.1 1 (by decide)
  have safe : a.safeReadOnly w (readings pub) (readings m) (readings s) := by
    change readings s 21 + readings s 1 < 2^w
    rw [r21,r1]; exact Nat.lt_of_le_of_lt hu al.teamsFit
  obtain ⟨es,t,run,cap,vals⟩ := a.runReadOnly pub macros m s safe
  have first : BoundedRun pub macros a s m 1 (I (u+1)) := by
    have out := congrFun vals
    have keep (j : Reg) (hj : j ≠ 23) : readings t j = readings s j := by
      simpa [a,Code.evalNat,hj] using out j
    refine ⟨es,t,m,run,cap,⟨⟨⟨fun j hj => (keep j (by rintro rfl; norm_num at hj)).trans (h.1 j hj),
      h.2.1,(keep 21 (by decide)).trans r21,(keep 22 (by decide)).trans h.2.2.2⟩,?_⟩,Nat.lt_succ_self _⟩⟩
    change readings t 23 = u+1
    simpa [a,Code.evalNat,addressOp,r21,r1] using out 23
  have loop (z : Bank w) (mz : Memory w) (init : I (u+1) (.ofWords z mz)) :=
    test_counted_loop 23 3 pairCheck l.teams (fun j => relayPairCost (len u j))
      (fun j => ∀ q < len u j, RelayWordAgrees (readings pub) mem u v j q) I
      (fun _ _ hz => ⟨hz.1.2,hz.1.1.1 3 (by decide)⟩)
      (fun i hi z mz hz => (pair_test pub macros al lengths room hu hi hz.2 z mz hz.1.1 hz.1.2).mono le_rfl Iff.rfl
        (fun _ h => ⟨h,Nat.lt_succ_of_lt hz.2⟩))
      (u+1) hu z mz init
  have inc (z : Bank w) (mz : Memory w) (hz : I l.teams (.ofWords z mz)) := by
    have step := (advance_cursor pub macros 21 (by decide) z mz u hz.1.1.1 hz.1.1.2.2.1
      (Nat.lt_of_le_of_lt hu al.teamsFit)).asTest rfl
    refine step.mono (Q := RelayState l mem v (u+1)) le_rfl Iff.rfl ?_
    rintro t ⟨ready,cur,kept,hm⟩
    exact ⟨ready,hm.trans hz.1.1.2.1,cur,(kept 22 (by decide)).trans hz.1.1.2.2.2⟩
  apply ((first.asTest rfl).seq fun z mz hz => (loop z mz hz).seq inc).mono
  · simp [relayRowCost, Nat.add_assoc]
  · simp
  · exact fun _ hp => hp

omit lengths room in
private theorem actualLengths (row : ℕ → TableRow) (fit : l.RowsFit w row) (hv : v < l.teams)
    (widths : ∀ i < l.teams^2, mem (l.widths+i) = l.pairWidth row l.count i) :
    RelayLengthRuns pub macros l mem v (fun u y => l.partnerLength row u v y) := by
  intro u hu y hy s m h cur
  have hm : readings m = mem := h.2.1
  obtain ⟨es,t,r,cap,ready,val,kept⟩ := scheduledLengthWord_run l row pub macros s m al fit h.1
    hu hv hy h.2.2.1 h.2.2.2 cur (by rwa [hm])
  exact ⟨es,t,m,r,cap,⟨ready,hm,(kept 21 (by decide)).trans h.2.2.1,
    (kept 22 (by decide)).trans h.2.2.2⟩,(kept 23 (by decide)).trans cur,val⟩

omit lengths room in
/-- The whole native relay test accepts exactly the physical comparisons for
all upper-triangular pairs. Its actual word-sized inner length is computed
from the real width array, before inspecting the two legs. -/
theorem checkRelays_test (row : ℕ → TableRow) (s : Bank w) (m : Memory w)
    (fit : l.RowsFit w row) (base : (pub 0).val = l.frame) (fields : l.frameFields (readings m))
    (localTeam : frameField (readings pub) (readings m) 0 = v) (hv : v < l.teams)
    (widths : ∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i)
    (space : RelayRooms w l.teams (fun u y => l.partnerLength row u v y) (readings pub) (readings m) v) :
    let len := fun u y => l.partnerLength row u v y
    TestRun pub macros checkRelays s m (relayCheckCost l.teams len)
      (RelayChecks l.teams len (readings pub) (readings m) v) (RelayState l (readings m) v l.teams) := by
  let len := fun u y => l.partnerLength row u v y
  have length := actualLengths pub macros al row fit hv widths
  let I := RelayState l (readings m) v
  have setup := (run_tableSetup pub macros s m l al base fields).asTest (by decide)
  have frame (t : Bank w) (mt : Memory w) (hp : l.ready (.ofWords t mt) ∧ readings mt = readings m) :
      BoundedRun pub macros (readFrame 22 62 63 0) t mt 4
        (fun z => l.ready z ∧ z.mem = readings m ∧ z.reg 22 = v) := by
    have hs : (readFrame 22 62 63 0).safeReadOnly w (readings pub) (readings mt) (readings t) := by
      have hb := (pub 0).isLt
      simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
        addressOpFits,readings,hb]
    obtain ⟨es,z,r,cap,out⟩ := (readFrame 22 62 63 0).runReadOnly pub macros mt t hs
    refine ⟨es,z,mt,r,cap,fun j hj => (congrFun out j).trans
      (((readFrame 22 62 63 0).evalNat_protected _ _ _ (lo := 13) (by decide) j (by omega)).trans
        (hp.1 j hj)),hp.2,?_⟩
    change readings z 22 = v
    rw [out,readFrameFixed,Function.update_self,hp.2]
    exact localTeam
  have init (t : Bank w) (mt : Memory w)
      (hp : l.ready (.ofWords t mt) ∧ readings mt = readings m ∧ readings t 22 = v) :
      BoundedRun pub macros (.copy 21 0) t mt 1 (I 0) := by
    apply (reset_cursor pub macros 21 (by decide) t mt hp.1).mono le_rfl
    rintro z ⟨ready,cur,kept,mm⟩
    exact ⟨ready,mm.trans hp.2.1,cur,(kept 22 (by decide)).trans hp.2.2⟩
  have loop (t : Bank w) (mt : Memory w) (hp : I 0 (.ofWords t mt)) :=
    test_counted_loop 21 3 rowCheck l.teams (relayRowCost l.teams len)
      (fun u => ∀ y, u < y → y < l.teams → ∀ q < len u y, RelayWordAgrees (readings pub) (readings m) u v y q)
      I (fun _ _ hz => ⟨hz.2.2.1,hz.1 3 (by decide)⟩)
      (fun i hi t mt hz => row_test pub macros al length space hi t mt hz)
      0 (Nat.zero_le _) t mt hp
  apply (setup.seq fun t mt hz => ((frame t mt hz).asTest (by decide)).seq fun z mz hz' =>
    ((init z mz hz').asTest rfl).seq loop).mono
  · simp [relayCheckCost,Nat.add_assoc,len]
    omega
  · simp [RelayChecks,len]
  · exact fun _ hp => hp

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAOffsetPass
section
/-! # Certified native construction of the complete partner-offset table

The body computes the row-major address, stores the current prefix, executes
the scheduled-length quotient, checks the next prefix, and advances the cursor.
The three counted loops then construct the two output tables in cubic time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {l : TableLayout} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

private theorem triple_calc (s : Bank w) (m : Memory w) (h : l.ready (.ofWords s m))
    (al : l.Allocated w) {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams) (hj : j < l.teams)
    (h21 : readings s 21 = u) (h22 : readings s 22 = v) (h23 : readings s 23 = j) :
    BoundedRun pub macros (tripleAddress 24 21 22 23 3 9) s m (tripleAddress 24 21 22 23 3 9).slots
      (fun z => z.reg 24 = tripleIndex l.offsets l.teams u v j ∧
        (∀ i : Reg, i.val < 24 → z.reg i = readings s i) ∧ z.mem = readings m) := by
  let c := tripleAddress 24 21 22 23 3 9
  have h3 : readings s 3 = l.teams := h 3 (by decide)
  have h9 : readings s 9 = l.offsets := h 9 (by decide)
  have hbound := al.address (offset_contains hu hv hj)
  change (u*l.teams+v)*l.teams+j+l.offsets < 2^w at hbound
  have hsquare : u*l.teams+v < 2^w := (pairKey_bound hu hv).trans al.square
  have safe : c.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [c, tripleAddress, Code.block, Code.evalNat, Code.safeReadOnly,
      addressOpFits, addressOp, h3,h9,h21,h22,h23]
    omega
  obtain ⟨es,t,r,ht,he⟩ := c.runReadOnly pub macros m s safe
  refine ⟨es,t,m,r,ht,?_,fun i hi => (congrFun he i).trans (c.evalNat_protected _ _ _
    (lo := 24) (by decide) i hi),rfl⟩
  change readings t 24 = _
  rw [he]
  simp (config := {decide := true}) [c,tripleAddress,tripleIndex,Code.block,Code.evalNat,addressOp,
    h3,h9,h21,h22,h23]

private def partnerTail : Code := .block [
  .binary .add 29 20 28, .ifLt 29 20 .reject .nop, .copy 20 29, .binary .add 23 23 1]

private theorem partnerTail_run (s : Bank w) (m : Memory w) (h : l.ready (.ofWords s m))
    {u v j pre len : ℕ} (hj : j < l.teams) (al : l.Allocated w)
    (h20 : readings s 20 = pre) (h21 : readings s 21 = u) (h22 : readings s 22 = v)
    (h23 : readings s 23 = j) (h28 : readings s 28 = len) (hfits : pre+len < 2^w) :
    BoundedRun pub macros partnerTail s m partnerTail.slots (fun z =>
      l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v ∧ z.reg 23 = j+1 ∧ z.reg 20 = pre+len ∧
        z.mem = readings m) := by
  have h1 : readings s 1 = 1 := h 1 (by decide)
  have hfitj := lt_of_le_of_lt (show j+1 ≤ l.teams from hj) al.teamsFit
  have safe : partnerTail.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [partnerTail,Code.block,Code.safeReadOnly,Code.evalNat,
      addressOpFits,addressOp,h20,h23,h28,h1,hfits,hfitj]
  obtain ⟨es,t,r,ht,he⟩ := partnerTail.runReadOnly pub macros m s safe
  refine ⟨es,t,m,r,ht,?_,?_,?_,?_,?_,rfl⟩
  · intro i hi
    exact (congrFun he i).trans ((partnerTail.evalNat_protected _ _ _
      (lo := 13) (by decide) i (by omega)).trans (h i hi))
  all_goals change readings t _ = _
  all_goals rw [he]
  all_goals simp (config := {decide := true}) [partnerTail,Code.block,Code.evalNat,addressOp,
    h20,h21,h22,h23,h28,h1]

/-- The exact native triple-address store and prefix update for one partner. -/
theorem tabulatePartner_kernel (row : ℕ → TableRow) (al : l.Allocated w) (fit : l.RowsFit w row) :
    PartnerKernel l row pub macros := by
  intro u v j hu hv hj s m h hw h21 h22 h23 h20
  let off := tripleIndex l.offsets l.teams u v j
  let pre := l.legPrefix row u v j
  let len := l.partnerLength row u v j
  have hn : l.legPrefix row u v (j+1) = pre+len := Finset.sum_range_succ ..
  have hfit : pre+len < 2^w := by
    rw [← hn]
    exact ((l.legPrefix_mono row u v hj).trans (l.legPrefix_le_sum row hu v)).trans_lt fit.widths
  apply (triple_calc pub macros s m h al hu hv hj h21 h22 h23).seq
  rintro t mt ⟨haddr,hkeep,hm⟩
  change readings t 24 = off at haddr
  change readings mt = readings m at hm
  have hr : l.ready (.ofWords t mt) := fun i hi => (hkeep i (by omega)).trans (h i hi)
  have t21 := (hkeep 21 (by decide)).trans h21
  have t22 := (hkeep 22 (by decide)).trans h22
  have t23 := (hkeep 23 (by decide)).trans h23
  have t20 := (hkeep 20 (by decide)).trans h20
  change readings t 20 = pre at t20
  apply ((Code.store 24 20).runFixed pub macros t mt trivial).seq
  intro t' mt' he
  have bank : readings t' = readings t := congrArg NatState.reg he
  have mem : readings mt' = Function.update (readings m) off pre := by
    have hmem := congrArg NatState.mem he
    change readings mt' = Function.update (readings mt) (readings t 24) (readings t 20) at hmem
    exact hmem.trans (by rw [hm,haddr,t20])
  have hw' (i : ℕ) (hi : i < l.teams^2) : readings mt' (l.widths+i) = l.pairWidth row l.count i := by
    have hne : l.widths+i ≠ off := fun eq => al.separate .offsets .widths off (by decide)
      (offset_contains hu hv hj) (eq ▸ l.contains_offset (a := .widths) hi)
    rw [mem, Function.update_of_ne hne, hw i hi]
  have hr' : l.ready (.ofWords t' mt') := fun i hi => (congrFun bank i).trans (hr i hi)
  obtain ⟨es,t'',r,cost,hr'',hlen,keep⟩ := scheduledLengthWord_run l row pub macros t' mt'
    al fit hr' hu hv hj ((congrFun bank 21).trans t21) ((congrFun bank 22).trans t22)
    ((congrFun bank 23).trans t23) hw'
  obtain ⟨fs,z,mz,tail,tc,hrz,rz21,rz22,rz23,rz20,mz'⟩ :=
    partnerTail_run pub macros t'' mt' hr'' hj al
      ((keep 20 (by decide)).trans ((congrFun bank 20).trans t20))
      ((keep 21 (by decide)).trans ((congrFun bank 21).trans t21))
      ((keep 22 (by decide)).trans ((congrFun bank 22).trans t22))
      ((keep 23 (by decide)).trans ((congrFun bank 23).trans t23)) hlen hfit
  refine ⟨_,z,mz,r.seq tail,?_,hrz,rz21,rz22,rz23,rz20.trans hn.symm,mz'.trans mem⟩
  exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost tc)

/-- The native offset pass computes all partner prefixes and oriented totals in
at most `128*(teams+1)^3` ticks, preserving every address outside the two arrays. -/
theorem offsetPass_image (l : TableLayout) (row : ℕ → TableRow) (s : Bank w) (m : Memory w)
    (al : l.Allocated w) (fit : l.RowsFit w row) (hr : l.ready (.ofWords s m))
    (hw : ∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i) :
    BoundedRun pub macros offsetPass s m (128*(l.teams+1)^3) (fun z =>
      l.ready z ∧ (∀ u < l.teams, ∀ v < l.teams, ∀ j < l.teams,
        z.mem (tripleIndex l.offsets l.teams u v j) = l.legPrefix row u v j) ∧
      (∀ u < l.teams, ∀ v < l.teams,
        z.mem (pairIndex l.used l.teams u v) = l.legPrefix row u v l.teams) ∧
      ∀ i, ¬l.contains .offsets i → ¬l.contains .used i → z.mem i = readings m i) :=
  offsetPass_of_partnerKernel s m al hr hw (tabulatePartner_kernel pub macros row al fit)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISARelayModel
section
/-!
# Typed meaning and cost of the physical relay checks

The scheduled word loops only visit the increasing half of the endpoint-pair
matrix. They check both copies of every typed hop routed through this team.
The number of occupied iterations is bounded by the exterior demand budget
plus the incomplete rounds for all endpoint pairs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- Either orientation of a pair checks the same Boolean agreement. -/
theorem RelayWordAgrees.swap {pub : Arg → ℕ} {mem : ℕ → ℕ} {u v y q : ℕ}
    (h : RelayWordAgrees pub mem u v y q) : RelayWordAgrees pub mem y v u q :=
  ⟨h.1.symm,h.1 ▸ h.2⟩

/-- The scheduler's increasing endpoint traversal checks exactly the two physical
legs for each hop of the unordered demand list. -/
theorem relayChecks_iff_hops (l : TableLayout) (row : ℕ → TableRow) (hR : 2 < l.teams)
    (v : Fin l.teams) (pub : Arg → ℕ) (mem : ℕ → ℕ) :
    RelayChecks l.teams (fun u j ↦ l.partnerLength row u v j) pub mem v ↔
      ∀ (u : Fin l.teams) (p : Routing.Hop hR (l.widthMatrix row) u v),
        RelayWordAgrees pub mem u v p.1 (p.2.val / (l.teams-2)) := by
  constructor
  · intro checks u p
    have ordered (x : Fin l.teams) (h : Routing.Hop hR (l.widthMatrix row) x v)
        (hx : x < h.1) : RelayWordAgrees pub mem x v h.1 (h.2.val / (l.teams-2)) := by
      apply checks x x.isLt h.1 hx h.1.isLt
      change h.2.val / (l.teams-2) < l.partnerLength row x v h.1
      rw [l.partnerLength_eq row x v h.1, ← Routing.ordinalEquiv_val hR x h.1 v _ h.2]
      exact (Routing.ordinalEquiv hR x h.1 v _ h.2).isLt
    rcases lt_trichotomy u p.1 with hl | he | hg
    · exact ordered u p hl
    · have hp := p.2.property
      simp only [Routing.pairBits, dite_eq_right (not_ne_iff.mpr he), notMem_empty] at hp
    · exact (ordered p.1 (Routing.otherHop hR (l.widthMatrix row) p) hg).swap
  · intro checks x hx y hxy hy q hq
    let u : Fin l.teams := ⟨x,hx⟩
    let j : Fin l.teams := ⟨y,hy⟩
    let e := Routing.ordinalEquiv hR u j v (Routing.demand (l.widthMatrix row) u j)
    let k : Fin (Routing.scheduledLength u j v (Routing.demand (l.widthMatrix row) u j)) :=
      ⟨q,(l.partnerLength_eq row u v j) ▸ hq⟩
    let p := e.symm k
    have eq := Routing.ordinalEquiv_val hR u j v _ p
    change (e (e.symm k)).val = p.val / (l.teams-2) at eq
    rw [e.apply_symm_apply] at eq
    change q = p.val / (l.teams-2) at eq
    rw [eq]
    exact checks u ⟨j,p⟩

/-- At a fixed relay the total number of occupied inner iterations is at most
the exterior budget plus one incomplete round per endpoint pair. -/
theorem relayIterations_le (l : TableLayout) (row : ℕ → TableRow) (hR : 2 < l.teams)
    (v : Fin l.teams) (X : ℕ)
    (budget : ∀ u, ∑ j, Routing.demand (l.widthMatrix row) u j ≤ X / 64) :
    ∑ u ∈ Ico 0 l.teams, ∑ j ∈ Ico (u+1) l.teams, l.partnerLength row u v j ≤ X+l.teams^2 := by
  have one (u : Fin l.teams) :
      ∑ j ∈ Ico (u.val+1) l.teams, l.partnerLength row u v j ≤ X/(64*(l.teams-2))+l.teams := by
    calc
      _ ≤ ∑ j ∈ range l.teams, l.partnerLength row u v j := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun j hj ↦ mem_range.mpr (mem_Ico.mp hj).2
        · exact fun _ _ _ ↦ Nat.zero_le _
      _ = Routing.legLoad hR (l.widthMatrix row) u v := l.legPrefix_eq_legLoad row hR u v
      _ ≤ X/(64*(l.teams-2))+l.teams := by
        rw [← Nat.div_div_eq_div_mul]
        exact (Routing.legLoad_le hR _ u v).trans (Nat.add_le_add_right
          (Nat.div_le_div_right (budget u)) _)
  have denom : l.teams ≤ 64*(l.teams-2) := by omega
  have prod : l.teams * (X/(64*(l.teams-2))) ≤ X :=
    (Nat.mul_le_mul_right _ denom).trans (Nat.mul_div_le X _)
  calc
    _ = ∑ u : Fin l.teams, ∑ j ∈ Ico (u.val+1) l.teams, l.partnerLength row u v j := by
      rw [Nat.Ico_zero_eq_range]
      exact (Fin.sum_univ_eq_sum_range (fun u ↦ ∑ j ∈ Ico (u+1) l.teams, l.partnerLength row u v j) _).symm
    _ ≤ ∑ _u : Fin l.teams, (X/(64*(l.teams-2))+l.teams) := sum_le_sum fun u _ ↦ one u
    _ = l.teams * (X/(64*(l.teams-2))) + l.teams^2 := by simp [Nat.mul_add,pow_two]
    _ ≤ X+l.teams^2 := Nat.add_le_add_right prod _

/-- A single team's physical relay scan uses O(X+R²) native ticks, including
all zero-length pair scans and all guard ticks. -/
theorem relayCheckCost_le (l : TableLayout) (row : ℕ → TableRow) (hR : 2 < l.teams)
    (v : Fin l.teams) (X : ℕ)
    (budget : ∀ u, ∑ j, Routing.demand (l.widthMatrix row) u j ≤ X/64) :
    relayCheckCost l.teams (fun u j ↦ l.partnerLength row u v j) ≤
      tableSetup.slots+6+l.teams*4+l.teams^2*(scheduledLengthWord.slots+4)+
        (X+l.teams^2)*(relayBody.slots+1) := by
  let len := fun (u j : ℕ) ↦ l.partnerLength row u v j
  let K := scheduledLengthWord.slots+4
  let B := relayBody.slots+1
  have each (u : ℕ) :
      relayRowCost l.teams len u+1 ≤ 4 + l.teams*K +
        (∑ j ∈ Ico (u+1) l.teams, len u j)*B := by
    have eq (j : ℕ) : relayPairCost (len u j)+1 = K+len u j*B := by
      dsimp [relayPairCost,K,B]; omega
    simp only [relayRowCost,eq,sum_add_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_id,←sum_mul]
    have bound := Nat.mul_le_mul_right K (Nat.sub_le l.teams (u+1))
    omega
  have bound := sum_le_sum (s := Ico 0 l.teams) (fun u _ ↦ each u)
  simp only [sum_add_distrib,sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul,Nat.cast_id,←sum_mul] at bound
  have prod := Nat.mul_le_mul_right B (relayIterations_le l row hR v X budget)
  unfold relayCheckCost
  change tableSetup.slots+4+1+((∑ u ∈ Ico 0 l.teams, (relayRowCost l.teams len u+1))+1) ≤
    tableSetup.slots+6+l.teams*4+l.teams^2*K+(X+l.teams^2)*B
  rw [pow_two, Nat.mul_assoc]
  change _ ≤ tableSetup.slots+6+l.teams*4+l.teams*(l.teams*K)+(X+l.teams*l.teams)*B
  rw [pow_two] at prod
  change (∑ u ∈ Ico 0 l.teams, ∑ j ∈ Ico (u+1) l.teams, len u j)*B ≤
    (X+l.teams*l.teams)*B at prod
  simp only [sum_add_distrib,sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul,Nat.cast_id,mul_one]
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionLegTable
section
/-! # Physical address safety from the actual transmission tables

A descriptor's loaded ordinal plus its local index belongs to its unordered
pair's demand. Every quotient inspected by a relay has an original bit on
each of the two incident legs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- The offset and total directories read after scheduling name two completely
addressable intervals, of cubic and square length respectively. -/
theorem TableLayout.Image.directoryFits {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before mem : ℕ → ℕ} (image : l.Image row before mem) (al : l.Allocated w)
    (pub : Arg → ℕ) (hf : pub 0 = l.frame) (loaded : l.frameFields before) :
    frameField pub mem 17 + l.teams^3 ≤ 2^w ∧ frameField pub mem 18 + l.teams^2 ≤ 2^w := by
  have frame (i : ℕ) (hi : i < 21) : frameField pub mem i = before (l.frame+i) := by
    rw [frameField, hf]
    have inside := l.contains_offset (a := .frame) hi
    exact image.outside _ (al.separate .frame .widths _ (by decide) inside)
      (al.separate .frame .ordinals _ (by decide) inside)
      (al.separate .frame .offsets _ (by decide) inside)
      (al.separate .frame .used _ (by decide) inside)
  rw [frame 17 (by decide), frame 18 (by decide), loaded.2.2.2.2.1, loaded.2.2.2.2.2.1]
  exact ⟨al.fits .offsets, al.fits .used⟩

/-- Every actual quotient of a scheduled pair gives two fitted addresses at its
relay, with the opposite endpoint supplying the second hop. -/
private theorem relayQuotientRooms (f : BroadcastFrame) {w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (im : f.At pub mem) (fit : f.Fits w (pub 0)) {width : Fin f.teams → Fin f.teams → ℕ}
    (tab : AddressTables fit.three width pub mem)
    (tripleFit : frameField pub mem 17 + f.teams^3 ≤ 2^w)
    (pairFit : frameField pub mem 18 + f.teams^2 ≤ 2^w)
    (capacity : ∀ u v, f.header + Routing.legLoad fit.three width u v +
      Routing.legLoad fit.three width v u ≤ f.capacity) (u y : Fin f.teams) (hu : u ≠ y)
    (q : ℕ) (hq : q < Routing.scheduledLength u y ⟨f.team,fit.own⟩ (Routing.demand width u y)) :
    LegRoom w pub mem u f.team y q ∧ LegRoom w pub mem y f.team u q := by
  let v : Fin f.teams := ⟨f.team,fit.own⟩
  let e := Routing.ordinalEquiv fit.three u y v (Routing.demand width u y)
  let j := e.symm ⟨q,hq⟩
  let bit : Routing.Hop fit.three width u v := ⟨y,j⟩
  have quotient : j.val / (f.teams-2) = q :=
    (Routing.ordinalEquiv_val fit.three u y v _ j).symm.trans (congrArg Fin.val (e.apply_symm_apply _))
  have path : j.val ∈ Routing.pairBits fit.three u y v (Routing.demand width u y) := j.property
  have hpath : j.val ∈ (Finset.range (Routing.demand width u y)).filter
      (fun k => Routing.relay fit.three hu k = v) := by
    simpa only [Routing.pairBits, dite_eq_left hu] using path
  have routed := (Finset.mem_filter.mp hpath).2
  have ne := Routing.relay_ne_endpoints fit.three hu j.val
  rw [routed] at ne
  rw [← quotient]
  exact ⟨hopLegRoom f im fit tab tripleFit pairFit (Or.inr rfl) ne.1.symm (capacity u v) bit,
    hopLegRoom f im fit tab tripleFit pairFit (Or.inr rfl) ne.2.symm (capacity y v)
      (Routing.otherHop fit.three width bit)⟩

/-- The native triangular loop's two-sided word-space contract follows from
the allocated table image and the physical block capacity of equation (8.2). -/
theorem TableLayout.Image.relayRooms {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before mem : ℕ → ℕ} (image : l.Image row before mem) (al : l.Allocated w)
    (pub : Arg → ℕ) (hf : pub 0 = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (im : f.At pub mem) (fit : f.Fits w (pub 0))
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity) :
    RelayRooms w l.teams (fun u y => l.partnerLength row u f.team y) pub mem f.team := by
  have tab := image.addressTables al pub hf loaded
  obtain ⟨tripleFit,pairFit⟩ := image.directoryFits al pub hf loaded
  rcases f with ⟨team,teams,processors,literal,link,header,dst⟩
  have hR : teams = l.teams := im.2.1.symm.trans tab.teams
  subst teams
  intro u hu y huy hy q hq
  let U : Fin l.teams := ⟨u,hu⟩
  let Y : Fin l.teams := ⟨y,hy⟩
  let V : Fin l.teams := ⟨team,fit.own⟩
  change q < l.partnerLength row U V Y at hq
  rw [l.partnerLength_eq row U V Y] at hq
  exact relayQuotientRooms _ im fit tab tripleFit pairFit capacity U Y
    (fun h => (Nat.ne_of_lt huy) (congrArg Fin.val h)) q hq

/-- A nonlocal descriptor's stored ordinal and local bit index are always below
the demand for its pair, in either endpoint orientation. -/
theorem TableLayout.Image.recordBit_lt_demand {l : TableLayout} {row : ℕ → TableRow}
    {before mem : ℕ → ℕ} (image : l.Image row before mem) {u y : Fin l.teams}
    (hu : u ≠ y) {i k : ℕ} (hi : i < l.count) (hk : k < (row i).width)
    (ends : (row i).first = u.val ∧ (row i).second = y.val ∨
      (row i).first = y.val ∧ (row i).second = u.val) :
    mem (l.ordinals+i)+k < Routing.demand (l.widthMatrix row) u y := by
  rw [image.ordinals i hi, Routing.demand, ite_eq_right hu]
  have ne : u.val ≠ y.val := fun e => hu (Fin.ext e)
  have hrow : (row i).first ≠ (row i).second := by
    rcases ends with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb] <;> first | exact ne | exact ne.symm
  have mono : Monotone (@Fin.val l.teams) := fun _ _ e => e
  have hb := (Nat.add_lt_add_left hk (l.ordinal row i)).trans_le (l.ordinal_add_width_le row hi hrow)
  rcases ends with ⟨ha,hb'⟩ | ⟨ha,hb'⟩
  · simpa only [TableLayout.widthMatrix, TableLayout.pairKey, ha, hb', mono.map_min, mono.map_max] using hb
  · simpa only [TableLayout.widthMatrix, TableLayout.pairKey, ha, hb', mono.map_min, mono.map_max,
      min_comm y.val u.val, max_comm y.val u.val] using hb

/-- At either endpoint of a nonlocal seven-word record, the directory lookup
at the stored ordinal plus any local bit offset has word room at every step. -/
theorem TableLayout.Image.endpointRecordRoom {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before mem : ℕ → ℕ} (image : l.Image row before mem) (al : l.Allocated w)
    (pub : Arg → ℕ) (hf : pub 0 = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (im : f.At pub mem) (fit : f.Fits w (pub 0))
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (peer : Fin l.teams) (hd : f.team ≠ peer.val) {i k : ℕ}
    (hi : i < l.count) (hk : k < (row i).width)
    (ends : (row i).first = f.team ∧ (row i).second = peer.val ∨
      (row i).first = peer.val ∧ (row i).second = f.team) :
    let j := mem (l.ordinals+i)+k
    LegRoom w pub mem (frameField pub mem 0)
      (endpointRelay (frameField pub mem 1) (frameField pub mem 0) peer j)
      peer (j/(frameField pub mem 1-2)) := by
  have tab := image.addressTables al pub hf loaded
  obtain ⟨tripleFit,pairFit⟩ := image.directoryFits al pub hf loaded
  rcases f with ⟨team,teams,processors,literal,link,header,dst⟩
  have hR : teams = l.teams := im.2.1.symm.trans tab.teams
  subst teams
  let u : Fin l.teams := ⟨team,fit.own⟩
  exact endpointLegRoom _ im fit tab tripleFit pairFit (fun v _ => capacity u v) peer hd _
    (image.recordBit_lt_demand (u := u) (fun e => hd (congrArg Fin.val e)) hi hk ends)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePairDirectoryFrame
section
/-! # Loading the native label-pair directory configuration from the real frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Physical frame values for the directory pass. Blocks are loaded indirectly
from the eighth word of the declaration header. -/
structure Layout.Fields (l : Layout) (m : ℕ → ℕ) : Prop where
  alphabet : m (l.frame+56) = l.Z
  symbols : m (l.frame+59) = l.d
  axes : m (l.frame+60) = l.axes
  header : m (l.frame+63) = l.header
  blocks : m (l.header+7) = l.blocks
  table : m (l.frame+91) = l.table

/-- Set the three small constants, load the true public field values, and
compute the squared digit radix and the number of ordered label pairs. -/
def setup : Code := .block [.constant 0 0,.constant 1 1,.constant 2 2,
  readFrame 3 62 63 59, readFrame 4 62 63 60, readFrame 5 62 63 56,
  readFrame 11 62 63 63, .constant 63 7,.binary .add 62 11 63,.load 6 62,
  readFrame 7 62 63 91,.binary .mul 8 5 5,.binary .mul 10 3 3]

set_option maxHeartbeats 2000000 in
/-- The fixed setup returns the exact ABI used by the pair loops and leaves
the shared memory unchanged. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (s : Bank w) (m : Memory w) (fit : l.Fits w) (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub mac setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  have hp : readings pub 0 = l.frame := hf
  have fs (dst : Reg) (f : Word 8) (z : NatState) (hh : f.val ≤ 91) :
      (readFrame dst 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe dst f _ z w (by rw [hp]; have := fit.frame; omega)
  have hc : l.Z*l.Z < 2^w := by change l.count < _; have := fit.directory; omega
  have h7 : 7 < 2^w := by have := fit.header; omega
  have h2 : 2 < 2^w := by omega
  have h1 : 1 < 2^w := by omega
  have h0 : 0 < 2^w := Nat.two_pow_pos _
  apply (setup.runFixed pub mac s m ?_).mono le_rfl
  · rintro z rfl
    constructor
    · intro j hj hn
      rcases j with ⟨j, hj'⟩
      change j ≤ 10 at hj
      change j ≠ 9 at hn
      interval_cases j <;> simp_all (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,readFrame_fixedEval,NatState.ofWords,Layout.param,Layout.count,fields.symbols,fields.axes,
        fields.alphabet,fields.header,fields.table,fields.blocks]
    · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,NatState.ofWords]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,readFrame_fixedEval,NatState.ofWords,hp,fields.header,fields.alphabet,fields.symbols,
      fs _ _ _ (by decide : (59 : Word 8).val ≤ 91), fs _ _ _ (by decide : (60 : Word 8).val ≤ 91),
      fs _ _ _ (by decide : (56 : Word 8).val ≤ 91), fs _ _ _ (by decide : (63 : Word 8).val ≤ 91),
      fs _ _ _ (by decide : (91 : Word 8).val ≤ 91),fit.header,fit.radix,hc,h7,h2,h1,h0]

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePairDirectory
section
/-! # Native frame-to-directory computation for ordered label pairs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The three actual memory loads for a particular source and destination label
recover exactly their kind, first packet index and vertex number. -/
theorem Image.lookup {l : Layout} {orig mem : ℕ → ℕ} (h : Image l orig l.count mem)
    (u v : ℕ) (hu : u < l.Z) (hv : v < l.Z) :
    let addr := l.table+3*(u*l.Z+v)
    mem addr = kind l.d u v l.axes ∧ mem (addr+1) = firstPacketIndex l.d u v l.axes l.blocks ∧
      mem (addr+2) = vertexNo l.d u v l.axes := by
  have hq : u*l.Z+v < l.count := by
    have hb := Nat.mul_le_mul_right l.Z hu
    rw [Nat.succ_mul] at hb
    exact (Nat.add_lt_add_left hv _).trans_le hb
  have hz := Nat.zero_lt_of_lt hv
  have hd : (u*l.Z+v)/l.Z = u := by
    rw [Nat.mul_comm u, Nat.mul_add_div hz, Nat.div_eq_of_lt hv,Nat.add_zero]
  have hm : (u*l.Z+v)%l.Z = v := by
    rw [Nat.mul_comm u,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hv]
  exact ⟨by simpa only [Layout.entry,hd,hm,Nat.add_zero] using h.fields _ hq 0 (by decide),
    by simpa only [Layout.entry,hd,hm] using h.fields _ hq 1 (by decide),
    by simpa only [Layout.entry,hd,hm] using h.fields _ hq 2 (by decide)⟩

/-- Load the declaration frame and construct the full public pair directory. -/
def directory : Code := .seq setup pass

/-- Every ordered pair has its three prescribed words in the table at frame
field 91. All memory outside the table agrees with the input memory. -/
theorem run_directory {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (s : Bank w) (m : Memory w) (fit : l.Fits w) (hf : (pub 0).val = l.frame)
    (fields : l.Fields (readings m)) :
    BoundedRun pub mac directory s m
      (setup.slots+(2+l.count*(start.slots+l.axes*(body.slots+1)+1+commit.slots+1)))
      (RowState l (readings m) l.count) := by
  apply (run_setup pub mac l s m fit hf fields).seq
  intro t mt h
  have same : readings mt = readings m := h.2
  simpa only [same] using run_pass pub mac l t mt fit h.1

/-- Every terminating execution from the loaded frame produces the same complete
directory. The fixed instruction counts give the explicit native work bound. -/
theorem directory_image_of_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    {s t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)} (fit : l.Fits w) (hf : (pub 0).val = l.frame)
    (fields : l.Fields (readings m)) (run : Runs pub mac directory s m es t mt) :
    traceCost es ≤ 30 + l.count*(24+27*l.axes) ∧ RowState l (readings m) l.count (.ofWords t mt) := by
  obtain ⟨fs,u,mu,good,cap,rows⟩ := run_directory pub mac l s m fit hf fields
  obtain ⟨rfl,rfl,rfl⟩ := good.unique_of_deterministic (by decide) run
  refine ⟨cap.trans_eq ?_,rows⟩
  change 28+(2+l.count*(10+l.axes*(26+1)+1+12+1)) = 30 + l.count*(24+27*l.axes)
  ring

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISABroadcastCompareBit
section
/-! # Comparing one incident prefix word with the copied reference

A failed word comparison rejects in the native instruction table. A successful comparison
changes just the scratch registers and position cursor and never writes shared memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem headerStable_of_low {f : BroadcastFrame} {s t : Bank w}
    (hs : f.Stable (readings s)) (low : ∀ i : Reg, i.val ≤ 9 ∨ i = 14 → t i = s i) :
    f.Stable (readings t) := by
  have h (i : Reg) (hi : i.val ≤ 9 ∨ i = 14) : readings t i = readings s i :=
    congrArg Fin.val (low i hi)
  simp only [BroadcastFrame.Stable, h 0 (by decide), h 1 (by decide), h 2 (by decide),
    h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide),
    h 8 (by decide), h 9 (by decide), h 14 (by decide)]
  exact hs

private theorem eq_from_return {x y : Reg} {s m es t mt}
    (r : Runs pub macros (requireEq x y) s m es t mt) : s x = s y := by
  obtain ⟨_,_,h⟩ := r.splitEq
  by_contra hn
  rw [ite_eq_right hn] at h
  cases h with | atom ha _ _ => cases ha

/-- One returning comparison checks the actual physical word against the word at the
copied-header address. Conversely, equal words cause a return within the slot bound. -/
theorem compareHeaderBit_paths {m : Memory w} (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    {s : Bank w} (stable : f.Stable (readings s)) (partner : (s 11).val < f.teams)
    (other : (s 11).val ≠ f.team) (more : (s 10).val < f.header) :
    ∃ t, f.Stable (readings t) ∧ t 11 = s 11 ∧ (t 10).val = (s 10).val+1 ∧
      ((m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val)) →
        ∃ es, Runs pub macros compareHeaderBit s m es t m ∧ traceCost es ≤ compareHeaderBit.slots) ∧
      ∀ {es u mu}, Runs pub macros compareHeaderBit s m es u mu → u = t ∧ mu = m ∧
        m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val) := by
  obtain ⟨gs,a,read,cost,low⟩ := readPhysical_run f pub macros s m 11 10 12 (by decide)
    image fit partner other (more.trans_le fit.cap)
  have a12 : a 12 = m (f.addr (s 11).val (s 10).val) := by simpa using low 12 (by decide)
  have keep (i : Reg) (hi : i.val < 30) (hd : i ≠ 12) : a i = s i := by simpa [hd] using low i hi
  let b := Function.update a (13 : Reg) (BinaryOp.add.eval (a 9) (a 10))
  have add : Runs pub macros (.binary .add 13 9 10) a m [tick w] b m := .localStep m rfl rfl
  have dest : (s 9).val = f.dst := stable.2.2.2.2.2.2.2.2.2.1
  have ptr : (b 13).val = f.dst + (s 10).val := by
    simp only [b, Function.update_self, BinaryOp.eval, Fin.val_add, keep 9 (by decide) (by decide),
      keep 10 (by decide) (by decide), dest]
    exact Nat.mod_eq_of_lt (by have := fit.out; omega)
  let c := Function.update b (15 : Reg) (m (b 13).val)
  have load : Runs pub macros (.load 15 13) b m
      [⟨.ordinary (some ((b 13).val, none)),[m (b 13).val],[],.plus⟩] c m :=
    Runs.load pub macros 15 13 b m
  have eqv : c 12 = c 15 ↔ m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val) := by
    rw [show c 12 = a 12 from by simp (config := {decide := true}) [c,b],
      show c 15 = m (b 13).val from Function.update_self .., a12, ptr]
  let t := Function.update c (10 : Reg) (BinaryOp.add.eval (c 10) (c 1))
  have inc : Runs pub macros (.binary .add 10 10 1) c m [tick w] t m := .localStep m rfl rfl
  have lowT (i : Reg) (hi : i.val < 30) (h10 : i ≠ 10) (h12 : i ≠ 12) (h13 : i ≠ 13) (h15 : i ≠ 15) :
      t i = s i := by simp [t,c,b,h10,h13,h15,keep i hi h12]
  have st : f.Stable (readings t) := by
    apply headerStable_of_low stable
    intro i hi
    have bound (x : Reg) (hx : 9 < x.val) (hx' : x ≠ 14) : i ≠ x := by
      rintro rfl
      rcases hi with h | h
      · omega
      · exact hx' h
    have small : i.val < 30 := by rcases hi with h | rfl <;> omega
    exact lowT i small (bound 10 (by decide) (by decide)) (bound 12 (by decide) (by decide))
      (bound 13 (by decide) (by decide)) (bound 15 (by decide) (by decide))
  have one : (s 1).val = 1 := stable.2.1
  have next : (t 10).val = (s 10).val + 1 := by
    simp (config := {decide := true}) only [t,c,b, Function.update_self,
      Function.update_of_ne (by decide : (10:Reg) ≠ 15), Function.update_of_ne (by decide : (10:Reg) ≠ 13),
      Function.update_of_ne (by decide : (1:Reg) ≠ 15), Function.update_of_ne (by decide : (1:Reg) ≠ 13),
      BinaryOp.eval, Fin.val_add, keep 10 (by decide) (by decide), keep 1 (by decide) (by decide), one]
    exact Nat.mod_eq_of_lt (by have := fit.out; omega)
  have forward (ok : m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val)) :
      ∃ es, Runs pub macros compareHeaderBit s m es t m ∧ traceCost es ≤ compareHeaderBit.slots := by
    have nop : Runs pub macros .nop c m [tick w] c m := .localStep m rfl rfl
    have ck : Runs pub macros (requireEq 12 15) c m [tick w,tick w] c m :=
      .ifEq (by simpa only [eqv.mpr ok, ite_true] using nop)
    refine ⟨_,read.seq (add.seq (load.seq (ck.seq inc))),?_⟩
    change traceCost (gs ++ _) ≤ (readPhysical 11 10 12).slots + _
    simp only [traceCost, VPVNP.RAMBuckets.cost_append]
    change traceCost gs + 5 ≤ (readPhysical 11 10 12).slots + 6
    omega
  refine ⟨t,st,lowT 11 (by decide) (by decide) (by decide) (by decide) (by decide),next,forward,?_⟩
  intro es u mu run
  obtain ⟨_,_,_,_,_,r₀,remaining⟩ := Runs.seq_iff.mp run
  obtain ⟨_,rfl,rfl⟩ := read.unique_of_deterministic (by decide) r₀
  obtain ⟨_,_,_,_,_,r₁,remaining⟩ := Runs.seq_iff.mp remaining
  obtain ⟨_,rfl,rfl⟩ := add.unique_of_deterministic rfl r₁
  obtain ⟨_,_,_,_,_,r₂,remaining⟩ := Runs.seq_iff.mp remaining
  obtain ⟨_,rfl,rfl⟩ := load.unique_of_deterministic rfl r₂
  obtain ⟨_,_,_,_,_,guard,_⟩ := Runs.seq_iff.mp remaining
  have ok := eqv.mp (eq_from_return guard)
  obtain ⟨_,normal,_⟩ := forward ok
  obtain ⟨_,hu,hm⟩ := run.unique_of_deterministic (by decide) normal
  exact ⟨hu,hm,ok⟩

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISABroadcastCompare
section
/-! # Native comparisons of the entire incident broadcast prefix

The inner scan reads every bit of a partner and tests it against the saved reference.
The outer scan skips precisely the caller's own team. Both scans preserve memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}

private theorem mem_eq_of_readings {m' : Memory w} (h : readings m' = readings m) : m' = m :=
  funext fun j => Fin.ext (congrFun h j)

private theorem comparePartner (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) :
    PartnerCheck pub macros m f.teams f.team (2 + f.header*(compareHeaderBit.slots+1))
      (.seq (.copy 10 0) (.whileLt 10 6 compareHeaderBit)) (fun s => f.Stable (readings s))
      (fun i => ∀ j < f.header, m (f.addr i j) = m (f.dst+j)) := by
  suffices all : ∀ i < f.teams, i ≠ f.team → ∀ s : Bank w, f.Stable (readings s) →
      (s 11).val = i →
      TestRun pub macros (.seq (.copy 10 0) (.whileLt 10 6 compareHeaderBit)) s m
        (2 + f.header*(compareHeaderBit.slots+1))
        (∀ j < f.header, m (f.addr i j) = m (f.dst+j))
        (fun z => f.Stable z.reg ∧ z.reg 11 = i ∧ z.mem = readings m) by
    constructor
    · intro i hi other s hs pos good
      obtain ⟨es,t,mt,r,c,st,ti,tm⟩ := (all i hi other s hs pos).complete good
      obtain rfl := mem_eq_of_readings tm
      exact ⟨es,t,r,c,st,Fin.ext (ti.trans pos.symm)⟩
    · intro i hi other s hs pos es t mt run
      obtain ⟨good,st,ti,tm⟩ := (all i hi other s hs pos).sound run
      exact ⟨mem_eq_of_readings tm,st,Fin.ext (ti.trans pos.symm),good⟩
  intro i hi other s hs pos
  let ok (j : ℕ) := m (f.addr i j) = m (f.dst+j)
  let Inv (j : ℕ) (z : NatState) := f.Stable z.reg ∧ z.reg 11 = i ∧ z.reg 10 = j ∧ z.mem = readings m
  have step : ∀ j < f.header, ∀ t mt, Inv j (.ofWords t mt) →
      TestRun pub macros compareHeaderBit t mt compareHeaderBit.slots (ok j) (Inv (j+1)) := by
    rintro j hj t mt ⟨st,hp,hj',hm⟩
    have eqm : mt = m := mem_eq_of_readings hm
    subst mt
    change (t 11).val = i at hp
    change (t 10).val = j at hj'
    obtain ⟨u,stable,part,next,forward,sound⟩ := compareHeaderBit_paths (macros := macros)
      f image fit st (hp ▸ hi) (hp ▸ other) (hj' ▸ hj)
    have post : Inv (j+1) (.ofWords u m) :=
      ⟨stable,(congrArg Fin.val part).trans hp,next.trans (congrArg (· + 1) hj'),rfl⟩
    constructor
    · intro check
      obtain ⟨es,r,c⟩ := forward (by simpa only [hp,hj'] using check)
      exact ⟨es,u,m,r,c,post⟩
    · intro es v mv run
      obtain ⟨rfl,rfl,eq⟩ := sound run
      exact ⟨by simpa only [hp,hj'] using eq,post⟩
  let u := Function.update s 10 (s 0)
  have start : Runs pub macros (.copy 10 0) s m [tick w] u m := .localStep m rfl rfl
  have inv : Inv 0 (.ofWords u m) := by
    refine ⟨?_,?_,?_,rfl⟩
    · simpa (config := {decide := true}) [BroadcastFrame.Stable,NatState.ofWords,readings,u] using hs
    · simpa (config := {decide := true}) [NatState.ofWords,readings,u] using pos
    · simpa [NatState.ofWords,readings,u] using hs.1
  have chk := test_counted_loop 10 6 compareHeaderBit f.header (fun _ => compareHeaderBit.slots)
    ok Inv (fun _ _ h => ⟨h.2.2.1,h.1.2.2.2.2.2.2.1⟩) step 0 (Nat.zero_le _) u m inv
  constructor
  · intro good
    obtain ⟨es,t,mt,r,c,st,hp,_,hm⟩ := chk.complete (fun j _ hj => good j hj)
    refine ⟨_,t,mt,start.seq r,?_,st,hp,hm⟩
    change 1 + traceCost es ≤ _
    have bound : traceCost es ≤ f.header*(compareHeaderBit.slots+1)+1 := by
      simpa [Finset.sum_const] using c
    omega
  · intro es t mt run
    obtain ⟨u',mu,_,_,_,first,loop⟩ := Runs.seq_iff.mp run
    obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic rfl start
    obtain ⟨pass,st,hp,_,hm⟩ := chk.sound loop
    exact ⟨fun j hj => pass j (Nat.zero_le _) hj,st,hp,hm⟩

private theorem stablePartner (f : BroadcastFrame) :
    PartnerRegs f.teams f.team (fun s : Bank w => f.Stable (readings s)) where
  values _ h := ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩
  counter s hs v := by
    simpa (config := {decide := true}) [BroadcastFrame.Stable, readings] using hs

private theorem partnerStart {s : Bank w} (f : BroadcastFrame) (hs : f.Stable (readings s)) :
    ∃ u, Runs pub macros (.copy 11 0) s m [tick w] u m ∧ f.Stable (readings u) ∧ (u 11).val = 0 :=
  ⟨_,Runs.localStep m rfl rfl,(stablePartner f).counter s hs _,by rw [Function.update_self]; exact hs.1⟩

/-- Equal incident prefixes give an actual returning scan bounded linearly in the teams and bits. -/
theorem compareHeaders_run {s : Bank w} (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (stable : f.Stable (readings s))
    (good : ∀ i < f.teams, i ≠ f.team → ∀ j < f.header, m (f.addr i j) = m (f.dst+j)) :
    ∃ es t, Runs pub macros compareHeaders s m es t m ∧
      traceCost es ≤ 2+f.teams*(6+f.header*(compareHeaderBit.slots+1)) ∧
      f.Stable (readings t) ∧ (t 11).val = f.teams := by
  obtain ⟨u,init,stable',zero⟩ := partnerStart (pub := pub) (macros := macros) (m := m) f stable
  obtain ⟨es,t,r,c,st,fin⟩ := partnerLoop_complete (stablePartner f) (comparePartner f image fit)
    good u stable' (zero ▸ Nat.zero_le _)
  refine ⟨_,t,init.seq r,?_,st,fin⟩
  change 1 + traceCost es ≤ _
  rw [zero,Nat.sub_zero,show 2+f.header*(compareHeaderBit.slots+1)+4 =
    6+f.header*(compareHeaderBit.slots+1) by omega] at c
  omega

/-- A returning scan validates every word in every incident prefix against the saved copy. -/
theorem compareHeaders_sound {s : Bank w} (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (stable : f.Stable (readings s)) {es t mt} (run : Runs pub macros compareHeaders s m es t mt) :
    mt = m ∧ f.Stable (readings t) ∧ (t 11).val = f.teams ∧
      ∀ i < f.teams, i ≠ f.team → ∀ j < f.header, m (f.addr i j) = m (f.dst+j) := by
  obtain ⟨u,init,stable',zero⟩ := partnerStart (pub := pub) (macros := macros) (m := m) f stable
  obtain ⟨u',mu,_,_,_,first,loop⟩ := Runs.seq_iff.mp run
  obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic rfl init
  exact partnerLoop_sound (stablePartner f) (comparePartner f image fit) stable' zero loop

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISABroadcastCopy
section
/-!
# Exact memory image after copying the reference prefix

The evaluator copies one bit at a time from an actual physical block, checks
that its word encoding is zero or one, and uses at most a constant number of
word instructions per copied bit. Every other address retains its previous
contents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The reference block after the first `count` positions have been copied. -/
def BroadcastFrame.copied (f : BroadcastFrame) (m : ℕ → ℕ) (count addr : ℕ) : ℕ :=
  if f.dst ≤ addr ∧ addr-f.dst < count then m (f.addr f.partner (addr-f.dst)) else m addr

private theorem copied_zero (f : BroadcastFrame) (m : ℕ → ℕ) : f.copied m 0 = m := by
  funext a
  simp [BroadcastFrame.copied]

private theorem copied_next (f : BroadcastFrame) (m : ℕ → ℕ) (i : ℕ) :
    Function.update (f.copied m i) (f.dst+i) (m (f.addr f.partner i)) = f.copied m (i+1) := by
  funext a
  by_cases h : a = f.dst+i
  · subst a; simp [BroadcastFrame.copied]
  · rw [Function.update_of_ne h]
    unfold BroadcastFrame.copied
    split_ifs with h₁ h₂ <;> first | rfl | omega

/-- Original physical words and frame fields precede the output copy. -/
theorem BroadcastFrame.copied_before (f : BroadcastFrame) (m : ℕ → ℕ) (count addr : ℕ)
    (h : addr < f.dst) : f.copied m count addr = m addr := by
  simp [copied,not_le.mpr h]

/-- Every copied bit equals the reference physical bit at the same offset. -/
theorem BroadcastFrame.copied_at (f : BroadcastFrame) (m : ℕ → ℕ) {i count : ℕ}
    (hi : i < count) : f.copied m count (f.dst+i) = m (f.addr f.partner i) := by
  simp [copied, hi]

/-- Writing the header copy never changes any of the seven header-control fields. -/
theorem BroadcastFrame.copied_image (f : BroadcastFrame) {w : ℕ} {pub : Arg → ℕ} {m : ℕ → ℕ}
    (fit : f.Fits w (pub 0)) (image : f.At pub m) (count : ℕ) : f.At pub (f.copied m count) := by
  have before (j : ℕ) (hj : j ≤ 25) :
      frameField pub (f.copied m count) j = frameField pub m j :=
    f.copied_before m count (pub 0+j) (by have := fit.frame; omega)
  simp only [At, before 0 (by decide), before 1 (by decide), before 2 (by decide), before 3 (by decide), before 4 (by decide), before 5 (by decide), before 25 (by decide)]
  exact image

/-- A team has a valid zero-or-one word at every reference prefix position. -/
def BroadcastFrame.ReferenceBits (f : BroadcastFrame) (m : ℕ → ℕ) : Prop :=
  ∀ i < f.header, m (f.addr f.partner i) < 2

private def CopyAt (f : BroadcastFrame) (original : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop :=
  f.Stable z.reg ∧ z.reg 10 = i ∧ z.mem = f.copied original i

private theorem copyHeaderBit_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (original : ℕ → ℕ) (bits : f.ReferenceBits original)
    (image : f.At (readings pub) original) (fit : f.Fits w (pub 0).val)
    (i : ℕ) (hi : i < f.header) (s : Bank w) (m : Memory w)
    (inv : CopyAt f original i (.ofWords s m)) :
    BoundedRun pub macros copyHeaderBit s m copyHeaderBit.slots (CopyAt f original (i+1)) := by
  obtain ⟨stable, cursor, memEq⟩ := inv
  change f.Stable (readings s) at stable
  change (s 10).val = i at cursor
  change readings m = f.copied original i at memEq
  have fm : f.At (readings pub) (readings m) := memEq ▸ f.copied_image fit image i
  have partner : (s 8).val = f.partner := stable.2.2.2.2.2.2.2.2.1
  obtain ⟨other,good⟩ := f.partner_spec fit.three
  obtain ⟨es,t,read,cost,hr⟩ := readPhysical_run f pub macros s m 8 10 12 (by decide) fm fit
    (partner ▸ good) (partner ▸ other) (cursor ▸ hi.trans_le fit.cap)
  have before : f.addr f.partner i < f.dst :=
    (f.addr_lt_input fit good other (hi.trans_le fit.cap)).trans_le
      (fit.input.trans (by have := fit.frame; omega))
  have h12 : (t 12).val = original (f.addr f.partner i) := by
    have e := congrArg Fin.val (hr 12 (by decide))
    simpa [readings,partner,cursor,← show readings m (f.addr f.partner i) =
      original (f.addr f.partner i) by rw [memEq, f.copied_before original i _ before]] using e
  have low (k : Reg) (hk : k.val < 30) (hne : k ≠ 12) : readings t k = readings s k :=
    congrArg Fin.val (by simpa [hne] using hr k hk)
  have st : f.Stable (readings t) := by
    simp only [BroadcastFrame.Stable, low 0 (by decide) (by decide), low 1 (by decide) (by decide), low 2 (by decide) (by decide), low 3 (by decide) (by decide), low 4 (by decide) (by decide), low 5 (by decide) (by decide), low 6 (by decide) (by decide), low 7 (by decide) (by decide), low 8 (by decide) (by decide), low 9 (by decide) (by decide), low 14 (by decide) (by decide)]
    exact stable
  have t10 : readings t 10 = i := (low 10 (by decide) (by decide)).trans cursor
  have t12 : readings t 12 = original (f.addr f.partner i) := h12
  have ⟨_,one,_,_,_,_,_,_,_,dest,two⟩ := st
  have inRange := bits i hi
  have hsafe : saveHeaderBit.fixedSafe w (readings pub) (.ofWords t m) := by
    simp (config := {decide:=true}) [saveHeaderBit,requireLt,Code.block,Code.fixedSafe,
      Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,NatState.ofWords,
      one,dest,two,t10,t12,inRange]
    have := fit.out; omega
  obtain ⟨fs,u,mu,save,ct,post⟩ := saveHeaderBit.runFixed pub macros t m hsafe
  refine ⟨_,u,mu,read.seq save,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost ct),?_⟩
  rw [post]
  constructor
  · simpa (config := {decide:=true}) [saveHeaderBit, requireLt, Code.block, Code.fixedEval, Code.evalNat,
      addressOp,NatState.ofWords,BroadcastFrame.Stable,two,t12,inRange] using st
  · constructor
    · simp (config := {decide:=true}) [saveHeaderBit,requireLt,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,NatState.ofWords,two,t12,inRange,t10,one]
    · simpa (config := {decide:=true}) [saveHeaderBit,requireLt,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,NatState.ofWords,two,t12,inRange,t10,dest,memEq] using copied_next f original i

/-- The complete prefix copy has the exact memory image and preserves the
stable control registers at a cost linear in its declared width. -/
theorem copyHeader_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings m)) (stable : f.Stable (readings s)) :
    BoundedRun pub macros copyHeader s m (2+f.header*(copyHeaderBit.slots+1))
      (fun z ↦ f.Stable z.reg ∧ z.mem = f.copied (readings m) f.header) := by
  let t := Function.update s 10 (s 0)
  have reset : Runs pub macros (.copy 10 0) s m [tick w] t m := Runs.localStep m rfl rfl
  have start : CopyAt f (readings m) 0 (.ofWords t m) := by
    refine ⟨?_,?_,(copied_zero ..).symm⟩
    · simpa (config := {decide:=true}) [t,NatState.ofWords,readings,BroadcastFrame.Stable,Function.update]
        using stable
    · simpa [t,NatState.ofWords,readings] using stable.1
  obtain ⟨es,u,mu,run,cost,hpost⟩ := run_counted_loop pub macros 10 6 copyHeaderBit
    f.header copyHeaderBit.slots (CopyAt f (readings m))
    (fun _ _ h ↦ ⟨h.2.1,h.1.2.2.2.2.2.2.1⟩)
    (fun i hi s' m' inv ↦ copyHeaderBit_run f pub macros (readings m) bits image fit i hi s' m' inv)
    0 (Nat.zero_le _) t m start
  refine ⟨_,u,mu,reset.seq run,?_,hpost.1,hpost.2.2⟩
  change 1+traceCost es ≤ _
  simp only [Nat.sub_zero] at cost
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISABroadcastProof
section
/-! # Complete native common-broadcast test

The branch is read on a physical incident block. Every other incident
block must carry the same prefix. The returned contiguous scratch words
are exactly the bits on the chosen reference block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- All physical incident prefixes equal the reference prefix. -/
def BroadcastFrame.Agrees (f : BroadcastFrame) (mem : ℕ → ℕ) : Prop :=
  ∀ v < f.teams, v ≠ f.team → ∀ j < f.header, mem (f.addr v j) = mem (f.addr f.partner j)

/-- Allowance for setup, the one reference copy, and all incident comparisons. -/
def BroadcastFrame.readTicks (f : BroadcastFrame) : ℕ :=
  headerSetup.slots + ((2+f.header*(copyHeaderBit.slots+1)) +
    (2+f.teams*(6+f.header*(compareHeaderBit.slots+1))))

private theorem copy_agrees_iff {w : ℕ} (f : BroadcastFrame) {base : ℕ}
    (fit : f.Fits w base) (m : ℕ → ℕ) (mt : Memory w)
    (image : readings mt = f.copied m f.header) :
    (∀ v < f.teams, v ≠ f.team → ∀ j < f.header, mt (f.addr v j) = mt (f.dst+j)) ↔ f.Agrees m := by
  have eq (v : ℕ) (hv : v < f.teams) (hd : v ≠ f.team) (j : ℕ) (hj : j < f.header) :
      mt (f.addr v j) = mt (f.dst+j) ↔ m (f.addr v j) = m (f.addr f.partner j) := by
    have before : f.addr v j < f.dst :=
      (f.addr_lt_input fit hv hd (hj.trans_le fit.cap)).trans_le
        (fit.input.trans (by have := fit.frame; omega))
    rw [←Fin.val_inj]
    change readings mt (f.addr v j) = readings mt (f.dst+j) ↔ _
    rw [image, f.copied_before m f.header _ before, f.copied_at m hj]
  exact ⟨fun h v hv hd j hj ↦ (eq v hv hd j hj).mp (h v hv hd j hj),
    fun h v hv hd j hj ↦ (eq v hv hd j hj).mpr (h v hv hd j hj)⟩

/-- On actual Boolean input words, the native broadcast checker returns exactly
when the physical prefixes agree. Its returned scratch memory contains the
reference prefix and preserves all words outside that interval. -/
theorem readBroadcast_test {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings m)) :
    TestRun pub macros readBroadcast s m f.readTicks (f.Agrees (readings m))
      (fun z ↦ f.Stable z.reg ∧ z.mem = f.copied (readings m) f.header) := by
  obtain ⟨es,t,first,cost,stable⟩ := headerSetup_run f pub macros s m image fit
  have setup : BoundedRun pub macros headerSetup s m headerSetup.slots
      (fun z ↦ f.Stable z.reg ∧ z.mem = readings m) := ⟨es,t,m,first,cost,stable,rfl⟩
  let P (z : NatState) := f.Stable z.reg ∧ z.mem = f.copied (readings m) f.header
  have compare (u : Bank w) (mu : Memory w) (hp : P (.ofWords u mu)) :
      TestRun pub macros compareHeaders u mu (2+f.teams*(6+f.header*(compareHeaderBit.slots+1)))
        (f.Agrees (readings m)) P := by
    obtain ⟨st,hm⟩ := hp
    change readings mu = f.copied (readings m) f.header at hm
    have img : f.At (readings pub) (readings mu) := hm ▸ f.copied_image fit image _
    have same := copy_agrees_iff f fit (readings m) mu hm
    constructor
    · intro h
      obtain ⟨fs,z,run,cap,kept,_⟩ := compareHeaders_run f img fit st (same.mpr h) (macros := macros)
      exact ⟨fs,z,mu,run,cap,kept,hm⟩
    · intro fs z mz run
      obtain ⟨rfl,st',_,agree⟩ := compareHeaders_sound f img fit st run
      exact ⟨same.mp agree,st',hm⟩
  have tail (u : Bank w) (mu : Memory w) (hp : f.Stable (readings u) ∧ readings mu = readings m) :
      TestRun pub macros (.seq copyHeader compareHeaders) u mu
        ((2+f.header*(copyHeaderBit.slots+1))+(2+f.teams*(6+f.header*(compareHeaderBit.slots+1))))
        (True ∧ f.Agrees (readings m)) P := by
    obtain ⟨st,hm⟩ := hp
    have same : mu = m := funext fun j ↦ Fin.ext (congrFun hm j)
    subst mu
    exact ((copyHeader_run f pub macros u m image fit bits st).asTest (by decide)).seq compare
  exact ((setup.asTest (by decide)).seq tail).mono le_rfl (by simp) (fun _ h ↦ h)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATickBudget
section
/-! # Tick allowance for the actual public routing passes

The common-prefix reader scans all incident copies, and the padding reader can
scan to the ends of all physical links. Their charge is bounded by the total
exterior capacity. The relay scan charges only occupied quotients plus the
upper triangle of endpoint pairs, while table construction charges records
and the cubic prefix directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- With the rounded processor link, the total capacity of all incident block
scans is at most the exterior budget, even when the division has a remainder. -/
theorem BroadcastFrame.total_capacity_le (f : BroadcastFrame) (ξ : ℝ) (n : ℕ)
    (link : f.link = TeamScales.link ξ f.teams n) :
    f.teams*f.capacity ≤ TeamScales.exterior ξ f.processors n := by
  let bits := TeamScales.width n (1-ξ)
  change f.link = bits/f.teams at link
  change f.teams*(f.link*f.processors) ≤ f.processors*bits
  rw [link]
  calc
    _ = f.processors*(bits/f.teams*f.teams) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

/-- True budget of the fixed native reference copy and comparison with every
incident physical header, uniformly in the processor count. -/
theorem BroadcastFrame.readTicks_le_exterior (f : BroadcastFrame) {w base : ℕ}
    (fit : f.Fits w base) (ξ : ℝ) (n : ℕ) (link : f.link = TeamScales.link ξ f.teams n) :
    f.readTicks ≤ 90*(TeamScales.exterior ξ f.processors n+f.teams+1) := by
  have total := f.total_capacity_le ξ n link
  have many : f.teams*f.header ≤ TeamScales.exterior ξ f.processors n :=
    (Nat.mul_le_mul_left _ fit.cap).trans total
  have one : f.header ≤ TeamScales.exterior ξ f.processors n :=
    (Nat.le_mul_of_pos_left _ (by have := fit.three; omega)).trans many
  have eq : f.readTicks = 53+42*f.header+6*f.teams+42*(f.teams*f.header) := by
    unfold readTicks
    change 49 + ((2+f.header*(41+1))+(2+f.teams*(6+f.header*(41+1)))) = _
    ring
  rw [eq]
  omega

/-- Sum of the four native time bounds consumed by broadcast, public schedule,
zero padding, and the actual occupied relay comparisons. -/
def routingCheckTicks (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow) : ℕ :=
  f.readTicks + 256*((l.teams+1)^3+l.count+1) +
    f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots +
    relayCheckCost l.teams (fun u j ↦ l.partnerLength row u f.team j)

/-- The compiled physical route validators use O(X₀+R³+#rows) ticks per team,
with the actual double rounding and numerical ISA constants. -/
theorem routingCheckTicks_le (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow)
    {w base : ℕ} (fit : f.Fits w base) (same : f.teams = l.teams)
    (ξ : ℝ) (n : ℕ) (link : f.link = TeamScales.link ξ f.teams n)
    (budget : ∀ u, ∑ j, Routing.demand (l.widthMatrix row) u j ≤ TeamScales.exterior ξ f.processors n/64) :
    routingCheckTicks f l row ≤ 768*(TeamScales.exterior ξ f.processors n+(l.teams+1)^3+l.count+1) := by
  let X := TeamScales.exterior ξ f.processors n
  have b := f.readTicks_le_exterior fit ξ n link
  have p := f.linkCheckTicks_le_exterior ξ n
    (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots link
  change f.readTicks ≤ 90*(X+f.teams+1) at b
  change f.linkCheckTicks _ _ ≤ 120*(X+f.teams+1) at p
  let v : Fin l.teams := ⟨f.team,fit.own.trans_eq same⟩
  have r := relayCheckCost_le l row (fit.three.trans_eq same) v X budget
  change relayCheckCost l.teams (fun u j ↦ l.partnerLength row u f.team j) ≤
    37+6+l.teams*4+l.teams^2*(29+4)+(X+l.teams^2)*(157+1) at r
  have sq : l.teams^2 ≤ (l.teams+1)^3 := by nlinarith only [Nat.zero_le (l.teams^3)]
  have team : l.teams ≤ (l.teams+1)^3 := by nlinarith only [Nat.zero_le (l.teams^3),Nat.zero_le (l.teams^2)]
  rw [same] at b p
  unfold routingCheckTicks
  change _ ≤ 768*(X+(l.teams+1)^3+l.count+1)
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingBits
section
/-! # Physical verification of a directed bin's unused bits

The verifier uses the identical singleton and packet addressing instructions as
the actual host scatter. It checks both physical endpoint banks without writing
the memory and consumes time proportional to the inspected padding interval.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM HostScatter
open private requireEq_return from OAI.Fused.B0238
open private ready_of_kept from OAI.Fused.B0241

/-- Compute and load the bit at the within-bin ordinal start+cursor. -/
def readBit : Code := .block [.binary .add 30 17 23,.ifEq 18 0 singletonSource packetSource,.load 32 31]

/-- Reject exactly a nonzero loaded bit, and advance to the next slot on success. -/
def bitStep : Code := .seq readBit (.seq (requireEq 32 0) (.binary .add 23 23 1))

/-- Visit the entire cached interval of the actual physical singleton or packet bank. -/
def bits : Code := .seq (.copy 23 0) (.whileLt 23 15 bitStep)

private theorem checkedEq {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (x y : Reg) :
    TestRun pub macros (requireEq x y) s m (requireEq x y).slots (s x = s y) (· = NatState.ofWords s m) := by
  have run (eq : s x = s y) : BoundedRun pub macros (requireEq x y) s m (requireEq x y).slots (· = NatState.ofWords s m) := by
    have safe : (requireEq x y).fixedSafe w (readings pub) (.ofWords s m) := by
      simp [requireEq,Code.fixedSafe,NatState.ofWords,readings,eq,Code.safeReadOnly]
    refine ((requireEq x y).runFixed pub macros s m safe).mono le_rfl ?_
    intro z h
    simpa [requireEq,Code.fixedEval,Code.evalNat,NatState.ofWords,readings,eq] using h
  refine ⟨run,?_⟩
  intro es t mt h
  have eq := requireEq_return h
  exact ⟨eq,((run eq).asTest (by rfl)).sound h |>.2⟩

set_option maxHeartbeats 1200000 in
/-- The arithmetic in both genuine source-address branches fits the physical words
and loads the actual memory bit. Every cache register survives. -/
theorem run_readBit {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (f : BitFields) (fit : f.Fits w) (j : ℕ) (hj : j < f.width) (s : Bank w) (m : Memory w)
    (ready : f.Ready (.ofWords s m)) (index : (s 23).val = j) :
    BoundedRun pub macros readBit s m readBit.slots (fun z =>
      (∀ r : Reg, r.val < 30 → z.reg r = (s r).val) ∧ z.mem = readings m ∧ z.reg 32 = readings m (f.source j)) := by
  let z := NatState.ofWords s m
  change z.reg 23 = j at index
  obtain ⟨r0,r1,r2,fields⟩ := ready
  change z.reg 0 = 0 at r0
  change z.reg 2 = 2 at r2
  obtain ⟨r15,r16,r17,r18,r19,r20,r21,r22,r12,r24,r25,r26,r27,r28⟩ :=
    BitFields.mk.inj (show BitFields.read z.reg = f from fields)
  have src := fit.source j hj
  have ordinal : f.start+j < 2^w := by have := fit.ordinals; omega
  have safe : readBit.fixedSafe w (readings pub) z := by
    by_cases single : f.kind = 0
    · rw [BitFields.source,ite_eq_left single] at src
      have a : f.key*(f.blocks*f.bc) < 2^w := by omega
      have b : f.singletonBase+f.key*(f.blocks*f.bc) < 2^w := by omega
      simp (config := {decide := true}) [readBit,singletonSource,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,index,r0,r12,r16,r17,r18,r25,r26,single,
        ordinal,fit.stride single,a,b,src]
    · rw [BitFields.source,ite_eq_right single] at src
      have bpos := fit.divisor single (Nat.zero_lt_of_lt hj)
      have packet := fit.packet j hj single
      have port := fit.port single (Nat.zero_lt_of_lt hj)
      have a : (f.first+(f.start+j)/f.bc)*f.bankWidth < 2^w := by omega
      have b : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth < 2^w := by omega
      have c : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth+f.selectorWidth < 2^w := by omega
      have v : 2*f.vertex < 2^w := by omega
      have vs : (2*f.vertex+f.side)*f.bc < 2^w := by omega
      have s0 : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth+f.selectorWidth+(2*f.vertex+f.side)*f.bc < 2^w := by omega
      simp (config := {decide := true}) [readBit,packetSource,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,index,r0,r2,r17,r18,r19,r20,r21,r24,r26,r27,r28,
        single,ordinal,bpos,packet,port,a,b,c,v,vs,s0,src]
  refine (readBit.runFixed pub macros s m safe).mono le_rfl ?_
  rintro _ rfl
  refine ⟨fun r hr => readBit.fixedEval_protected (readings pub) z (by decide) r hr,?_⟩
  change (readBit.fixedEval (readings pub) z).mem = z.mem ∧
    (readBit.fixedEval (readings pub) z).reg 32 = z.mem (f.source j)
  by_cases single : f.kind = 0
  · simp (config := {decide := true}) [readBit,BitFields.source,singletonSource,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,index,r0,r12,r16,r17,r18,r25,r26,single]
  · simp (config := {decide := true}) [readBit,BitFields.source,packetSource,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,index,r0,r2,r17,r18,r19,r20,r21,r24,r26,r27,r28,single]

/-- Cost charged for one physical bit and its loop guard. -/
def bitCost := readBit.slots+(requireEq 32 0).slots+2

/-- The native padding scan is an exact test, including the empty interval. It
preserves the complete memory and the public cache and outer pair cursor. -/
theorem run_bits {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (f : BitFields) (fit : f.Fits w) (s : Bank w) (m : Memory w) (ready : f.Ready (.ofWords s m)) :
    TestRun pub macros bits s m (2+f.width*bitCost) (∀ j < f.width, readings m (f.source j)=0)
      (fun z => Kept (readings s) z.reg ∧ z.mem=readings m) := by
  let I (j : ℕ) (z : NatState) := Kept (readings s) z.reg ∧ z.reg 23=j ∧ z.mem=readings m
  have regs (j : ℕ) (z : NatState) (hz : I j z) : z.reg 23=j ∧ z.reg 15=f.width := by
    exact ⟨hz.2.1,congrArg BitFields.width (ready_of_kept ready hz.1).2.2.2⟩
  have step (j : ℕ) (hj : j<f.width) (t : Bank w) (mt : Memory w) (h : I j (.ofWords t mt)) :
      TestRun pub macros bitStep t mt (readBit.slots+((requireEq 32 0).slots+1))
        (readings m (f.source j)=0) (I (j+1)) := by
    have rd := (run_readBit pub macros f fit j hj t mt (ready_of_kept ready h.1) h.2.1).asTest (by decide)
    refine (rd.seq (b := .seq (requireEq 32 0) (.binary .add 23 23 1))
      (ob := readings m (f.source j)=0 ∧ True) (cb := (requireEq 32 0).slots+1) ?_).mono le_rfl (by simp) (fun _ => id)
    intro t₁ m₁ rdout
    obtain ⟨kept,mem,bit⟩ := rdout
    have same (i : Reg) (hi : i.val<30) (hne : i ≠ 23) : (t₁ i).val=(s i).val := (kept i hi).trans (h.1 i hi hne)
    have zr : (t₁ 0).val = 0 := (same 0 (by decide) (by decide)).trans ready.1
    have one : (t₁ 1).val = 1 := (same 1 (by decide) (by decide)).trans ready.2.1
    have cur : (t₁ 23).val=j := (kept _ (by decide)).trans h.2.1
    have tested : t₁ 32=t₁ 0 ↔ readings m (f.source j)=0 := by
      rw [Fin.ext_iff]
      rw [show (t₁ 32).val = readings m (f.source j) from bit.trans (congrFun h.2.2 _),zr]
    have check := (checkedEq pub macros t₁ m₁ 32 0).mono le_rfl tested (fun _ => id)
    apply check.seq
    intro t₂ m₂ eq
    have same₂ := congrArg NatState.reg eq
    have mem₂ := congrArg NatState.mem eq
    have inc : j+1 < 2^w := by
      have cap := (s 15).isLt
      have wd : (s 15).val = f.width := congrArg BitFields.width ready.2.2.2
      omega
    have ix : (t₂ 23).val=j := (congrFun same₂ 23).trans cur
    have un : (t₂ 1).val=1 := (congrFun same₂ 1).trans one
    have safe : (Code.binary .add 23 23 1).fixedSafe w (readings pub) (.ofWords t₂ m₂) := by
      simpa [Code.fixedSafe,Code.safeReadOnly,NatState.ofWords,readings,addressOpFits,ix,un] using inc
    apply ((Code.binary .add 23 23 1).runFixed pub macros t₂ m₂ safe).asTest (by decide) |>.mono le_rfl Iff.rfl
    rintro z rfl
    refine ⟨?_,?_,mem₂.trans (mem.trans h.2.2)⟩
    · intro i hi hne
      change Function.update _ 23 _ i = _
      rw [Function.update_of_ne hne]
      exact (congrFun same₂ i).trans (same i hi hne)
    · simp only [Code.fixedEval,Code.evalNat,addressOp,Function.update_self,NatState.ofWords,readings,ix,un]
  have init := ((Code.copy 23 0).runFixed pub macros s m trivial).asTest (by decide)
  refine (init.seq (b := .whileLt 23 15 bitStep) (cb := (∑ _j ∈ Finset.Ico 0 f.width, bitCost)+1)
    (ob := ∀ j, 0 ≤ j → j < f.width → readings m (f.source j)=0) (Q := I f.width) ?_).mono ?_ (by simp) ?_
  · intro t mt eq
    apply (test_counted_loop 23 15 bitStep f.width (fun _ => readBit.slots+((requireEq 32 0).slots+1))
      (fun j => readings m (f.source j)=0) I regs step 0 (Nat.zero_le _) t mt ?_).mono ?_ Iff.rfl (fun _ => id)
    · rw [eq]; exact ⟨fun r _ h => Function.update_of_ne h ..,ready.1,rfl⟩
    · unfold bitCost
      rw [show readBit.slots+((requireEq 32 0).slots+1)+1 = readBit.slots+(requireEq 32 0).slots+2 by omega]
  · simp [Code.slots,Nat.add_comm]; omega
  · intro z hz; exact ⟨hz.1,hz.2.2⟩

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableIntervalPass
section
/-! # Linear-time native compilation of every transmission interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Clearing just the square table establishes the initial width and ordinal invariant. -/
theorem intervalImage_cleared (l : TableLayout) (row : ℕ → TableRow) (m : ℕ → ℕ) :
    l.IntervalImage row m 0 (zeroPrefix l.widths (l.teams^2) m) := by
  constructor
  · intro k hk
    simp [zeroPrefix, TableLayout.pairWidth, hk]
  · intro i hi
    omega
  · intro x hx _
    change ¬ (l.widths ≤ x ∧ x < l.widths+l.teams^2) at hx
    simp [zeroPrefix, hx]

/-- The fixed interval pass visits one whole seven-word descriptor per iteration.
The terminal square table and every interval ordinal are certified against the mathematical
prefix counts, including records with zero width and co-located endpoints. -/
theorem run_intervalPass {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : TableLayout) (row : ℕ → TableRow) (al : l.Allocated w) (fit : l.RowsFit w row)
    (before : ℕ → ℕ) (initial : l.recordsMatch row before)
    (s : Bank w) (m : Memory w) (ready : l.ready (.ofWords s m))
    (start : l.IntervalImage row before 0 (readings m)) :
    BoundedRun pub macros intervalPass s m (l.count*(tabulateInterval.slots+1)+2)
      (fun z => l.ready z ∧ l.IntervalImage row before l.count z.mem) := by
  let P (i : ℕ) (z : NatState) := l.ready z ∧ z.reg 13 = i ∧ l.IntervalImage row before i z.mem
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 13 = i ∧ z.reg 7 = l.count :=
    ⟨h.2.1, h.1 7 (by decide)⟩
  have step (i : ℕ) (hi : i < l.count) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros tabulateInterval u mu tabulateInterval.slots (P (i+1)) :=
    (run_tabulateInterval pub macros l row al fit before initial i hi u mu h.1 h.2.1 h.2.2).mono le_rfl
      (fun _ hz => ⟨hz.1,hz.2.1,hz.2.2 ▸ h.2.2.store al fit hi⟩)
  have init := (Code.copy 13 0).runFixed pub macros s m trivial
  have run := init.seq (b := .whileLt 13 7 tabulateInterval)
    (t := (l.count-0)*(tabulateInterval.slots+1)+1) (Q := P l.count)
    (fun u mu hu => run_counted_loop pub macros 13 7 tabulateInterval l.count tabulateInterval.slots
      P regs step 0 (Nat.zero_le _) u mu (by
        rw [hu]
        refine ⟨TableLayout.ready_fixed ready (c := .copy 13 0) (by decide) _, ?_, start⟩
        simp [Code.fixedEval,Code.evalNat, show (NatState.ofWords s m).reg 0 = 0 from ready 0 (by decide)]))
  exact run.mono (by change 1+((l.count-0)*(tabulateInterval.slots+1)+1) ≤ _; rw [Nat.sub_zero]; omega)
    fun _ h => ⟨h.1,h.2.2⟩

end RoutingISA

end BorderVNP
end Computability
end OAI
end
