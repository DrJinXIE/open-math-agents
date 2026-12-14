-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0248x0
import OAI.Fused.B0232
import OAI.Fused.B0239
import OAI.Fused.B0238
import Mathlib.Tactic.IntervalCases

-- SOURCE OAI.Computability.BorderVNP.FragmentBucketScatter
section
/-! # Stable native scatter into consecutive per-cell triples -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- An address is outside this half-open allocation. -/
def Outside (a size addr : ℕ) : Prop := addr < a ∨ a+size ≤ addr

private theorem outside_of_apart {a n b m i : ℕ} (h : apart a n b m) (hi : i < n) :
    Outside b m (a+i) := by rcases h with h|h <;> unfold Outside <;> omega

/-- All words outside the two scatter destinations retain their initial contents. -/
def Layout.Unchanged (l : Layout) (before after : ℕ → ℕ) : Prop :=
  ∀ addr, Outside l.triples (3*l.rows) addr → Outside l.cursors l.cells addr → after addr = before addr

theorem Layout.Unchanged.input {l : Layout} {tag : Fin l.rows → Fin l.cells} {p : Fin l.rows → Fin 3 → ℕ}
    {before after} {w : ℕ} (h : l.Unchanged before after) (fit : l.Fits w) (input : l.Input tag p before) :
    l.Input tag p after := by
  have eq (i : Fin l.rows) (j : ℕ) (hj : j < 4) :
      after (l.quads+4*i.val+j) = before (l.quads+4*i.val+j) := by
    rw [Nat.add_assoc]
    have lt : 4*i.val+j < 4*l.rows := by have := i.isLt; omega
    exact h _ (outside_of_apart fit.qt lt) (outside_of_apart fit.qc lt)
  refine ⟨fun i => (eq i 0 (by decide)).trans (input.cell i),fun i j => ?_⟩
  rw [Nat.add_assoc,eq i (1+j.val) (by have := j.isLt; omega),← Nat.add_assoc]
  exact input.field i j

private theorem read_other (mem : ℕ → ℕ) (base cursor next addr : ℕ) (p : Fin 3 → ℕ)
    (slot : Outside base 3 addr) (away : addr ≠ cursor) :
    scatterWrites mem base cursor next p addr = mem addr := by
  have h0 : addr ≠ base := by rcases slot with h|h <;> omega
  have h1 : addr ≠ base+1 := by rcases slot with h|h <;> omega
  have h2 : addr ≠ base+2 := by rcases slot with h|h <;> omega
  simp [scatterWrites,Function.update_of_ne,h0,h1,h2,away]

private theorem read_field (mem : ℕ → ℕ) (base cursor next : ℕ) (p : Fin 3 → ℕ)
    (j : Fin 3) (apart : base+j.val ≠ cursor) :
    scatterWrites mem base cursor next p (base+j.val) = p j := by
  fin_cases j <;> simp_all [scatterWrites,Function.update_of_ne]

variable {l : Layout} (tag : Fin l.rows → Fin l.cells) (p : Fin l.rows → Fin 3 → ℕ)

/-- At prefix length i the cell cursor is its exclusive base plus the occurrences
read so far. All earlier physical triples are already at their stable addresses. -/
structure ScatterState (before : ℕ → ℕ) (i : ℕ) (mem : ℕ → ℕ) : Prop where
  cursor : ∀ c : Fin l.cells, mem (l.cursors+c.val) = start tag c.val + prior tag i c
  written : ∀ j : Fin l.rows, j.val < i → ∀ k : Fin 3,
    mem (l.triples+3*(dest tag j).val+k.val) = p j k
  other : l.Unchanged before mem

theorem ScatterState.first {before : ℕ → ℕ} (starts : ∀ c : Fin l.cells, before (l.cursors+c.val) = start tag c.val) :
    ScatterState tag p before 0 before :=
  ⟨fun c => by rw [prior_zero,Nat.add_zero,starts],fun _ h => by omega,fun _ _ _ => rfl⟩

theorem ScatterState.next {w : ℕ} (fit : l.Fits w) (i : Fin l.rows) {before mem : ℕ → ℕ}
    (old : ScatterState tag p before i.val mem) :
    ScatterState tag p before (i.val+1) (scatterWrites mem (l.triples+3*(dest tag i).val) (l.cursors+(tag i).val)
      ((dest tag i).val+1) (p i)) := by
  let dst := (dest tag i).val
  have di : dst < l.rows := (dest tag i).isLt
  have sep (j : Fin l.rows) (k : Fin 3) (c : Fin l.cells) : l.triples+3*j.val+k.val ≠ l.cursors+c.val := by
    rw [Nat.add_assoc]
    exact apart_ne fit.tc (by have := j.isLt; have := k.isLt; omega) c.isLt
  constructor
  · intro c
    rw [prior_step]
    by_cases eq : tag i = c
    · subst c
      simp only [scatterWrites,Function.update_self,ite_true,dest_val]
      omega
    · have neq : l.cursors+c.val ≠ l.cursors+(tag i).val := by
        intro h; exact eq (Fin.ext (Nat.add_left_cancel h).symm)
      have out : Outside (l.triples+3*dst) 3 (l.cursors+c.val) := by
        have h := fit.tc; have hc := c.isLt
        rcases h with h|h <;> unfold Outside <;> omega
      rw [read_other mem _ _ _ _ _ out neq,ite_eq_right eq,Nat.add_zero,old.cursor]
  · intro j hj k
    by_cases eq : j = i
    · subst j; exact read_field mem _ _ _ (p i) k (sep (dest tag i) k (tag i))
    · have ne : (dest tag j).val ≠ dst := by
        intro same; exact eq ((dest tag).injective (Fin.ext same))
      have oldi : j.val < i.val := by have := Fin.val_ne_of_ne eq; omega
      have out : Outside (l.triples+3*dst) 3 (l.triples+3*(dest tag j).val+k.val) := by
        have hk := k.isLt; unfold Outside; omega
      rw [read_other mem _ _ _ _ _ out (sep (dest tag j) k (tag i)),old.written j oldi]
  · intro addr ha hb
    have out : Outside (l.triples+3*dst) 3 addr := by rcases ha with h|h <;> unfold Outside <;> omega
    have away : addr ≠ l.cursors+(tag i).val := by have := (tag i).isLt; rcases hb with h|h <;> omega
    exact (read_other mem _ _ _ _ _ out away).trans (old.other addr ha hb)

/-- Scatter the chronological quadruple directory once, copying only its three
actual words per retained interval and charging one constant per input row. -/
def scatter : Code := forEach 13 3 scatterStep

/-- Native postcondition giving exact stable output, final cursors, the untouched
physical source and every unrelated memory address, including both cell header words. -/
theorem scatter_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (fit : l.Fits w) (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m))
    (input : l.Input tag p (readings m)) (starts : ∀ c : Fin l.cells, readings m (l.cursors+c.val) = start tag c.val) :
    BoundedRun pub macros scatter s m (2+l.rows*(scatterStep.slots+1)) (fun z =>
      l.Ready z ∧ z.reg 0 = (s 0).val ∧ ScatterState tag p (readings m) l.rows z.mem) := by
  let I (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 13 = i ∧ z.reg 0 = (s 0).val ∧
    ScatterState tag p (readings m) i z.mem
  have init : I 0 ((Code.constant 13 0).fixedEval (readings pub) (.ofWords s m)) := by
    simpa (config := {decide := true}) [I,Layout.Ready,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using
      And.intro ready (ScatterState.first tag p starts)
  have step (i : Fin l.rows) (t : Bank w) (mt : Memory w) (h : I i.val (.ofWords t mt)) :
      BoundedRun pub macros scatterStep t mt scatterStep.slots (I (i.val+1)) := by
    obtain ⟨rd,idx,r0,prev⟩ := h
    have cursor := (prev.cursor (tag i)).trans (dest_val tag i).symm
    apply (scatterStep_run pub macros l tag p fit i t mt rd idx (prev.other.input fit input) cursor).mono le_rfl
    rintro z ⟨idx',low,mem⟩
    refine ⟨?_,idx',(low 0 (by decide)).trans r0,mem ▸ prev.next tag p fit i⟩
    rcases rd with ⟨a,b,c,d,e,f⟩
    exact ⟨(low 2 (by decide)).trans a,(low 3 (by decide)).trans b,(low 4 (by decide)).trans c,
      (low 5 (by decide)).trans d,(low 6 (by decide)).trans e,(low 7 (by decide)).trans f⟩
  apply (forEach_run pub macros 13 3 scatterStep l.rows scatterStep.slots I s m init
    (fun _ _ h => ⟨h.2.1,h.1.2.1⟩) step).mono le_rfl
  exact fun _ h => ⟨h.1,h.2.2.1,h.2.2.2⟩

end FragmentBucket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionReadPreservation
section
/-! # Read-only memory across a physical transmission range

Only an endpoint locally selected for writing needs an address-fit or disjointness
bound. A sending team performs no writes, even to its nominal destination addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Registers whose destination intervals a team actually writes in the selected role. -/
def Role.destinations : Role → List Reg
  | .sharedHere => [13,14]
  | .receiveA => [13]
  | .dataHere | .receiveB => [14]
  | .sendData => []

private theorem dest_ne_cursor {mode : Role} {d : Reg} (h : d ∈ mode.destinations) : d ≠ 16 := by
  intro he
  subst d
  cases mode <;> revert h <;> decide

/-- A single transmission update preserves every word outside its actual physical writes. -/
theorem Role.output_eq_of_outside (mode : Role) (pub : Arg → Word w) (s : Bank w)
    (m : Memory w) (b : Bool) (a : ℕ)
    (outside : ∀ d ∈ mode.destinations, a ≠ (s d + s 16).val) :
    mode.output pub s m b a = m a := by
  cases mode with
  | sharedHere =>
    rw [Role.output,write,Function.update_of_ne (outside 14 (by decide)),
      write,Function.update_of_ne (outside 13 (by decide))]
  | dataHere | receiveB =>
    exact Function.update_of_ne (outside 14 (by decide)) ..
  | receiveA =>
    exact Function.update_of_ne (outside 13 (by decide)) ..
  | sendData => rfl

/-- A prefix of an addressed range leaves every word outside the selected destination
intervals unchanged. The endpoint sums may equal the word capacity at the exclusive end. -/
theorem rangeMemory_eq_of_outside (mode : Role) (pub : Arg → Word w) (s : Bank w)
    (m : Memory w) (bits : ℕ → Bool) (k a : ℕ)
    (fit : ∀ d ∈ mode.destinations, (s d).val+k ≤ 2^w)
    (outside : ∀ d ∈ mode.destinations, a < (s d).val ∨ (s d).val+k ≤ a) :
    rangeMemory mode pub s m bits k a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rangeMemory,Role.output_eq_of_outside]
    · exact ih (fun d hd ↦ by have := fit d hd; omega)
        (fun d hd ↦ by have := outside d hd; omega)
    · intro d hd
      have hb := fit d hd
      have hk : k < 2^w := by omega
      have hs : (s d).val+k < 2^w := by omega
      rw [Function.update_of_ne (dest_ne_cursor hd),Function.update_self,
        Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hs]
      have := outside d hd
      omega

/-- A protected consecutive array is unchanged after the range. This applies equally
to frame words, prefix tables, offset tables, source literals, and the two pin arrays. -/
theorem rangeMemory_segment (mode : Role) (pub : Arg → Word w) (s : Bank w)
    (m : Memory w) (bits : ℕ → Bool) (k base len : ℕ)
    (fit : ∀ d ∈ mode.destinations, (s d).val+k ≤ 2^w)
    (disjoint : ∀ d ∈ mode.destinations, base+len ≤ (s d).val ∨ (s d).val+k ≤ base) :
    ∀ i < len, rangeMemory mode pub s m bits k (base+i) = m (base+i) := by
  intro i hi
  apply rangeMemory_eq_of_outside _ _ _ _ _ _ _ fit
  intro d hd
  have := disjoint d hd
  omega

end RoutingISA.Transmission

namespace RoutingISA.Pins

open VPVNP.BurstRAM Transmission

variable {w : ℕ} {L : Layout}

/-- All original processor literal, exterior, and pin words survive every partial range
whose local destination intervals lie above the actual initialized header. -/
theorem ProcessorFields.ContainsInput.rangeMemory {r : ProcessorFields L} {m : Memory w}
    (h : r.ContainsInput m) (mode : Role) (pub : Arg → Word w) (s : Bank w) (bits : ℕ → Bool)
    (k : ℕ) (fit : ∀ d ∈ mode.destinations, (s d).val+k ≤ 2^w)
    (above : ∀ d ∈ mode.destinations, r.header.length ≤ (s d).val) :
    r.ContainsInput (Transmission.rangeMemory mode pub s m bits k) := by
  intro a ha
  rw [rangeMemory_eq_of_outside mode pub s m bits k a fit
    (fun d hd ↦ Or.inl (ha.trans_le (above d hd)))]
  exact h a ha

/-- Protecting the 25 consecutive public descriptor words preserves the pin layout read
from the real memory, for every prefix of the selected transmission interval. -/
theorem Frame.rangeMemory {pub : Arg → Word w} {m : Memory w} (h : Frame L (readings pub) (readings m))
    (mode : Role) (s : Bank w) (bits : ℕ → Bool) (k : ℕ)
    (fit : ∀ d ∈ mode.destinations, (s d).val+k ≤ 2^w)
    (disjoint : ∀ d ∈ mode.destinations,
      (pub 0).val+25 ≤ (s d).val ∨ (s d).val+k ≤ (pub 0).val) :
    Frame L (readings pub) (readings (Transmission.rangeMemory mode pub s m bits k)) := by
  have fields (i : ℕ) (hi : i < 25) :
      frameField (readings pub) (readings (Transmission.rangeMemory mode pub s m bits k)) i =
        frameField (readings pub) (readings m) i :=
    congrArg Fin.val (rangeMemory_segment mode pub s m bits k (pub 0).val 25 fit disjoint i hi)
  exact ⟨(fields 0 (by decide)).trans h.team, (fields 1 (by decide)).trans h.teams,
    (fields 2 (by decide)).trans h.processors, (fields 3 (by decide)).trans h.literal,
    (fields 4 (by decide)).trans h.link, (fields 21 (by decide)).trans h.ibase,
    (fields 22 (by decide)).trans h.hbase, (fields 23 (by decide)).trans h.width,
    (fields 24 (by decide)).trans h.starbase⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPinsIdentity
section
/-! # Native identity check on all secondary pins of the designated team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Each live and reference bit read by the identity loop has a representable address. -/
structure IdentityFits (L : Layout) (w : ℕ) : Prop where
  /-- The processor layout permits division by the literal width. -/
  literal : 0 < L.literal
  /-- The flattened physical pin address fits. -/
  live : ∀ i < L.width, livePinAddress L.teams L.literal L.link i < 2^w
  /-- The advised reference array address fits. -/
  reference : ∀ i < L.width, L.starbase+i < 2^w

/-- Equality of the physical live and advised reference words at one genuine position. -/
def pinMatch (L : Layout) (m : Memory w) (i : ℕ) : Prop :=
  m (livePinAddress L.teams L.literal L.link i) = m (L.starbase+i)

private theorem identityLoop_runs (L : Layout) (fit : IdentityFits L w) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (k x : ℕ) (s : Bank w)
    (ready : Ready L x s) (remaining : x+k = L.width)
    (matched : ∀ i, x ≤ i → i < L.width → pinMatch L m i) :
    ∃ es t, Runs pub macros (.whileLt 6 8 identityPinStep) s m es t m ∧
      traceCost es ≤ 1+k*(1+identityPinStep.slots) ∧ Ready L L.width t := by
  induction k generalizing x s with
  | zero =>
    have he : x = L.width := by simpa using remaining
    have eq : s 6 = s 8 := Fin.ext (ready.cursor.trans (he.trans ready.width.symm))
    exact ⟨_,s,.whileDone (by simp [eq]),by change 1 ≤ 1+0*(1+identityPinStep.slots); simp, he ▸ ready⟩
  | succ k ih =>
    have hx : x < L.width := by omega
    have guard : s 6 < s 8 := by
      change readings s 6 < readings s 8
      rwa [ready.cursor,ready.width]
    have hw : L.width < 2^w := ready.width ▸ (s 8).isLt
    obtain ⟨es,t,step,cost,post⟩ := identityPinStep_run L x pub macros m s ready fit.literal
      (fit.live x hx) (fit.reference x hx) (by omega) (matched x le_rfl hx)
    obtain ⟨fs,u,loop,time,finish⟩ := ih (x+1) t post (by omega)
      (fun i hi hj ↦ matched i (by omega) hj)
    refine ⟨_,u,.whileStep guard step loop,?_,finish⟩
    change 1 + traceCost (es++fs) ≤ _
    rw [Transmission.cost_append, Nat.succ_mul]
    omega

private theorem identityLoop_sound (L : Layout) (fit : IdentityFits L w) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (k x : ℕ) (s : Bank w)
    (ready : Ready L x s) (remaining : x+k = L.width) {es t mt}
    (r : Runs pub macros (.whileLt 6 8 identityPinStep) s m es t mt) :
    ∀ i, x ≤ i → i < L.width → pinMatch L m i := by
  induction k generalizing x s es with
  | zero => omega
  | succ k ih =>
    have hx : x < L.width := by omega
    have guard : s 6 < s 8 := by
      change readings s 6 < readings s 8
      rwa [ready.cursor,ready.width]
    have hw : L.width < 2^w := ready.width ▸ (s 8).isLt
    cases r with
    | atom h => cases h
    | whileDone h => contradiction
    | whileStep _ step loop =>
      obtain ⟨here, rfl, post, _⟩ := identityPinStep_sound L x pub macros m s ready fit.literal
        (fit.live x hx) (fit.reference x hx) (by omega) step
      intro i hi hj
      rcases eq_or_lt_of_le hi with he | ht
      · exact he ▸ here
      · exact ih (x+1) _ post (by omega) loop i ht hj

/-- The designated team must match its actual pin with the advised pin at every genuine
position. The remaining teams skip this comparison. -/
def IdentityMatches (L : Layout) (m : Memory w) : Prop :=
  L.team = 0 → ∀ i < L.width, pinMatch L m i

/-- Matching inputs return within the fixed setup cost and one bounded native step per bit. -/
theorem checkIdentityPins_run (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (fit : L.team = 0 → IdentityFits L w) (matched : IdentityMatches L m) :
    ∃ es t, Runs pub macros checkIdentityPins s m es t m ∧
      traceCost es ≤ pinSetup.slots + 2 + L.width*(1+identityPinStep.slots) := by
  obtain ⟨fs, a, setup, bound, ready⟩ := pinSetup_run L pub macros m s frame hframe ht hs hc
  have test : a 0 = a 2 ↔ L.team = 0 := by
    rw [Fin.ext_iff]
    exact ready.team ▸ ready.zero ▸ Iff.rfl
  by_cases h0 : L.team = 0
  · obtain ⟨gs,t,loop,cost,_⟩ := identityLoop_runs L (fit h0) pub macros m L.width 0 a ready
      (Nat.zero_add _) (fun i _ hi ↦ matched h0 i hi)
    refine ⟨_,t,.seq setup (.ifEq (by rw [ite_eq_left (test.mpr h0)]; exact loop)), ?_⟩
    rw [Transmission.cost_append]
    change traceCost fs + (1 + traceCost gs) ≤ _
    omega
  · refine ⟨_,a,.seq setup (.ifEq (by rw [ite_eq_right (test.not.mpr h0)]; exact Runs.localStep _ rfl rfl)), ?_⟩
    rw [Transmission.cost_append]
    change traceCost fs + 2 ≤ _
    omega

/-- Exact normal-return condition for the full native pin check, including its frame
initialization and its branch on the team number. -/
theorem checkIdentityPins_iff (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (fit : L.team = 0 → IdentityFits L w) :
    (∃ es t mt, Runs pub macros checkIdentityPins s m es t mt) ↔ IdentityMatches L m := by
  obtain ⟨es, a, setup, _, ready⟩ := pinSetup_run L pub macros m s frame hframe ht hs hc
  have test : a 0 = a 2 ↔ L.team = 0 := by
    rw [Fin.ext_iff]
    exact ready.team ▸ ready.zero ▸ Iff.rfl
  constructor
  · rintro ⟨gs,t,mt,r⟩ ht0
    have eq := test.mpr ht0
    unfold checkIdentityPins at r
    cases r with
    | atom h => cases h
    | seq initRun branch =>
      obtain ⟨_, rfl, rfl⟩ := setup.unique_of_deterministic (by decide) initRun
      cases branch with
      | atom h => cases h
      | ifEq tail =>
        rw [ite_eq_left eq] at tail
        exact fun i hi ↦ identityLoop_sound L (fit ht0) pub macros m L.width 0 a ready
          (Nat.zero_add _) tail i (Nat.zero_le _) hi
  · intro matched
    obtain ⟨fs,u,run,_⟩ := checkIdentityPins_run L pub macros m s frame hframe ht hs hc fit matched
    exact ⟨fs,u,m,run⟩

/-- On every returning native check the original memory is intact, the trace has no
private choices and the charged ticks are linear in the genuine width. -/
theorem checkIdentityPins_effects (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (fit : L.team = 0 → IdentityFits L w) {es t mt}
    (r : Runs pub macros checkIdentityPins s m es t mt) :
    mt = m ∧ es.flatMap TeamRAM.Event.choices = [] ∧
      traceCost es ≤ pinSetup.slots + 2 + L.width*(1+identityPinStep.slots) := by
  have matched := (checkIdentityPins_iff L pub macros m s frame hframe ht hs hc fit).mp ⟨_,_,_,r⟩
  obtain ⟨gs,u,rr,bound⟩ := checkIdentityPins_run L pub macros m s frame hframe ht hs hc fit matched
  obtain ⟨rfl,_,rfl⟩ := rr.unique_of_deterministic (by decide) r
  exact ⟨rfl,noChoices r (by decide),bound⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionSafeTables
section
/-!
# Immutable words of the physical endpoint schedule

The address program reads the frame, the cubic partner-prefix array and the square oriented
totals array. The following lemmas carry their *actual* values through each selected scan,
allowing writable input slots elsewhere in memory to change.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- Words read to locate scheduled physical endpoint bits in a team of `R` peers. -/
def scheduleRead (pub : Arg → ℕ) (m : ℕ → ℕ) (R a : ℕ) : Prop :=
  (∃ i ≤ 25, a = pub 0+i) ∨
    (∃ u v j : Fin R, a = tripleIndex (frameField pub m 17) R u v j) ∨
    ∃ u v : Fin R, a = pairIndex (frameField pub m 18) R u v

/-- Equality of all addressed immutable words required by a physical routing lookup. -/
def KeepsSchedule (pub : Arg → ℕ) (R : ℕ) (m m' : ℕ → ℕ) : Prop :=
  ∀ a, scheduleRead pub m R a → m' a = m a

/-- The stored base address and dimension words survive any writes outside the table. -/
theorem KeepsSchedule.field {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') {i : ℕ} (hi : i ≤ 25) :
    frameField pub m' i = frameField pub m i := keep _ (Or.inl ⟨_,hi,rfl⟩)

/-- A scan with separated destination slots preserves the complete broadcast frame. -/
theorem KeepsSchedule.broadcast {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') {f : BroadcastFrame} (h : f.At pub m) : f.At pub m' := by
  simpa only [BroadcastFrame.At, keep.field (by decide : 0 ≤ 25), keep.field (by decide : 1 ≤ 25),
    keep.field (by decide : 2 ≤ 25), keep.field (by decide : 3 ≤ 25),
    keep.field (by decide : 4 ≤ 25), keep.field (by decide : 5 ≤ 25), keep.field le_rfl] using h

/-- All oriented prefix and load words still agree with the same mathematical hop bijections. -/
theorem KeepsSchedule.addressTables {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') {hR : 2<R} {width : Fin R → Fin R → ℕ}
    (tab : AddressTables hR width pub m) : AddressTables hR width pub m' := by
  refine ⟨(keep.field (by decide)).trans tab.teams, ?_, ?_⟩
  · intro u v j
    rw [keep.field (by decide : 17 ≤ 25)]
    exact (keep _ (.inr (.inl ⟨u,v,j,rfl⟩))).trans (tab.front u v j)
  · intro u v
    rw [keep.field (by decide : 18 ≤ 25)]
    exact (keep _ (.inr (.inr ⟨u,v,rfl⟩))).trans (tab.total u v)

/-- Every prefix of a valid destination range preserves the routing data if its actual
writable intervals fit in memory and are disjoint from the relevant read words. -/
theorem rangeMemory_keepsSchedule {w R : ℕ} (mode : Role) (pub : Arg → Word w) (s : Bank w)
    (m : Memory w) (bits : ℕ → Bool) (k : ℕ) (hk : k ≤ (s 11).val)
    (fit : ∀ d ∈ mode.destinations, (s d).val+(s 11).val ≤ 2^w)
    (apart : ∀ a, scheduleRead (readings pub) (readings m) R a →
      ∀ d ∈ mode.destinations, a < (s d).val ∨ (s d).val+(s 11).val ≤ a) :
    KeepsSchedule (readings pub) R (readings m) (readings (rangeMemory mode pub s m bits k)) := by
  intro a ha
  exact congrArg Fin.val (rangeMemory_eq_of_outside mode pub s m bits k a
    (fun d hd => by have := fit d hd; omega)
    (fun d hd => by have := apart a ha d hd; omega))

/-- The sender does not write to either destination array. Its memory remains the memory
at the beginning of the range at every offset. -/
theorem rangeMemory_send {w : ℕ} (pub : Arg → Word w) (s : Bank w) (m : Memory w) (bits : ℕ → Bool)
    (k : ℕ) : rangeMemory .sendData pub s m bits k = m := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDirectory
section
/-! # Actual public directory reads for the routed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

/-- An interval in the directory. The type tag distinguishes data delivery from a
wire shared by two substituted tables. -/
structure Range (w : ℕ) where
  /-- Zero for a shared wire, one for delivery. -/
  kind : Word w
  /-- Origin or first wire endpoint. -/
  teamA : Word w
  /-- Recipient or second endpoint. -/
  teamB : Word w
  /-- Number of bits in this interval. -/
  width : Word w
  /-- Absolute address of the first source bit. -/
  source : Word w
  /-- Absolute address of the first endpoint slot. -/
  dstA : Word w
  /-- Absolute address of the second endpoint slot. -/
  dstB : Word w
  /-- First ordinal within the physical team pair. -/
  ordinal : Word w

variable {w : ℕ}

/-- Interpret seven successive directory words and the single base-ordinal word. -/
def rangeAt (m : Memory w) (base ord : Word w) : Range w :=
  ⟨m base.val, m (base+1).val, m (base+2).val, m (base+3).val, m (base+4).val,
    m (base+5).val, m (base+6).val, m ord.val⟩

/-- The seven words and their ordinal in the working bank. -/
def rangeBank (s : Bank w) : Range w := ⟨s 8,s 9,s 10,s 11,s 12,s 13,s 14,s 15⟩

/-- Register effect of one actual directory pop. -/
private def afterPop (m : Memory w) (s : Bank w) (d c : Reg) : Bank w :=
  Function.update (Function.update s d (m (s c).val)) c (s c + s 1)

private theorem pop_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (d c : Reg) (hcd : c ≠ d) (h1 : (1 : Reg) ≠ d) :
    ∃ es, Runs pub macros (popWord d c) s m es (afterPop m s d c) m ∧ traceCost es = 2 := by
  have hload := Runs.load pub macros d c s m
  refine ⟨_,.seq hload (Runs.localStep _ rfl ?_),rfl⟩
  simp [Code.atom, BinaryOp.eval, afterPop,hcd,h1]

private theorem afterPop_apply (m : Memory w) (s : Bank w) (d c i : Reg) :
    afterPop m s d c i = if i=c then s c+s 1 else if i=d then m (s c).val else s i := by
  simp [afterPop,Function.update_apply]

/-- Fetching a range performs precisely the prescribed eight reads, leaves memory
unchanged, advances both cursors, and clears the within-range offset. -/
theorem loadRange_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (h₁ : s 1 = 1) (h₀ : s 2 = 0) :
    ∃ es t, Runs pub macros loadRange s m es t m ∧ traceCost es = 17 ∧
      rangeBank t = rangeAt m (s 3) (s 6) ∧ t 3 = s 3 + 7 ∧ t 6 = s 6 + 1 ∧ t 16 = 0 ∧
      (∀ i : Reg, i.val ≤ 5 → i ≠ 3 → t i = s i) := by
  let s1 := afterPop m s 8 3
  obtain ⟨e0,r0,h0c⟩ := pop_runs pub macros m s 8 3 (by decide) (by decide)
  let s2 := afterPop m s1 9 3
  obtain ⟨e1,r1,h1c⟩ := pop_runs pub macros m s1 9 3 (by decide) (by decide)
  let s3 := afterPop m s2 10 3
  obtain ⟨e2,r2,h2c⟩ := pop_runs pub macros m s2 10 3 (by decide) (by decide)
  let s4 := afterPop m s3 11 3
  obtain ⟨e3,r3,h3c⟩ := pop_runs pub macros m s3 11 3 (by decide) (by decide)
  let s5 := afterPop m s4 12 3
  obtain ⟨e4,r4,h4c⟩ := pop_runs pub macros m s4 12 3 (by decide) (by decide)
  let s6 := afterPop m s5 13 3
  obtain ⟨e5,r5,h5c⟩ := pop_runs pub macros m s5 13 3 (by decide) (by decide)
  let s7 := afterPop m s6 14 3
  obtain ⟨e6,r6,h6c⟩ := pop_runs pub macros m s6 14 3 (by decide) (by decide)
  let s8 := afterPop m s7 15 6
  obtain ⟨e7,r7,h7c⟩ := pop_runs pub macros m s7 15 6 (by decide) (by decide)
  let t := Function.update s8 16 (s8 2)
  have rc : Runs pub macros (.copy 16 2) s8 m [tick w] t m := Runs.localStep _ rfl rfl
  refine ⟨_,t,r0.seq (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq rc))))))),?_,?_,?_,?_,?_,?_⟩
  · simp only [cost_append,h0c,h1c,h2c,h3c,h4c,h5c,h6c,h7c]; rfl
  all_goals try
    intro i hi h3
    have above (a : Reg) (h : 5 < a.val) : i ≠ a := by intro e; subst i; omega
    simp (config := { decide := true }) [t,s8,s7,s6,s5,s4,s3,s2,s1,afterPop_apply,above,h3]
  all_goals
    have addWord (i j : ℕ) : (Fin.ofNat _ i : Word w) + Fin.ofNat _ j = Fin.ofNat _ (i+j) :=
      Fin.ext (Nat.add_mod ..).symm
    have h2 : (1 : Word w) + 1 = 2 := addWord 1 1
    have h3 : (1 : Word w) + 2 = 3 := addWord 1 2
    have h4 : (1 : Word w) + 3 = 4 := addWord 1 3
    have h5 : (1 : Word w) + 4 = 5 := addWord 1 4
    have h6 : (1 : Word w) + 5 = 6 := addWord 1 5
    have h7 : (1 : Word w) + 6 = 7 := addWord 1 6
    simp (config := { decide := true }) [rangeBank,rangeAt,t,s8,s7,s6,s5,s4,s3,s2,s1,afterPop_apply,h₁,h₀,add_assoc]
    all_goals simp only [h2,h3,h4,h5,h6,h7] <;> trivial

/-- The start-of-directory frame in actual initialized shared memory. -/
def directoryFrame (pub : Arg → Word w) (m : Memory w) (i : Word w) := m (pub 0 + i).val

/-- The setup opcode table loads the relevant memory-frame words and sets both
loop constants independently of the incoming register bank. -/
theorem setup_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) :
    ∃ es t, Runs pub macros setup s m es t m ∧ traceCost es ≤ setup.slots ∧
      t 0 = directoryFrame pub m 0 ∧ t 1 = 1 ∧ t 2 = 0 ∧ t 5 = 0 ∧
      t 3 = directoryFrame pub m 12 ∧ t 4 = directoryFrame pub m 13 ∧
      t 6 = directoryFrame pub m 20 := by
  let F (i : Word w) := m (pub 0 + i).val
  have read (d a scratch : Reg) (field : Word 8) (b : Bank w)
      (das : a ≠ scratch) :
      ∃ es u, Runs pub macros (readFrame d a scratch field) b m es u m ∧ traceCost es = 4 ∧
        u = Function.update (Function.update (Function.update b scratch (Fin.ofNat _ field.val))
          a (pub 0 + Fin.ofNat _ field.val)) d (F (Fin.ofNat _ field.val)) := by
    let s₁ := Function.update b a (pub 0)
    let s₂ := Function.update s₁ scratch (Fin.ofNat _ field.val)
    let s₃ := Function.update s₂ a (pub 0 + Fin.ofNat _ field.val)
    have eq : s₂ a = pub 0 := by simp [s₂,s₁,das]
    have eq₂ : s₂ scratch = Fin.ofNat _ field.val := Function.update_self ..
    have h3 : Runs pub macros (.binary .add a a scratch) s₂ m [tick w] s₃ m :=
      Runs.localStep _ rfl (by simp only [Code.atom, BinaryOp.eval, eq, eq₂]; rfl)
    have r₄ := Runs.load pub macros d a s₃ m
    refine ⟨_,_,Runs.seq (Runs.localStep _ rfl rfl) (.seq (Runs.localStep _ rfl rfl) (.seq h3 r₄)), rfl, ?_⟩
    simp [s₃,s₂,s₁,F,Function.update_comm das,Function.update_idem]
  obtain ⟨e0,s0,r0,h0,hs0⟩ := read 0 27 28 0 s (by decide)
  let s1 := Function.update s0 1 (1 : Word w)
  let s2 := Function.update s1 2 (0 : Word w)
  have r1 : Runs pub macros (.constant 1 1) s0 m [tick w] s1 m := Runs.localStep _ rfl rfl
  have r2 : Runs pub macros (.constant 2 0) s1 m [tick w] s2 m := Runs.localStep _ rfl rfl
  obtain ⟨e3,s3,r3,h3,hs3⟩ := read 3 27 28 12 s2 (by decide)
  obtain ⟨e4,s4,r4,h4,hs4⟩ := read 4 27 28 13 s3 (by decide)
  let s5 := Function.update s4 5 (s4 2)
  have r5 : Runs pub macros (.copy 5 2) s4 m [tick w] s5 m := Runs.localStep _ rfl rfl
  obtain ⟨e6,s6,r6,h6,hs6⟩ := read 6 27 28 20 s5 (by decide)
  refine ⟨_,s6,Runs.seq r0 (.seq r1 (.seq r2 (.seq r3 (.seq r4 (.seq r5 r6))))),?_,?_⟩
  · simp only [cost_append,h0,h3,h4,h6]; rfl
  · simp [hs6,s5,hs4,hs3,s2,s1,hs0,F,directoryFrame]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDispatch
section
/-! # Sparse role selection on a physical team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The small decision tree at the entry to a range. An unrelated team skips its payload. -/
inductive Decision where
  | skip | invalid
  | active (mode : Role)
  | test (x y : Reg) (yes no : Decision)

/-- Compile the decisions to physical comparison instructions. -/
def Decision.code : Decision → Code
  | .skip => .nop
  | .invalid => .reject
  | .active m => scan m.bitCode
  | .test x y a b => .ifEq x y a.code b.code

/-- Interpret the same decisions on the current team, tag, and endpoint words.
The outer option rejects malformed tags; the inner option omits nonincident ranges. -/
def Decision.role (s : Bank w) : Decision → Option (Option Role)
  | .skip => some none
  | .invalid => none
  | .active m => some (some m)
  | .test x y a b => if s x = s y then a.role s else b.role s

/-- Maximum number of comparisons before reaching the selected role. -/
def Decision.depth : Decision → ℕ
  | .test _ _ a b => 1+max a.depth b.depth
  | _ => 0

/-- The actual team-side tests for shared and data intervals. -/
def decision : Decision :=
  .test 8 2
    (.test 0 9 (.test 9 10 (.active .sharedHere) (.active .receiveA))
      (.test 0 10 (.active .receiveB) .skip))
    (.test 8 1
      (.test 0 9 (.test 9 10 (.active .dataHere) (.active .sendData))
        (.test 0 10 (.active .receiveB) .skip))
      .invalid)

/-- The emitted decision tree is the one used by the native evaluator. -/
theorem decision_code : decision.code = dispatch := rfl

/-- Memory after skipping or processing this range. -/
def finishedMemory (role : Option Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (bits : ℕ → Bool) : Memory w :=
  role.elim m fun mode => rangeMemory mode pub s m bits (s 11).val

/-- The bit-dependent cost is charged to the selected endpoint only. -/
def payloadCost (role : Option Role) (len : ℕ) : ℕ :=
  role.elim 0 fun mode => len*(mode.bitCode.slots+2)

/-- A range selected at the current team has safe arithmetic and passes all sender checks
in the sequence of true memories. An unselected range needs no payload checks. -/
def Ready (role : Option Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) (bits : ℕ → Bool) : Prop :=
  ∀ mode, role = some mode → ∀ j < (s 11).val, ∀ t, sameRange (Function.update s 16 (Fin.ofNat _ j)) t →
    mode.permits pub t (rangeMemory mode pub s m bits j)

/-- Dispatch executes the chosen scan and preserves every lower register except its offset.
The total bound charges the number of comparisons even for skipped ranges. -/
theorem Decision.run {D : Decision} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bits : ℕ → Bool) {role : Option Role}
    (hrole : D.role s = some role) (h1 : s 1 = 1) (h0 : s 16 = 0)
    (ok : Ready role pub s m bits) :
    ∃ es t, Runs pub macros D.code s m es t (finishedMemory role pub s m bits) ∧
      (∀ i : Reg, i.val < 16 → t i = s i) ∧ traceCost es ≤ D.depth + payloadCost role (s 11).val + 1 := by
  induction D with
  | invalid => cases hrole
  | skip =>
    cases hrole
    exact ⟨_,_,Runs.localStep _ rfl rfl,fun _ _ => rfl,le_rfl⟩
  | active mode =>
    cases hrole
    obtain ⟨es,t,r,hl,hc⟩ := scan_runs mode pub macros s m bits h1 h0 (ok mode rfl)
    refine ⟨es,t,r,fun i hi => ?_,by simpa [Decision.depth,payloadCost] using hc⟩
    exact (hl i hi.le).trans (Function.update_of_ne (fun he => by subst i; omega) ..)
  | test x y a b iha ihb =>
    by_cases eq : s x = s y
    · have hr : a.role s = some role := by simpa [Decision.role,eq] using hrole
      obtain ⟨es,t,r,hl,hc⟩ := iha hr
      refine ⟨_,t,.ifEq (by rw [ite_eq_left eq]; exact r),hl,?_⟩
      change 1 + traceCost es ≤ 1 + max a.depth b.depth + _ + 1
      omega
    · have hr : b.role s = some role := by simpa [Decision.role,eq] using hrole
      obtain ⟨es,t,r,hl,hc⟩ := ihb hr
      refine ⟨_,t,.ifEq (by rw [ite_eq_right eq]; exact r),hl,?_⟩
      change 1 + traceCost es ≤ 1 + max a.depth b.depth + _ + 1
      omega

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionModel
section
/-! # The transmission interval as a physical memory operation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Normalize the scratch and directory registers, retaining just the fields needed for
an interval. The table interpreter need not actually initialize these scratch words. -/
def Range.bank (r : Range w) (self : Word w) : Bank w := fun i =>
  match i.val with
  | 0 => self
  | 1 => 1
  | 8 => r.kind
  | 9 => r.teamA
  | 10 => r.teamB
  | 11 => r.width
  | 12 => r.source
  | 13 => r.dstA
  | 14 => r.dstB
  | 15 => r.ordinal
  | 16 => 0
  | _ => 0

/-- Selecting the team-side role only requires the public descriptor and the team number. -/
def Range.selected (r : Range w) (self : Word w) : Option (Option Role) :=
  decision.role (r.bank self)

/-- The expected addressed memory transformation on the selected team. -/
def Range.apply (r : Range w) (self : Word w) (pub : Arg → Word w) (m : Memory w) (bits : ℕ → Bool) : Memory w :=
  (r.selected self).elim m (fun role => finishedMemory role pub (r.bank self) m bits)

/-- The number of payload bits handled by this team. -/
def Range.teamCost (r : Range w) (self : Word w) : ℕ :=
  (r.selected self).elim 0 (fun role => payloadCost role r.width.val)

private theorem fields {r : Range w} {self : Word w} {s : Bank w} (hr : rangeBank s = r)
    (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0) :
    ∀ i : Reg, i = 0 ∨ i = 1 ∨ i = 2 ∨ (8 ≤ i.val ∧ i.val ≤ 15) → s i = r.bank self i := by
  intro i hi
  subst r
  rcases hi with rfl | rfl | rfl | h
  · exact hself
  · exact h1
  · exact h0
  · rcases i with ⟨i,hi⟩
    obtain ⟨hlo,hhi⟩ := h
    interval_cases i <;> rfl

/-- Scratch contents cannot change which interval a team selects. -/
theorem Range.role_eq {r : Range w} {s : Bank w} {self : Word w}
    (hr : rangeBank s = r) (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0) :
    decision.role s = r.selected self := by
  have h := fields hr hself h1 h0
  simp only [Range.selected,decision,Decision.role,h 0 (by decide),h 1 (by decide),
    h 2 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide)]

/-- The ideal memory after any number of processed bits is independent of scratch values
and the directory cursors. The endpoint address and source are re-read from the real memory
at that bit. -/
theorem Range.memory_eq {r : Range w} {s : Bank w} {self : Word w}
    (hr : rangeBank s = r) (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0)
    (mode : Role) (pub : Arg → Word w) (m : Memory w) (bits : ℕ → Bool) (k : ℕ) :
    rangeMemory mode pub s m bits k = rangeMemory mode pub (r.bank self) m bits k := by
  have h := fields hr hself h1 h0
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rangeMemory, ih]
    cases mode <;>
      simp only [Role.output,write,endpointNat_eq,Function.update_self,Function.update_of_ne (by decide : (1 : Reg) ≠ 16),
        Function.update_of_ne (by decide : (2 : Reg) ≠ 16),Function.update_of_ne (by decide : (9 : Reg) ≠ 16),
        Function.update_of_ne (by decide : (10 : Reg) ≠ 16),Function.update_of_ne (by decide : (12 : Reg) ≠ 16),
        Function.update_of_ne (by decide : (13 : Reg) ≠ 16),Function.update_of_ne (by decide : (14 : Reg) ≠ 16),
        Function.update_of_ne (by decide : (15 : Reg) ≠ 16),
        h 1 (by decide),h 2 (by decide),h 9 (by decide),h 10 (by decide),h 12 (by decide),
        h 13 (by decide),h 14 (by decide),h 15 (by decide)]

/-- The forward dispatch theorem returns the pure addressed memory transformation of its row. -/
theorem Range.finished_eq {r : Range w} {s : Bank w} {self : Word w} {role : Option Role}
    (hr : rangeBank s = r) (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0)
    (sel : r.selected self = some role) (pub : Arg → Word w) (m : Memory w) (bits : ℕ → Bool) :
    finishedMemory role pub s m bits = r.apply self pub m bits := by
  rw [Range.apply,sel]
  cases role with
  | none => rfl
  | some mode =>
    change rangeMemory mode pub s m bits (s 11).val = rangeMemory mode pub (r.bank self) m bits r.width.val
    rw [Range.memory_eq hr hself h1 h0, show s 11 = r.width from congrArg Range.width hr]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end
