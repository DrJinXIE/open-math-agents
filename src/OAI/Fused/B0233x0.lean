-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0223
import OAI.Fused.B0208

-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMFrame
section
/-! # Register and memory effects of the fixed residue-reader loop bodies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

variable {w : ℕ}

/-- All recorded signs are positive, with exactly the given sequence of
binary choices and the given number of ticks. -/
def TraceOK (es : List (TeamRAM.Event w)) (bits : List Bool) (ticks : ℕ) : Prop :=
  es.length = ticks ∧ es.flatMap TeamRAM.Event.choices = bits ∧ ∀ e ∈ es, e.sign = .plus

/-- Combining two fragments concatenates choices and adds ticks. -/
theorem TraceOK.append {es fs : List (TeamRAM.Event w)} {bs cs : List Bool} {k l : ℕ}
    (h : TraceOK es bs k) (j : TraceOK fs cs l) : TraceOK (es ++ fs) (bs ++ cs) (k+l) := by
  rcases h with ⟨he,hb,hs⟩
  rcases j with ⟨je,jb,js⟩
  exact ⟨by simp [he,je], by simp [hb,jb], fun e h => (List.mem_append.mp h).elim (hs e) (js e)⟩

/-- An ordinary branch test contributes one tick and no guess. -/
theorem TraceOK.cons_tick {es : List (TeamRAM.Event w)} {bs : List Bool} {k : ℕ}
    (h : TraceOK es bs k) : TraceOK (tick w :: es) bs (k+1) := by
  rcases h with ⟨he,hb,hs⟩
  exact ⟨by simp [he], by simp [tick, hb], by simp [tick]; exact hs⟩

/-- Embed a natural address or counter into the current machine width. -/
def word (w n : ℕ) : Word w := Fin.ofNat _ n

@[simp] theorem word_zero (w : ℕ) : word w 0 = 0 := rfl

@[simp] theorem word_one (w : ℕ) : word w 1 = 1 := rfl

@[simp] theorem word_two (w : ℕ) : word w 2 = 2 := rfl

@[simp] theorem word_add (w i j : ℕ) : word w (i+j) = word w i + word w j := Fin.ext (Nat.add_mod ..)

theorem word_val (w n : ℕ) (h : n < 2^w) : (word w n).val = n := Nat.mod_eq_of_lt h

/-- The six externally supplied registers of the reader. -/
structure Frame where
  /-- Number of Boolean gates. -/
  gates : ℕ
  /-- Number of private binary guesses. -/
  guesses : ℕ
  /-- Address of the first three-word gate record. -/
  advice : ℕ
  /-- Address of the constant zero, at the start of the valuation bank. -/
  base : ℕ
  /-- Absolute address selected as output. -/
  output : ℕ
  /-- Number of query bits before the private guesses. -/
  query : ℕ

/-- The input frame is installed in the agreed register bank. -/
def Frame.loaded (d : Frame) (s : Bank w) : Prop :=
  s 32 = word w d.gates ∧ s 33 = word w d.guesses ∧ s 34 = word w d.advice ∧ s 35 = word w d.base ∧ s 36 = word w d.output ∧
    s 37 = word w d.query

/-- The invariant common to both loops: operand registers and scratch constants. -/
def Frame.stable (d : Frame) (s : Bank w) : Prop := d.loaded s ∧ s 38 = 1 ∧ s 39 = 0

/-- The valuation bank precedes the advice bank, and the end sentinel for the
last three-word record fits in a word. -/
def Frame.fits (d : Frame) (w : ℕ) : Prop :=
  gateBase d.base d.query d.guesses + d.gates ≤ d.advice ∧ d.advice + 3 * d.gates < 2^w

/-- The six setup instructions put the first guess address and the zero
counter into their live registers. -/
theorem setup_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.loaded s) :
    let e := effect false s m setup
    d.stable e.bank ∧ e.bank 40 = word w (d.base + 2 + d.query) ∧ e.bank 41 = 0 ∧
      e.mem = m ∧ TraceOK e.trace [] 6 := by
  rcases hs with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  simp [setup, Code.block, effect, Frame.stable, Frame.loaded, Function.update, BinaryOp.eval,
    TraceOK, tick, h₀,h₁,h₂,h₃,h₄,h₅]; rfl

/-- Guess body writes one raw bit at the current cursor and increments both
counters. Its branch takes five ticks for either bit value. -/
theorem guess_effect (d : Frame) (s : Bank w) (m : Memory w) (b : Bool) (hs : d.stable s)
    (cursor i : ℕ) (hc : s 40 = word w cursor) (hi : s 41 = word w i) (hfit : cursor < 2^w) :
    let e := effect b s m guessBody
    d.stable e.bank ∧ e.bank 40 = word w (cursor + 1) ∧ e.bank 41 = word w (i + 1) ∧
      e.mem = Function.update m cursor (wordBit w b) ∧ TraceOK e.trace [b] 5 := by
  rcases hs with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩, h₆, h₇⟩
  cases b <;>
    simp [guessBody, Code.block, effect, Frame.stable, Frame.loaded, Function.update, BinaryOp.eval,
      TraceOK, tick, choiceTick, wordBit, h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hc,hi, word_val _ _ hfit]; rfl

/-- The three actual shared words at a gate's instruction pointer. -/
def Row.atAddress (r : Row) (m : Memory w) (ip : ℕ) : Prop :=
  m ip = word w r.left ∧ m (ip + 1) = word w r.right ∧ m (ip + 2) = wordBit w r.invert

/-- Word-level implementation of a row using its three advised operands and
the two indirectly addressed values. -/
theorem gate_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.stable s)
    (cursor i ip : ℕ) (hc : s 40 = word w cursor) (hi : s 41 = word w i) (hp : s 42 = word w ip)
    (r : Row) (hr : r.atAddress m ip) (hl : r.left < 2^w) (hright : r.right < 2^w)
    (hfit : cursor < 2^w) (hip : ip + 2 < 2^w) :
    let e := effect false s m gateBody
    d.stable e.bank ∧ e.bank 40 = word w (cursor + 1) ∧ e.bank 41 = word w (i + 1) ∧
      e.bank 42 = word w (ip + 3) ∧ e.mem = Function.update m cursor (r.value m) ∧
      TraceOK e.trace [] 13 := by
  rcases hs with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩, h₆, h₇⟩
  rcases hr with ⟨hr₀,hr₁,hr₂⟩
  have ip₀ : ip < 2^w := by omega
  have ip₁ : ip+1 < 2^w := by omega
  have hstep (j : ℕ) : word w j + 1 = word w (j+1) := (word_add w j 1).symm
  simp only [gateBody, Code.block, effect]
  simp [Frame.stable, Frame.loaded, Function.update, BinaryOp.eval,
    TraceOK, tick, Row.value, h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hc,hi,hp,
    hstep, -word_add, word_val _ _ hfit, word_val _ _ hip, word_val _ _ ip₀, word_val _ _ ip₁,
    word_val _ _ hl, word_val _ _ hright, hr₀,hr₁,hr₂, Nat.add_assoc]

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMScan
section
/-!
# Sequential scans of binary choices and shared gate records

The first scan consumes exactly one branch per private input bit. The second
scan is deterministic. Neither scans the exponential set of possible grid
points or uses a full pin as an address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM RoutingISA
variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- One complete structured execution with prescribed positive weight, binary
choices, clock and final memory. -/
def Exact (c : Code) (s : Bank w) (m : Memory w) (bs : List Bool) (k : ℕ)
    (z : Bank w) (mz : Memory w) : Prop :=
  ∃ es, Runs pub macros c s m es z mz ∧ TraceOK es bs k

variable {pub macros}

/-- Concatenation of positive-weight executions. -/
theorem Exact.seq {c d : Code} {s t z : Bank w} {m mt mz : Memory w} {bs cs : List Bool}
    {a b : ℕ} (h : Exact pub macros c s m bs a t mt)
    (j : Exact pub macros d t mt cs b z mz) :
    Exact pub macros (.seq c d) s m (bs++cs) (a+b) z mz := by
  obtain ⟨es,he,ke⟩ := h
  obtain ⟨fs,hf,kf⟩ := j
  exact ⟨es++fs,.seq he hf,ke.append kf⟩

/-- Sequentially store the guessed words at consecutive addresses. -/
def putBits (m : Memory w) (start : ℕ) : List Bool → Memory w
  | [] => m
  | b :: bs => putBits (Function.update m start (wordBit w b)) (start+1) bs

/-- Sequentially evaluate gate rows, assigning their fresh destinations. -/
def putRows (m : Memory w) (start : ℕ) : List Row → Memory w
  | [] => m
  | r :: rs => putRows (Function.update m start (r.value m)) (start+1) rs

/-- Advice records at the given start and all their source addresses fit. -/
def loadedRows (m : Memory w) (ip : ℕ) : List Row → Prop
  | [] => True
  | r :: rs => r.atAddress m ip ∧ r.left < 2^w ∧ r.right < 2^w ∧ loadedRows m (ip+3) rs

/-- Memory strictly below the first record is independent of all advice words. -/
theorem loadedRows_congr {m m' : Memory w} (ip : ℕ) (rs : List Row)
    (h : ∀ j ≥ ip, m' j = m j) (hs : loadedRows m ip rs) : loadedRows m' ip rs := by
  induction rs generalizing ip with
  | nil => trivial
  | cons r rs ih =>
    rcases hs with ⟨⟨h₀,h₁,h₂⟩, hl, hr, rest⟩
    exact ⟨⟨(h _ le_rfl).trans h₀, (h _ (by omega)).trans h₁, (h _ (by omega)).trans h₂⟩, hl, hr,
      ih _ (fun j hj => h _ (by omega)) rest⟩

variable (pub macros)

/-- The loop over private binary words has exactly one execution for the
specified choices, including its final guard test. -/
theorem guess_loop (d : Frame) (bs : List Bool) (s : Bank w) (m : Memory w) (i start : ℕ)
    (hs : d.stable s) (hi : s 41 = word w i) (hc : s 40 = word w start)
    (hn : i + bs.length = d.guesses) (hbound : d.guesses < 2^w)
    (hspace : start + bs.length < 2^w) :
    ∃ z, Exact pub macros (.whileLt 41 33 guessBody) s m bs (6 * bs.length + 1) z
      (putBits m start bs) ∧ d.stable z ∧ z 40 = word w (start+bs.length) := by
  induction bs generalizing s m i start with
  | nil =>
    have eq : i = d.guesses := by simpa using hn
    have endLoop : ¬s 41 < s 33 := by simp [hi,hs.1.2.1,eq]
    exact ⟨s, ⟨[tick w], .whileDone endLoop, by simp [TraceOK,tick]⟩, hs, by simpa using hc⟩
  | cons b bs ih =>
    have hit : i < d.guesses := by simp at hn; omega
    have guard : s 41 < s 33 := by
      change (s 41).val < (s 33).val
      rw [hi,hs.1.2.1,word_val _ _ (hit.trans hbound),word_val _ _ hbound]
      exact hit
    let e := effect b s m guessBody
    obtain ⟨hs', hc', hi', hm', ht⟩ := guess_effect d s m b hs start i hc hi (by simp at hspace; omega)
    obtain ⟨z,⟨es,hr,he⟩,hstable,hcursor⟩ := ih e.bank e.mem (i+1) (start+1) hs' hi' hc'
      (by simp at hn; omega) (by simp at hspace; omega)
    have step := Runs.whileStep guard (guessBody_runs pub macros b s m) hr
    have tr := (ht.append he).cons_tick
    refine ⟨z, ⟨tick w :: (e.trace ++ es), ?_, ?_⟩, hstable, ?_⟩
    · simpa only [putBits, ← hm'] using step
    · rw [show 6 * (b :: bs).length + 1 = 5 + (6*bs.length+1) + 1 by simp; omega]
      exact tr
    · simpa [Nat.add_assoc, Nat.add_comm 1] using hcursor

/-- The deterministic loop scans the actual three-word gate records.
Writes to the preceding valuation bank preserve the remaining advice. -/
theorem gate_loop (d : Frame) (rs : List Row) (s : Bank w) (m : Memory w) (i start ip : ℕ)
    (hs : d.stable s) (hi : s 41 = word w i) (hc : s 40 = word w start) (hp : s 42 = word w ip)
    (hn : i + rs.length = d.gates) (hbound : d.gates < 2^w)
    (hspace : start + rs.length ≤ ip) (hip : ip + 3 * rs.length < 2^w)
    (ha : loadedRows m ip rs) :
    ∃ z, Exact pub macros (.whileLt 41 32 gateBody) s m [] (14 * rs.length + 1) z
      (putRows m start rs) ∧ d.stable z := by
  induction rs generalizing s m i start ip with
  | nil =>
    have eq : i = d.gates := by simpa using hn
    have endLoop : ¬s 41 < s 32 := by simp [hi,hs.1.1,eq]
    exact ⟨s, ⟨[tick w], .whileDone endLoop, by simp [TraceOK,tick]⟩, hs⟩
  | cons r rs ih =>
    have hit : i < d.gates := by simp at hn; omega
    have guard : s 41 < s 32 := by
      change (s 41).val < (s 32).val
      rw [hi,hs.1.1,word_val _ _ (hit.trans hbound),word_val _ _ hbound]
      exact hit
    rcases ha with ⟨hrow, hl, hright, htail⟩
    let e := effect false s m gateBody
    obtain ⟨hs', hc', hi', hp', hm', ht⟩ := gate_effect d s m hs start i ip hc hi hp r hrow hl hright
      (by simp at hspace hip; omega) (by simp [Nat.mul_succ] at hip; omega)
    have ha' : loadedRows e.mem (ip+3) rs := by
      apply loadedRows_congr _ _ _ htail
      intro j hj
      rw [show e.mem = _ from hm', Function.update_of_ne (by simp at hspace; omega : j ≠ start)]
    obtain ⟨z,⟨es,hr,he⟩,hstable⟩ := ih e.bank e.mem (i+1) (start+1) (ip+3) hs' hi' hc' hp'
      (by simp at hn; omega) (by simp at hspace; omega) (by simp [Nat.mul_succ] at hip; omega) ha'
    have step := Runs.whileStep guard (gateBody_runs pub macros s m) hr
    have tr := (ht.append he).cons_tick
    refine ⟨z, ⟨tick w :: (e.trace ++ es), ?_, ?_⟩, hstable⟩
    · simpa only [putRows, ← hm'] using step
    · rw [show 14 * (r :: rs).length + 1 = 13 + (14*rs.length+1) + 1 by simp; omega]
      exact tr

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyScatter
section
/-!
# Native accumulation of the team's private monomial exponents

The input stream alternates a coordinate with its nonnegative increment. Registers
48, 49, 50, 51, and 63 hold the tally base, dimension, current record pointer,
end pointer, and one. The fragment uses registers 52 through 56 for scratch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyScatter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val word_add TraceOK effect effect_runs)

/-- The pair of instructions reading a word at the record cursor and advancing it. -/
def readNext (dst : Reg) : Code := .seq (.load dst 50) (.binary .add 50 50 63)

/-- Compute the prospective new value before the unsigned overflow test. -/
def sumStep : Code := .seq (.load 55 54) (.binary .add 56 55 53)

/-- Read a complete record, check its coordinate and both additions, then store
the new tally. Each check occupies an actual instruction in the fixed ISA. -/
def body : Code := .seq (readNext 52) (.ifLt 50 51
  (.seq (readNext 53) (.ifLt 52 49
    (.seq (.binary .add 54 48 52) (.ifLt 54 48 .reject
      (.seq sumStep (.ifLt 56 55 .reject (.store 54 56)))))
    .reject))
  .reject)

/-- Fall through only after the record cursor reaches the precise end pointer. -/
def scatter : Code := .seq (.whileLt 50 51 body) (.ifEq 50 51 .nop .reject)

/-- All registers outside the designated writable scratch/cursor range are preserved. -/
def Preserved {w : ℕ} (s t : Bank w) : Prop :=
  ∀ j, j ≠ 50 → j ≠ 52 → j ≠ 53 → j ≠ 54 → j ≠ 55 → j ≠ 56 → t j = s j

/-- The input and preserved registers identify a valid scatter call. -/
def Loaded {w : ℕ} (s : Bank w) (base dim cursor stop : ℕ) : Prop :=
  (s 48).val = base ∧ (s 49).val = dim ∧ (s 50).val = cursor ∧
    (s 51).val = stop ∧ (s 63).val = 1

/-- Coordinate and increment words at the successive record addresses. -/
def RecordsAt {w : ℕ} (m : Memory w) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | p, r :: rs => (m p).val = r.1 ∧ (m (p+1)).val = r.2 ∧ RecordsAt m (p+2) rs

/-- Total natural increment delivered to one physical tally address. -/
def incrementAt (base a : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | r :: rs => (if base+r.1 = a then r.2 else 0) + incrementAt base a rs

/-- Initial tally values plus the specified increments, as a word-addressed memory.
An address outside the record coordinates receives zero total increment. -/
def after {w : ℕ} (base : ℕ) (rs : List (ℕ × ℕ)) (m : Memory w) : Memory w :=
  fun a => m a + word w (incrementAt base a rs)

/-- Every tally address is disjoint from the contiguous advice records. -/
def Separate (base dim cursor stop : ℕ) : Prop :=
  ∀ i < dim, base+i < cursor ∨ stop ≤ base+i

private theorem add_val {w : ℕ} (x y : Word w) (h : x.val + y.val < 2^w) :
    (x+y).val = x.val+y.val := Nat.mod_eq_of_lt h

/-- Register preservation composes across successive records. -/
theorem Preserved.trans {w : ℕ} {s t u : Bank w} (h : Preserved s t)
    (h' : Preserved t u) : Preserved s u :=
  fun i a b c d e f => (h' i a b c d e f).trans (h i a b c d e f)

/-- One complete in-range record consumes twelve ticks, including all three
arithmetic/coordinate guards and the check that the second record word exists. -/
theorem body_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {base dim p stop i v : ℕ} (hs : Loaded s base dim p stop)
    (hend : p+2 ≤ stop) (hi : i < dim) (haddr : base+i < 2^w)
    (hv : (m (base+i)).val + v < 2^w) (hrec : (m p).val = i) (hinc : (m (p+1)).val = v) :
    ∃ es t, Runs pub mac body s m es t (Function.update m (base+i) (m (base+i) + m (p+1))) ∧
      Loaded t base dim (p+2) stop ∧ Preserved s t ∧ TraceOK es [] 12 := by
  rcases hs with ⟨hb,hd,hp,he,hone⟩
  have hstop : stop < 2^w := he ▸ (s 51).isLt
  let u := Function.update (Function.update s (52 : Reg) (m p)) (50 : Reg) (s 50+s 63)
  let t := Function.update (Function.update u (53 : Reg) (m (p+1))) (50 : Reg) (u 50+u 63)
  let y := Function.update t (54 : Reg) (t 48+t 52)
  let z := Function.update (Function.update y (55 : Reg) (m (base+i))) (56 : Reg) (m (base+i)+m (p+1))
  let e₁ := (effect false s m (readNext 52)).trace
  let e₂ := (effect false u m (readNext 53)).trace
  let e₃ := (effect false y m sumStep).trace
  have up : (u 50).val = p+1 := by
    simp only [u, Function.update_self]
    rw [add_val _ _ (by omega),hp,hone]
  have tp : (t 50).val = p+2 := by
    have ho : (u 63).val = 1 := by simpa [u,Function.update] using hone
    simp only [t, Function.update_self]
    rw [add_val _ _ (by omega), up, ho]
  have ya : (y 54).val = base+i := by
    simp only [y, Function.update_self]
    have a : (t 48).val = base := by simpa [t,u,Function.update] using hb
    have c : (t 52).val = i := by simpa [t,u,Function.update] using hrec
    rw [add_val _ _ (by omega),a,c]
  have run₁ : Runs pub mac (readNext 52) s m e₁ u m := by
    simpa [readNext, effect, u, e₁, hp, BinaryOp.eval, Function.update] using
      effect_runs pub mac false s m (readNext 52) (by decide)
  have run₂ : Runs pub mac (readNext 53) u m e₂ t m := by
    simpa [readNext, effect, t, e₂, up, BinaryOp.eval, Function.update] using
      effect_runs pub mac false u m (readNext 53) (by decide)
  have run₃ : Runs pub mac (.binary .add 54 48 52) t m [tick w] y m :=
    Runs.localStep m rfl rfl
  have run₄ : Runs pub mac sumStep y m e₃ z m := by
    have yi : y 53 = m (p+1) := by simp [y,t,Function.update]
    simpa [sumStep, effect, z, e₃, ya, yi, Function.update, BinaryOp.eval] using
      effect_runs pub mac false y m sumStep (by decide)
  have guard₁ : u 50 < u 51 := by
    change (u 50).val < (u 51).val
    have h : (u 51).val = stop := by simpa [u, Function.update] using he
    omega
  have guard₂ : t 52 < t 49 := by
    change (t 52).val < (t 49).val
    simp [t,u,Function.update,hrec,hd,hi]
  have guard₃ : ¬ y 54 < y 48 := by
    change ¬ (y 54).val < (y 48).val
    have h : (y 48).val = base := by simpa [y,t,u,Function.update] using hb
    omega
  have guard₄ : ¬ z 56 < z 55 := by
    change ¬ (z 56).val < (z 55).val
    simp only [z, Function.update_self]
    have hsum := add_val (m (base+i)) (m (p+1)) (by omega)
    simp [Function.update, hsum]
  let e₄ : TeamRAM.Event w := ⟨.ordinary (some (base+i, some (m (base+i)+m (p+1)))), [m (base+i)], [], .plus⟩
  have store : Runs pub mac (.store 54 56) z m [e₄] z (Function.update m (base+i) (m (base+i)+m (p+1))) := by
    have za : (z 54).val = base+i := by simpa [z,Function.update] using ya
    have zv : z 56 = m (base+i)+m (p+1) := by simp [z]
    simpa only [za, zv, e₄] using Runs.store pub mac 54 56 z m
  have branch₄ := Runs.ifLt (pub := pub) (macros := mac) (s := z) (m := m) (x := 56) (y := 55) (a := .reject) (b := .store 54 56)
    (by simpa only [ite_eq_right guard₄] using store)
  have branch₃ := Runs.ifLt (pub := pub) (macros := mac) (s := y) (m := m) (x := 54) (y := 48) (a := .reject) (b := .seq sumStep _)
    (by simpa only [ite_eq_right guard₃] using Runs.seq run₄ branch₄)
  have branch₂ := Runs.ifLt (pub := pub) (macros := mac) (s := t) (m := m) (x := 52) (y := 49) (a := .seq (.binary .add 54 48 52) _) (b := .reject)
    (by simpa only [ite_eq_left guard₂] using Runs.seq run₃ branch₃)
  have branch₁ := Runs.ifLt (pub := pub) (macros := mac) (s := u) (m := m) (x := 50) (y := 51) (a := .seq (readNext 53) _) (b := .reject)
    (by simpa only [ite_eq_left guard₁] using Runs.seq run₂ branch₂)
  refine ⟨_, z, Runs.seq run₁ branch₁, ?_, ?_, ?_⟩
  · simp [Loaded,z,y,t,u,Function.update,hb,hd,he,hone] at tp ⊢
    exact tp
  · intro j h₀ h₂ h₃ h₄ h₅ h₆
    simp [z,y,t,u,Function.update,h₀,h₂,h₃,h₄,h₅,h₆]
  · simp [TraceOK, e₁,e₂,e₃,e₄, effect, readNext, sumStep, tick]

end DiagonalTallyScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMCompare
section
/-! # Native check of the team's claimed subtotal row

Each check reads the claimed broadcast word and the independently accumulated local
counter. It advances both pointers exactly once on equality and rejects on disagreement.
Neither the instruction table nor the number of registers depends on the array length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- The current local word and the corresponding proposed broadcast word. -/
def readPair : Code := .block [.load 54 48, .load 55 50]

/-- Advance the local and broadcast cursors. Register 63 holds one. -/
def advancePair : Code := .block [.binary .add 48 48 63, .binary .add 50 50 63]

/-- One pair of word probes, followed by the equality guard. -/
def checkPair : Code := .seq readPair (.ifEq 54 55 advancePair .reject)

/-- Compare a contiguous local counter array to the team's row in the shared broadcast.
Registers 48,49 are the start and end of the local array, and 50 is the broadcast cursor. -/
def verifyRow : Code := .whileLt 48 49 checkPair

private theorem readPair_effect (s : Bank w) (m : Memory w) :
    let e := effect false s m readPair
    e.bank 54 = m (s 48).val ∧ e.bank 55 = m (s 50).val ∧
    e.bank 48 = s 48 ∧ e.bank 49 = s 49 ∧ e.bank 50 = s 50 ∧ e.bank 63 = s 63 ∧
    e.mem = m ∧ TraceOK e.trace [] 2 := by
  simp [readPair, effect, Code.block, TraceOK, Function.update]

private theorem advancePair_effect (s : Bank w) (m : Memory w) :
    let e := effect false s m advancePair
    e.bank 48 = s 48 + s 63 ∧ e.bank 49 = s 49 ∧ e.bank 50 = s 50 + s 63 ∧
    e.bank 63 = s 63 ∧ e.mem = m ∧ TraceOK e.trace [] 2 := by
  simp [advancePair, effect, Code.block, BinaryOp.eval, TraceOK, tick, Function.update]

private theorem checkPair_runs (s : Bank w) (m : Memory w) (hc : m (s 48).val = m (s 50).val) :
    ∃ es t, Runs pub macros checkPair s m es t m ∧ TraceOK es [] 5 ∧
      t 48 = s 48+s 63 ∧ t 49 = s 49 ∧ t 50 = s 50+s 63 ∧ t 63 = s 63 := by
  let e := effect false s m readPair
  let a := effect false e.bank m advancePair
  obtain ⟨h54,h55,h48,h49,h50,h63,hem,hTrace⟩ := readPair_effect s m
  obtain ⟨ha48,ha49,ha50,ha63,ham,haTrace⟩ := advancePair_effect e.bank m
  change e.mem = m at hem
  change a.mem = m at ham
  have read := effect_runs pub macros false s m readPair (by decide)
  change Runs pub macros readPair s m e.trace e.bank e.mem at read
  rw [hem] at read
  have inc := effect_runs pub macros false e.bank m advancePair (by decide)
  change Runs pub macros advancePair e.bank m a.trace a.bank a.mem at inc
  rw [ham] at inc
  have heq : e.bank 54 = e.bank 55 := h54.trans (hc.trans h55.symm)
  refine ⟨_,_, .seq read (.ifEq (by simpa only [heq, ite_true] using inc)), ?_, ?_⟩
  · simpa using hTrace.append haTrace.cons_tick
  · exact ⟨ha48.trans (congrArg₂ (·+·) h48 h63), ha49.trans h49,
      ha50.trans (congrArg₂ (·+·) h50 h63), ha63.trans h63⟩

/-- Equal arrays give an actual native returning path. Six ticks per coordinate suffice,
plus the final loop test. The check performs no guesses or stores. -/
theorem verifyRow_runs (len localAddr claimAddr : ℕ) (s : Bank w) (m : Memory w)
    (hlocal : localAddr+len < 2^w) (hclaim : claimAddr+len < 2^w)
    (hs : s 48 = word w localAddr) (he : s 49 = word w (localAddr+len))
    (hclaimreg : s 50 = word w claimAddr) (hone : s 63 = 1)
    (hmatch : ∀ i < len, m (localAddr+i) = m (claimAddr+i)) :
    ∃ es t, Runs pub macros verifyRow s m es t m ∧ TraceOK es [] (6*len+1) ∧
      t 48 = word w (localAddr+len) ∧ t 49 = s 49 ∧ t 50 = word w (claimAddr+len) ∧ t 63 = 1 := by
  induction len generalizing s localAddr claimAddr with
  | zero =>
    refine ⟨_,_, .whileDone (by rw [hs,he]; simp), ?_, ?_⟩
    · simp [TraceOK, tick]
    · exact ⟨hs, rfl, hclaimreg, hone⟩
  | succ len ih =>
    have hguard : s 48 < s 49 := by
      change (s 48).val < (s 49).val
      rw [hs,he,word_val _ _ (by omega),word_val _ _ hlocal]; omega
    have hm : m (s 48).val = m (s 50).val := by
      rw [hs,hclaimreg,word_val _ _ (by omega),word_val _ _ (by omega)]
      simpa using hmatch 0 (by omega)
    obtain ⟨es,t,hr,ht,h48,h49,h50,h63⟩ := checkPair_runs (pub := pub) (macros := macros) s m hm
    have h48' : t 48 = word w (localAddr+1) := by rw [h48,hs,hone,word_add,word_one]
    have h50' : t 50 = word w (claimAddr+1) := by rw [h50,hclaimreg,hone,word_add,word_one]
    obtain ⟨tail,z,hr',ht',hz48,hz49,hz50,hz63⟩ :=
      ih (localAddr+1) (claimAddr+1) t (by omega) (by omega) h48'
        (by rw [h49,he]; congr 1; omega) h50' (h63.trans hone)
        (fun i hi => by simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hmatch (i+1) (by omega))
    refine ⟨_,_,.whileStep hguard hr hr', ?_, ?_⟩
    · rw [show 6*(len+1)+1 = (5+(6*len+1))+1 by omega]
      exact (ht.append ht').cons_tick
    · refine ⟨?_, hz49.trans h49, ?_, hz63⟩
      · rw [hz48]; congr 1; omega
      · rw [hz50]; congr 1; omega

private theorem checkPair_necessary {s t : Bank w} {m mt : Memory w} {es}
    (hr : Runs pub macros checkPair s m es t mt) : m (s 48).val = m (s 50).val := by
  unfold checkPair at hr
  cases hr with
  | atom ha _ _ => cases ha
  | seq pre post =>
    let e := effect false s m readPair
    have he := effect_runs pub macros false s m readPair (by decide)
    obtain ⟨_, hbank, _⟩ := he.unique_of_deterministic (by decide) pre
    rw [← hbank] at post
    cases post with
    | atom ha _ _ => cases ha
    | ifEq run =>
      obtain ⟨h54,h55,_⟩ := readPair_effect s m
      by_contra hbad
      have hne : e.bank 54 ≠ e.bank 55 := fun eq => hbad (h54.symm.trans (eq.trans h55))
      rw [ite_eq_right hne] at run
      cases run with | atom ha _ _ => cases ha

/-- A normally returning check forces equality at every physical word.
The assertion holds for arbitrary claimed words and every genuine trace. -/
theorem verifyRow_sound (len localAddr claimAddr : ℕ) (s : Bank w) (m : Memory w)
    (hlocal : localAddr+len < 2^w) (hclaim : claimAddr+len < 2^w)
    (hs : s 48 = word w localAddr) (he : s 49 = word w (localAddr+len))
    (hclaimreg : s 50 = word w claimAddr) (hone : s 63 = 1)
    {t mt es} (hr : Runs pub macros verifyRow s m es t mt) :
    ∀ i < len, m (localAddr+i) = m (claimAddr+i) := by
  induction len generalizing s localAddr claimAddr es with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ len ih =>
    have hguard : s 48 < s 49 := by
      change (s 48).val < (s 49).val
      rw [hs,he,word_val _ _ (by omega),word_val _ _ hlocal]; omega
    unfold verifyRow at hr
    cases hr with
    | atom ha _ _ => cases ha
    | whileDone hg => contradiction
    | whileStep _ step loop =>
      have hm := checkPair_necessary step
      obtain ⟨fs,v,run,_,h48,h49,h50,h63⟩ := checkPair_runs (pub := pub) (macros := macros) s m hm
      obtain ⟨_, rfl, rfl⟩ := run.unique_of_deterministic (by decide) step
      intro i hi
      cases i with
      | zero => simpa [hs, hclaimreg, word_val _ _ (show localAddr < 2^w by omega),
          word_val _ _ (show claimAddr < 2^w by omega)] using hm
      | succ i =>
        have hx := ih (localAddr+1) (claimAddr+1) v (by omega) (by omega)
          (by rw [h48,hs,hone,word_add,word_one]) (by rw [h49,he]; congr 1; omega)
          (by rw [h50,hclaimreg,hone,word_add,word_one]) (h63.trans hone) loop i (by omega)
        simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hx

/-- Every row check has at most one execution, including the old words at all probes. -/
theorem verifyRow_unique {s t u : Bank w} {m mt mu : Memory w} {es fs}
    (a : Runs pub macros verifyRow s m es t mt) (b : Runs pub macros verifyRow s m fs u mu) :
    es = fs ∧ t = u ∧ mt = mu := a.unique_of_deterministic (by decide) b

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryWriter
section
/-! # Native stores for the seven-word placement directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word word_val word_add)

variable {w : ℕ}

/-- Chronological stores at consecutive natural addresses. -/
def putWords (m : Memory w) (atWord : ℕ) : List (Word w) → Memory w
  | [] => m
  | x::xs => putWords (Function.update m atWord x) (atWord+1) xs

/-- The seven-word writer fills just the declared interval. -/
theorem putWords_outside (m : Memory w) (a j : ℕ) (xs : List (Word w))
    (outside : j < a ∨ a + xs.length ≤ j) : putWords m a xs j = m j := by
  induction xs generalizing a m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at outside
    rw [putWords, ih (Function.update m a x) (a+1) (by omega), Function.update_of_ne (by omega : j ≠ a)]

/-- The output directory can be appended by emitting successive record intervals. -/
theorem putWords_append (m : Memory w) (a : ℕ) (xs ys : List (Word w)) :
    putWords m a (xs++ys) = putWords (putWords m a xs) (a+xs.length) ys := by
  induction xs generalizing m a with
  | nil => simp [putWords]
  | cons x xs ih => simp only [List.cons_append, List.length_cons, putWords, ih]; congr 1; omega

/-- The word at any written address is the matching source-list element. -/
theorem putWords_read (m : Memory w) (a : ℕ) (xs : List (Word w)) (i : Fin xs.length) :
    putWords m a xs (a+i) = xs[i] := by
  induction xs generalizing m a with
  | nil => exact i.elim0
  | cons x xs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero, Nat.add_zero, putWords]
      rw [putWords_outside _ _ _ _ (Or.inl (by omega)), Function.update_self]
      rfl
    · simp only [Fin.val_succ, putWords]
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih (Function.update m a x) (a+1) k

/-- A list of store/increment instructions copies exactly the requested registers into
memory, preserving their values and advancing the cursor once per word. -/
theorem pushWords_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (rs : List Reg)
    (s : Bank w) (m : Memory w) (a : ℕ) (hc : s 20 = word w a) (hu : s 1 = 1)
    (hfit : a + rs.length < 2^w) (hreg : ∀ r ∈ rs, r ≠ 20) :
    ∃ es, Runs pub macros (pushWords rs) s m es
      (Function.update s 20 (word w (a+rs.length))) (putWords m a (rs.map s)) ∧
      traceCost es = 2*rs.length+1 := by
  induction rs generalizing s m a with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, List.map_nil, putWords, pushWords, ← hc, Function.update_eq_self]
    exact ⟨_, Runs.localStep m rfl rfl, rfl⟩
  | cons r rs ih =>
    simp only [List.length_cons] at hfit
    have ha : (s 20).val = a := hc ▸ word_val w a (by omega)
    let m' := Function.update m a (s r)
    let s' := Function.update s 20 (word w (a+1))
    have store := Runs.store pub macros 20 r s m
    rw [ha] at store
    have add : Runs pub macros (.binary .add 20 20 1) s m' [tick w] s' m' := by
      apply Runs.localStep _ rfl
      simp only [s',Code.atom,BinaryOp.eval,hc,hu,word_add,DiagonalResidueRAM.word_one]
      rfl
    have hs' : s' 1 = 1 := by simpa [s'] using hu
    obtain ⟨es,h,ct⟩ := ih s' m' (a+1) (Function.update_self ..) hs' (by omega)
      (fun v hv => hreg v (List.mem_cons_of_mem _ hv))
    have map_eq : rs.map s' = rs.map s := by
      apply List.map_congr_left
      intro v hv
      exact Function.update_of_ne (hreg v (List.mem_cons_of_mem _ hv)) ..
    have rend : Function.update s' 20 (word w (a+1+rs.length)) =
        Function.update s 20 (word w (a+(rs.length+1))) := by
      dsimp only [s']; rw [Function.update_idem]; congr 2; omega
    rw [rend, map_eq] at h
    exact ⟨_, .seq store (.seq add h), by
      change 1+(1+traceCost es) = 2*(rs.length+1)+1
      omega⟩

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterDigits
section
/-! # Scattering routed and locally chosen bits to one physical packet

The selector and crossing words have separate read cursors. Every visited packet
position advances the write cursor, including unused reserved positions. Only a
private position issues a binary choice. The ordinary assembly trace, including
the old value observed at each store, is determined by these choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

/-- Origin of a bit in the owned part of the fixed packet reservation. -/
inductive Mode
  | selector | crossing | privateBit | unused
  deriving DecidableEq

/-- Realization of a position. A private position supplies exactly one Boolean choice. -/
inductive Digit
  | selector | crossing | privateBit (bit : Bool) | unused
  deriving DecidableEq

/-- Instruction kind determined before guessing a local bit. -/
def Digit.mode : Digit → Mode
  | .selector => .selector | .crossing => .crossing | .privateBit _ => .privateBit | .unused => .unused

/-- Ordered nondeterministic input consumed by this one instruction fragment. -/
def Digit.choices : Digit → List Bool
  | .privateBit b => [b] | _ => []

/-- The fixed code for one locally guessed bit once its branch is selected. -/
def writeLocal (b : Bool) : Code := .block [
  .constant 60 (if b then 1 else 0), .store 38 60, .binary .add 38 38 59]

/-- One physical source word is loaded at the source cursor and stored at the packet cursor. -/
def copyDigit (src : Reg) : Code := .block [
  .load 60 src, .store 38 60, .binary .add src src 59, .binary .add 38 38 59]

/-- Read cursors are 36 and 37, the destination cursor is 38, and 59 contains one. -/
def Mode.code : Mode → Code
  | .selector => copyDigit 36 | .crossing => copyDigit 37
  | .privateBit => .choose (writeLocal true) (writeLocal false)
  | .unused => .binary .add 38 38 59

/-- Symbolic result of the native opcodes, including chronological read and write events. -/
def Digit.step {w : ℕ} (d : Digit) (s : Bank w) (m : Memory w) : Effect w :=
  effect (match d with | .privateBit b => b | _ => false) s m d.mode.code

/-- Each selected digit has its actual physical execution. -/
theorem step_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (d : Digit) (s : Bank w) (m : Memory w) :
    Runs pub mac d.mode.code s m (d.step s m).trace (d.step s m).bank (d.step s m).mem := by
  apply effect_runs
  cases d <;> rfl

/-- Every returning single-slot execution is the realization of one matching digit. -/
theorem step_inv {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {k : Mode} {s : Bank w} {m es t mt} (run : Runs pub mac k.code s m es t mt) :
    ∃ d : Digit, d.mode = k ∧ es = (d.step s m).trace ∧ t = (d.step s m).bank ∧ mt = (d.step s m).mem := by
  cases k with
  | selector => exact ⟨.selector,rfl,run.unique_of_deterministic (by decide) (step_run _ _ .selector ..)⟩
  | crossing => exact ⟨.crossing,rfl,run.unique_of_deterministic (by decide) (step_run _ _ .crossing ..)⟩
  | unused => exact ⟨.unused,rfl,run.unique_of_deterministic (by decide) (step_run _ _ .unused ..)⟩
  | privateBit =>
    cases run with
    | atom ha _ _ => cases ha
    | choose bit body =>
      cases bit
      all_goals
        have equal := body.unique_of_deterministic (by decide)
          (effect_runs _ _ false s m _ (by decide))
        obtain ⟨rfl,rfl,rfl⟩ := equal
      · exact ⟨.privateBit false,rfl,rfl,rfl,rfl⟩
      · exact ⟨.privateBit true,rfl,rfl,rfl,rfl⟩

/-- A digit contributes at most four positive ordinary events. -/
theorem Digit.trace_spec {w : ℕ} (d : Digit) (s : Bank w) (m : Memory w) :
    let tr := (d.step s m).trace
    TraceOK tr d.choices tr.length ∧ tr.length ≤ 4 ∧ traceCost tr = tr.length := by
  cases d with
  | privateBit bit => cases bit <;> simp [Digit.step, Digit.mode, Digit.choices, Mode.code,
      writeLocal,Code.block,effect,TraceOK,choiceTick,tick,traceCost,VPVNP.RAMBuckets.cost,
      TeamTranscript.Action.extra]
  | _ => simp [Digit.step, Digit.mode, Digit.choices, Mode.code,copyDigit,Code.block,
      effect,TraceOK,tick,traceCost,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]

/-- A fixed packet layout compiles into actual byte-ISA statements, one per reserved word. -/
def program : List Mode → Code
  | [] => .nop
  | a::as => .seq a.code (program as)

/-- Execution on the stream of locally chosen bits. -/
def result {w : ℕ} : List Digit → Bank w → Memory w → Effect w
  | [],s,m => ⟨s,m,[tick w]⟩
  | d::ds,s,m =>
    let head := d.step s m
    let tail := result ds head.bank head.mem
    {tail with trace := head.trace++tail.trace}

/-- Every local-choice assignment realizes a path with exactly the corresponding memory image. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (ds : List Digit) (s : Bank w) (m : Memory w) :
    Runs pub mac (program (ds.map Digit.mode)) s m (result ds s m).trace (result ds s m).bank
      (result ds s m).mem := by
  induction ds generalizing s m with
  | nil => exact Runs.localStep _ rfl rfl
  | cons d ds ih => exact (step_run _ _ _ _ _).seq (ih _ _)

/-- Conversely, every returning run determines the local bit assignment and its complete trace. -/
theorem program_run_inv {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (ks : List Mode) {s : Bank w} {m es t mt} (h : Runs pub mac (program ks) s m es t mt) :
    ∃ ds, ds.map Digit.mode = ks ∧ es = (result ds s m).trace ∧ t = (result ds s m).bank ∧
      mt = (result ds s m).mem := by
  induction ks generalizing s m es t mt with
  | nil => exact ⟨[],rfl,h.unique_of_deterministic (by decide) (program_run _ _ [] ..)⟩
  | cons k ks ih =>
    obtain ⟨_,_,_,_,he,h1,h2⟩ := Runs.seq_iff.mp h
    obtain ⟨d,hd,rfl,rfl,rfl⟩ := step_inv h1
    obtain ⟨ds,hs,rfl,rfl,rfl⟩ := ih h2
    exact ⟨d::ds,by simp [hd,hs],he,rfl,rfl⟩

/-- Native choices, sign, and word-operation cost of a packet layout with all reserved positions. -/
theorem result_trace {w : ℕ} (ds : List Digit) (s : Bank w) (m : Memory w) :
    let tr := (result ds s m).trace
    TraceOK tr (ds.flatMap Digit.choices) tr.length ∧ traceCost tr ≤ 4*ds.length+1 := by
  induction ds generalizing s m with
  | nil => simp [result,TraceOK,tick,traceCost,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]
  | cons d ds ih =>
    obtain ⟨h₁,h₂,h₃⟩ := d.trace_spec s m
    obtain ⟨t₁,t₂⟩ := ih (d.step s m).bank (d.step s m).mem
    refine ⟨by simpa [result] using h₁.append t₁, ?_⟩
    simp only [result, traceCost, VPVNP.RAMBuckets.cost_append, List.length_cons]
    change traceCost (d.step s m).trace + traceCost _ ≤ _
    omega

/-- Once the fixed layout is known, the sequence of private choices distinguishes every realization. -/
theorem choices_injective {a b : List Digit} (hm : a.map Digit.mode = b.map Digit.mode)
    (hc : a.flatMap Digit.choices = b.flatMap Digit.choices) : a = b := by
  induction a generalizing b with
  | nil => simpa using hm.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at hm
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at hm
      obtain ⟨hh,ht⟩ := hm
      cases x <;> cases y <;> simp [Digit.mode] at hh <;>
        simp [Digit.choices] at hc <;> first
        | exact congrArg (List.cons _) (ih ht hc)
        | exact congrArg₂ List.cons (congrArg Digit.privateBit hc.1) (ih ht hc.2)

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end
