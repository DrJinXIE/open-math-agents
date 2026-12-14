-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0233x0
import OAI.Fused.B0106x0
import OAI.Fused.B0233x2

-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMSum
section
/-! # Summing a column of team subtotals

The verified broadcast is team-major. The values for one fixed coordinate
therefore lie at a regular stride. This fixed table reads exactly those words and
accumulates their sum in a single register, leaving every input array untouched.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- One probe of the current team subtotal. Advance by one row's width. -/
def sumOne : Code := .block [.load 54 48, .binary .add 52 52 54,
  .binary .add 48 48 49, .binary .add 51 51 63]

/-- The column loop. Registers 48–52 carry the pointer, stride, team limit,
current team, and sum. Register 63 holds one. -/
def sumColumn : Code := .whileLt 51 50 sumOne

/-- Word sum of a finite strided sequence, read from the actual memory. -/
def stridedSum (m : Memory w) (stride : ℕ) (ptr : ℕ) : ℕ → Word w
  | 0 => 0
  | n+1 => m ptr + stridedSum m stride (ptr+stride) n

/-- The strided scan visits each broadcast subtotal exactly once. -/
theorem stridedSum_eq (m : Memory w) (stride ptr n : ℕ) :
    stridedSum m stride ptr n = ∑ i : Fin n, m (ptr+stride*i.val) := by
  induction n generalizing ptr with
  | zero => simp [stridedSum]
  | succ n ih =>
    rw [stridedSum, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.mul_succ]
    congr 1
    omega

/-- The registers outside the loop's four scratch destinations survive it. -/
def ColumnFrame (s t : Bank w) : Prop :=
  ∀ j : Reg, j ≠ 48 → j ≠ 51 → j ≠ 52 → j ≠ 54 → t j = s j

private theorem sumOne_effect (s : Bank w) (m : Memory w) :
    let e := effect false s m sumOne
    e.bank 48 = s 48+s 49 ∧ e.bank 51 = s 51+s 63 ∧
    e.bank 52 = s 52+m (s 48).val ∧ ColumnFrame s e.bank ∧
    e.mem = m ∧ TraceOK e.trace [] 4 := by
  simp [sumOne, Code.block, effect, BinaryOp.eval, TraceOK, tick, ColumnFrame, Function.update]
  intro j ha hb hc hd
  simp [ha, hb, hc, hd]

/-- Native evaluation of a whole column. Its full trace has five ticks per
word and a final loop test. All accumulation takes place at word width. -/
theorem sumColumn_runs (len i ptr stride : ℕ) (s : Bank w) (m : Memory w)
    (hptr : ptr + stride*len < 2^w) (hidx : i+len < 2^w)
    (h48 : s 48 = word w ptr) (h49 : s 49 = word w stride)
    (h50 : s 50 = word w (i+len)) (h51 : s 51 = word w i) (h63 : s 63 = 1) :
    ∃ es t, Runs pub macros sumColumn s m es t m ∧ TraceOK es [] (5*len+1) ∧
      t 48 = word w (ptr+stride*len) ∧ t 51 = word w (i+len) ∧
      t 52 = s 52 + stridedSum m stride ptr len ∧ ColumnFrame s t := by
  induction len generalizing i ptr s with
  | zero =>
    refine ⟨_,_, .whileDone (by rw [h51,h50]; simp), ?_, ?_⟩
    · simp [TraceOK, tick]
    · simp [h48,h51,stridedSum,ColumnFrame]
  | succ len ih =>
    have hg : s 51 < s 50 := by
      change (s 51).val < (s 50).val
      rw [h51,h50,word_val _ _ (by omega),word_val _ _ hidx]; omega
    let e := effect false s m sumOne
    obtain ⟨hp,hj,hs,hframe,hm,ht⟩ := sumOne_effect s m
    have body := effect_runs pub macros false s m sumOne (by decide)
    change Runs pub macros sumOne s m e.trace e.bank e.mem at body
    change e.mem = m at hm
    rw [hm] at body
    have hp' : e.bank 48 = word w (ptr+stride) := by rw [hp,h48,h49,word_add]
    have hj' : e.bank 51 = word w (i+1) := by rw [hj,h51,h63,word_add,word_one]
    have h49' := (hframe 49 (by decide) (by decide) (by decide) (by decide)).trans h49
    have h50' := (hframe 50 (by decide) (by decide) (by decide) (by decide)).trans h50
    have h63' := (hframe 63 (by decide) (by decide) (by decide) (by decide)).trans h63
    have ptrEq : ptr+stride+stride*len = ptr+stride*(len+1) := by ring
    obtain ⟨fs,t,loop,ft,ep,ej,et,ef⟩ :=
      ih (i+1) (ptr+stride) e.bank (ptrEq ▸ hptr) (by omega) hp' h49'
        (by rw [h50']; congr 1; omega) hj' h63'
    refine ⟨_,_, .whileStep hg body loop, ?_, ep.trans (congrArg _ ptrEq), ?_, ?_, ?_⟩
    · rw [show 5*(len+1)+1 = (4+(5*len+1))+1 by omega]
      exact (ht.append ft).cons_tick
    · rw [ej]; congr 1; omega
    · rw [et, hs, h48, word_val _ _ (by omega), stridedSum, add_assoc]
    · intro j ha hb hc hd
      exact (ef j ha hb hc hd).trans (hframe j ha hb hc hd)

/-- Each valid column scan has at most one trace. -/
theorem sumColumn_unique {s t u : Bank w} {m mt mu : Memory w} {es fs}
    (a : Runs pub macros sumColumn s m es t mt) (b : Runs pub macros sumColumn s m fs u mu) :
    es = fs ∧ t = u ∧ mt = mu := a.unique_of_deterministic (by decide) b

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMTotals
section
/-! # Writing every global parameter and gadget total

The common broadcast stores teams in increasing order and the coordinates of each team
contiguously. This deterministic outer loop runs the strided scan once per coordinate.
Its output is an ordinary word array at distinct addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Select the current column and zero the accumulator and team counter. -/
def startColumn : Code := .block [.binary .add 48 59 56, .constant 51 0, .constant 52 0]

/-- Write the completed global sum at its own coordinate. -/
def finishColumn : Code := .block [.binary .add 54 58 56, .store 54 52, .binary .add 56 56 63]

/-- Scan one complete team column, store it and advance the coordinate index. -/
def columnBody : Code := .seq startColumn (.seq sumColumn finishColumn)

/-- Collect all parameter exponents and gadget multiplicities. -/
def aggregate : Code := .whileLt 56 49 columnBody

/-- Addresses and dimensions for a common broadcast and its totals. -/
structure TotalsFrame where
  /-- Number of parameter and gadget coordinates combined. -/
  dim : ℕ
  /-- Number of teams. -/
  teams : ℕ
  /-- Word address of the first decoded subtotal. -/
  claims : ℕ
  /-- Word address of the first global total. -/
  totals : ℕ

/-- The invariant registers for the aggregation loop. -/
def TotalsFrame.loaded (f : TotalsFrame) (s : Bank w) : Prop :=
  s 49 = word w f.dim ∧ s 50 = word w f.teams ∧ s 58 = word w f.totals ∧
    s 59 = word w f.claims ∧ s 63 = 1

/-- Addresses, counters, and post-loop pointer values fit in one machine word. -/
def TotalsFrame.fits (f : TotalsFrame) (w : ℕ) : Prop :=
  f.claims+f.dim*f.teams+f.dim < 2^w ∧ f.totals+f.dim < 2^w ∧ f.teams < 2^w

/-- The decoded broadcast in shared word memory. -/
def TotalsFrame.contains (f : TotalsFrame) (a : ℕ → ℕ → Word w) (m : Memory w) : Prop :=
  ∀ i < f.teams, ∀ j < f.dim, m (f.claims+j+f.dim*i) = a i j

private theorem startColumn_effect (f : TotalsFrame) (s : Bank w) (m : Memory w)
    (h : f.loaded s) {j : ℕ} (hj : s 56 = word w j) :
    let e := effect false s m startColumn
    f.loaded e.bank ∧ e.bank 56 = word w j ∧ e.bank 48 = word w (f.claims+j) ∧
    e.bank 51 = 0 ∧ e.bank 52 = 0 ∧ e.mem = m ∧ TraceOK e.trace [] 3 := by
  obtain ⟨h49,h50,h58,h59,h63⟩ := h
  simp [startColumn, Code.block, effect, BinaryOp.eval, TotalsFrame.loaded, Function.update,
    TraceOK, tick, h49,h50,h58,h59,h63,hj]

private theorem finishColumn_effect (f : TotalsFrame) (s : Bank w) (m : Memory w)
    (h : f.loaded s) {j : ℕ} (hj : s 56 = word w j) (haddr : f.totals+j < 2^w) :
    let e := effect false s m finishColumn
    f.loaded e.bank ∧ e.bank 56 = word w (j+1) ∧
    e.mem = Function.update m (f.totals+j) (s 52) ∧ TraceOK e.trace [] 3 := by
  obtain ⟨h49,h50,h58,h59,h63⟩ := h
  have hx : (word w f.totals+word w j).val = f.totals+j := by
    rw [← word_add,word_val _ _ haddr]
  simp [finishColumn, Code.block, effect, BinaryOp.eval, TotalsFrame.loaded, Function.update,
    TraceOK, tick,h49,h50,h58,h59,h63,hj,hx]

private theorem columnBody_runs (f : TotalsFrame) (hfit : f.fits w)
    (s : Bank w) (m : Memory w) (h : f.loaded s) {j : ℕ} (hj : s 56 = word w j) (hd : j < f.dim) :
    ∃ es t, Runs pub macros columnBody s m es t
      (Function.update m (f.totals+j) (stridedSum m f.dim (f.claims+j) f.teams)) ∧
      TraceOK es [] (5*f.teams+7) ∧ f.loaded t ∧ t 56 = word w (j+1) := by
  obtain ⟨hf₁,hf₂,hf₃⟩ := hfit
  let e := effect false s m startColumn
  obtain ⟨hl,hj',hptr,hctr,hacc,hm,hTrace⟩ := startColumn_effect f s m h hj
  have hs := effect_runs pub macros false s m startColumn (by decide)
  change Runs pub macros startColumn s m e.trace e.bank e.mem at hs
  change e.mem = m at hm
  rw [hm] at hs
  obtain ⟨fs,t,run,ft,_,_,h52,frame⟩ :=
    sumColumn_runs (pub := pub) (macros := macros) f.teams 0 (f.claims+j) f.dim e.bank m
      (by omega) (by simpa using hf₃) hptr hl.1 (by simpa using hl.2.1)
      (by simpa using hctr) hl.2.2.2.2
  have stable : f.loaded t :=
    ⟨(frame 49 (by decide) (by decide) (by decide) (by decide)).trans hl.1,
    (frame 50 (by decide) (by decide) (by decide) (by decide)).trans hl.2.1,
    (frame 58 (by decide) (by decide) (by decide) (by decide)).trans hl.2.2.1,
    (frame 59 (by decide) (by decide) (by decide) (by decide)).trans hl.2.2.2.1,
    (frame 63 (by decide) (by decide) (by decide) (by decide)).trans hl.2.2.2.2⟩
  have hjt := (frame 56 (by decide) (by decide) (by decide) (by decide)).trans hj'
  let z := effect false t m finishColumn
  obtain ⟨hz,hzj,hzm,hzt⟩ := finishColumn_effect f t m stable hjt (by omega)
  have hr := effect_runs pub macros false t m finishColumn (by decide)
  change Runs pub macros finishColumn t m z.trace z.bank z.mem at hr
  change z.mem = _ at hzm
  rw [hzm, h52,hacc,zero_add] at hr
  refine ⟨_,_,.seq hs (.seq run hr), ?_, hz, hzj⟩
  rw [show 5*f.teams+7 = 3+((5*f.teams+1)+3) by omega]
  exact hTrace.append (ft.append hzt)

/-- Memory obtained by writing the indicated slice of the sum array. -/
def writeTotals (f : TotalsFrame) (a : ℕ → Word w) (m : Memory w) (j : ℕ) : ℕ → Memory w
  | 0 => m
  | len+1 => writeTotals f a (Function.update m (f.totals+j) (a j)) (j+1) len

/-- The complete aggregation has one actual returning run with a fixed linear tick bound
in the number of broadcast subtotals. It materializes their word sums coordinatewise. -/
theorem aggregate_runs (f : TotalsFrame) (hfit : f.fits w)
    (hsep : f.claims+f.dim*f.teams ≤ f.totals)
    (data : ℕ → ℕ → Word w) (j len : ℕ) (hjl : j+len = f.dim)
    (s : Bank w) (m : Memory w) (h : f.loaded s) (hj : s 56 = word w j)
    (ha : f.contains data m) :
    ∃ es t, Runs pub macros aggregate s m es t
      (writeTotals f (fun c => ∑ i : Fin f.teams, data i.val c) m j len) ∧
      TraceOK es [] ((5*f.teams+8)*len+1) ∧ f.loaded t ∧ t 56 = word w f.dim := by
  induction len generalizing j s m with
  | zero =>
    have hjd : j = f.dim := by omega
    refine ⟨_,_,.whileDone (by rw [hj,h.1,hjd]; simp), ?_, h, hjd ▸ hj⟩
    simp [TraceOK, tick]
  | succ len ih =>
    have hd : j < f.dim := by omega
    have hg : s 56 < s 49 := by
      change (s 56).val < (s 49).val
      rw [hj,h.1,word_val _ _ (by have := hfit.2.1; omega),
        word_val _ _ (by have := hfit.2.1; omega)]
      exact hd
    obtain ⟨es,t,hr,ht,hl,htj⟩ := columnBody_runs (pub := pub) (macros := macros) f hfit s m h hj hd
    have he : stridedSum m f.dim (f.claims+j) f.teams = ∑ i : Fin f.teams, data i.val j := by
      rw [stridedSum_eq]
      exact Finset.sum_congr rfl fun i _ => ha i i.isLt j hd
    rw [he] at hr
    let m' := Function.update m (f.totals+j) (∑ i : Fin f.teams, data i.val j)
    have ha' : f.contains data m' := by
      intro i hi c hc
      have hlt : f.claims+c+f.dim*i < f.totals+j := by
        have hh := Nat.mul_le_mul_left f.dim (Nat.succ_le_of_lt hi)
        rw [Nat.mul_succ] at hh
        omega
      exact (Function.update_of_ne hlt.ne ..).trans (ha i hi c hc)
    obtain ⟨fs,u,loop,ft,hu,uj⟩ := ih (j+1) (by omega) t m' hl htj ha'
    refine ⟨_,_, .whileStep hg hr loop, ?_, hu, uj⟩
    rw [show (5*f.teams+8)*(len+1)+1 =
      (5*f.teams+7+((5*f.teams+8)*len+1))+1 by ring]
    exact (ht.append ft).cons_tick

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMValues
section
/-! # Natural exponents in the global tally array

On bounded inputs the native column scans compute the natural exponents of the
assigned monomial. The first coordinates store parameter exponents, followed by
the multiplicities of the fixed list of gadget entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Inside the written slice, each coordinate has precisely its designated total. -/
theorem writeTotals_at {w : ℕ} (f : TotalsFrame) (a : ℕ → Word w) (m : Memory w)
    (j len c : ℕ) (hl : j ≤ c) (hu : c < j+len) :
    writeTotals f a m j len (f.totals+c) = a c := by
  have outside (m : Memory w) (i l d : ℕ) (hd : d < i ∨ i+l ≤ d) :
      writeTotals f a m i l (f.totals+d) = m (f.totals+d) := by
    induction l generalizing i m with
    | zero => rfl
    | succ l ih =>
      rw [writeTotals, ih _ _ (by omega)]
      exact Function.update_of_ne (by omega) ..
  induction len generalizing j m with
  | zero => omega
  | succ l ih =>
    rw [writeTotals]
    rcases Nat.eq_or_lt_of_le hl with rfl | hlt
    · rw [outside _ _ _ _ (.inl (by omega)), Function.update_self]
    · exact ih _ _ (by omega) (by omega)

/-- Casting the natural subtotal sum into a machine word agrees with word addition. -/
theorem word_sum {w R : ℕ} (f : Fin R → ℕ) :
    (∑ i, word w (f i)) = word w (∑ i, f i) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Fin.sum_univ_succ (fun i => word w (f i)), Fin.sum_univ_succ f, ih, word_add]

/-- The emitted word can be read as the natural sum when that sum fits the selected width. -/
theorem totals_nat {w : ℕ} (f : TotalsFrame) (a : ℕ → ℕ → ℕ) (m : Memory w)
    (c : ℕ) (hc : c < f.dim) (hfit : (∑ i : Fin f.teams, a i.val c) < 2^w) :
    (writeTotals f (fun j => ∑ i : Fin f.teams, word w (a i.val j)) m 0 f.dim (f.totals+c)).val =
      ∑ i : Fin f.teams, a i.val c := by
  rw [writeTotals_at _ _ _ _ _ _ (by omega) (by omega),word_sum,word_val _ _ hfit]

/-- Natural tally row associated to one fully specified team's unary bits and
gadget counts. This is the precise data used by the final residue entry. -/
noncomputable def tallyRow {R h u b : ℕ} (t : Diagonal.Tally (Fin R) (Fin h) (Fin u) b)
    (i : Fin R) (j : Fin (h+u)) : ℕ :=
  Fin.append (fun p => ∑ k : Fin b, if t.powers i p k then 2^k.val else 0) (t.counts i) j

/-- The parameter part of the column sum is the exponent of the actual formal monomial. -/
theorem tallyRow_parameter {R h u b : ℕ} (t : Diagonal.Tally (Fin R) (Fin h) (Fin u) b)
    (p : Fin h) : (∑ i, tallyRow t i (Fin.castAdd u p)) = t.exponents p := by
  classical
  simp [tallyRow, Fin.append_left, Diagonal.Tally.exponents, Diagonal.batchExponent,
    Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- Each chosen gadget entry contributes its multiplicity even if that entry has value zero. -/
theorem tallyRow_gadget {R h u b : ℕ} (t : Diagonal.Tally (Fin R) (Fin h) (Fin u) b)
    (g : Fin u) : (∑ i, tallyRow t i (Fin.natAdd h g)) = ∑ i, t.counts i g := by
  simp only [tallyRow, Fin.append_right]

/-- Verifying every team's own broadcast row forces the entire array. -/
theorem unique_claims {R d : ℕ} (a : Fin R → Fin d → ℕ) :
    ∃! claim : Fin R → Fin d → ℕ, ∀ team coord, claim team coord = a team coord :=
  ⟨a, fun _ _ => rfl, fun _ h => funext fun i => funext fun j => h i j⟩

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyScatterGuards
section
/-! # Necessary word-range checks on a returning scatter instruction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyScatter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem tail_run {a b : Code} {s m es t mt gs y my}
    (hd : a.deterministic = true) (pre : Runs pub mac a s m gs y my)
    (run : Runs pub mac (.seq a b) s m es t mt) :
    ∃ fs, Runs pub mac b y my fs t mt := by
  cases run with
  | atom h _ _ => cases h
  | seq first second =>
    obtain ⟨_,rfl,rfl⟩ := pre.unique_of_deterministic hd first
    exact ⟨_, second⟩

private theorem requireLt {a : Code} {x y : Reg} {s m es t mt}
    (run : Runs pub mac (.ifLt x y a .reject) s m es t mt) :
    s x < s y ∧ ∃ fs, Runs pub mac a s m fs t mt := by
  cases run with
  | atom h _ _ => cases h
  | ifLt child =>
    by_cases h : s x < s y
    · exact ⟨h, _, by simpa only [ite_eq_left h] using child⟩
    · rw [ite_eq_right h] at child
      cases child with | atom ha _ _ => cases ha

private theorem requireLe {a : Code} {x y : Reg} {s m es t mt}
    (run : Runs pub mac (.ifLt x y .reject a) s m es t mt) :
    s y ≤ s x ∧ ∃ fs, Runs pub mac a s m fs t mt := by
  cases run with
  | atom h _ _ => cases h
  | ifLt child =>
    by_cases h : s x < s y
    · rw [ite_eq_left h] at child
      cases child with | atom ha _ _ => cases ha
    · exact ⟨le_of_not_gt h, _, by simpa only [ite_eq_right h] using child⟩

private theorem no_wrap (x y : Word w) (h : x ≤ x+y) : x.val + y.val < 2^w := by
  change x.val ≤ (x+y).val at h
  rw [Fin.val_add_eq_ite] at h
  have := y.isLt
  split at h <;> omega

/-- On an arbitrary returning body trace, the coordinate is in range, the increment
word is before the end of the record stream, and neither the tally address nor the
new tally wraps. These properties follow from the four emitted comparisons. -/
theorem body_guards {s t : Bank w} {m mt : Memory w} {es}
    (run : Runs pub mac body s m es t mt) :
    let coord := m (s 50).val
    let inc := m (s 50+s 63).val
    let old := m (s 48 + coord).val
    s 50+s 63 < s 51 ∧ coord < s 49 ∧ (s 48).val + coord.val < 2^w ∧ old.val + inc.val < 2^w := by
  let u := effect false s m (readNext 52)
  let v := effect false u.bank u.mem (readNext 53)
  let y := effect false v.bank v.mem (.binary .add 54 48 52)
  obtain ⟨_,r₁⟩ := tail_run (by decide) (effect_runs pub mac false s m (readNext 52) (by decide)) run
  obtain ⟨h₁,_,r₂⟩ := requireLt r₁
  obtain ⟨_,r₃⟩ := tail_run (by decide) (effect_runs pub mac false u.bank u.mem (readNext 53) (by decide)) r₂
  obtain ⟨h₂,_,r₄⟩ := requireLt r₃
  obtain ⟨_,r₅⟩ := tail_run (by decide) (effect_runs pub mac false v.bank v.mem (.binary .add 54 48 52) (by decide)) r₄
  obtain ⟨h₃,_,r₆⟩ := requireLe r₅
  obtain ⟨_,r₇⟩ := tail_run (by decide) (effect_runs pub mac false y.bank y.mem sumStep (by decide)) r₆
  obtain ⟨h₄,_,_⟩ := requireLe r₇
  simp [u,v,y,readNext,sumStep,effect,BinaryOp.eval,Function.update] at h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,no_wrap _ _ h₃,no_wrap _ _ h₄⟩

end DiagonalTallyScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReturningRange
section
/-! # Overflow rejection implies natural bounds on each actually returned operand stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyScatter

open VPVNP.BurstRAM RoutingISA
open private recordsAt_congr from OAI.Fused.B0233x2

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Every intermediate addition in a returning scatter passed its actual overflow
check. Consequently even a guessed stream that has not been authenticated elsewhere
has a genuinely bounded natural subtotal at every address whenever the loop returns. -/
theorem loop_return_guards (rs : List (ℕ × ℕ)) {s t : Bank w} {m mt : Memory w} {es}
    {base dim p stop : ℕ} (loaded : Loaded s base dim p stop)
    (span : p+2*rs.length=stop) (separate : Separate base dim p stop) (records : RecordsAt m p rs)
    (run : Runs pub mac (.whileLt 50 51 body) s m es t mt) :
    (∀ r ∈ rs, r.1<dim) ∧ ∀ a, (m a).val+incrementAt base a rs < 2^w := by
  induction rs generalizing s m p es with
  | nil => simp [incrementAt]
  | cons r rs ih =>
    rcases r with ⟨i,v⟩
    obtain ⟨coord,inc,tail⟩ := records
    obtain ⟨hb,hd,hp,he,one⟩ := loaded
    have hs : stop < 2^w := he ▸ (s 51).isLt
    have more : s 50 < s 51 := by
      change (s 50).val < (s 51).val
      simp only [List.length_cons] at span
      omega
    cases run with
    | atom bad _ _ => cases bad
    | whileDone done => exact (done more).elim
    | whileStep _ first rest =>
      have guards := body_guards first
      have ptr : (s 50+s 63).val=p+1 := by
        rw [Fin.val_add,hp,one,Nat.mod_eq_of_lt]
        simp only [List.length_cons] at span
        omega
      have bounded : base+i < 2^w := by simpa only [hb,hp,coord] using guards.2.2.1
      have addr : (s 48 + m (s 50).val).val=base+i := by rw [Fin.val_add,hp,hb,coord,Nat.mod_eq_of_lt bounded]
      have noWrap : (m (base+i)).val+v < 2^w := by simpa only [ptr,addr,inc] using guards.2.2.2
      have hi : i<dim := by
        have test : (m (s 50).val).val < (s 49).val := guards.2.1
        rwa [hp,hd,coord] at test
      have len : p+2+2*rs.length=stop := by simp only [List.length_cons] at span; omega
      obtain ⟨_,u,step,next,_,_⟩ := body_runs pub mac s m ⟨hb,hd,hp,he,one⟩ (by omega) hi bounded noWrap coord inc
      obtain ⟨_,eq,bank⟩ := first.unique_of_deterministic (by decide) step
      rw [eq,bank] at rest
      let m' := Function.update m (base+i) (m (base+i)+m (p+1))
      have intact : RecordsAt m' (p+2) rs := recordsAt_congr m m' rs _ tail (fun a lo top => by
        have off := separate i hi
        have other : a≠base+i := by omega
        simp [m',other])
      have continued : Separate base dim (p+2) stop := by
        intro j hj
        have off := separate j hj
        omega
      obtain ⟨remaining,total⟩ := ih next len continued intact rest
      refine ⟨?_,?_⟩
      · intro r mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact hi
        · exact remaining r later
      intro a
      by_cases same : a=base+i
      · subst a
        have add : (m (base+i)+m (p+1)).val=(m (base+i)).val+v := by
          rw [Fin.val_add,inc,Nat.mod_eq_of_lt noWrap]
        simpa [m',incrementAt,add,Nat.add_assoc] using total (base+i)
      · simpa [m',incrementAt,same,Ne.symm same] using total a

/-- Returning through the whole scatter includes a returning guarded loop. -/
theorem scatter_return_guards (rs : List (ℕ × ℕ)) {s t : Bank w} {m mt : Memory w} {es}
    {base dim p stop : ℕ} (loaded : Loaded s base dim p stop)
    (span : p+2*rs.length=stop) (separate : Separate base dim p stop) (records : RecordsAt m p rs)
    (run : Runs pub mac scatter s m es t mt) :
    (∀ r ∈ rs, r.1<dim) ∧ ∀ a, (m a).val+incrementAt base a rs < 2^w := by
  cases run with
  | atom bad _ _ => cases bad
  | seq first _ => exact loop_return_guards rs loaded span separate records first

end DiagonalTallyScatter

end BorderVNP
end Computability
end OAI
end
