-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0296
import OAI.Fused.B0251x1
import OAI.Fused.B0254
import OAI.Fused.B0208
import OAI.Fused.B0297x0
import OAI.Fused.B0268x0
import OAI.Fused.B0298x0

-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedSingleRowModel
section
/-! # Exact source cursors and memory of a physical singleton row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM

/-- A row of singleton trials fixes one ordered symbol pair and visits all remaining label digits.
Each pair that shares a coordinate has its own interval of singleton bits. -/
structure SingleRowData (n d len : ℕ) where
  /-- Coordinate at which the two symbols are fixed. -/
  axis : Fin (n+1)
  /-- Source symbol at the grouping coordinate. -/
  left : Fin d
  /-- Destination symbol at the grouping coordinate. -/
  right : Fin d
  /-- Absolute start of the global singleton reservation. -/
  bank : ℕ
  /-- Next selector address at entry. Singleton visits leave this cursor in place. -/
  selector : ℕ
  /-- Next address in the shared crossing stream at entry. -/
  crossing : ℕ
  /-- Prescribed bits at actual ordered endpoint labels. -/
  value : Label (n+1) d × Label (n+1) d → Fin len → Bool

namespace SingleRowData

variable {n d len w : ℕ} (D : SingleRowData n d len)

/-- A candidate is active precisely when the reconstructed endpoint labels share a coordinate. -/
abbrev selected (t : Fin (singlePairTrials n d)) := singleTrialValid D.axis D.left D.right t

/-- Actual endpoint labels of a candidate. -/
def pair (t : Fin (singlePairTrials n d)) : Label (n+1) d × Label (n+1) d :=
  (singleOrderedPairs D.axis D.left D.right t).val

/-- Consecutive bits at one endpoint pair, in the native ordinal order. -/
def bits (t : Fin (singlePairTrials n d)) := List.ofFn (D.value (D.pair t))

/-- Source mode of each singleton slot is determined by group equality. -/
def positions (t : Fin (singlePairTrials n d)) :=
  singlePositions (decide (D.left = D.right)) (D.bits t)

/-- Label codes returned by the physical candidate preparation. -/
def codes (t : Fin (singlePairTrials n d)) : ℕ × ℕ :=
  ((finFunctionFinEquiv (D.pair t).1).val,(finFunctionFinEquiv (D.pair t).2).val)

/-- Address of this candidate's interval in the complete ordered label-pair reservation. -/
def address (t : Fin (singlePairTrials n d)) :=
  singleBase D.bank (d^(n+1)) len (D.codes t).1 (D.codes t).2

/-- Number of shared crossing words consumed at a selected pair. -/
def crossWords := if D.left = D.right then 0 else len

/-- Crossing cursor and full memory after the first `k` trials of this ordered symbol row. -/
def before (m : Memory w) : ℕ → ℕ × Memory w
  | 0 => (D.crossing,m)
  | k+1 =>
    let prev := before m k
    if ht : k < singlePairTrials n d then
      let t := (⟨k,ht⟩ : Fin (singlePairTrials n d))
      if D.selected t then (prev.1+D.crossWords,image (D.positions t) (D.address t) prev.2)
      else prev
    else prev

/-- The step at a selected row index advances the shared stream by its width and performs
the actual local or copied stores. -/
theorem before_visit (m : Memory w) (t : Fin (singlePairTrials n d)) (h : D.selected t) :
    D.before m (t.val+1) = ((D.before m t.val).1+D.crossWords,
      image (D.positions t) (D.address t) (D.before m t.val).2) := by
  simp only [before,t.isLt,dite_true,Fin.eta,h,ite_true]

/-- A rejected candidate performs no stores and consumes no crossing word. -/
theorem before_skip (m : Memory w) (t : Fin (singlePairTrials n d)) (h : ¬D.selected t) :
    D.before m (t.val+1) = D.before m t.val := by
  simp only [before,t.isLt,dite_true,Fin.eta,h,ite_false]

/-- Initial routed input and address separation for all selected families. -/
def PreparedRow (src : Set ℕ) (m : Memory w) : Prop :=
  ∀ t, D.selected t → Prepared src (D.positions t)
    ⟨D.selector,(D.before m t.val).1,D.address t⟩ m

/-- Every prefix of the native stores preserves the routed input and the frame data in
the source region, including prefixes ending at rejected digit trials. -/
theorem before_source {src : Set ℕ} (m : Memory w) (prepared : D.PreparedRow src m) (k : ℕ) :
    ∀ j ∈ src, (D.before m k).2 j = m j := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro j hj
    by_cases hk : k < singlePairTrials n d
    · let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
      by_cases yes : D.selected t
      · rw [D.before_visit m t yes]
        have ready := prepared_congr _ _ _ _ ih (prepared t yes)
        exact (ready.image_source hj).trans (ih j hj)
      · rw [D.before_skip m t yes]
        exact ih j hj
    · simpa only [before,hk,dite_false] using ih j hj

/-- The two label codes, their paired key and the exclusive end of their interval fit in the
full label-square allocation. This covers zero-length singleton intervals too. -/
theorem fits {limit : ℕ} (t : Fin (singlePairTrials n d))
    (keys : d^(n+1)*d^(n+1) ≤ limit) (allocation : D.bank+d^(n+1)*d^(n+1)*len < limit) :
    (D.codes t).1 < limit ∧ (D.codes t).2 < limit ∧
      (D.codes t).1*d^(n+1)+(D.codes t).2 < limit ∧ D.address t+len < limit := by
  let A := d^(n+1)
  let a := finFunctionFinEquiv (D.pair t).1
  let b := finFunctionFinEquiv (D.pair t).2
  have pos : 0 < A := pow_pos (Nat.zero_lt_of_lt D.left.isLt) _
  have key : a.val*A+b.val < A*A := by
    have hh := (finProdFinEquiv (a,b)).isLt
    change b.val+A*a.val < A*A at hh
    simpa only [Nat.add_comm,Nat.mul_comm] using hh
  have scale : A ≤ A*A := Nat.le_mul_of_pos_right A pos
  have last : (a.val*A+b.val+1)*len ≤ A*A*len := Nat.mul_le_mul_right len key
  change a.val < limit ∧ b.val < limit ∧ a.val*A+b.val < limit ∧ D.bank+(a.val*A+b.val)*len+len < limit
  change D.bank + A*A*len < limit at allocation
  rw [Nat.add_mul,Nat.one_mul] at last
  exact ⟨a.isLt.trans_le (scale.trans keys),b.isLt.trans_le (scale.trans keys),key.trans_le keys,by omega⟩

end SingleRowData

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedScatterSingleRow
section
/-! # Actual native scatter through the full singleton-candidate row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM Finset

variable {w n d len : ℕ} (D : SingleRowData n d len)

/-- Fixed ABI of the singleton-row loop on entry. -/
structure Entry (s : Bank w) : Prop where
  /-- Constant zero. -/
  zero : readings s 0 = 0
  /-- Unit word used by the trial counter. -/
  one : readings s 1 = 1
  /-- Symbol alphabet. -/
  radix : readings s 10 = d
  /-- Number of complete tails after fixing one coordinate. -/
  tails : readings s 11 = d^n
  /-- Place value of the grouping symbol. -/
  place : readings s 12 = d^D.axis.val
  /-- Ordered source symbol. -/
  left : readings s 14 = D.left.val
  /-- Ordered destination symbol. -/
  right : readings s 15 = D.right.val
  /-- Starting trial index. -/
  start : readings s 18 = 0
  /-- Number of ordered pair trials. -/
  bound : readings s 19 = singlePairTrials n d
  /-- Width of one singleton interval. -/
  width : readings s 21 = len
  /-- Routed selector cursor at row entry. -/
  selector : s 36 = word w D.selector
  /-- Routed crossing cursor at row entry. -/
  crossing : s 37 = word w D.crossing

/-- Physical state reached after the first `k` ordered label candidates. -/
structure At (initial : Bank w) (mem : Memory w) (k : ℕ) (s : Bank w) (m : Memory w) : Prop where
  /-- All persistent low registers survive except the actual trial counter. -/
  low : ∀ j : Reg, j.val < 24 → j ≠ 18 → s j = initial j
  /-- Word-sized trial cursor. -/
  trial : readings s 18 = k
  /-- The singleton scan consumes no selector words. -/
  selector : s 36 = word w D.selector
  /-- Crossing consumption of exactly the preceding selected off-diagonal intervals. -/
  crossing : s 37 = word w (D.before mem k).1
  /-- Exact sequence of writes from all prior accepted families. -/
  memory : m = (D.before mem k).2

private theorem bump {initial s : Bank w} {mem m : Memory w} {k : ℕ} (one : readings s 1 = 1)
    (trial : readings s 18 = k) (cap : k+1 < 2^w) (low : ∀ j : Reg, j.val < 24 → j ≠ 18 → s j = initial j)
    (sel : s 36 = word w D.selector) (cross : s 37 = word w (D.before mem (k+1)).1)
    (hm : m = (D.before mem (k+1)).2) : D.At initial mem (k+1) (bumpBank s 18) m := by
  have fits : (s 18).val + (s 1).val < 2^w := by
    change readings s 18 + readings s 1 < _
    rwa [trial,one]
  refine ⟨fun j hj hn => (Function.update_of_ne hn ..).trans (low j hj hn),?_,sel,cross,hm⟩
  change ((Function.update s 18 (s 18 + s 1)) 18).val = k+1
  rw [Function.update_self,Fin.val_add_eq_of_add_lt fits]
  exact congrArg₂ Nat.add trial one

/-- Private bits consumed by one family: all its singleton bits on the diagonal, none across
distinct groups. -/
def localBits (t : Fin (singlePairTrials n d)) :=
  ((D.positions t).map Position.digit).flatMap Digit.choices

/-- Whole native singleton-row scan. Rejected candidates consume no private bit. Every selected
pair scatters the prescribed bits at its real mixed-radix address, advancing the shared stream
only for distinct groups. The complete bound charges the bit loop only at selected pairs. -/
theorem scatterRow_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (initial : Bank w) (m₀ : Memory w) (entry : D.Entry initial)
    (prepared : D.PreparedRow src m₀) (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m₀ ((pub 0).val+56) = d^(n+1)) (bankAt : readings m₀ ((pub 0).val+88) = D.bank)
    (frameFit : (pub 0).val+88 < 2^w) (keys : d^(n+1)*d^(n+1) ≤ 2^w)
    (allocation : D.bank+d^(n+1)*d^(n+1)*len < 2^w) :
    TraceRun pub mac (rowLoop (singleCandidate n) scatterSingle) initial m₀
      (rowChoices D.selected D.localBits)
      ((∑ t : Fin (singlePairTrials n d), (6*n+17+3 + if D.selected t then startSingle.slots+5*len+2 else 1))+1)
      (D.At initial m₀ (singlePairTrials n d)) := by
  let N := singlePairTrials n d
  let I := D.At initial m₀
  let P (t : Fin N) (r : Bank w) (m : Memory w) := I t.val r m ∧
    readings r 24 = (D.codes t).1 ∧ readings r 25 = (D.codes t).2 ∧
    readings r 40 = if D.selected t then 1 else 0
  have cap : N < 2^w := by
    change singlePairTrials n d < _
    rw [← entry.bound]
    exact (initial 19).isLt
  have regs k r m (hi : I k r m) : readings r 18 = k ∧ readings r 19 = N :=
    ⟨hi.trial,(congrArg Fin.val (hi.low 19 (by decide) (by decide))).trans entry.bound⟩
  have prepare (t : Fin N) r m (hi : I t.val r m) :
      TraceRun pub mac (singleCandidate n) r m [] (6*n+17) (P t) := by
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (hi.low j hj hn)
    obtain ⟨fitL,fitR,_,_⟩ := D.fits t keys allocation
    obtain ⟨es,y,my,run,cost,addrL,addrR,flag,keep,unchanged⟩ := singleCandidate_run pub mac r m D.axis D.left D.right t
      ((low 0 (by decide) (by decide)).trans entry.zero) ((low 1 (by decide) (by decide)).trans entry.one)
      ((low 10 (by decide) (by decide)).trans entry.radix) ((low 11 (by decide) (by decide)).trans entry.tails)
      ((low 12 (by decide) (by decide)).trans entry.place) ((low 14 (by decide) (by decide)).trans entry.left)
      ((low 15 (by decide) (by decide)).trans entry.right) hi.trial fitL fitR
    have frame := singleCandidate_frame n
    have events := run.unsigned_events frame.1
    refine ⟨es,y,my,run,⟨rfl,List.flatMap_eq_nil_iff.mpr (fun e he => (events e he).1),
      fun e he => (events e he).2⟩,cost,?_,addrL,addrR,flag⟩
    exact ⟨fun j hj hn => (Fin.ext (keep j hj)).trans (hi.low j hj hn),(keep 18 (by decide)).trans hi.trial,
      (run.keepsReg frame.2.1).trans hi.selector,(run.keepsReg frame.2.2).trans hi.crossing,
      (funext fun j => Fin.ext (congrFun unchanged j)).trans hi.memory⟩
  have flag t r m (hp : P t r m) : r 40 = r 1 ↔ D.selected t := by
    obtain ⟨hi,_,_,flag⟩ := hp
    have unit : readings r 1 = 1 := (congrArg Fin.val (hi.low 1 (by decide) (by decide))).trans entry.one
    rw [Fin.ext_iff]
    change readings r 40 = readings r 1 ↔ _
    by_cases h : D.selected t <;> simp [flag,unit,h]
  have visit (t : Fin N) (yes : D.selected t) r m (hp : P t r m) :
      TraceRun pub mac scatterSingle r m (D.localBits t) (startSingle.slots+5*len+2)
        (fun y my => I (t.val+1) (bumpBank y 18) my) := by
    obtain ⟨hi,left,right,_⟩ := hp
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (hi.low j hj hn)
    have same : decide (r 14 = r 15) = decide (D.left = D.right) := by
      rw [decide_eq_decide,Fin.ext_iff,Fin.ext_iff]
      change readings r 14 = readings r 15 ↔ _
      rw [show readings r 14 = D.left.val from (low 14 (by decide) (by decide)).trans entry.left,
        show readings r 15 = D.right.val from (low 15 (by decide) (by decide)).trans entry.right]
    have width : (D.bits t).length = len := List.length_ofFn
    have source (j : ℕ) (hj : j ∈ src) : m j = m₀ j :=
      (congrFun hi.memory j).trans (D.before_source m₀ prepared t.val j hj)
    have ready := prepared_congr _ _ _ _ source (prepared t yes)
    obtain ⟨_,_,keyFit,allocFit⟩ := D.fits t keys allocation
    have destFit : singleBase D.bank (d^(n+1)) (D.bits t).length (D.codes t).1 (D.codes t).2+(D.bits t).length < 2^w := by
      simpa only [width,address] using allocFit
    have input : Prepared src (singlePositions (decide (r 14 = r 15)) (D.bits t))
        ⟨D.selector,(D.before m₀ t.val).1,singleBase D.bank (d^(n+1)) (D.bits t).length (D.codes t).1 (D.codes t).2⟩ m := by
      simpa only [same,width,positions,address] using ready
    obtain ⟨y,es,run,trace,cost,cursor,stable⟩ := scatterSingle_run pub mac src (D.bits t) D.bank (d^(n+1))
      (D.codes t).1 (D.codes t).2 D.selector (D.before m₀ t.val).1 r m left right
      ((low 21 (by decide) (by decide)).trans (entry.width.trans width.symm)) hi.selector hi.crossing
      ((congrArg Fin.val (source _ frameZ)).trans zAt) ((congrArg Fin.val (source _ frameBank)).trans bankAt)
      frameFit keyFit destFit input
    have keep (j : Reg) (hj : j.val < 24) : y j = r j :=
      stable j ((by decide : ∀ j : Reg, j.val < 24 → j ∉ ([36,37,38,55,56,57,59,60,62,63] : List Reg)) j hj)
    rw [single_advance,same,width] at cursor
    refine ⟨es,y,_,run,by simpa only [localBits,positions,same] using trace,by simpa only [width] using cost,?_⟩
    apply D.bump ((congrArg Fin.val (keep 1 (by decide))).trans ((low 1 (by decide) (by decide)).trans entry.one))
      ((congrArg Fin.val (keep 18 (by decide))).trans hi.trial) (Nat.succ_le_of_lt t.isLt |>.trans_lt cap)
      (fun j hj hn => (keep j hj).trans (hi.low j hj hn)) cursor.1
    · rw [D.before_visit m₀ t yes]
      simpa only [crossWords,decide_eq_true_eq] using cursor.2.1
    · rw [D.before_visit m₀ t yes]
      simp only [same,width,positions,address,hi.memory]
  have skip (t : Fin N) (no : ¬D.selected t) r m (hp : P t r m) : I (t.val+1) (bumpBank r 18) m := by
    have hi := hp.1
    apply D.bump ((congrArg Fin.val (hi.low 1 (by decide) (by decide))).trans entry.one) hi.trial
      (Nat.succ_le_of_lt t.isLt |>.trans_lt cap) hi.low hi.selector
    · simpa only [D.before_skip m₀ t no] using hi.crossing
    · simpa only [D.before_skip m₀ t no] using hi.memory
  exact traceRow_run (singleCandidate n) scatterSingle (6*n+17) D.selected D.localBits
    (fun _ => startSingle.slots+5*len+2) I P regs prepare flag visit skip initial m₀
    ⟨fun _ _ _ => rfl,entry.start,entry.selector,entry.crossing,rfl⟩

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterSingletonReadback
section
/-! # Reading back the singleton banks after an owned row scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open Physical Physical.Owned RoutingISA VPVNP.BurstRAM DiagonalResidueRAM

open scoped Classical

variable {n d len w : ℕ} (D : SingleRowData n d len)

private abbrev Pair (n d : ℕ) := Label (n+1) d × Label (n+1) d

private def key {n d : ℕ} (p : Pair n d) :=
  (finFunctionFinEquiv p.1).val*d^(n+1)+(finFunctionFinEquiv p.2).val

private theorem key_val {n d : ℕ} (p : Pair n d) :
    key p = (finProdFinEquiv (finFunctionFinEquiv p.1,finFunctionFinEquiv p.2)).val := by
  dsimp [key,finProdFinEquiv]
  ac_rfl

private theorem key_inj {n d : ℕ} : Function.Injective (key (n := n) (d := d)) := by
  intro p q he
  rw [key_val,key_val] at he
  have h := finProdFinEquiv.injective (Fin.ext he)
  exact Prod.ext (finFunctionFinEquiv.injective (congrArg Prod.fst h))
    (finFunctionFinEquiv.injective (congrArg Prod.snd h))

/-- Native word address of a particular bit in the singleton bank of an ordered pair of labels. -/
def slotAddress (p : Label (n+1) d × Label (n+1) d) (j : Fin len) : ℕ :=
  singleBase D.bank (d^(n+1)) len (finFunctionFinEquiv p.1).val (finFunctionFinEquiv p.2).val+j.val

private theorem positions_len (t : Fin (singlePairTrials n d)) : (D.positions t).length = len := by
  simp [positions,singlePositions,bits]

private theorem one_slot (m : Memory w) (t : Fin (singlePairTrials n d)) (j : Fin len) :
    image (D.positions t) (D.address t) m (D.slotAddress (D.pair t) j) =
      wordBit w (D.value (D.pair t) j) := by
  let k : Fin (D.positions t).length := ⟨j.val,(D.positions_len t).symm ▸ j.isLt⟩
  apply image_at _ _ _ k
  by_cases same : D.left = D.right <;>
    simp [k,positions,singlePositions,bits,same,Position.value]

private theorem other_slot (t : Fin (singlePairTrials n d)) (p : Pair n d) (j : Fin len)
    (ne : D.pair t ≠ p) :
    D.slotAddress p j < D.address t ∨ D.address t+(D.positions t).length ≤ D.slotAddress p j := by
  rw [D.positions_len]
  change D.bank+key p*len+j.val < D.bank+key (D.pair t)*len ∨
    D.bank+key (D.pair t)*len+len ≤ D.bank+key p*len+j.val
  rcases lt_or_gt_of_ne (key_inj.ne ne) with h | h
  · have le := Nat.mul_le_mul_right len h
    rw [Nat.succ_mul] at le
    omega
  · have le := Nat.mul_le_mul_right len h
    rw [Nat.succ_mul] at le
    have := j.isLt
    omega

private def visited (k : ℕ) (p : Pair n d) : Prop :=
  ∃ t : Fin (singlePairTrials n d), t.val < k ∧ D.selected t ∧ D.pair t = p

private theorem visited_next (t : Fin (singlePairTrials n d)) (p : Pair n d) :
    D.visited (t.val+1) p ↔ D.visited t.val p ∨ (D.selected t ∧ D.pair t = p) := by
  constructor
  · rintro ⟨u,hu,hs,he⟩
    by_cases eq : u = t
    · subst u; exact Or.inr ⟨hs,he⟩
    · exact Or.inl ⟨u,by have := Fin.val_ne_of_ne eq; omega,hs,he⟩
  · rintro (⟨u,hu,hs,he⟩|⟨hs,he⟩)
    · exact ⟨u,by omega,hs,he⟩
    · exact ⟨t,Nat.lt_succ_self _,hs,he⟩

private theorem prefix_slot (m : Memory w) (k : ℕ) (hk : k ≤ singlePairTrials n d)
    (p : Pair n d) (j : Fin len) :
    (D.before m k).2 (D.slotAddress p j) = if D.visited k p then wordBit w (D.value p j)
      else m (D.slotAddress p j) := by
  classical
  induction k with
  | zero => simp [before,visited]
  | succ k ih =>
    let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
    change (D.before m (t.val+1)).2 _ = if D.visited (t.val+1) p then _ else _
    rw [D.visited_next]
    by_cases selected : D.selected t
    · rw [D.before_visit m t selected]
      by_cases same : D.pair t = p
      · subst p
        simpa only [selected,and_self,eq_self,true_and,or_true,ite_true] using D.one_slot (D.before m k).2 t j
      · dsimp only
        rw [image_outside _ _ _ (D.other_slot t p j same)]
        simpa only [same,and_false,or_false] using ih (by omega)
    · rw [D.before_skip m t selected]
      simpa only [selected,false_and,or_false] using ih (by omega)

/-- Every actual singleton whose two grouping symbols agree with this ordered row
has its prescribed word in the final bank, whether routed or locally guessed. -/
theorem final_slot {blocks width : ℕ} (D : SingleRowData n d (blocks*width)) (m : Memory w)
    (z : SingleSlot n d blocks width) (left : z.1.val.1 D.axis = D.left) (right : z.1.val.2 D.axis = D.right) :
    (D.before m (singlePairTrials n d)).2 (D.slotAddress z.1.val z.2) = wordBit w (D.value z.1.val z.2) := by
  let e := singleOrderedPairs D.axis D.left D.right
  let p : {p : Pair n d // p.1 D.axis = D.left ∧ p.2 D.axis = D.right} := ⟨z.1.val,left,right⟩
  let t := e.symm p
  have he : D.pair t = z.1.val := congrArg Subtype.val (e.apply_symm_apply p)
  have yes : D.selected t := by
    change ¬∀ i, (D.pair t).1 i ≠ (D.pair t).2 i
    rw [he]
    exact z.1.property
  rw [D.prefix_slot m _ le_rfl,ite_eq_left ⟨t,t.isLt,yes,he⟩]

/-- Another oriented grouping row leaves this singleton word exactly as it was. -/
theorem final_unrelated (m : Memory w) (p : Label (n+1) d × Label (n+1) d) (j : Fin len)
    (other : ¬(p.1 D.axis = D.left ∧ p.2 D.axis = D.right)) :
    (D.before m (singlePairTrials n d)).2 (D.slotAddress p j) = m (D.slotAddress p j) := by
  rw [D.prefix_slot m _ le_rfl,ite_eq_right]
  rintro ⟨t,_,_,rfl⟩
  exact other ((singleOrderedPairs D.axis D.left D.right t).property)

/-- Any already correct word survives another row scan, including a rescan of the same row. -/
theorem final_preserves_correct (m : Memory w) (p : Label (n+1) d × Label (n+1) d) (j : Fin len)
    (correct : m (D.slotAddress p j) = wordBit w (D.value p j)) :
    (D.before m (singlePairTrials n d)).2 (D.slotAddress p j) = wordBit w (D.value p j) := by
  rw [D.prefix_slot m _ le_rfl,correct]
  simp

/-- Every address outside the global ordered-pair singleton reservation retains
its original word, throughout the row and at the final memory. -/
theorem final_outside (m : Memory w) (k a : ℕ)
    (outside : a < D.bank ∨ D.bank+d^(n+1)*d^(n+1)*len ≤ a) : (D.before m k).2 a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < singlePairTrials n d
    · let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
      by_cases yes : D.selected t
      · rw [D.before_visit m t yes]
        apply (image_outside _ _ _ ?_).trans ih
        rw [D.positions_len]
        change a < D.bank + key (D.pair t)*len ∨ D.bank + key (D.pair t)*len + len ≤ a
        have hk' : key (D.pair t) < d^(n+1)*d^(n+1) := by
          rw [key_val]
          exact Fin.isLt _
        have lim := Nat.mul_le_mul_right len hk'
        rw [Nat.succ_mul] at lim
        omega
      · rw [D.before_skip m t yes]; exact ih
    · simpa only [before,hk,dite_false] using ih

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedStageFrame
section
/-! # Transfer of the outer pair-loop state across an addressed scatter stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open VPVNP.BurstRAM DiagonalResidueRAM Owned

/-- Fixed control registers retained by every complete side of a pair, including
the two outer-loop registers and the growing vertex directory cursor. -/
abbrev Control (j : Reg) : Prop := j ∈ ([0,1,3,4,7,14,15,22,23] : List Reg)

/-- Word equality of all outer control registers. -/
def Keeps {w : ℕ} (u v : Bank w) : Prop := ∀ j, Control j → v j = u j

/-- Inputs whose actual addresses must remain resident between row stages. -/
structure Protected (l : OwnedRowSetup.Layout) (n frame : ℕ) (src : Set ℕ) : Prop where
  /-- Only the five primary scalar words actually loaded by the adapter. -/
  fields : ∀ j ∈ [59,60,61,62,63], frame+j ∈ src
  /-- The block count and packet-bank pointer of the secondary header. -/
  secondary : l.header+7 ∈ src ∧ l.header+8 ∈ src
  /-- Power entries for all possible chosen axes. -/
  powers : ∀ j ≤ n, l.power+j ∈ src

/-- The frame addresses remain loaded after any scatter retaining the protected words. -/
theorem Protected.loaded {w n : ℕ} {l : OwnedRowSetup.Layout} {pub : Arg → Word w} {src : Set ℕ}
    (protect : Protected l n (pub 0).val src) {m mu : Memory w}
    (h : l.Loaded n (readings pub) (readings m)) (keep : ∀ j ∈ src, mu j = m j) :
    l.Loaded n (readings pub) (readings mu) := by
  have field (j : ℕ) (hj : j ∈ [59,60,61,62,63]) :
      frameField (readings pub) (readings mu) j = frameField (readings pub) (readings m) j :=
    congrArg Fin.val (keep _ (protect.fields j hj))
  exact ⟨(field 59 (by decide)).trans h.d,(field 60 (by decide)).trans h.axes,
    (field 61 (by decide)).trans h.bc,(field 62 (by decide)).trans h.power,
    (field 63 (by decide)).trans h.header,(congrArg Fin.val (keep _ protect.secondary.1)).trans h.blocks,
    (congrArg Fin.val (keep _ protect.secondary.2)).trans h.bank,fun j hj =>
      (congrArg Fin.val (keep _ (protect.powers j hj))).trans (h.powers j hj)⟩

/-- Symbol and grouping inputs left by the outer pair scan. -/
structure Entry {w n d : ℕ} (i : Fin (n+1)) (a b : Fin d) (r : Bank w) : Prop where
  /-- Zero word. -/
  zero : readings r 0 = 0
  /-- Unit word. -/
  one : readings r 1 = 1
  /-- Selected grouping coordinate. -/
  axis : readings r 4 = i.val
  /-- First symbol in this pass. -/
  left : readings r 14 = a.val
  /-- Second symbol in this pass. -/
  right : readings r 15 = b.val

/-- Restore the entry state from the actual persistent control words. -/
theorem Entry.keep {w n d : ℕ} {i : Fin (n+1)} {a b : Fin d} {r t : Bank w}
    (h : Entry i a b r) (keep : Keeps r t) : Entry i a b t :=
  ⟨(congrArg Fin.val (keep 0 (by decide))).trans h.zero,(congrArg Fin.val (keep 1 (by decide))).trans h.one,
    (congrArg Fin.val (keep 4 (by decide))).trans h.axis,(congrArg Fin.val (keep 14 (by decide))).trans h.left,
    (congrArg Fin.val (keep 15 (by decide))).trans h.right⟩

/-- Preserve the external control words through both a setup and a full native scatter loop. -/
theorem keeps_setup_loop {w : ℕ} {r u t : Bank w}
    (first : ∀ j, OwnedRowSetup.Held j → readings u j = readings r j)
    (second : ∀ j : Reg, j.val < 24 → j ≠ 18 → t j = u j) : Keeps r t := by
  intro j hj
  have props := (by decide : ∀ j : Reg, Control j → j.val < 24 ∧ j ≠ 18 ∧ OwnedRowSetup.Held j) j hj
  exact (second j props.1 props.2.1).trans (Fin.ext (first j props.2.2))

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedSingleStage
section
/-! # One complete oriented singleton stage with its actual frame setup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open VPVNP.BurstRAM DiagonalResidueRAM Cube.Scatter Owned Cube.Physical.Owned

/-- Addressed setup followed by the entire owned singleton pass. -/
def singleStage (n : ℕ) : Code := .seq OwnedRowSetup.single (rowLoop (singleCandidate n) scatterSingle)

/-- All private choices, memory and routed cursors of one oriented pass, as
returned from its actual scalar frame and current outer-loop control registers. -/
theorem singleStage_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : OwnedRowSetup.Layout) (D : SingleRowData n l.d (l.blocks*l.bc)) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (entry : Entry D.axis D.left D.right r)
    (sel : r 36 = word w D.selector) (cross : r 37 = word w D.crossing)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (prepared : D.PreparedRow src m) (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = l.d^(n+1)) (bankAt : readings m ((pub 0).val+88) = D.bank)
    (frameFit : (pub 0).val+88 < 2^w) (keys : l.d^(n+1)*l.d^(n+1) ≤ 2^w)
    (allocation : D.bank+l.d^(n+1)*l.d^(n+1)*(l.blocks*l.bc) < 2^w) :
    TraceRun pub mac (singleStage n) r m (rowChoices D.selected D.localBits)
      (OwnedRowSetup.single.slots +
        ((∑ t : Fin (singlePairTrials n l.d), (6*n+20+if D.selected t then startSingle.slots+5*(l.blocks*l.bc)+2 else 1))+1))
      (fun t mt => Keeps r t ∧ t 36 = word w D.selector ∧ t 37 = word w (D.before m (singlePairTrials n l.d)).1 ∧
        mt = (D.before m (singlePairTrials n l.d)).2) := by
  have first := traceRun_unsigned (OwnedRowSetup.single_run pub mac r m l D.axis D.left D.right
    loaded fit entry.zero entry.one entry.axis entry.left entry.right) (by decide)
  let post (t : Bank w) (mt : Memory w) := Keeps r t ∧ t 36 = word w D.selector ∧
    t 37 = word w (D.before m (singlePairTrials n l.d)).1 ∧ mt = (D.before m (singlePairTrials n l.d)).2
  have run := first.seq (Q := post) (fun u mu h => by
    obtain ⟨⟨r0,r1,r10,r11,r12,r14,r15,r18,r19⟩,_,r21,hold,hm⟩ := h
    have eqmem : mu = m := funext fun j => Fin.ext (congrFun hm j)
    subst mu
    have en : D.Entry u := ⟨r0,r1,r10,r11,r12,r14,r15,r18,r19,r21,
      (Fin.ext (hold 36 (by decide))).trans sel,(Fin.ext (hold 37 (by decide))).trans cross⟩
    apply (D.scatterRow_run pub mac src u m en prepared frameZ frameBank zAt bankAt frameFit keys allocation).mono le_rfl
    intro t mt h
    exact ⟨keeps_setup_loop hold h.low,h.selector,h.crossing,h.memory⟩)
  simpa only [singleStage,post,List.nil_append,show 6*n+17+3 = 6*n+20 by omega] using run

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedDoubleStage
section
/-! # Both oriented singleton scatters on an unordered group row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open VPVNP.BurstRAM DiagonalResidueRAM Cube.Scatter Owned Cube.Physical.Owned

/-- Reverse the symbol registers for the second pass and restore them before returning to the
outer pair loop. -/
def doubleStage (n : ℕ) : Code := .seq (singleStage n) (.seq OwnedRowSetup.swap (.seq (singleStage n) OwnedRowSetup.swap))

/-- Tick allowance of one fully addressed singleton scatter stage. -/
def singleStageCost {n d len : ℕ} (D : SingleRowData n d len) :=
  OwnedRowSetup.single.slots +
    ((∑ t : Fin (singlePairTrials n d), (6*n+20+if D.selected t then startSingle.slots+5*len+2 else 1))+1)

private structure Reversed {w : ℕ} (r t : Bank w) : Prop where
  left : t 14 = r 15
  right : t 15 = r 14
  keep : ∀ j : Reg, j ≠ 14 → j ≠ 15 → j ≠ 54 → t j = r j

private theorem swapTrace {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w) :
    TraceRun pub mac OwnedRowSetup.swap r m [] 3 (fun t mt => Reversed r t ∧ mt = m) := by
  apply (traceRun_unsigned (OwnedRowSetup.swap_run pub mac r m) (by decide)).mono le_rfl
  rintro t mt ⟨a,b,kept,mem⟩
  exact ⟨⟨Fin.ext a,Fin.ext b,fun j h1 h2 h3 => Fin.ext (kept j h1 h2 h3)⟩,
    funext fun j => Fin.ext (congrFun mem j)⟩

private theorem reverseEntry {w n d : ℕ} {i : Fin (n+1)} {a b : Fin d} {r t : Bank w}
    (entry : Entry i a b r) (rev : Reversed r t) : Entry i b a t :=
  ⟨(congrArg Fin.val (rev.keep 0 (by decide) (by decide) (by decide))).trans entry.zero,
    (congrArg Fin.val (rev.keep 1 (by decide) (by decide) (by decide))).trans entry.one,
    (congrArg Fin.val (rev.keep 4 (by decide) (by decide) (by decide))).trans entry.axis,
    (congrArg Fin.val rev.left).trans entry.right,(congrArg Fin.val rev.right).trans entry.left⟩

private theorem reverse_twice {w : ℕ} {r a b c t : Bank w}
    (first : Keeps r a) (swapA : Reversed a b) (second : Keeps b c) (swapB : Reversed c t) : Keeps r t := by
  intro j hj
  by_cases left : j = 14
  · subst j
    exact swapB.left.trans ((second 15 (by decide)).trans (swapA.right.trans (first 14 (by decide))))
  by_cases right : j = 15
  · subst j
    exact swapB.right.trans ((second 14 (by decide)).trans (swapA.left.trans (first 15 (by decide))))
  have scratch : j ≠ 54 := (by decide : ∀ j : Reg, Control j → j ≠ 54) j hj
  exact (swapB.keep j left right scratch).trans
    ((second j hj).trans ((swapA.keep j left right scratch).trans (first j hj)))

/-- Both orientations of one group-pair row, starting from its real frame and current physical
memory. The shared cursors pass directly from one stage to the next, all caller control words
are restored, and the ending memory is the two successive native scatter images. -/
theorem doubleStage_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : OwnedRowSetup.Layout) (first second : SingleRowData n l.d (l.blocks*l.bc)) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (entry : Entry first.axis first.left first.right r)
    (axis : second.axis = first.axis) (left : second.left = first.right) (right : second.right = first.left)
    (sameBank : second.bank = first.bank) (sameSel : second.selector = first.selector)
    (nextCross : second.crossing = (first.before m (singlePairTrials n l.d)).1)
    (sel : r 36 = word w first.selector) (cross : r 37 = word w first.crossing)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (protect : Protected l n (pub 0).val src)
    (preparedA : first.PreparedRow src m) (preparedB : second.PreparedRow src (first.before m (singlePairTrials n l.d)).2)
    (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = l.d^(n+1)) (bankAt : readings m ((pub 0).val+88) = first.bank)
    (frameFit : (pub 0).val+88 < 2^w) (keys : l.d^(n+1)*l.d^(n+1) ≤ 2^w)
    (allocation : first.bank+l.d^(n+1)*l.d^(n+1)*(l.blocks*l.bc) < 2^w) :
    let endA := first.before m (singlePairTrials n l.d)
    let endB := second.before endA.2 (singlePairTrials n l.d)
    TraceRun pub mac (doubleStage n) r m
      (rowChoices first.selected first.localBits ++ rowChoices second.selected second.localBits)
      (singleStageCost first + (3 + (singleStageCost second + 3)))
      (fun t mt => Keeps r t ∧ t 36 = word w first.selector ∧ t 37 = word w endB.1 ∧ mt = endB.2) := by
  intro endA endB
  let Q (t : Bank w) (mt : Memory w) := Keeps r t ∧ t 36 = word w first.selector ∧ t 37 = word w endB.1 ∧ mt = endB.2
  have source (j : ℕ) (hj : j ∈ src) : endA.2 j = m j := first.before_source m preparedA _ j hj
  have loadB := protect.loaded loaded source
  have zB := (congrArg Fin.val (source _ frameZ)).trans zAt
  have bankB := (congrArg Fin.val (source _ frameBank)).trans (bankAt.trans sameBank.symm)
  have allocB : second.bank+l.d^(n+1)*l.d^(n+1)*(l.blocks*l.bc) < 2^w := sameBank ▸ allocation
  have initial := singleStage_run pub mac l first src r m entry sel cross loaded fit preparedA frameZ frameBank
    zAt bankAt frameFit keys allocation
  have all := initial.seq (Q := Q) (cs := rowChoices second.selected second.localBits)
    (k := 3+(singleStageCost second+3)) (fun a ma ha => by
      obtain ⟨keepA,asel,across,memA⟩ := ha
      subst ma
      apply (swapTrace pub mac a endA.2).seq (cs := rowChoices second.selected second.localBits)
        (k := singleStageCost second+3)
      rintro b mb ⟨swA,rfl⟩
      have en : Entry second.axis second.left second.right b := by
        rw [axis,left,right]
        exact reverseEntry (entry.keep keepA) swA
      have bsel := (swA.keep 36 (by decide) (by decide) (by decide)).trans (asel.trans (congrArg (word w) sameSel.symm))
      have bcross := (swA.keep 37 (by decide) (by decide) (by decide)).trans (across.trans (congrArg (word w) nextCross.symm))
      have visitB := singleStage_run pub mac l second src b endA.2 en bsel bcross loadB fit preparedB frameZ frameBank
        zB bankB frameFit keys allocB
      have finish := visitB.seq (Q := Q) (cs := []) (k := 3) (fun c mc hc => by
        obtain ⟨keepB,csel,ccross,memB⟩ := hc
        apply (swapTrace pub mac c mc).mono le_rfl
        rintro t mt ⟨swB,rfl⟩
        exact ⟨reverse_twice keepA swA keepB swB,
          (swB.keep 36 (by decide) (by decide) (by decide)).trans (csel.trans (congrArg (word w) sameSel)),
          (swB.keep 37 (by decide) (by decide) (by decide)).trans ccross,memB⟩)
      simpa only [singleStageCost,List.append_nil] using finish)
  exact all

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAPacketTally
section
/-! # Native packet callback for the owned symbol-row scan

The stable register 8 points at eight metadata words. They specify the selector
bit width and number of terms, edge radix, row base, dimension, digit-scratch
base, slot count and edge width. The packet base in register 24 comes from the
owned candidate iterator. Only the row and the digit scratch can change in memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PacketTally

open RoutingISA VPVNP.BurstRAM Cube.Physical Cube.Tally
open scoped Classical

/-- The declared metadata agrees with the chosen physical cube instance. -/
structure Header (mem : ℕ → ℕ) (addr n K h row scratch s : ℕ) : Prop where
  /-- Bits per selector prefix. -/
  bits : mem (addr+0) = selectorWidth n K h
  /-- Number of valid mixed-radix selector ordinals. -/
  terms : mem (addr+1) = Fintype.card (Selector n K h)
  /-- Radix of the ordered edge tuple. -/
  radix : mem (addr+2) = Fintype.card (Edge (n+1))
  /-- Beginning of the current physical pair row. -/
  rowBase : mem (addr+3) = row
  /-- Number of candidate cut directions. -/
  dimension : mem (addr+4) = n+1
  /-- Temporary array for the decoded edge ordinals. -/
  digits : mem (addr+5) = scratch
  /-- Number of edge slots in the selector. -/
  count : mem (addr+6) = h
  /-- Width assigned to each selected edge. -/
  edgeWidth : mem (addr+7) = s

/-- Read an offset of the metadata relative to register 8. -/
def loadField (dst : Reg) (offset : Word 8) : RoutingISA.Code := .block [
  .constant 62 offset, .binary .add 62 8 62, .load dst 62]

/-- Install the selector reader and the accumulator's actual input registers. -/
def setup : RoutingISA.Code := .block [loadField 41 0,loadField 42 1,loadField 44 2,loadField 45 3,
  loadField 46 4,loadField 47 5,loadField 48 6,loadField 49 7]

/-- Read and validate a packet's genuine selector and add its edge contributions. -/
def callback : RoutingISA.Code := .seq setup (.seq SelectorRead.reader RowAccum.packetFromSelector)

/-- Slot and loop allowance for one accepted packet callback. -/
def cost (n K h : ℕ) := setup.slots + (SelectorRead.init.slots+
  selectorWidth n K h*(SelectorRead.step.slots+1)+1+(requireLt 43 42).slots + (15*h+7))

private theorem fieldSafe {w : ℕ} (dst : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ)
    (reg : Reg → ℕ) (addr : reg 8+f.val < 2^w) :
    (loadField dst f).safeReadOnly w p m reg := by
  simp (config := {decide := true}) [loadField,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,addr]
  omega

private theorem fieldValue (dst : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (reg : Reg → ℕ) :
    (loadField dst f).evalNat p m reg =
      Function.update (Function.update reg 62 (reg 8+f.val)) dst (m (reg 8+f.val)) := by
  simp (config := {decide := true}) [loadField,Code.block,Code.evalNat,addressOp]

private structure Inputs (r : Reg → ℕ) (n K h row scratch s : ℕ) : Prop where
  width : r 41 = selectorWidth n K h
  terms : r 42 = Fintype.card (Selector n K h)
  radix : r 44 = Fintype.card (Edge (n+1))
  rowBase : r 45 = row
  dimension : r 46 = n+1
  digits : r 47 = scratch
  count : r 48 = h
  edgeWidth : r 49 = s

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem setup_run (r : Bank w) (m : Memory w) (n K h row scratch s : ℕ)
    (head : Header (readings m) (readings r 8) n K h row scratch s)
    (addr : readings r 8+7 < 2^w) :
    BoundedRun pub mac setup r m setup.slots (fun z => z.mem = readings m ∧
      (∀ j : Reg, j.val < 41 → z.reg j = readings r j) ∧ Inputs z.reg n K h row scratch s) := by
  let reg := readings r
  let p := readings pub
  let mem := readings m
  have sa (dst : Reg) (f : Word 8) (hf : f.val ≤ 7) (z : Reg → ℕ) (keep : z 8 = reg 8) :
      (loadField dst f).safeReadOnly w p mem z := fieldSafe _ _ _ _ _ (by rw [keep]; change readings r 8+_ < _; omega)
  have safe : setup.safeReadOnly w p mem reg := by
    simp only [setup,Code.block,Code.safeReadOnly]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals apply sa _ _ (by decide); simp (config := {decide := true}) [fieldValue]
  obtain ⟨es,t,run,cap,eq⟩ := setup.runReadOnly pub mac m r safe
  refine ⟨es,t,m,run,cap,rfl,fun j hj => (congrFun eq j).trans (setup.evalNat_protected _ _ _ (by decide) j hj),?_⟩
  change Inputs (readings t) _ _ _ _ _ _
  rw [eq]
  obtain ⟨a,b,c,d,e,f,g,q⟩ := head
  simp only [Nat.add_zero] at a
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp (config := {decide := true}) [setup,Code.block,Code.evalNat,fieldValue,a,b,c,d,e,f,g,q]

/-- The unique decoded selector, with an empty result for malformed inputs. -/
noncomputable def selection (n K h : ℕ) (mem : ℕ → ℕ) (base : ℕ) : Option (Selector n K h) :=
  if good : SelectorRead.Valid mem base (selectorWidth n K h) (Fintype.card (Selector n K h))
    then some ((selectorOrder n K h).symm ⟨_,good.2⟩) else none

/-- A stored legal selector is precisely the one decoded by the callback. -/
theorem selection_of_stored {n K h : ℕ} {mem : ℕ → ℕ} {base : ℕ} {u : Selector n K h}
    (stored : SelectorRead.Stored mem base u) : selection n K h mem base = some u := by
  have valid : SelectorRead.Valid mem base (selectorWidth n K h) (Fintype.card (Selector n K h)) := by
    refine ⟨fun j hj => ?_,stored.rank ▸ (selectorOrder n K h u).isLt⟩
    rw [stored ⟨j,hj⟩]
    exact Nat.lt_succ_of_le (Bool.toNat_le _)
  simp only [selection,dite_eq_left valid,Option.some.injEq]
  apply (selectorOrder n K h).injective
  exact (Equiv.apply_symm_apply ..).trans (Fin.ext stored.rank)

/-- The actual contribution inferred from the packet bits. Its value on a rejected
prefix is zero, so a prefix sum can be defined on every input bank. -/
noncomputable def contribution {n d blocks : ℕ} (K h b s : ℕ) (mem : ℕ → ℕ) (base : ℕ)
    (p : Packet n d blocks) (j : Fin (n+1)) : ℕ :=
  match selection n K h mem base with
  | none => 0
  | some u => crossCount b s (fun _ => u) (.inl p) j

/-- State produced at the end of the concrete native packet callback. -/
def Added {n d blocks : ℕ} (K h b s : ℕ) (mem : ℕ → ℕ) (packet row scratch : ℕ)
    (p : Packet n d blocks) (z : NatState) : Prop :=
  (∀ j : Fin (n+1), z.mem (row+j.val) = mem (row+j.val) + contribution K h b s mem packet p j) ∧
  ∀ a, (a < row ∨ row+(n+1) ≤ a) → (a < scratch ∨ scratch+h ≤ a) → z.mem a = mem a

/-- Native execution accepts exactly the well-formed selector, adds its physical cut
widths, and preserves every word outside the two bounded work arrays. -/
theorem callback_test {n d blocks K h : ℕ} (r : Bank w) (m : Memory w) (p : Packet n d blocks)
    (b s row scratch packet : ℕ) (rp : readings r 24 = packet)
    (head : Header (readings m) (readings r 8) n K h row scratch s)
    (headerRoom : readings r 8+7 < 2^w) (packetRoom : packet+selectorWidth n K h ≤ 2^w)
    (rowRoom : row+(n+1) ≤ 2^w) (digitRoom : scratch+h ≤ 2^w)
    (separate : scratch+h ≤ row ∨ row+(n+1) ≤ scratch)
    (sumRoom : ∀ j < n+1, readings m (row+j)+h*s < 2^w) :
    TestRun pub mac callback r m (cost n K h)
      (SelectorRead.Valid (readings m) packet (selectorWidth n K h) (Fintype.card (Selector n K h)))
      (fun z => Added K h b s (readings m) packet row scratch p z ∧
        ∀ j : Reg, j.val < 41 → z.reg j = readings r j) := by
  let mem := readings m
  let ok := SelectorRead.Valid mem packet (selectorWidth n K h) (Fintype.card (Selector n K h))
  let P (z : NatState) := Added K h b s mem packet row scratch p z ∧
    ∀ j : Reg, j.val < 41 → z.reg j = readings r j
  have first := setup_run (pub := pub) (mac := mac) r m n K h row scratch s head headerRoom
  have second (t : Bank w) (mt : Memory w) (hz : readings mt = mem)
      (low : ∀ j : Reg, j.val < 41 → readings t j = readings r j)
      (input : Inputs (readings t) n K h row scratch s) := by
    have cap : selectorWidth n K h ≤ w := Nat.clog_le_of_le_pow (input.terms ▸ (t 42).isLt.le)
    exact SelectorRead.reader_run (pub := pub) (mac := mac) t mt packet _ _ ((low 24 (by decide)).trans rp)
      input.width input.terms (by omega) cap packetRoom
  have complete (good : ok) : BoundedRun pub mac callback r m (cost n K h) P := by
    obtain ⟨u,stored,_⟩ := (SelectorRead.valid_iff_existsUnique mem packet).mp good
    apply first.seq
    rintro t mt ⟨hm,low,input⟩
    have hm' : readings mt = mem := hm
    have read := (second t mt hm' low input).complete (hm' ▸ good)
    apply read.seq
    rintro v mv ⟨hmv,rank,keep⟩
    have keepReg (j : Reg) (h : ¬SelectorRead.Scratch j) : readings v j = readings t j := keep j h
    have back : readings mv = mem := hmv.trans hm'
    have rk : readings v 43 = (selectorOrder n K h u).val :=
      rank.trans (hm' ▸ stored.rank)
    have run := RowAccum.packetFromSelector_run pub mac v mv row scratch b s (fun _ => u) p
      rk ((keepReg 44 (by simp [SelectorRead.Scratch])).trans input.radix) ((keepReg 45 (by simp [SelectorRead.Scratch])).trans input.rowBase)
      ((keepReg 46 (by simp [SelectorRead.Scratch])).trans input.dimension) ((keepReg 47 (by simp [SelectorRead.Scratch])).trans input.digits)
      ((keepReg 48 (by simp [SelectorRead.Scratch])).trans input.count) ((keepReg 49 (by simp [SelectorRead.Scratch])).trans input.edgeWidth)
      rowRoom digitRoom separate (back ▸ sumRoom)
    obtain ⟨es,z,mz,rr,charge,post⟩ := run
    refine ⟨es,z,mz,rr,charge,⟨⟨fun j => ?_,fun a ha hd => (post.2.2 a ha hd).trans (congrFun back a)⟩,?_⟩⟩
    · simpa only [contribution,selection_of_stored stored,back] using post.1 j
    · intro j hj
      have stable : ∀ j : Reg, j.val < 41 → RowAccum.packetFromSelector.keeps j = true := by decide
      have untouched := stable j hj
      have outside : ¬SelectorRead.Scratch j := by
        rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num at hj
      exact (congrArg Fin.val (rr.keepsReg untouched)).trans ((keepReg j outside).trans (low j hj))
  refine ⟨complete,?_⟩
  intro es t mt rr
  obtain ⟨_,_,_,_,_,su,rest⟩ := Runs.seq_iff.mp rr
  obtain ⟨_,_,_,_,_,sr,_⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,hm,low,input⟩ := (first.asTest (by decide)).sound su
  have good := ((second _ _ hm low input).sound sr).1
  change SelectorRead.Valid (readings _) _ _ _ at good
  change readings _ = mem at hm
  rw [hm] at good
  have pass : ok := good
  exact ⟨pass,((complete pass).asTest (by decide)).sound rr |>.2⟩

end Cube.PacketTally

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAPacketTallyPrefix
section
/-! # Actual crossing contributions over prefixes of the owned packet scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PacketTally

open Physical Physical.Owned Finset

variable {n d blocks : ℕ}

/-- One contribution at a mixed-radix counter. Skipped counters contribute zero. -/
def atTrial (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (k : ℕ) (j : Fin (n+1)) : ℕ :=
  if hk : k < packetTrials n d blocks then
    ((packetTrial i sym ⟨k,hk⟩).map (fun p => f p j)).getD 0
  else 0

/-- Sum at one direction after scanning a prefix of the local candidates. -/
def rowPrefix (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (k : ℕ) (j : Fin (n+1)) : ℕ := ∑ t ∈ range k, atTrial i sym f t j

/-- At a valid counter the new summand is precisely the associated physical packet. -/
theorem prefix_valid (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (t : Fin (packetTrials n d blocks)) (good : packetTrialValid t) (j : Fin (n+1)) :
    rowPrefix i sym f (t.val+1) j = rowPrefix i sym f t.val j + f (packetRowEquiv i sym ⟨t,good⟩).val j := by
  simp [rowPrefix,sum_range_succ,atTrial,t.isLt,packetTrial,good]

/-- The row receives no update at a rejected mixed-radix candidate. -/
theorem prefix_skip (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (t : Fin (packetTrials n d blocks)) (bad : ¬packetTrialValid t) (j : Fin (n+1)) :
    rowPrefix i sym f (t.val+1) j = rowPrefix i sym f t.val j := by
  simp [rowPrefix,sum_range_succ,atTrial,t.isLt,packetTrial,bad]

/-- All visited packets together give the physical sum over the one owned unordered row. -/
theorem prefix_full (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (j : Fin (n+1)) :
    rowPrefix i sym f (packetTrials n d blocks) j = ∑ p : {p : Packet n d blocks // p.1.1 i = sym}, f p.val j := by
  let val (t : Fin (packetTrials n d blocks)) := atTrial i sym f t.val j
  calc
    _ = ∑ t : Fin (packetTrials n d blocks), val t := (Fin.sum_univ_eq_sum_range ..).symm
    _ = ∑ t, if packetTrialValid t then val t else 0 := sum_congr rfl fun t _ => by
      by_cases ht : packetTrialValid t <;> simp [ht,val,atTrial,packetTrial]
    _ = ∑ t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}, val t.val := by
      rw [← sum_filter, sum_subtype (p := packetTrialValid) (univ.filter packetTrialValid) (fun _ => by simp) val]
    _ = _ := Fintype.sum_equiv (packetRowEquiv i sym) _ _ fun t => by
      simp [val,atTrial,packetTrial,t.property]

/-- The true physical crossing width from a valid selector, in any coordinate,
is at most the number of edge slots times the edge width. -/
theorem contribution_le (K h b s : ℕ) (mem : ℕ → ℕ) (base : ℕ) (p : Packet n d blocks) (j : Fin (n+1)) :
    contribution K h b s mem base p j ≤ h*s := by
  unfold contribution
  split
  · omega
  · rw [RowAccum.packet_direction_sum]
    simpa using (sum_le_sum (s := (univ : Finset (Fin h))) (g := fun _ => s) (fun k _ =>
      show (if _ then s else 0) ≤ s by split <;> omega))

/-- A public per-packet width bound limits every intermediate row count. -/
theorem prefix_le (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (B : ℕ) (bound : ∀ p j, f p j ≤ B) (k : ℕ) (j : Fin (n+1)) :
    rowPrefix i sym f k j ≤ k*B := by
  have point (t : ℕ) : atTrial i sym f t j ≤ B := by
    unfold atTrial
    split
    · cases packetTrial i sym _ with
      | none => simp
      | some p => exact bound p j
    · omega
  simpa [rowPrefix] using (sum_le_sum (s := range k) (g := fun _ => B) (fun t _ => point t))

end Cube.PacketTally

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAPacketTallyRow
section
/-! # Native execution of every selected packet in one physical declaration row

The invariant tracks the subtotal in every cut direction and preserves the
header, packet banks and all memory outside the local row and digit scratch.
Validity is tested on the actual selector words stored at each packet address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PacketTally

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM Tally
open scoped Classical

/-- An address outside both mutable work arrays. -/
def Outside (n h row scratch a : ℕ) : Prop :=
  (a < row ∨ row+(n+1) ≤ a) ∧ (a < scratch ∨ scratch+h ≤ a)

/-- Natural fit and separation facts for the fixed owned-row allocation. -/
structure Rooms (w n d blocks K h row scratch head bank stride : ℕ) : Prop where
  /-- The header fits eight words. -/
  metadata : head+7 < 2^w
  /-- Candidate enumeration fits one counter. -/
  counter : packetTrials n d blocks < 2^w
  /-- Packet stride is positive. -/
  positive : 0 < stride
  /-- The selector prefix fits in one packet. -/
  width : selectorWidth n K h ≤ stride
  /-- The complete padded packet bank fits. -/
  packets : bank+(d*d)^(n+1)*2*blocks*stride ≤ 2^w
  /-- The mutable pair row fits. -/
  rowWords : row+(n+1) ≤ 2^w
  /-- The temporary decoded edge sequence fits. -/
  digitWords : scratch+h ≤ 2^w
  /-- Row and scratch do not overlap. -/
  work : scratch+h ≤ row ∨ row+(n+1) ≤ scratch
  /-- Metadata survives the writes. -/
  metadataOutside : ∀ k < 8, Outside n h row scratch (head+k)
  /-- Every allocated packet word survives the writes. -/
  packetOutside : ∀ a, bank ≤ a → a < bank+(d*d)^(n+1)*2*blocks*stride → Outside n h row scratch a

private theorem header_transfer {mem old : ℕ → ℕ} {a n K h row scratch s : ℕ}
    (head : Header old a n K h row scratch s) (keep : ∀ k < 8, mem (a+k) = old (a+k)) :
    Header mem a n K h row scratch s :=
  ⟨(keep 0 (by decide)).trans head.bits,(keep 1 (by decide)).trans head.terms,
    (keep 2 (by decide)).trans head.radix,(keep 3 (by decide)).trans head.rowBase,
    (keep 4 (by decide)).trans head.dimension,(keep 5 (by decide)).trans head.digits,
    (keep 6 (by decide)).trans head.count,(keep 7 (by decide)).trans head.edgeWidth⟩

private theorem words_transfer (n K h : ℕ) {mem old : ℕ → ℕ} {a : ℕ}
    (same : ∀ k < selectorWidth n K h, mem (a+k) = old (a+k)) :
    (SelectorRead.Valid mem a (selectorWidth n K h) (Fintype.card (Selector n K h)) ↔
      SelectorRead.Valid old a (selectorWidth n K h) (Fintype.card (Selector n K h))) ∧
      selection n K h mem a = selection n K h old a := by
  have decoded : SelectorRead.decoded mem a (selectorWidth n K h) =
      SelectorRead.decoded old a (selectorWidth n K h) := by
    apply congrArg (VPVNP.RAMSerialization.wordBits _).symm
    exact funext fun j => by rw [same j.val j.isLt]
  have valid : SelectorRead.Valid mem a (selectorWidth n K h) (Fintype.card (Selector n K h)) ↔
      SelectorRead.Valid old a (selectorWidth n K h) (Fintype.card (Selector n K h)) := by
    unfold SelectorRead.Valid
    rw [decoded]
    exact and_congr_left' (forall_congr' fun j => forall_congr' fun hj => by rw [same j hj])
  refine ⟨valid,?_⟩
  by_cases hv : SelectorRead.Valid old a (selectorWidth n K h) (Fintype.card (Selector n K h))
  · simp only [selection,dite_eq_left hv,dite_eq_left (valid.mpr hv),Option.some.injEq]
    congr 2
    exact congrArg Fin.val decoded
  · simp only [selection,dite_eq_right hv,dite_eq_right (valid.not.mpr hv)]

private structure RowState {n d blocks : ℕ} (i : Fin (n+1)) (sym : Symbols d)
    (f : Packet n d blocks → Fin (n+1) → ℕ) (old : ℕ → ℕ) (h row scratch : ℕ)
    (reg : Reg → ℕ) (k : ℕ) (z : NatState) : Prop where
  low : ∀ r : Reg, r.val < 24 → r ≠ 18 → z.reg r = reg r
  cursor : z.reg 18 = k
  subtotal : ∀ j : Fin (n+1), z.mem (row+j.val) = old (row+j.val) + rowPrefix i sym f k j
  outside : ∀ a, Outside n h row scratch a → z.mem a = old a

private theorem ready_transfer {n d blocks : ℕ} (i : Fin (n+1)) (sym : Symbols d)
    (stride bank k : ℕ) (x y : NatState)
    (head : RoutingISA.Owned.packetReady (blocks := blocks) i sym stride bank 0 x)
    (low : ∀ r : Reg, r.val < 24 → r ≠ 18 → y.reg r = x.reg r) (cursor : y.reg 18 = k) :
    RoutingISA.Owned.packetReady (blocks := blocks) i sym stride bank k y := by
  simp only [RoutingISA.Owned.packetReady] at head ⊢
  simp only [low 0 (by decide) (by decide),low 1 (by decide) (by decide),
    low 2 (by decide) (by decide),low 10 (by decide) (by decide),low 11 (by decide) (by decide),
    low 12 (by decide) (by decide),low 13 (by decide) (by decide),low 14 (by decide) (by decide),
    low 15 (by decide) (by decide),low 16 (by decide) (by decide),low 17 (by decide) (by decide),
    low 19 (by decide) (by decide),cursor,true_and]
  tauto

/-- Complete concrete scan of a strict physical row, including skipped trials and
the native selector and accumulator callback at every valid trial. The success
condition involves only the original addressed packet words. -/
theorem row_run {w n d blocks K h : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (sym : Symbols d)
    (b s row scratch bank stride : ℕ)
    (ready : RoutingISA.Owned.packetReady (blocks := blocks) i sym stride bank 0 (.ofWords r m))
    (head : Header (readings m) (readings r 8) n K h row scratch s)
    (room : Rooms w n d blocks K h row scratch (readings r 8) bank stride)
    (sums : ∀ j : Fin (n+1), readings m (row+j.val)+packetTrials n d blocks*(h*s) < 2^w) :
    let addr := fun p : Packet n d blocks => bank+packetIndex p*stride
    let f := fun (p : Packet n d blocks) => contribution K h b s (readings m) (addr p) p
    TestRun pub mac (RoutingISA.Owned.rowLoop (RoutingISA.Owned.packetCandidate n) callback) r m
      ((∑ t : Fin (packetTrials n d blocks),
        (6*n+22 + if packetTrialValid t then cost n K h else 1))+1)
      (∀ p : {p : Packet n d blocks // p.1.1 i = sym}, SelectorRead.Valid (readings m) (addr p.val)
        (selectorWidth n K h) (Fintype.card (Selector n K h)))
      (fun z => (∀ j : Fin (n+1), z.mem (row+j.val) = readings m (row+j.val)+∑ p : {p : Packet n d blocks // p.1.1 i = sym}, f p.val j) ∧
        (∀ a, Outside n h row scratch a → z.mem a = readings m a) ∧
        (∀ q : Reg, q.val < 24 → q ≠ 18 → z.reg q = readings r q) ∧ z.reg 18 = packetTrials n d blocks) := by
  let old := readings m
  let reg := readings r
  let addr (p : Packet n d blocks) := bank+packetIndex p*stride
  let f (p : Packet n d blocks) := contribution K h b s old (addr p) p
  let I := RowState i sym f old h row scratch reg
  let good (t : Fin (packetTrials n d blocks)) := ∀ ht : packetTrialValid t,
    SelectorRead.Valid old (addr (packetRowEquiv i sym ⟨t,ht⟩).val) (selectorWidth n K h)
      (Fintype.card (Selector n K h))
  have init : I 0 (.ofWords r m) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,cur,_⟩ := ready
    exact ⟨fun _ _ _ => rfl,cur,fun j => by simp [rowPrefix,old,NatState.ofWords],fun _ _ => rfl⟩
  have stable : RoutingISA.Owned.stableLow I := fun k z y hs keep hm =>
    ⟨fun j hj ne => (keep j hj).trans (hs.low j hj ne),(keep 18 (by decide)).trans hs.cursor,
      fun j => (congrFun hm _).trans (hs.subtotal j),fun a ha => (congrFun hm a).trans (hs.outside a ha)⟩
  have regs k z (hs : I k z) := ready_transfer i sym stride bank k _ z ready hs.low hs.cursor
  have skip (t : Fin (packetTrials n d blocks)) (ht : ¬packetTrialValid t) (z : NatState) (hs : I t.val z) :
      I (t.val+1) (RoutingISA.Owned.increment 18 z) := by
    refine ⟨fun j hj ne => (Function.update_of_ne ne ..).trans (hs.low j hj ne),
      by simp [RoutingISA.Owned.increment,hs.cursor],
      fun j => ?_,hs.outside⟩
    simpa only [RoutingISA.Owned.increment,prefix_skip i sym f t ht] using hs.subtotal j
  have visit (t : Fin (packetTrials n d blocks)) (ht : packetTrialValid t) (u : Bank w) (mu : Memory w)
      (hs : I t.val (.ofWords u mu)) (atPacket : RoutingISA.Owned.packetAt i sym stride bank t (.ofWords u mu)) :
      TestRun pub mac callback u mu (cost n K h) (good t) (RoutingISA.Owned.nextAt I 18 t.val) := by
    let p := (packetRowEquiv i sym ⟨t,ht⟩).val
    have rank := trialPacketIndex_eq i sym ⟨t,ht⟩
    have pk : readings u 24 = addr p := by simpa only [NatState.ofWords,addr,p,← rank] using atPacket.1
    have pkIndex : packetIndex p < (d*d)^(n+1)*2*blocks := rank ▸ trialPacketIndex_lt i sym t
    have bound : addr p+stride ≤ bank+(d*d)^(n+1)*2*blocks*stride := by
      have v := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt pkIndex)
      rw [Nat.succ_mul] at v
      dsimp [addr]; omega
    have width := room.width
    have packetSpace := room.packets
    have packetRoom : addr p+selectorWidth n K h ≤ 2^w := by omega
    have h8 : readings u 8 = reg 8 := hs.low 8 (by decide) (by decide)
    have live : Header (readings mu) (readings u 8) n K h row scratch s := by
      rw [h8]
      exact header_transfer head fun k hk => hs.outside _ (room.metadataOutside k hk)
    have liveBits (k : ℕ) (hk : k < selectorWidth n K h) :
        readings mu (addr p+k) = old (addr p+k) := by
      apply hs.outside _ (room.packetOutside _ ?_ ?_)
      · dsimp [addr]; omega
      · omega
    have ⟨valid,sel⟩ := words_transfer n K h liveBits
    have fit (j : ℕ) (hj : j < n+1) : readings mu (row+j)+h*s < 2^w := by
      let v : Fin (n+1) := ⟨j,hj⟩
      have start := hs.subtotal v
      change readings mu (row+j) = old (row+j)+rowPrefix i sym f t.val v at start
      have sum := sums v
      have pre := prefix_le i sym f (h*s) (fun p j => contribution_le ..) t.val v
      have mx := Nat.mul_le_mul_right (h*s) (Nat.succ_le_of_lt t.isLt)
      rw [Nat.succ_mul] at mx
      change old (row+j)+packetTrials n d blocks*(h*s) < _ at sum
      omega
    have run := callback_test (pub := pub) (mac := mac) u mu p b s row scratch (addr p) pk live
      (h8 ▸ room.metadata) packetRoom room.rowWords room.digitWords room.work fit
    apply run.mono le_rfl (valid.trans ⟨fun good _ => good,fun good => good ht⟩)
    rintro z ⟨⟨rows,out⟩,low⟩
    have cur := (low 18 (by decide)).trans hs.cursor
    have one : reg 1 = 1 := ready.2.1
    refine ⟨(low 1 (by decide)).trans ((hs.low 1 (by decide) (by decide)).trans one),cur,
      ⟨fun j hj ne => (Function.update_of_ne ne ..).trans ((low j (by omega)).trans (hs.low j hj ne)),
      by simp [RoutingISA.Owned.increment,cur],fun j => ?_,
      fun a ha => (out a ha.1 ha.2).trans (hs.outside a ha)⟩⟩
    have cg : contribution K h b s (readings mu) (addr p) p j = f p j := by
      simp only [f,contribution,sel]
    change z.mem (row+j.val) = old (row+j.val) + rowPrefix i sym f (t.val+1) j
    rw [rows j,cg,show readings mu (row+j.val) = _ from hs.subtotal j,prefix_valid i sym f t ht]
    exact Nat.add_assoc ..
  have run := RoutingISA.Owned.packetRow_run pub mac i sym stride bank callback (fun _ => cost n K h)
    good I stable regs room.counter room.positive (fun t => trialPacketBase_lt i sym t room.positive room.packets)
    visit skip r m init
  apply run.mono le_rfl ?_ ?_
  · constructor
    · intro all p
      let t := (packetRowEquiv i sym).symm p
      have same : packetRowEquiv i sym t = p := Equiv.apply_symm_apply ..
      exact same ▸ all t.val t.property t.property
    · intro all t ht _
      exact all (packetRowEquiv i sym ⟨t,ht⟩)
  · intro z hs
    exact ⟨fun j => (hs.subtotal j).trans (congrArg (old (row+j.val)+·) (prefix_full i sym f j)),
      hs.outside,hs.low,hs.cursor⟩

/-- Constant setup, linear selector read and one quotient and row update per slot. -/
theorem cost_eq (n K h : ℕ) : cost n K h = 39 + 12*selectorWidth n K h + 15*h := by
  change 24+(4+selectorWidth n K h*12+1+3+(15*h+7)) = _
  omega

/-- On the selector assignment stored in the owned packet banks, the entire packet
pass adds exactly the first sum in the strict physical row formula. -/
theorem physical_row_run {w n d blocks K h : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (sym : Symbols d)
    (b s row scratch bank stride : ℕ) (select : Packet n d blocks → Selector n K h)
    (ready : RoutingISA.Owned.packetReady (blocks := blocks) i sym stride bank 0 (.ofWords r m))
    (head : Header (readings m) (readings r 8) n K h row scratch s)
    (room : Rooms w n d blocks K h row scratch (readings r 8) bank stride)
    (sums : ∀ j : Fin (n+1), readings m (row+j.val)+packetTrials n d blocks*(h*s) < 2^w)
    (stored : ∀ p : {p : Packet n d blocks // p.1.1 i = sym},
      SelectorRead.Stored (readings m) (bank+packetIndex p.val*stride) (select p.val)) :
    BoundedRun pub mac (RoutingISA.Owned.rowLoop (RoutingISA.Owned.packetCandidate n) callback) r m
      ((∑ t : Fin (packetTrials n d blocks),
        (6*n+22 + if packetTrialValid t then cost n K h else 1))+1)
      (fun z => (∀ j : Fin (n+1), z.mem (row+j.val) = readings m (row+j.val) +
        ∑ t : {t : Fin (packetTrials n d blocks) // packetTrialValid t},
          crossCount b s select (.inl (packetRowEquiv i sym t).val) j) ∧
        (∀ a, Outside n h row scratch a → z.mem a = readings m a) ∧
        (∀ q : Reg, q.val < 24 → q ≠ 18 → z.reg q = readings r q) ∧ z.reg 18 = packetTrials n d blocks) := by
  have run := row_run pub mac r m i sym b s row scratch bank stride ready head room sums
  have valid (p : {p : Packet n d blocks // p.1.1 i = sym}) :
      SelectorRead.Valid (readings m) (bank+packetIndex p.val*stride) (selectorWidth n K h)
        (Fintype.card (Selector n K h)) := by
    refine ⟨fun j hj => ?_,(stored p).rank ▸ (selectorOrder n K h (select p.val)).isLt⟩
    rw [stored p ⟨j,hj⟩]
    exact Nat.lt_succ_of_le (Bool.toNat_le _)
  apply (run.complete valid).mono le_rfl
  rintro z ⟨rowAt,remaining⟩
  refine ⟨fun j => (rowAt j).trans (congrArg (readings m (row+j.val)+·) ?_),remaining⟩
  apply Fintype.sum_equiv (packetRowEquiv i sym).symm
  intro p
  rw [Equiv.apply_symm_apply]
  simp only [contribution,selection_of_stored (stored p)]
  rfl

end Cube.PacketTally

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISADeclaredRowTally
section
/-! # Native recomputation of the actual physical declaration row

A strict symbol pair runs its own packet loop and both disjoint singleton
orientations. A diagonal pair needs only its one singleton loop. Starting
with zero row words gives precisely the row of the physical declaration
tested by the two groups, with no reliance on a supplied subtotal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.DeclaredRow

open Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM

variable {n d blocks K h : ℕ}

/-- The sum of selected packet contributions in one strict row. -/
def packetCount (B s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (sym : Symbols d) (j : Fin (n+1)) : ℕ :=
  ∑ t : {t : Fin (packetTrials n d blocks) // packetTrialValid t},
    crossCount B s select (.inl (packetRowEquiv i sym t).val) j

/-- The three local loops partition the strict row, including all singleton offsets. -/
theorem strict_partition (B s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (sym : Symbols d) :
    packetCount B s select i sym j +
      SingleTally.countAt B s select i sym.val.1 sym.val.2 j +
      SingleTally.countAt B s select i sym.val.2 sym.val.1 j =
    subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j := by
  have hsum := RowAccum.strictRow_subtotal B s select i j sym
  rw [Fintype.sum_sum_type, ← Nat.add_assoc] at hsum
  exact hsum

/-- Strict-row code executes the packet tally and both ordered singleton passes. -/
def strict (n : ℕ) : Code :=
  .seq (Owned.rowLoop (Owned.packetCandidate n) PacketTally.callback)
    (.seq (SingleTally.oriented n) (.seq SingleTally.swap (SingleTally.oriented n)))

/-- Exact trace allowance of the sparse strict-row traversal. -/
def strictCost (i : Fin (n+1)) (sym : Symbols d) (blocks B K h : ℕ) : ℕ :=
  ((∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then
    PacketTally.cost n K h else 1))+1) +
    ((4+SingleTally.rowCost i sym.val.1 sym.val.2 (blocks*(h*B))) +
    (3+(4+SingleTally.rowCost i sym.val.2 sym.val.1 (blocks*(h*B)))))

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- A real selector tuple stored at its packet bank addresses yields its
full physical subtotal. No memory outside the local row and decoder scratch
is modified. The starting subtotal may be nonzero. -/
theorem strict_run (r : Bank w) (m : Memory w) (i : Fin (n+1)) (sym : Symbols d)
    (B s base scratch bank stride : ℕ) (select : Packet n d blocks → Selector n K h)
    (ready : Owned.packetReady (blocks := blocks) i sym stride bank 0 (.ofWords r m))
    (cfg : SingleTally.Config i sym.val.1 sym.val.2 base (blocks*(h*B)) (.ofWords r m))
    (header : PacketTally.Header (readings m) (readings r 8) n K h base scratch s)
    (room : PacketTally.Rooms w n d blocks K h base scratch (readings r 8) bank stride)
    (ctr : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w) (dim : n+1 < 2^w)
    (packetFit : ∀ j : Fin (n+1), readings m (base+j.val)+packetTrials n d blocks*(h*s) < 2^w)
    (stored : ∀ p : {p : Packet n d blocks // p.1.1 i = sym},
      SelectorRead.Stored (readings m) (bank+packetIndex p.val*stride) (select p.val))
    (fit : ∀ j : Fin (n+1), readings m (base+j.val) +
      subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j < 2^w) :
    BoundedRun pub mac (strict n) r m (strictCost i sym blocks B K h) fun z =>
      (∀ j : Fin (n+1), z.mem (base+j.val) = readings m (base+j.val) +
        subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j) ∧
      ∀ x, PacketTally.Outside n h base scratch x → z.mem x = readings m x := by
  let PC := packetCount B s select i sym
  let S := SingleTally.countAt B s select i sym.val.1 sym.val.2
  let T := SingleTally.countAt B s select i sym.val.2 sym.val.1
  have total (j : Fin (n+1)) : PC j + S j + T j =
      subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j :=
    strict_partition B s select i j sym
  apply (PacketTally.physical_row_run pub mac r m i sym B s base scratch bank stride select
    ready header room packetFit stored).seq
  intro u mu hp
  have pu (j : Fin (n+1)) : readings mu (base+j.val) = readings m (base+j.val) + PC j := hp.1 j
  have conf := cfg.transfer fun q hq h18 _ => hp.2.2.1 q hq h18
  have headroom (j : Fin (n+1)) : readings mu (base+j.val) + S j < 2^w := by
    have hh := fit j
    rw [← total j] at hh
    rw [pu]
    omega
  apply (SingleTally.oriented_run pub mac i sym.val.1 sym.val.2 base B s select u mu conf ctr labelFit
    dim room.rowWords headroom).seq
  intro v mv hv
  have vv (j : Fin (n+1)) : readings mv (base+j.val) = readings m (base+j.val) + PC j + S j :=
    (hv.2.1 j).trans (congrArg (·+S j) (pu j))
  apply (SingleTally.swap_run pub mac i sym.val.1 sym.val.2 base (blocks*(h*B)) v mv hv.1).seq
  intro y my hy
  have yv : readings my = readings mv := hy.2
  have lastroom (j : Fin (n+1)) : readings my (base+j.val) + T j < 2^w := by
    rw [yv,vv]
    have hh := fit j
    rw [← total j] at hh
    omega
  apply (SingleTally.oriented_run pub mac i sym.val.2 sym.val.1 base B s select y my hy.1 ctr labelFit
    dim room.rowWords lastroom).mono le_rfl
  intro z hz
  constructor
  · intro j
    rw [hz.2.1 j,yv,vv,← total j]
    simp only [T, Nat.add_assoc]
  · intro x hx
    rw [hz.2.2 x hx.1,yv]
    exact (hv.2.2 x hx.1).trans (hp.2.1 x hx)

/-- A diagonal row is exactly the physical ordered singleton pass. -/
theorem diagonal_run (r : Bank w) (m : Memory w) (i : Fin (n+1)) (a : Fin d)
    (B s base : ℕ) (select : Packet n d blocks → Selector n K h)
    (cfg : SingleTally.Config i a a base (blocks*(h*B)) (.ofWords r m))
    (ctr : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w)
    (dim : n+1 < 2^w) (room : base+(n+1) ≤ 2^w)
    (fit : ∀ j : Fin (n+1), readings m (base+j.val) +
      subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j < 2^w) :
    BoundedRun pub mac (SingleTally.oriented n) r m (4+SingleTally.rowCost i a a (blocks*(h*B))) fun z =>
      (∀ j : Fin (n+1), z.mem (base+j.val) = readings m (base+j.val) +
        subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j) ∧
      ∀ x, x < base ∨ base+(n+1) ≤ x → z.mem x = readings m x := by
  have he (j : Fin (n+1)) : SingleTally.countAt B s select i a a j =
      subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j :=
    RowAccum.diagonalRow_subtotal B s select i j a
  exact (SingleTally.oriented_run pub mac i a a base B s select r m cfg ctr labelFit dim room
    (fun j => (he j).symm ▸ fit j)).mono le_rfl fun _ hz =>
      ⟨fun j => (hz.2.1 j).trans (congrArg (readings m (base+j.val)+·) (he j)), hz.2.2⟩

end RoutingISA.DeclaredRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISADeclaredRowFrame
section
/-! # Keeping the outer unordered-pair cursor across a row tally

Registers 22 and 23 carry the current unordered-pair trial and its bound.
Neither the packet candidate filter nor the scalar row updates overwrite
these registers on either conditional branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.DeclaredRow

private theorem candidates_keep (n : ℕ) :
    (Owned.packetCandidate n).keeps 22 = true ∧ (Owned.packetCandidate n).keeps 23 = true ∧
    (Owned.singleCandidate n).keeps 22 = true ∧ (Owned.singleCandidate n).keeps 23 = true := by
  induction n with
  | zero => decide
  | succ n ih =>
    change ((Owned.packetCandidate n).keeps 22 && true) = true ∧
      ((Owned.packetCandidate n).keeps 23 && true) = true ∧
      (Owned.singleCandidate n).keeps 22 = true ∧ (Owned.singleCandidate n).keeps 23 = true
    simpa only [Bool.and_true] using ih

/-- The sole diagonal row scan preserves each reserved outer cursor word. -/
theorem diagonal_keeps (n : ℕ) (k : Reg) (hk : k = 22 ∨ k = 23) :
    (SingleTally.oriented n).keeps k = true := by
  obtain ⟨_,_,h22,h23⟩ := candidates_keep n
  rcases hk with rfl | rfl
  · change ((Owned.singleCandidate n).keeps 22 && true) = true
    simp [h22]
  · change ((Owned.singleCandidate n).keeps 23 && true) = true
    simp [h23]

/-- The packet and two singleton orientations of a strict row preserve the
outer unordered-pair cursor and its bound on all executed paths. -/
theorem strict_keeps (n : ℕ) (k : Reg) (hk : k = 22 ∨ k = 23) :
    (strict n).keeps k = true := by
  obtain ⟨h22,h23,_,_⟩ := candidates_keep n
  have hs := diagonal_keeps n k hk
  rcases hk with rfl | rfl
  · change (((Owned.packetCandidate n).keeps 22 && true) &&
      ((SingleTally.oriented n).keeps 22 && (SingleTally.oriented n).keeps 22)) = true
    simp [h22,hs]
  · change (((Owned.packetCandidate n).keeps 23 && true) &&
      ((SingleTally.oriented n).keeps 23 && (SingleTally.oriented n).keeps 23)) = true
    simp [h23,hs]

end RoutingISA.DeclaredRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowCode
section
/-! # Native per-role verification of the cube declaration

The row is addressed by its two sorted symbols, while its raw subtotal is
recomputed from zero for each owner role. Eight native words after the entire
packet bank describe the tallier and the next words hold its decoded digits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Tally Constants

/-- Keep the outgoing vertex cursor and the two actual singleton radix powers
before converting those powers to the strict packet-loop dimensions. -/
def snapshot : Code := .block [.copy 61 7,.copy 6 11,.copy 7 12]

/-- Store one metadata field and advance the descriptor cursor. -/
def push (src : Reg) : Code := .block [.store 51 src,.binary .add 51 51 1]

/-- Append a fixed-template natural to the actual descriptor. -/
def pushLiteral (value : ℕ) : Code := .seq (literal (digits value)) (push 58)

/-- Derive the descriptor address from the sparse packet-trial allocation and
write the first two fields from the fixed selector parameters. -/
def beginHeader : Code := .block [.binary .mul 50 19 11,.binary .mul 50 50 16,.binary .add 50 17 50,
  .copy 51 50,push 8,push 9]

/-- Materialize the complete packet descriptor and the digit scratch pointer.
The raw row always occupies the first dimension words at H[0]. -/
def metadata (n h s : ℕ) : Code := .block [beginHeader,pushLiteral (Fintype.card (Edge (n+1))),
  CubeLengths.field 9 0,push 9,.binary .add 53 5 1,push 53,
  .constant 53 8,.binary .add 53 50 53,push 53,pushLiteral h,pushLiteral s,.copy 8 50]

/-- Read H[1] and derive its actual row-major address. Install the coordinate
count and the raw row for clearing before the selected-role subtotal traversal. -/
def rowAddress : Code := .block [CubeLengths.field 59 1,.binary .mul 53 14 10,.binary .add 53 53 15,
  .binary .add 57 5 1,.binary .mul 53 53 57,.binary .add 59 59 53,.copy 56 0,.copy 58 9]

/-- Read the scalar shape, retain its native radix powers and install packet parameters. -/
def prime (n b h K s : ℕ) : Code := .block [OwnedRowSetup.single,snapshot,OwnedRowSetup.packetRadices,
  OwnedRowSetup.parameters n b h K s]

/-- Install all shape, packet, scalar, metadata and row address registers. -/
def setup (n b h K s : ℕ) : Code := .seq (prime n b h K s) (.seq (metadata n h s) rowAddress)

/-- Prepare the direct guarded comparison and restore the caller's vertex cursor. -/
def finish : Code := .block [.copy 7 61,.copy 56 0,.binary .add 57 5 1,.copy 58 9,.copy 60 1]

/-- Strict row verifier for an already assembled incident packet bank. The two
singleton orientations are followed by restoring the ordered symbol registers. -/
def strictChecked (n b h K s : ℕ) : Code :=
  .seq (setup n b h K s) (.seq clear (.seq (DeclaredRow.strict n)
    (.seq SingleTally.swap (.seq finish compare))))

/-- Diagonal row verifier for one scalar orientation of an incident symbol. -/
def diagonalChecked (n b h K s : ℕ) : Code :=
  .seq (setup n b h K s) (.seq clear (.seq (SingleTally.oriented n) (.seq finish compare)))

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowMetadata
section
/-! # Writing the physical packet-tally descriptor for a local declaration row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open Cube Cube.Tally VPVNP.BurstRAM Constants

/-- First descriptor address immediately after the sparse packet-trial reservation. -/
def metadataHead (base trials radix stride : ℕ) := base+trials*radix*stride

/-- Complete eight-word physical metadata in consecutive write order. -/
def metadataWords (n K h row head s : ℕ) : List ℕ := [
  selectorWidth n K h,Fintype.card (Selector n K h),Fintype.card (Edge (n+1)),
  row,n+1,head+8,h,s]

private theorem push_eval (src : Reg) (p : Arg → ℕ) (z : NatState) (one : z.reg 1 = 1) :
    (push src).fixedEval p z =
      ⟨Function.update z.reg 51 (z.reg 51+1),Function.update z.mem (z.reg 51) (z.reg src)⟩ := by
  simp [push,Code.block,Code.fixedEval,Code.evalNat,addressOp,one]

private theorem push_safe (src : Reg) (p : Arg → ℕ) (z : NatState) {w : ℕ}
    (one : z.reg 1 = 1) (room : z.reg 51+1 < 2^w) : (push src).fixedSafe w p z := by
  simp [push,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,addressOpFits,one,room]

private theorem lit_eval (x w : ℕ) (p : Arg → ℕ) (z : NatState)
    (one : z.reg 1 = 1) (unit : z.reg 57 = 1) (fits : x < 2^w) :
    (pushLiteral x).fixedEval p z = ⟨Function.update (Function.update z.reg 58 x) 51 (z.reg 51+1),
      Function.update z.mem (z.reg 51) x⟩ := by
  simp (config := {decide:=true}) [pushLiteral,Code.fixedEval,(literal_word_effect x w p z unit fits).2,push_eval,one]

private theorem lit_safe (x w : ℕ) (p : Arg → ℕ) (z : NatState)
    (one : z.reg 1 = 1) (unit : z.reg 57 = 1) (fits : x < 2^w) (room : z.reg 51+1 < 2^w) :
    (pushLiteral x).fixedSafe w p z := by
  obtain ⟨safe,value⟩ := literal_word_effect x w p z unit fits
  simp (config := {decide:=true}) [pushLiteral,Code.fixedSafe,value,safe,push_safe,one,room]

private theorem secondary_eval (p : Arg → ℕ) (z : NatState) :
    (CubeLengths.field 9 0).fixedEval p z =
      ⟨Function.update (Function.update (Function.update z.reg 63 0) 62 (z.mem (p 0+63)))
        9 (z.mem (z.mem (p 0+63))),z.mem⟩ := by
  simp (config := {decide:=true}) [CubeLengths.field,Code.block,Code.fixedEval,Code.evalNat,addressOp,readFrame_fixedEval]
  funext j
  by_cases h9 : j = 9 <;> by_cases h62 : j = 62 <;> by_cases h63 : j = 63 <;> simp_all

private theorem secondary_safe (p : Arg → ℕ) (z : NatState) (w : ℕ)
    (hf : p 0+63 < 2^w) (hh : z.mem (p 0+63) < 2^w) : (CubeLengths.field 9 0).fixedSafe w p z := by
  simp (config := {decide:=true}) [CubeLengths.field,Code.block,readFrame,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
    Code.evalNat,addressOpFits,addressOp,hf,hh]
  omega

/-- The eight table entries give exactly the packet tally's checked header. -/
theorem metadataWords_header (n K h row head s : ℕ) (m : ℕ → ℕ) :
    PacketTally.Header (Constants.image head (metadataWords n K h row head s) m) head n K h row (head+8) s := by
  have field (k : Fin 8) := Constants.image_at head (metadataWords n K h row head s) m
    (⟨k.val,k.isLt⟩ : Fin (metadataWords n K h row head s).length)
  exact ⟨field 0,field 1,field 2,field 3,field 4,field 5,field 6,field 7⟩

/-- The local row's descriptor writer fetches the true H[0], issues all eight consecutive
stores, restores the descriptor and subtotal pointers, and leaves all other addresses alone.
The two actual frame reads are below the descriptor reservation. -/
theorem metadata_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (n K h s base trials radix stride header row : ℕ)
    (one : readings r 1 = 1) (dim : readings r 5 = n) (bits : readings r 8 = selectorWidth n K h)
    (count : readings r 9 = Fintype.card (Selector n K h)) (rad : readings r 11 = radix)
    (span : readings r 16 = stride) (bank : readings r 17 = base) (steps : readings r 19 = trials)
    (unit : readings r 57 = 1)
    (primary : readings m ((pub 0).val+63) = header) (secondary : readings m header = row)
    (primaryBefore : (pub 0).val+63 < metadataHead base trials radix stride)
    (headerBefore : header < metadataHead base trials radix stride)
    (productFit : trials*radix < 2^w)
    (room : metadataHead base trials radix stride + 8 + h < 2^w)
    (edgesFit : Fintype.card (Edge (n+1)) < 2^w) (axesFit : n+1 < 2^w) (sFit : s < 2^w) :
    let head := metadataHead base trials radix stride
    BoundedRun pub mac (metadata n h s) r m (metadata n h s).slots (fun z =>
      z.reg 8 = head ∧ z.reg 9 = row ∧ PacketTally.Header z.mem head n K h row (head+8) s ∧
      (∀ a, a < head ∨ head+8 ≤ a → z.mem a = readings m a) ∧
      (∀ j : Reg, j ∉ ([8,9,50,51,53,58,62,63] : List Reg) → z.reg j = readings r j)) := by
  intro head
  let p := readings pub
  let st := NatState.ofWords r m
  have r8 : st.reg 8 = selectorWidth n K h := bits
  have r9 : st.reg 9 = Fintype.card (Selector n K h) := count
  have r11 : st.reg 11 = radix := rad
  have r16 : st.reg 16 = stride := span
  have r17 : st.reg 17 = base := bank
  have r19 : st.reg 19 = trials := steps
  have r1 : st.reg 1 = 1 := one
  have r57 : st.reg 57 = 1 := unit
  have r5 : st.reg 5 = n := dim
  let A := p 0+63
  have hA : A < head := primaryBefore
  have hH : header < head := headerBefore
  have atA : st.mem A = header := primary
  have atH : st.mem header = row := secondary
  have hRoom : head+8+h < 2^w := room
  have space (k : ℕ) (hk : k ≤ 8) : head+k < 2^w := by omega
  have noA (k : ℕ) : A ≠ head+k := by omega
  have noH (k : ℕ) : header ≠ head+k := by omega
  have termEq : base+trials*radix*stride = head := rfl
  have mulFit : trials*radix*stride < 2^w := by omega
  have fitH : h < 2^w := by omega
  have fitA : A < 2^w := by omega
  have fitHeader : header < 2^w := by omega
  have rd (z : NatState) := secondary_eval p z
  have lv (x : ℕ) (z : NatState) := lit_eval x w p z
  have ls (x : ℕ) (z : NatState) := lit_safe x w p z
  simp at edgesFit
  have hv : 8 < 2^w := by omega
  have headFit : head < 2^w := by omega
  have belowA : A ≠ head := Nat.ne_of_lt hA
  have belowH : header ≠ head := Nat.ne_of_lt hH
  have aeq : p 0+63 = A := rfl
  have safe : (metadata n h s).fixedSafe w p st := by
    simp (config := {decide:=true,maxDischargeDepth:=20}) [metadata,beginHeader,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,push_eval,push_safe,lv,ls,rd,secondary_safe,r1,r5,r8,r9,r11,r16,r17,r19,r57,Nat.add_assoc,
      termEq,aeq,atA,atH,belowA,belowH,noA,noH,space,headFit,productFit,mulFit,hv,fitH,fitA,fitHeader,edgesFit,axesFit,sFit]
  obtain ⟨es,t,mt,run,cost,out⟩ := (metadata n h s).runFixed pub mac r m safe
  have eval : NatState.ofWords t mt = (metadata n h s).fixedEval p st := out
  let ws := metadataWords n K h row head s
  have results : (NatState.ofWords t mt).reg 8 = head ∧ (NatState.ofWords t mt).reg 9 = row ∧
      (NatState.ofWords t mt).mem = Constants.image head ws st.mem := by
    rw [eval]
    simp (config := {decide:=true,maxDischargeDepth:=20}) [metadata,beginHeader,Code.block,Code.fixedEval,Code.evalNat,addressOp,push_eval,
      lv,rd,r1,r5,r8,r9,r11,r16,r17,r19,r57,Nat.add_assoc,termEq,aeq,atA,atH,belowA,belowH,noA,noH,fitH,edgesFit,sFit,
      ws,metadataWords,Constants.image]
  obtain ⟨out8,out9,image⟩ := results
  refine ⟨es,t,mt,run,cost,out8,out9,image ▸ metadataWords_header n K h row head s st.mem,?_,?_⟩
  · intro a ha
    rw [image]
    exact Constants.image_outside head ws _ _ ha
  · intro j hj
    have keepsLit (bs : List Bool) (hn : j ≠ 58) : (literal bs).keeps j = true := by
      induction bs with
      | nil => simpa only [literal,Code.keeps,decide_eq_true_eq] using hn
      | cons b bs ih => cases b <;> simp [literal,Code.keeps,ih,hn]
    have ne := hj
    simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at ne
    obtain ⟨h8,h9,h50,h51,h53,h58,h62,h63⟩ := ne
    apply congrArg Fin.val (run.keepsReg ?_)
    simp [metadata,beginHeader,Code.block,push,pushLiteral,CubeLengths.field,readFrame,Code.keeps,
      h8,h9,h50,h51,h53,h62,h63,keepsLit _ h58]

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowPrime
section
/-! # Installing both scalar and packet trial parameters for a local declaration row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Physical.Owned
open OwnedRowSetup

/-- Native setup keeps both radix systems, their common endpoints, the
caller vertex cursor and the selector metadata used in the eight-word header. -/
structure Primed (l : Layout) (n b h K s i lo hi vertex : ℕ) (r : Reg → ℕ) : Prop where
  zero : r 0 = 0
  one : r 1 = 1
  two : r 2 = 2
  dim : r 5 = n
  tail : r 6 = l.d^n
  place : r 7 = l.d^i
  width : r 8 = selectorWidth n K h
  count : r 9 = Fintype.card (Selector n K h)
  radix : r 10 = l.d
  square : r 11 = l.d*l.d
  squarePlace : r 12 = (l.d*l.d)^i
  blocks : r 13 = l.blocks
  left : r 14 = lo
  right : r 15 = hi
  stride : r 16 = bankWidth n b h K s
  bank : r 17 = l.bank
  cursor : r 18 = 0
  trials : r 19 = packetTrials n l.d l.blocks
  bits : r 21 = l.blocks*l.bc
  literalOne : r 57 = 1
  saved : r 61 = vertex

private theorem parametersOne {w n b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {v y : Bank w} {mv my : Memory w} {es : List (TeamRAM.Event w)}
    (run : Runs pub mac (parameters n b h K s) v mv es y my) (hw : 1 < 2^w) : readings y 57 = 1 := by
  let tail := Code.block [Constants.literal (Constants.digits (selectorWidth n K h)),.copy 8 58,
    Constants.literal (Constants.digits (Fintype.card (Selector n K h))),.copy 9 58,
    Constants.literal (Constants.digits (bankWidth n b h K s)),.copy 16 58]
  have keep (ds : List Bool) : (Constants.literal ds).keeps 57 = true := by
    induction ds with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [Constants.literal,Code.keeps,ih]
  have kt : tail.keeps 57 = true := by simp (config := {decide := true}) [tail,Code.block,Code.keeps,keep]
  change Runs pub mac (.seq (.constant 57 1) tail) _ _ _ _ _ at run
  cases run with
  | atom ha _ _ => cases ha
  | seq f t =>
    have fixed := ((Code.constant 57 1).runFixed pub mac v mv hw).asTest (by decide)
    have e := (fixed.sound f).2
    exact (congrArg Fin.val (t.keepsReg kt)).trans (by simpa [Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using
      (congrArg (fun z : NatState => z.reg 57) e))

/-- Native execution of the common prefix for strict and diagonal rows. -/
theorem prime_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (i : Fin (n+1)) (lo hi : Fin l.d) (b h K s : ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (trials : packetTrials n l.d l.blocks < 2^w) (widthFit : selectorWidth n K h < 2^w)
    (countFit : Fintype.card (Selector n K h) < 2^w) (strideFit : bankWidth n b h K s < 2^w)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (left : readings r 14 = lo.val) (right : readings r 15 = hi.val) :
    BoundedRun pub mac (prime n b h K s) r m (prime n b h K s).slots
      (fun z => Primed l n b h K s i.val lo.val hi.val (readings r 7) z.reg ∧ z.mem = readings m) := by
  apply (prepare_run pub mac r m l i loaded fit h0 h1 axis).seq
  rintro t mt ⟨hp,hold,hm⟩
  apply (snapshot.runFixed pub mac t mt (by simp [snapshot,Code.block,Code.fixedSafe,Code.safeReadOnly])).seq
  rintro u mu hu
  have moved : readings u = (snapshot.fixedEval (readings pub) (.ofWords t mt)).reg := congrArg NatState.reg hu
  have mm : readings mu = readings mt := congrArg NatState.mem hu
  have keep (j : Reg) (h61 : j ≠ 61) (h6 : j ≠ 6) (h7 : j ≠ 7) : readings u j = readings t j := by
    simp [moved,snapshot,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,h61,h6,h7]
  have u6 : readings u 6 = l.d^n := by simpa (config := {decide := true})
    [moved,snapshot,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords] using hp.labels
  have u7 : readings u 7 = l.d^i.val := by simpa (config := {decide := true})
    [moved,snapshot,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords] using hp.place
  have u61 : readings u 61 = readings r 7 := by simpa (config := {decide := true})
    [moved,snapshot,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords] using hold 7 (by decide)
  have hiPow := Nat.pow_le_pow_right (Nat.zero_lt_of_lt lo.isLt) (by omega : i.val ≤ n)
  have place : l.d^i.val*l.d^i.val < 2^w := (Nat.mul_le_mul hiPow hiPow).trans_lt fit.endpoints
  have bound : singlePairTrials n l.d*l.blocks*2 = packetTrials n l.d l.blocks := by
    simp only [singlePairTrials,packetTrials,mul_pow]; ac_rfl
  have cnt : singlePairTrials n l.d*l.blocks*2 < 2^w := bound ▸ trials
  have h10 := (keep 10 (by decide) (by decide) (by decide)).trans hp.radix
  have h12 := (keep 12 (by decide) (by decide) (by decide)).trans hp.place
  have h13 := (keep 13 (by decide) (by decide) (by decide)).trans hp.blocks
  have h19 := (keep 19 (by decide) (by decide) (by decide)).trans hp.trials
  have h2 := (keep 2 (by decide) (by decide) (by decide)).trans hp.two
  have safe : packetRadices.fixedSafe w (readings pub) (.ofWords u mu) := by
    simp (config := {decide := true}) [packetRadices,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
      Code.safeReadOnly,addressOp,addressOpFits,NatState.ofWords,h10,h12,h13,h19,h2,place,fit.square,cnt]
    omega
  apply (packetRadices.runFixed pub mac u mu safe).seq
  rintro v mv hv
  have regs : readings v = (packetRadices.fixedEval (readings pub) (.ofWords u mu)).reg :=
    congrArg NatState.reg hv
  have vm : readings mv = readings mu := congrArg NatState.mem hv
  have kv (j : Reg) (j11 : j ≠ 11) (j12 : j ≠ 12) (j19 : j ≠ 19) : readings v j = readings u j := by
    simp [regs,packetRadices,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,j11,j12,j19]
  have v11 : readings v 11 = l.d*l.d := by
    simp (config := {decide := true}) [regs,packetRadices,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,h10]
  have v12 : readings v 12 = (l.d*l.d)^i.val := by
    simp (config := {decide := true}) [regs,packetRadices,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,h12,mul_pow]
  have v19 : readings v 19 = packetTrials n l.d l.blocks := by
    simp (config := {decide := true}) [regs,packetRadices,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,h19,h13,h2,bound]
  have hw : 1 < 2^w := by have := fit.primary; omega
  obtain ⟨es,y,my,run,cap,res⟩ := parameters_run pub mac v mv n b h K s widthFit countFit strideFit hw
  obtain ⟨width,count,stride,ky,ym⟩ := res
  have litOne : readings y 57 = 1 := by
    exact parametersOne run hw
  refine ⟨es,y,my,run,cap,?_,ym.trans (vm.trans (mm.trans hm))⟩
  constructor
  all_goals first | exact width | exact count | exact stride | exact litOne | skip
  all_goals rw [ky _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  all_goals first | exact v11 | exact v12 | exact v19 | skip
  all_goals rw [kv _ (by decide) (by decide) (by decide)]
  all_goals first | exact u6 | exact u7 | exact u61 | skip
  all_goals rw [keep _ (by decide) (by decide) (by decide)]
  all_goals first
    | exact hp.two | exact hp.dim | exact hp.radix | exact hp.blocks | exact hp.bank
    | exact hp.cursor | exact hp.bits | exact (hold _ (by decide)).trans h0 | exact (hold _ (by decide)).trans h1
    | exact (hold _ (by decide)).trans left | exact (hold _ (by decide)).trans right

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end
