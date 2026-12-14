-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0137
import OAI.Fused.B0157
import OAI.Computability.VPVNP.RAMTapeSuccessorRecord
import OAI.Fused.B0006
import OAI.Fused.B0158b
import OAI.Fused.B0105x1
import OAI.Fused.B0134

-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowAddress
section
/-! # The bitonic sorter’s finite row-address machine

The global wire has the row bits followed by the site bits in little-endian
order. The phase and stride are unary counters on the tape. Two indexed reads
supply the direction. A third pass toggles the stride bit within the row, if
present, and converts the resulting offset to a unary record count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRowAddress

open BurstRAM TapeWord

/-- The phase and stride bit positions queried in the global wire address to determine the
comparator orientation. -/
inductive Axis where | phase | stride
  deriving DecidableEq

instance : Fintype Axis := derive_fintype% _

/-- Ports for the row and site indices, stage parameters, orientation and partner decisions,
and scratch for bit scans and unary conversion. -/
inductive Port where
  | row | site | index (axis : Axis) | orientation | offset | localFlag
  | observed (axis : Axis) | bits | count | rev | tmp
  deriving DecidableEq, Fintype

/-- The unary index of the phase bit to read from the concatenated row and site address. -/
abbrev Port.phase : Port := .index .phase
/-- The unary index of the stride bit used for both orientation and partner selection. -/
abbrev Port.stride : Port := .index .stride

private abbrev marks (n : ℕ) := List.replicate n true

private structure Work where
  observed : Axis → List Bool := fun _ => []
  orientation : List Bool := []
  localFlag : List Bool := []
  offset : ℕ := 0
  bits : List Bool := []
  count : List Bool := []
  rev : List Bool := []

private def number (a j : ℕ) : Axis → ℕ
  | .phase => a
  | .stride => j

private def frame (row site : List Bool) (a j : ℕ) (s : Work) : Stacks Port
  | .row => row
  | .site => site
  | .index ax => marks (number a j ax)
  | .observed ax => s.observed ax
  | .orientation => s.orientation
  | .offset => marks s.offset
  | .localFlag => s.localFlag
  | .bits => s.bits
  | .count => s.count
  | .rev => s.rev
  | .tmp => []

private def copy (src dst : Port) := SuccessorFields.prependCopy src dst .tmp

private theorem copy_run (src dst : Port) (hd : src ≠ dst) (hs : src ≠ .tmp) (ht : dst ≠ .tmp)
    (s : Stacks Port) (h : s .tmp = []) :
    (copy src dst).Runs (5*(s src).length+2) s (Function.update s dst (s src ++ s dst)) :=
  SuccessorFields.prependCopy_runs _ _ _ hd hs ht s h

private def scanPorts (flag : Port) : IndexScan.Port → Port
  | .bits => .bits
  | .count => .count
  | .rev => .rev
  | .flag => flag

private def readWire (axis : Axis) : FiniteRoutine Port :=
  (((copy .site .bits).followedBy (copy .row .bits)).followedBy
    (copy (.index axis) .count)).followedBy ((IndexScan.routine false).onPorts (scanPorts (.observed axis)))

private theorem readWire_run (axis : Axis) (row site : List Bool) (a j : ℕ) (obs : Axis → List Bool)
    (ho : obs axis = []) :
    let k := number a j axis
    let g := value (row ++ site)
    ∃ t ≤ 8*(row.length+site.length)+6*k+9, (readWire axis).Runs t
      (frame row site a j {observed := obs})
      (frame row site a j {observed := Function.update obs axis [g.testBit k]}) := by
  let k := number a j axis
  let F := frame row site a j
  let s₀ : Work := {observed := obs}
  let s₁ := {s₀ with bits := site}
  let s₂ := {s₁ with bits := row ++ site}
  let s₃ := {s₂ with count := marks k}
  let s₄ : Work := {observed := Function.update obs axis [(value (row ++ site)).testBit k]}
  have c₁ := copy_run .site .bits (by decide) (by decide) (by decide) (F s₀) rfl
  have c₂ := copy_run .row .bits (by decide) (by decide) (by decide) (F s₁) rfl
  have c₃ := copy_run (.index axis) .count (by intro h; cases h) (by intro h; cases h) (by decide) (F s₂) rfl
  have e₁ : Function.update (F s₀) Port.bits (site ++ []) = F s₁ := by
    funext p; cases p <;> simp [F, s₀, s₁, frame, Function.update]
  have e₂ : Function.update (F s₁) Port.bits (row ++ site) = F s₂ := by
    funext p; cases p <;> rfl
  have e₃ : Function.update (F s₂) Port.count (marks k ++ []) = F s₃ := by
    funext p; cases p <;> simp [F, s₂, s₃, frame, Function.update]
  change (copy ..).Runs (5*site.length+2) (F s₀) (Function.update (F s₀) .bits (site ++ [])) at c₁
  change (copy ..).Runs (5*row.length+2) (F s₁) (Function.update (F s₁) .bits (row ++ site)) at c₂
  change (copy ..).Runs (5*(marks k).length+2) (F s₂) (Function.update (F s₂) .count (marks k ++ [])) at c₃
  rw [e₁] at c₁
  rw [e₂] at c₂
  rw [e₃, List.length_replicate] at c₃
  obtain ⟨n, hn, hscan⟩ := IndexScan.runs false k (row ++ site)
  have scan : ((IndexScan.routine false).onPorts (scanPorts (.observed axis))).Runs n (F s₃) (F s₄) := by
    apply FiniteRoutine.runs_onPorts_framed _ (by intro x y h; cases x <;> cases y <;> simp_all [scanPorts]) hscan
    · intro p; cases p <;> first | rfl | exact ho
    · intro p; cases p <;> first | rfl | exact Function.update_self ..
    · intro p h
      cases p with
      | observed z =>
        exact Function.update_of_ne (by intro e; subst z; exact h .flag rfl) ..
      | bits => exact (h .bits rfl).elim
      | count => exact (h .count rfl).elim
      | row | site | index | orientation | offset | localFlag | rev | tmp => rfl
  refine ⟨_, ?_, ((c₁.followedBy c₂).followedBy c₃).followedBy scan⟩
  simp only [List.length_append] at hn
  dsimp only [k] at *
  omega

private inductive EqState where | phase | stride (x : Bool) | emit (b : Bool) | done
  deriving DecidableEq, Fintype

private def eqCode : StackCode Port EqState
  | .phase => .pop (.observed .phase) fun x => .stride (x.getD false)
  | .stride x => .pop (.observed .stride) fun y => .emit (x == y.getD false)
  | .emit b => .push .orientation b .done
  | .done => .halt true

private def equalBits : FiniteRoutine Port := FiniteRoutine.ofStackCode eqCode id .phase (· == .done)

private theorem equalBits_run (row site : List Bool) (a j : ℕ) (x y : Bool) :
    equalBits.Runs 3 (frame row site a j {observed := fun | .phase => [x] | .stride => [y]})
      (frame row site a j {orientation := [x == y]}) := by
  let F := frame row site a j
  let s₀ : Work := {observed := fun | .phase => [x] | .stride => [y]}
  let s₁ : Work := {observed := fun | .phase => [] | .stride => [y]}
  let s₂ : Work := {}
  let s₃ : Work := {orientation := [x == y]}
  have e₁ : Function.update (F s₀) (.observed .phase) [] = F s₁ := by
    funext p; cases p <;> first | rfl | rename_i k; cases k <;> rfl
  have e₂ : Function.update (F s₁) (.observed .stride) [] = F s₂ := by
    funext p; cases p <;> first | rfl | rename_i k; cases k <;> rfl
  have e₃ : Function.update (F s₂) Port.orientation [x == y] = F s₃ := by
    funext p; cases p <;> rfl
  have run : StackRuns eqCode 3 .phase (F s₀) .done (F s₃) := by
    refine .cons (.pop rfl) ?_
    change StackRuns eqCode 2 (.stride x) (Function.update (F s₀) (.observed .phase) []) _ _
    rw [e₁]
    refine .cons (.pop rfl) ?_
    change StackRuns eqCode 1 (.emit (x == y)) (Function.update (F s₁) (.observed .stride) []) _ _
    rw [e₂]
    refine .cons (.push rfl) ?_
    change StackRuns eqCode 0 .done (Function.update (F s₂) .orientation [x == y]) _ _
    rw [e₃]
    exact .nil ..
  exact FiniteRoutine.runs_ofStackCode_framed Function.injective_id rfl rfl
    (fun q h => by simp only [beq_iff_eq] at h; subst q; rfl) run (fun _ => rfl) (fun _ => rfl)
    (fun p h => (h p rfl).elim)

private def unaryPorts : Unary.Port → Port
  | .bits => .rev
  | .out => .offset
  | .tmp => .tmp

private def offsetRoutine : FiniteRoutine Port :=
  (((copy .row .bits).followedBy (copy .stride .count)).followedBy
    ((IndexScan.routine true).onPorts (scanPorts .localFlag))).followedBy (Unary.routine.onPorts unaryPorts)

private theorem offset_run (row site : List Bool) (a j : ℕ) (direction : Bool) :
    let peer := IndexScan.flip j row
    ∃ t ≤ 12*row.length+6*j+7*value peer+8, offsetRoutine.Runs t
      (frame row site a j {orientation := [direction]})
      (frame row site a j {orientation := [direction], offset := value peer, localFlag := [decide (j<row.length)]}) := by
  let F := frame row site a j
  let s₀ : Work := {orientation := [direction]}
  let s₁ := {s₀ with bits := row}
  let s₂ := {s₁ with count := marks j}
  let peer := IndexScan.flip j row
  let s₃ := {s₀ with localFlag := [decide (j < row.length)], rev := peer.reverse}
  let s₄ := {s₃ with offset := value peer, rev := []}
  have c₁ := copy_run .row .bits (by decide) (by decide) (by decide) (F s₀) rfl
  have c₂ := copy_run .stride .count (by decide) (by decide) (by decide) (F s₁) rfl
  have e₁ : Function.update (F s₀) Port.bits (row ++ []) = F s₁ := by
    funext p; cases p <;> simp [F, s₀, s₁, frame, Function.update]
  have e₂ : Function.update (F s₁) Port.count (marks j ++ []) = F s₂ := by
    funext p; cases p <;> simp [F, s₁, s₂, frame, Function.update]
  change (copy ..).Runs (5*row.length+2) (F s₀) (Function.update (F s₀) .bits (row ++ [])) at c₁
  change (copy ..).Runs (5*(marks j).length+2) (F s₁) (Function.update (F s₁) .count (marks j ++ [])) at c₂
  rw [e₁] at c₁
  rw [e₂, List.length_replicate] at c₂
  obtain ⟨n, hn, hscan⟩ := IndexScan.runs true j row
  have scan : ((IndexScan.routine true).onPorts (scanPorts .localFlag)).Runs n (F s₂) (F s₃) := by
    apply FiniteRoutine.runs_onPorts_framed _ (by intro x y h; cases x <;> cases y <;> simp_all [scanPorts]) hscan
    · intro p; cases p <;> rfl
    · intro p; cases p <;> rfl
    · intro p h; cases p <;> first | rfl | exact (h .bits rfl).elim | exact (h .count rfl).elim
                                         | exact (h .rev rfl).elim | exact (h .flag rfl).elim
  obtain ⟨u, hu, hunary⟩ := Unary.runs peer
  have un : (Unary.routine.onPorts unaryPorts).Runs u (F s₃) (F s₄) := by
    apply FiniteRoutine.runs_onPorts_framed _ (by intro x y h; cases x <;> cases y <;> simp_all [unaryPorts]) hunary
    · intro p; cases p <;> rfl
    · intro p; cases p <;> rfl
    · intro p h; cases p <;> first | rfl | exact (h .bits rfl).elim | exact (h .out rfl).elim
  refine ⟨_, ?_, ((c₁.followedBy c₂).followedBy scan).followedBy un⟩
  simp only [peer, IndexScan.length_flip] at hu
  omega

/-- All input-dependent parameters are bit stacks. The instruction table is fixed. -/
def routine : FiniteRoutine Port :=
  (((readWire .phase).followedBy (readWire .stride)).followedBy equalBits).followedBy offsetRoutine

/-- Initialize the row-address machine with the given row and site bits, unary phase and
stride, and empty work stacks. -/
def initial (row site : List Bool) (a j : ℕ) : Stacks Port := frame row site a j {}

/-- The three outputs are a one-bit orientation, a one-bit local stride indicator,
and the unary record offset. The original row, site and both counters are retained. -/
def final (row site : List Bool) (a j : ℕ) (keepMin localStride : Bool) (offset : ℕ) : Stacks Port :=
  frame row site a j {orientation := [keepMin], localFlag := [localStride], offset := offset}

theorem initial_port (row site : List Bool) (a j : ℕ) (p : Port) :
    initial row site a j p = match p with
      | .row => row
      | .site => site
      | .index .phase => List.replicate a true
      | .index .stride => List.replicate j true
      | _ => [] := by
  cases p <;> first | rfl | rename_i ax; cases ax <;> rfl

theorem final_port (row site : List Bool) (a j : ℕ) (keepMin localStride : Bool)
    (offset : ℕ) (p : Port) :
    final row site a j keepMin localStride offset p = match p with
      | .orientation => [keepMin]
      | .localFlag => [localStride]
      | .offset => List.replicate offset true
      | _ => initial row site a j p := by
  cases p <;> rfl

/-- Tick allowance for the indexed phase and stride reads and conversion of the possibly
toggled h-bit row index to a unary offset. -/
def budget (h d a j : ℕ) : ℕ := 28*h+16*d+6*a+12*j+7*2^h+29

/-- The maximum phase, equal to the total width, reads a zero direction bit.
This also covers empty row and site words. -/
theorem runs_bits (row site : List Bool) (a j : ℕ) :
    let g := value site * 2^row.length + value row
    let off := if j < row.length then RAMSort.partner j (value row) else value row
    ∃ t ≤ budget row.length site.length a j, routine.Runs t (initial row site a j)
      (final row site a j (g.testBit j == g.testBit a) (decide (j < row.length)) off) := by
  let g := value (row ++ site)
  let obs : Axis → List Bool := Function.update (fun _ => []) .phase [g.testBit a]
  obtain ⟨t, ht, h₁⟩ := readWire_run .phase row site a j (fun _ => []) rfl
  obtain ⟨u, hu, h₂⟩ := readWire_run .stride row site a j obs rfl
  have he : Function.update obs Axis.stride [g.testBit j] =
      fun | .phase => [g.testBit a] | .stride => [g.testBit j] := by funext ax; cases ax <;> rfl
  change (readWire .stride).Runs u _ (frame row site a j {observed := Function.update obs .stride [g.testBit j]}) at h₂
  rw [he] at h₂
  have eq := equalBits_run row site a j (g.testBit a) (g.testBit j)
  obtain ⟨v, hv, h₃⟩ := offset_run row site a j (g.testBit a == g.testBit j)
  have chain := ((h₁.followedBy h₂).followedBy eq).followedBy h₃
  have hval := value_lt (IndexScan.flip j row)
  rw [IndexScan.length_flip] at hval
  have hg : g = value site * 2^row.length + value row := by simp [g, value_append, Nat.mul_comm, Nat.add_comm]
  change routine.Runs _ (initial row site a j)
    (final row site a j (g.testBit a == g.testBit j) (decide (j < row.length)) (value (IndexScan.flip j row))) at chain
  rw [hg, IndexScan.flip_value, BEq.comm] at chain
  refine ⟨_, ?_, chain⟩
  change t ≤ 8*(row.length+site.length)+6*a+9 at ht
  change u ≤ 8*(row.length+site.length)+6*j+9 at hu
  unfold budget
  omega

theorem runs {h d : ℕ} (i : Word h) (v : Word d) (a j : ℕ) :
    let g := v.val * 2^h + i.val
    let off := if j < h then RAMSort.partner j i.val else i.val
    ∃ t ≤ budget h d a j, routine.Runs t (initial (wordBits i) (wordBits v) a j)
      (final (wordBits i) (wordBits v) a j (g.testBit j == g.testBit a) (decide (j<h)) off) := by
  simpa only [length_wordBits, value_wordBits] using runs_bits (wordBits i) (wordBits v) a j

/-- Running the row-address program in a caller's register bank changes only
the three designated output stacks. -/
theorem runs_framed {K : Type} [DecidableEq K] (ports : Port → K) (hp : Function.Injective ports)
    {h d : ℕ} (i : Word h) (v : Word d) (a j : ℕ) (s : Stacks K)
    (hi : ∀ p, s (ports p) = initial (wordBits i) (wordBits v) a j p) :
    let g := v.val * 2^h + i.val
    let off := if j < h then RAMSort.partner j i.val else i.val
    ∃ t ≤ budget h d a j, (routine.onPorts ports).Runs t s
      (Function.update (Function.update (Function.update s (ports .orientation)
        [g.testBit j == g.testBit a]) (ports .localFlag) [decide (j < h)]) (ports .offset) (marks off)) := by
  obtain ⟨t, ht, run⟩ := runs i v a j
  refine ⟨t, ht, ?_⟩
  apply FiniteRoutine.runs_onPorts_framed _ hp run hi
  · intro p
    rw [final_port]
    cases p <;> simp [Function.update, hp.eq_iff, hi]
  · intro k hk
    simp [Function.update, Ne.symm (hk .orientation), Ne.symm (hk .localFlag), Ne.symm (hk .offset)]

/-- The lower-numbered wire in an XOR pair is the one with a zero stride bit. -/
theorem lt_partner_iff (g j : ℕ) : g < RAMSort.partner j g ↔ g.testBit j = false := by
  have same (k : ℕ) (hk : j < k) : (RAMSort.partner j g).testBit k = g.testBit k := by
    simp [RAMSort.partner, Nat.testBit_two_pow_of_ne hk.ne]
  have toggled : (RAMSort.partner j g).testBit j = !(g.testBit j) := by
    simp [RAMSort.partner, Nat.testBit_two_pow_self]
  cases h : g.testBit j with
  | false =>
    have lt := Nat.lt_of_testBit j h (by simpa [h] using toggled)
      (fun k hk => (same k hk).symm)
    simp [lt]
  | true =>
    have lt := Nat.lt_of_testBit j (by simpa [h] using toggled) h same
    simp [Nat.not_lt_of_ge lt.le]

private theorem direction_eq (g a : ℕ) : RAMSort.phaseDirection a g = !(g.testBit a) := by
  simp only [RAMSort.phaseDirection, Nat.testBit_eq_decide_div_mod_eq, ← decide_not, decide_eq_decide]
  have := Nat.mod_lt (g / 2^a) (by decide : 0 < 2)
  omega

/-- The machine's orientation chooses precisely the output assigned by the
bitonic comparator, with the row's own record as the first input. -/
theorem select_eq_comparator {α : Type*} [LinearOrder α] (g a j : ℕ) (own other : α) :
    (if g.testBit j == g.testBit a then min own other else max own other) =
      if g < RAMSort.partner j g then RAMSort.lower (RAMSort.phaseDirection a g) own other
      else RAMSort.upper (RAMSort.phaseDirection a g) other own := by
  simp only [lt_partner_iff, direction_eq]
  cases g.testBit j <;> cases g.testBit a <;> simp [RAMSort.lower, RAMSort.upper, min_comm, max_comm]

/-- A nonlocal stride changes precisely bit `j-h` of the site. The allocated
physical field specifies the same peer as the global wire calculation. -/
theorem cross_siteBit {h d : ℕ} (s : RAMSort.Stage (h+d)) (hc : h ≤ s.stride) :
    ((RAMSort.crossStageEquiv h d).symm ⟨s,hc⟩).siteBit = s.stride - h := by
  change s.phase - h - 1 - (s.phase - s.stride - 1) = s.stride - h
  have := s.stride_lt
  omega

end RAMTape.SortRowAddress

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortLayerRowsPorts
section
/-!
# Stack assignments inside a sorting layer

The address routine reads the binary index, and the record lookup reads
its unary copy. The partner count and two decision bits go directly from
the address routine to the record routine. Both routines preserve the
site identifier and the stage counters throughout the traversal.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary

/-- Site address, stage counters, observed wire bits and scratch stacks used when computing the
comparator's partner and orientation. -/
inductive Extra
  | site | phase | stride | observed (axis : SortRowAddress.Axis) | bits | count | rev | tmp
  deriving DecidableEq, Fintype

/-- Combine the record-operation ports with the additional ports for computing a row's address
and partner. -/
abbrev Data := SortRow.Port ⊕ Extra
/-- The layer's data stacks together with the row iterator's binary and unary counters. -/
abbrev Port := Data ⊕ SortOffsets.Port

/-- Connect the record routine's row offset to the iterator's unary counter and its other
operands to the layer data. -/
def rowPorts : SortRow.Port → Port
  | .row => .inr .unary
  | p => .inl (.inl p)

/-- Route the address computation to the iterator's binary row index, preserved site and stage
parameters, and its decision and scratch stacks. -/
def addressPorts : SortRowAddress.Port → Port
  | .row => .inr .index
  | .site => .inl (.inr .site)
  | .index .phase => .inl (.inr .phase)
  | .index .stride => .inl (.inr .stride)
  | .orientation => .inl (.inl .orientation)
  | .offset => .inl (.inl .partner)
  | .localFlag => .inl (.inl .localFlag)
  | .observed a => .inl (.inr (.observed a))
  | .bits => .inl (.inr .bits)
  | .count => .inl (.inr .count)
  | .rev => .inl (.inr .rev)
  | .tmp => .inl (.inr .tmp)

theorem rowPorts_injective : Function.Injective rowPorts := by decide
theorem addressPorts_injective : Function.Injective addressPorts := by decide

/-- The site and stage data shared by consecutive visits. Only the accumulated
output, the two exchange streams, and the list of flags change during a layer. -/
def bank {d : ℕ} (v : Word d) (a j w : ℕ)
    (current next send recv flags : List Bool) : Stacks Data
  | .inl .current => current
  | .inl .next => next
  | .inl .crossSend => send
  | .inl .crossReceive => recv
  | .inl .width => List.replicate w true
  | .inl .flags => flags
  | .inr .site => wordBits v
  | .inr .phase => List.replicate a true
  | .inr .stride => List.replicate j true
  | _ => []

/-- This wire keeps the smaller record precisely when the stride bit and phase bit of its
global wire index agree. -/
def keepMin {h d : ℕ} (s : Stage (h+d)) (v : Word d) (i : Word h) : Bool :=
  let g := v.val * 2^h + i.val
  g.testBit s.stride == g.testBit s.phase

/-- For an in-site stride, toggle its bit in the row index to find the partner. A cross-site
comparator uses the same row at the peer site. -/
def peerIndex {h d : ℕ} (s : Stage (h+d)) (i : Word h) : Word h :=
  if hj : s.stride < h then ⟨partner s.stride i, partner_lt i.isLt hj⟩ else i

/-- The prepared row has its three address outputs installed in the record
routine's input ports, with every other port equal to the callback's entry. -/
def prepared {h d : ℕ} (s : Stage (h+d)) (v : Word d) (i : Word h) (data : Stacks Data) : Stacks Port :=
  let orig := SortOffsets.visit data i
  fun p => match p with
    | .inl (.inl .orientation) => [keepMin s v i]
    | .inl (.inl .localFlag) => [decide (s.stride < h)]
    | .inl (.inl .partner) => List.replicate (peerIndex s i).val true
    | _ => orig p

/-- Running the installed address machine leaves all pending tape streams
available to the record operation on that row. -/
theorem address_run {h d w : ℕ} (s : Stage (h+d)) (v : Word d) (i : Word h)
    (cur next send recv flags : List Bool) :
    let b := bank v s.phase s.stride w cur next send recv flags
    ∃ t ≤ SortRowAddress.budget h d s.phase s.stride,
      (SortRowAddress.routine.onPorts addressPorts).Runs t (SortOffsets.visit b i) (prepared s v i b) := by
  obtain ⟨t,ht,hr⟩ := SortRowAddress.runs i v s.phase s.stride
  refine ⟨t, ht, ?_⟩
  apply FiniteRoutine.runs_onPorts_framed _ addressPorts_injective hr
  · intro p
    rw [SortRowAddress.initial_port]
    cases p <;> first | rfl | rename_i ax; cases ax <;> rfl
  · intro p
    rw [SortRowAddress.final_port, SortRowAddress.initial_port]
    cases p with
    | index ax => cases ax <;> rfl
    | offset =>
      by_cases hj : s.stride < h <;> simp [prepared, addressPorts, peerIndex, hj]
    | _ => rfl
  · intro p hp
    rcases p with (r | e) | f
    · cases r <;> first | rfl | exact (hp .orientation rfl).elim
                            | exact (hp .offset rfl).elim | exact (hp .localFlag rfl).elim
    · rfl
    · rfl

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortReplaySlot
section
/-! # The decoded value and validity of an addressed sorting record

The physical comparator works on five arbitrary words, while the word-work
replay uses the checked bit decoder. Re-encoding the parsed slot characterizes
precisely when that decoder returns a record, including the all-zero empty slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMMemory RAMSort RAMSerialization RAMBoundary

variable {h d w : ℕ}

/-- Parsing a raw five-word slot and re-encoding it reproduces every word, including the
all-zero encoding of an empty slot. -/
abbrev Canonical (hw : 2 ≤ w) (a : RawSlot w) := (recordFormat hw).words ((recordFormat hw).parse a) = a

theorem canonical_iff (hw : 2 ≤ w) (a : RawSlot w) :
    Canonical hw a ↔ ∃ r, (recordFormat hw).words r = a := by
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨r, rfl⟩
    simp [Canonical, Format.parse_words]

theorem canonical_observed (hw : 2 ≤ w) (a : RawSlot w) :
    Sorter.canonical (fun i ↦ SuccessorTags.Tag.ofNat (a i).val) = true ↔ Canonical hw a :=
  (Sorter.canonical_iff hw a).trans (canonical_iff hw a).symm

theorem parsed_eq_iff (hw : 2 ≤ w) {a b : RawSlot w} (ha : Canonical hw a) (hb : Canonical hw b) :
    parsedSlot hw a = parsedSlot hw b ↔ a = b := by
  refine ⟨?_, fun h => h ▸ rfl⟩
  intro he
  have hh := congrArg OrderedSlot.record he
  change ((recordFormat hw).parse a).map WordRecord.record =
    ((recordFormat hw).parse b).map WordRecord.record at hh
  have inj : Function.Injective (Option.map (WordRecord.record (w := w))) := by
    intro r t ht
    cases r <;> cases t <;> simp_all [WordRecord.record_injective.eq_iff]
  exact ha.symm.trans ((congrArg (recordFormat hw).words (inj hh)).trans hb)

/-- The raw five words at the exact bit address used by the checked RAM scan. -/
def fieldWords (w : ℕ) (incident : ℕ → Bool) (s : Stage (h+d)) (dir : Fin 2) (i : Fin (2^h)) :
    RawSlot w :=
  (arrayBits 5 w).symm (fun bit => incident ((fieldStart h w s.phase s.stride dir.val i.val).eval + bit.val))

theorem readSlot_eq (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (dir : Fin 2)
    (i : Fin (2^h)) :
    (readSlot hw incident s dir i).1 =
      if Canonical hw (fieldWords w incident s dir i) then some (parsedSlot hw (fieldWords w incident s dir i))
      else none := by
  let bits := fun bit : Fin (5*w) => incident ((fieldStart h w s.phase s.stride dir.val i.val).eval + bit.val)
  let a := (arrayBits 5 w).symm bits
  have he : (recordFormat hw).encode ((recordFormat hw).parse a) = bits ↔ Canonical hw a :=
    ((arrayBits 5 w).eq_symm_apply).symm
  simp only [readSlot, decodeSlot_eq, Format.decode]
  change (if (recordFormat hw).encode ((recordFormat hw).parse a) = bits then some ((recordFormat hw).parse a)
      else none).map _ = if Canonical hw a then some (parsedSlot hw a) else none
  simp only [he]
  split <;> rfl

/-- The integer address comparison and phase-direction test in the checked
replay give the same bit as the finite row-address routine. -/
theorem orientation (g a j : ℕ) :
    (decide (g < partner j g) == phaseDirection a g) = (g.testBit j == g.testBit a) := by
  have he : phaseDirection a g = !(g.testBit a) := by
    simp only [phaseDirection, Nat.testBit_eq_decide_div_mod_eq, ← decide_not, decide_eq_decide]
    have := Nat.mod_lt (g / 2^a) (by decide : 0 < 2)
    omega
  have hd : decide (g < partner j g) = decide (g.testBit j = false) := decide_eq_decide.mpr (SortRowAddress.lt_partner_iff g j)
  rw [he, hd]
  cases g.testBit j <;> cases g.testBit a <;> decide

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortReplayFields
section
/-! # Physical exchange fields as streams of five-word sorting records -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open RAMSort RAMLayout RAMBoundary Boundary

variable {h d H w : ℕ}

/-- Decoding one addressed record and writing its five words recovers its original bits,
including for malformed tags and noncanonical payloads. -/
theorem recordBytes_fieldWords (w : ℕ) (raw : ℕ → Bool) (s : Stage (h+d)) (dir : Fin 2)
    (i : Fin (2^h)) :
    recordBytes (fieldWords w raw s dir i) = List.ofFn fun bit : Fin (5*w) =>
      raw ((fieldStart h w s.phase s.stride dir.val i.val).eval+bit.val) :=
  (SuccessorFields.raw_eq_flatten_words _).symm

/-- Row-major concatenation of the addressed five-word records exactly recovers the
incident send or receive field selected by this cross-site stride. -/
theorem fieldWords_bits (hslots : 2^h = 4*H) (incident : Fin (width d H w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ k : Fin (width d H w), raw k.val = incident k)
    (s : Stage (h+d)) (hc : h ≤ s.stride) (dir : Fin 2) :
    (List.ofFn fun j : Fin (blockBits H w) =>
      incident (offset d H w (.inr ((crossStageEquiv h d).symm ⟨s,hc⟩,dir,j)))) =
      blockBytes (List.ofFn (fieldWords w raw s dir)) := by
  let l := (crossStageEquiv h d).symm ⟨s,hc⟩
  let f (k : Fin (blockBits H w)) := incident (offset d H w (.inr (l,dir,k)))
  have hwidth : 2^h*(5*w) = blockBits H w := by rw [hslots, blockBits]; ring
  let f' (k : Fin (2^h*(5*w))) := f (k.cast hwidth)
  have he : List.ofFn f = List.ofFn f' := by
    apply List.ext_getElem (by simp [hwidth])
    intro k h₁ h₂
    simp [f']
  change List.ofFn f = _
  rw [he, SuccessorFields.raw_eq_flatten, blockBytes, List.flatMap_def, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  change (List.ofFn fun bit => f' (finProdFinEquiv (i,bit))) = recordBytes (fieldWords w raw s dir i)
  rw [recordBytes_fieldWords]
  apply congrArg List.ofFn
  funext bit
  rw [fieldStart_physical hslots s hc dir i bit, hraw]
  apply congrArg (fun k : Fin (blockBits H w) => incident (offset d H w (.inr (l,dir,k))))
  apply Fin.ext
  change bit.val + 5*w*i.val = i.val*5*w+bit.val
  ring

/-- The two consecutive streams in the physical schedule carry exactly the rows
of the outgoing and incoming blocks for this stage. -/
theorem fieldPair_eq_blocks (hslots : 2^h = 4*H) (incident : Fin (width d H w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ k : Fin (width d H w), raw k.val = incident k)
    (s : Stage (h+d)) (hc : h ≤ s.stride) :
    SortSchedule.fieldPair incident ((crossStageEquiv h d).symm ⟨s,hc⟩).ordinal.val =
      blockBytes (List.ofFn (fieldWords w raw s 0)) ++ blockBytes (List.ofFn (fieldWords w raw s 1)) := by
  let l := (crossStageEquiv h d).symm ⟨s,hc⟩
  rw [SortSchedule.fieldPair, dite_eq_left l.ordinal.isLt]
  change (List.ofFn fun k : Fin (blockBits H w) =>
    incident (offset d H w (.inr ((layerEquiv d).symm ((layerEquiv d) l),0,k)))) ++
    (List.ofFn fun k : Fin (blockBits H w) =>
    incident (offset d H w (.inr ((layerEquiv d).symm ((layerEquiv d) l),1,k)))) = _
  rw [Equiv.symm_apply_apply]
  exact congrArg₂ List.append (fieldWords_bits hslots incident raw hraw s hc 0)
    (fieldWords_bits hslots incident raw hraw s hc 1)

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortOneStagePorts
section
/-! # Registers shared by the boundary moves and row traversal of a sorting stage

The row traversal and the exchange-stream split share their temporary ports.
The stage also has a preserved unary record count for splitting a whole block.
When installed in the schedule, its phase and stride refer directly to the
schedule's counters.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOneStage

open BurstRAM RAMBoundary Boundary

/-- The extra port holds the unary number of records in a site block. -/
abbrev Port := SortLayerRows.Port ⊕ Unit

private def row (p : SortRow.Port) : Port := .inl (.inl (.inl p))

/-- Initialize one stage's row and boundary stacks, including the site identifier, stage
exponents, live record streams, flags and unary block size. -/
def bank {d : ℕ} (v : Word d) (a j w h : ℕ) (current next send recv flags : List Bool) :
    Stacks Port :=
  Sum.elim (SortOffsets.idle (SortLayerRows.bank v a j w current next send recv flags) h)
    (fun _ => List.replicate (2^h) true)

/-- Connect the local-versus-cross-site stride test to the row-width and stride counters and
temporary storage. -/
def dispatchPorts : SortLayerDispatch.Port → Port
  | .width => .inl (.inr .width)
  | .stride => .inl (.inl (.inr .stride))
  | .tmp => .inl (.inl (.inr .tmp))

/-- Route block splitting and advancement to the same current, next, incident and scratch
stacks used by the row traversal. -/
def boundaryPorts : SortBoundary.Port → Port
  | .current => row .current
  | .next => row .next
  | .crossSend => row .crossSend
  | .crossReceive => row .crossReceive
  | .width => row .width
  | .slots => .inr ()
  | .scratch1 => row .lookup
  | .scratch2 => row .saved

theorem dispatchPorts_injective : Function.Injective dispatchPorts := by decide
theorem boundaryPorts_injective : Function.Injective boundaryPorts := by decide

/-- The local branch leaves the incident stream in place. The cross-site
branch separates its first block onto the send stack. -/
def prepare : FiniteRoutine Port :=
  SortLayerDispatch.routine dispatchPorts (SortBoundary.splitCross.onPorts boundaryPorts) .ret

private theorem split_run {d : ℕ} (v : Word d) (a j w h : ℕ)
    (cur send recv flags : List Bool) (hlen : send.length = 2^h*(5*w)) :
    (SortBoundary.splitCross.onPorts boundaryPorts).Runs (SortBoundary.splitCost (2^h) w)
      (bank v a j w h cur [] [] (send++recv) flags)
      (bank v a j w h cur [] send recv flags) := by
  let initial := bank v a j w h cur [] [] (send++recv) flags
  let small := initial ∘ boundaryPorts
  have hr := SortBoundary.splitCross_runs (2^h) w small send recv hlen rfl rfl rfl rfl rfl rfl
  apply FiniteRoutine.runs_onPorts_framed _ boundaryPorts_injective hr
  · intro p; rfl
  · intro p; cases p <;> rfl
  · intro p hp
    rcases p with ((r|e)|o)|u
    · cases r <;> first | rfl | exact (hp .crossSend rfl).elim | exact (hp .crossReceive rfl).elim
    · cases e <;> rfl
    · rfl
    · rfl

theorem prepare_cross {d : ℕ} (v : Word d) (a j w h : ℕ)
    (cur send recv flags : List Bool) (hc : h ≤ j) (hlen : send.length = 2^h*(5*w)) :
    prepare.Runs (6*h+5+SortBoundary.splitCost (2^h) w)
      (bank v a j w h cur [] [] (send++recv) flags)
      (bank v a j w h cur [] send recv flags) :=
  SortLayerDispatch.cross_runs _ dispatchPorts_injective _ .ret rfl rfl hc (split_run v a j w h cur send recv flags hlen)

theorem prepare_local {d : ℕ} (v : Word d) (a j w h : ℕ)
    (cur recv flags : List Bool) (hl : j < h) :
    prepare.Runs (6*j+8) (bank v a j w h cur [] [] recv flags) (bank v a j w h cur [] [] recv flags) :=
  SortLayerDispatch.local_runs _ dispatchPorts_injective (SortBoundary.splitCross.onPorts boundaryPorts)
    .ret (s := bank v a j w h cur [] [] recv flags) rfl rfl hl (Routine.runs_ret _)

/-- Discard the old current block and reverse the completed next block into its place on the
stage's physical ports. -/
def advance : FiniteRoutine Port := SortBoundary.advance.onPorts boundaryPorts

theorem advance_runs {d : ℕ} (v : Word d) (a j w h : ℕ)
    (cur next recv flags : List Bool) :
    advance.Runs (cur.length + 2*next.length + 2)
      (bank v a j w h cur next.reverse [] recv flags)
      (bank v a j w h next [] [] recv flags) := by
  let initial := bank v a j w h cur next.reverse [] recv flags
  let small := initial ∘ boundaryPorts
  have hr := SortBoundary.advance_runs small
  change SortBoundary.advance.Runs (cur.length + 2*next.reverse.length + 2) small
    (Function.update (Function.update small .next []) .current next.reverse.reverse) at hr
  rw [List.reverse_reverse, List.length_reverse] at hr
  apply FiniteRoutine.runs_onPorts_framed _ boundaryPorts_injective hr
  · intro p; rfl
  · intro p; cases p <;> rfl
  · intro p hp
    rcases p with ((r|e)|o)|u
    · cases r <;> first | rfl | exact (hp .current rfl).elim | exact (hp .next rfl).elim
    · cases e <;> rfl
    · rfl
    · rfl

theorem rows_runs {d : ℕ} (v : Word d) (a j w h : ℕ)
    {cur next send recv flags cur' next' send' recv' flags' : List Bool}
    {rows : FiniteRoutine SortLayerRows.Port} {t : ℕ}
    (hr : rows.Runs t (SortOffsets.idle (SortLayerRows.bank v a j w cur next send recv flags) h)
      (SortOffsets.idle (SortLayerRows.bank v a j w cur' next' send' recv' flags') h)) :
    (rows.onPorts (Sum.inl : SortLayerRows.Port → Port)).Runs t
      (bank v a j w h cur next send recv flags) (bank v a j w h cur' next' send' recv' flags') := by
  apply FiniteRoutine.runs_onPorts_framed _ Sum.inl_injective hr
  · intro p; rfl
  · intro p; rfl
  · rintro (p|u) hp
    · exact (hp p rfl).elim
    · rfl

/-- Share the stage's phase and stride directly with the schedule counters and route its
remaining stacks to the schedule's data bank. -/
def schedulePorts : Port → SortSchedule.Port Port
  | .inl (.inl (.inr .phase)) => .inl .phase
  | .inl (.inl (.inr .stride)) => .inl .stride
  | p => .inr p

theorem schedulePorts_injective : Function.Injective schedulePorts := by decide

/-- Between layers, the schedule itself supplies phase and stride. -/
def data {d : ℕ} (v : Word d) (w h : ℕ) (cur : Word h → RawSlot w)
    (recv flags : List Bool) : Stacks Port :=
  bank v 0 0 w h (blockBytes (List.ofFn cur)) [] [] recv flags

private theorem schedule_bank {d : ℕ} (v : Word d) (a j w h left : ℕ) (cur : Word h → RawSlot w)
    (recv flags : List Bool) (p : Port) :
    SortSchedule.bank (data v w h cur recv flags) left a j (schedulePorts p) =
      bank v a j w h (blockBytes (List.ofFn cur)) [] [] recv flags p := by
  rcases p with ((r|e)|o)|u
  · cases r <;> rfl
  · cases e <;> rfl
  · rfl
  · rfl

theorem schedule_run {d : ℕ} (v : Word d) (a j w h left : ℕ) (cur cur' : Word h → RawSlot w)
    (recv flags recv' flags' : List Bool) {native : FiniteRoutine Port} {t : ℕ}
    (hr : native.Runs t (bank v a j w h (blockBytes (List.ofFn cur)) [] [] recv flags)
      (bank v a j w h (blockBytes (List.ofFn cur')) [] [] recv' flags')) :
    (native.onPorts schedulePorts).Runs t
      (SortSchedule.bank (data v w h cur recv flags) left a j)
      (SortSchedule.bank (data v w h cur' recv' flags') left a j) := by
  apply FiniteRoutine.runs_onPorts_framed _ schedulePorts_injective hr
    (schedule_bank v a j w h left cur recv flags) (schedule_bank v a j w h left cur' recv' flags')
  intro p hp
  rcases p with c | (((r|e)|o)|u)
  · cases c <;> rfl
  · exact (hp (.inl (.inl (.inl r))) rfl).elim
  · cases e <;> rfl
  · exact (hp (.inl (.inr o)) rfl).elim
  · exact (hp (.inr u) rfl).elim

end RAMTape.SortOneStage

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortStream
section
/-! # The sorting suffix as a sequence of raw record blocks -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStream

open RAMSort RAMLayout Boundary SortReplay

variable {h d H w : ℕ}

/-- Every nonlocal layer consumes its two blocks, in send/receive order.
The addressed words are reconstructed directly from arbitrary incident bits. -/
def bytes (w : ℕ) (raw : ℕ → Bool) (s : Stage (h+d)) : List Bool :=
  if s.stride < h then [] else
    blockBytes (List.ofFn (fieldWords w raw s 0)) ++ blockBytes (List.ofFn (fieldWords w raw s 1))

private theorem chronological (hslots : 2^h = 4*H) (incident : Fin (width d H w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ k : Fin (width d H w), raw k.val = incident k)
    (ss : List (Stage (h+d))) :
    (ss.filterMap (SortSchedule.exchangeNumber h)).flatMap (SortSchedule.fieldPair incident) =
      ss.flatMap (bytes w raw) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.filterMap_cons, List.flatMap_cons]
    by_cases hj : s.stride < h
    · rw [show SortSchedule.exchangeNumber h s = none by simp [SortSchedule.exchangeNumber, Nat.not_le_of_lt hj]]
      simp only [bytes, hj, ite_true, List.nil_append, ih]
    · have hc := Nat.le_of_not_gt hj
      rw [SortSchedule.exchangeNumber_eq s hc]
      simp only [List.flatMap_cons, ih, bytes, hj, ite_false]
      rw [fieldPair_eq_blocks hslots incident raw hraw s hc]

/-- Removing the two successor fields leaves precisely the stream on which
the stage routine operates. This covers malformed tags and padding. -/
theorem suffix (hslots : 2^h = 4*H) (incident : Fin (width d H w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ k : Fin (width d H w), raw k.val = incident k) :
    (List.ofFn incident).drop (16*w) = (phases (h+d) (h+d) le_rfl).flatMap (bytes w raw) := by
  have h₁ := SuccessorFields.incident_prefix incident
  have h₂ := SortSchedule.incident_stream h incident
  rw [chronological hslots incident raw hraw] at h₂
  exact List.append_cancel_left (h₁.symm.trans h₂)

end RAMTape.SortStream

end VPVNP
end Computability
end OAI
end
