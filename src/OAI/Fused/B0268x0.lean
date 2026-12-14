-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0253x1
import OAI.Fused.B0211
import OAI.Fused.B0207x1
import OAI.Fused.B0239
import OAI.Fused.B0238
import OAI.Fused.B0232
import OAI.Fused.B0248x2
import OAI.Fused.B0254
import OAI.Fused.B0233x2

-- SOURCE OAI.Computability.BorderVNP.CubeTeamNativeAssignment
section
/-! # The finite native group assignment pass of Section 8.2

The native pass scans the current team totals, records the selected team and
increments its scaled weight. Its work is linear in the number of groups
times the number of teams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Commit one owner and its increased load, then advance the group cursor. -/
def commitGroup : Code := .block [
  .binary .add 14 5 8, .load 15 14, .binary .add 16 11 15,
  .binary .add 17 7 8, .store 17 10, .binary .add 18 6 10, .store 18 16,
  .binary .add 8 8 1]

/-- Process all groups in numeric symbol order. -/
def assignmentLoop : Code := .seq (.copy 8 0) (.whileLt 8 4 (teamMinimum.seq commitGroup))

/-- Section 8.2's native frame read, team initialization, and group traversal. -/
def assignGroupsNative : Code := loadTeamLayout.seq (clearTotals.seq assignmentLoop)

/-- Total tick bound, including the setup and both terminating guards. -/
def assignmentTicks (l : Layout) : ℕ :=
  loadTeamLayout.slots + (4*(l.r+1)+2 + (l.groups*(12*(l.r+1)+9)+2))

private theorem run_commitGroup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (ws orig : ℕ → ℕ) (k : ℕ) (hk : k < l.groups)
    (al : l.Allocated w) (hr : l.Ready (.ofWords s m)) (t : Tables l ws orig k (readings m))
    (h8 : readings s 8 = k) (h10 : readings s 10 = (owner l.r ws k).val)
    (h11 : readings s 11 = loads l.r ws k (owner l.r ws k))
    (hw : orig (l.weights+k) = ws k) (hsum : ∑ i ∈ Finset.range l.groups, ws i < 2^w) :
    BoundedRun pub macros commitGroup s m 8 (fun z =>
      l.Ready z ∧ z.reg 8 = k+1 ∧ Tables l ws orig (k+1) z.mem) := by
  let z := NatState.ofWords s m
  let j := owner l.r ws k
  have h1 : z.reg 1 = 1 := hr.oneReg
  have h5 : z.reg 5 = l.weights := hr.weightBase
  have h6 : z.reg 6 = l.totals := hr.totalBase
  have h7 : z.reg 7 = l.owners := hr.ownerBase
  change z.reg 8 = k at h8
  change z.reg 10 = j.val at h10
  change z.reg 11 = loads l.r ws k j at h11
  have hread : z.mem (l.weights+k) = ws k :=
    (t.other _ (al.weightsTotals k hk) (al.weightsOwners k hk)).trans hw
  have hweight := al.weightsFit k hk
  have howner := al.ownersFit k hk
  have htotal := al.totalsFit j
  have inc : k+1 < 2^w := Nat.lt_of_le_of_lt hk (hr.groupCount ▸ (s 4).isLt)
  have hsum' : loads l.r ws k j + ws k < 2^w := by
    apply lt_of_le_of_lt _ hsum
    apply (Nat.add_le_add_right (loads_le _ _ _ _) _).trans
    rw [← Finset.sum_range_succ]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hk)
  have safe : commitGroup.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [commitGroup,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,h1,h5,h6,h7,h8,h10,h11,hread,
      inc,hweight,howner,htotal,hsum']
  apply (commitGroup.runFixed pub macros s m safe).mono (by decide)
  rintro y rfl
  refine ⟨hr.congr (fun a ha => commitGroup.fixedEval_protected _ _ (by decide) a ha), ?_, ?_⟩
  · change (commitGroup.fixedEval _ z).reg 8 = k+1
    simp (config := {decide := true}) [commitGroup,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,h1,h8]
  · change Tables l ws orig (k+1) (commitGroup.fixedEval _ z).mem
    convert t.commit al hk using 1
    simp (config := {decide := true}) [commitGroup,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,h5,h6,h7,h8,h10,h11,hread,commitWords,j]
    rfl

/-- The loop consumes a linearly bounded minimum scan per group and returns all
actual owners and loads while preserving every other word. -/
theorem run_assignmentLoop {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (ws orig : ℕ → ℕ) (al : l.Allocated w)
    (ready : l.Ready (.ofWords s m)) (initial : Tables l ws orig 0 (readings m))
    (hw : ∀ i < l.groups, orig (l.weights+i) = ws i)
    (hsum : ∑ i ∈ Finset.range l.groups, ws i < 2^w) :
    BoundedRun pub macros assignmentLoop s m (l.groups*(12*(l.r+1)+9)+2)
      (fun z => l.Ready z ∧ Tables l ws orig l.groups z.mem) := by
  let b := teamMinimum.seq commitGroup
  let cost := 12*(l.r+1)+8
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 8 = i ∧ Tables l ws orig i z.mem
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 8 = i ∧ z.reg 4 = l.groups :=
    ⟨h.2.1,h.1.groupCount⟩
  have step (i : ℕ) (hi : i < l.groups) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros b u mu cost (P (i+1)) := by
    have run := run_teamMinimum pub macros u mu l.totals (loads l.r ws i)
      h.1.zeroReg h.1.oneReg h.1.teamCount h.1.totalBase h.2.2.totals al.totalsFit
    apply run.seq
    rintro v mv ⟨hp,hm,h10,h11⟩
    change readings mv = readings mu at hm
    exact run_commitGroup pub macros v mv l ws orig i hi al (h.1.congr fun a ha =>
      hp a (by omega)) (by rw [hm]; exact h.2.2) ((hp 8 (by decide)).trans h.2.1)
      h10 h11 (hw i hi) hsum
  have run := ((Code.copy 8 0).runFixed pub macros s m trivial).seq (b := .whileLt 8 4 b)
    (t := (l.groups-0)*(cost+1)+1) (Q := P l.groups) (fun u mu hu =>
    run_counted_loop pub macros 8 4 b l.groups cost P regs step 0 (by omega) u mu (by
      rw [hu]
      refine ⟨ready.congr (fun j hj => Code.fixedEval_protected _ _ _ (by decide) j hj), ?_, initial⟩
      simpa [Code.fixedEval,Code.evalNat] using ready.zeroReg))
  exact run.mono (by
    change 1+(l.groups-0)*(12*(l.r+1)+8+1)+1 ≤ _
    rw [Nat.sub_zero, show 12*(l.r+1)+8+1 = 12*(l.r+1)+9 by omega]
    omega)
    fun _ h => ⟨h.1,h.2.2⟩

/-- The full native program from a physical input frame. It implements the public
group assignment for every admissible word array, including an empty group list. -/
theorem run_assignGroupsNative {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (ws : ℕ → ℕ) (al : l.Allocated w)
    (fit : readings pub 0+77 < 2^w) (frame : l.Frame (readings pub 0) (readings m))
    (hw : ∀ i < l.groups, readings m (l.weights+i) = ws i)
    (hsum : ∑ i ∈ Finset.range l.groups, ws i < 2^w) :
    BoundedRun pub macros assignGroupsNative s m (assignmentTicks l)
      (fun z => l.Ready z ∧ Tables l ws (readings m) l.groups z.mem) := by
  apply (run_loadTeamLayout pub macros s m l fit frame).seq
  rintro u mu ⟨hr,hm⟩
  apply (run_clearTotals pub macros u mu l ws al hr).seq
  rintro v mv ⟨hr',ht⟩
  change readings mu = readings m at hm
  rw [hm] at ht
  exact run_assignmentLoop pub macros v mv l ws (readings m) al hr' ht hw hsum

end Cube.TeamNative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamNativeBudget
section
/-! # The paper's joint-weight bound on native team totals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

/-- Every team total actually written by the public pass, measured in the paper's
units, is at most the mean weight plus the largest permitted group weight. -/
theorem Tables.team_weight_le {l : Layout} {ws orig mem : ℕ → ℕ}
    (t : Tables l ws orig l.groups mem) (M : ℚ) (hM : 0 ≤ M)
    (hw : ∀ i < l.groups, unscale (ws i) ≤ M) (j : Fin (l.r+1)) :
    unscale (mem (l.totals+j.val)) ≤
      ((List.range l.groups).map (fun i => unscale (ws i))).sum/(l.r+1)+M := by
  rw [t.totals, congrFun (loads_unscale l.r ws l.groups) j]
  apply assigned_weight_le _ M hM
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  exact ⟨by unfold unscale; positivity, hw i (List.mem_range.mp hi)⟩

/-- The owner stored for group `i` minimizes the current rational joint load, with
the paper's numerical tie rule. -/
theorem Tables.owner_eq_rational {l : Layout} {ws orig mem : ℕ → ℕ}
    (t : Tables l ws orig l.groups mem) {i : ℕ} (hi : i < l.groups) :
    mem (l.owners+i) = (firstMinimum (assignGroups
      ((List.range i).map (fun k => unscale (ws k))) (fun _ : Fin (l.r+1) => 0))).val := by
  rw [t.owners i hi, ← loads_unscale l.r ws i, firstMinimum_unscale]
  rfl

end Cube.TeamNative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupWeightLayout
section
/-! # Inputs and exact prefix weights of the group histogram -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM

/-- Public word addresses and dimensions for constructing the group-weight vector. -/
structure Layout where
  /-- Native frame base and declaration-header base. -/
  frame : ℕ
  /-- Base of the secondary declaration header. -/
  header : ℕ
  /-- Alphabet of symbols, number of cube axes and selected axis. -/
  groups : ℕ
  /-- Number of cube coordinates. -/
  axes : ℕ
  /-- Selected grouping coordinate. -/
  axis : ℕ
  /-- Crossing matrix base, fixed off-diagonal selector length and output weight array. -/
  rows : ℕ
  /-- Fixed number of selector bits in each strict symbol row. -/
  selectors : ℕ
  /-- Base of the output group-weight array. -/
  weights : ℕ
  /-- Count of packed cells, their labels and their incoming data totals. -/
  cells : ℕ
  /-- Base of the packed-cell product-label array. -/
  labels : ℕ
  /-- Base of the incoming bit widths per cell. -/
  demands : ℕ
  /-- Public table of alphabet powers and number of product labels. -/
  powers : ℕ
  /-- Number of product labels. -/
  alphabet : ℕ
  /-- Number of wires per packet block and number of blocks per ordered label pair. -/
  blockWidth : ℕ
  /-- Number of packet blocks per ordered pair of product labels. -/
  blocks : ℕ

/-- Place value of the grouping coordinate in the little-endian label code. -/
def Layout.place (l : Layout) := l.groups^l.axis

/-- Raw charge for one symbol, obtained by inclusion and exclusion of the two ends. -/
def Layout.raw (l : Layout) :=
  l.blocks*l.blockWidth*(l.alphabet/l.groups)*(2*l.alphabet-l.alphabet/l.groups)

/-- Row location of an unordered symbol pair in the declared square matrix. -/
def Layout.rowAddr (l : Layout) (s t : ℕ) :=
  l.rows + ((min s t)*l.groups + max s t)*l.axes + l.axis

/-- Numeric grouping symbol of a packed cell. -/
def Layout.symbol (l : Layout) (orig : ℕ → ℕ) (c : ℕ) :=
  orig (l.labels+c) / l.place % l.groups

/-- Contribution to group `s` from one ordered pair of symbols.
The two orders count incidence separately at the two ends. -/
def Layout.rowCharge (l : Layout) (orig : ℕ → ℕ) (q s : ℕ) :=
  if q/l.groups = s ∧ s ≠ q%l.groups then orig (l.rowAddr s (q%l.groups)) + l.selectors else 0

/-- Incoming bits at a cell are charged once to its receiving group. -/
def Layout.dataCharge (l : Layout) (orig : ℕ → ℕ) (c s : ℕ) :=
  if l.symbol orig c = s then orig (l.demands+c) else 0

/-- Shared width incident to a symbol after the first `k` ordered-pair reads. -/
def Layout.sharedTotal (l : Layout) (orig : ℕ → ℕ) (k s : ℕ) :=
  ∑ q ∈ Finset.range k, l.rowCharge orig q s

/-- Delivery width after the first `k` packed-cell reads. -/
def Layout.dataTotal (l : Layout) (orig : ℕ → ℕ) (k s : ℕ) :=
  ∑ c ∈ Finset.range k, l.dataCharge orig c s

/-- Exact value to store at group `s`. -/
def Layout.weight (l : Layout) (orig : ℕ → ℕ) (s : ℕ) :=
  TeamNative.scaledWeight (l.sharedTotal orig (l.groups*l.groups) s) (l.dataTotal orig l.cells s) l.raw

/-- Initialization, incident declaration reads and incoming data reads. -/
inductive Phase | init | shared | data
  deriving DecidableEq

/-- Each square-matrix read or packed-cell read occurs only once in its pass. -/
def Phase.count (p : Phase) (l : Layout) := match p with
  | .init => l.groups | .shared => l.groups*l.groups | .data => l.cells

/-- Exact weight after a prefix of a pass. -/
def Phase.value (p : Phase) (l : Layout) (orig : ℕ → ℕ) (i s : ℕ) := match p with
  | .init => if s < i then l.raw else orig (l.weights+s)
  | .shared => TeamNative.scaledWeight (l.sharedTotal orig i s) 0 l.raw
  | .data => TeamNative.scaledWeight (l.sharedTotal orig (l.groups*l.groups) s) (l.dataTotal orig i s) l.raw

/-- Exact prefix contents of every output word, with all other addresses preserved. -/
structure Image (p : Phase) (l : Layout) (orig mem : ℕ → ℕ) (i : ℕ) : Prop where
  /-- Output words, including unprocessed slots in the initialization pass. -/
  weights : ∀ s < l.groups, mem (l.weights+s) = p.value l orig i s
  /-- The program only writes the group-weight interval. -/
  outside : ∀ a, (∀ s < l.groups, a ≠ l.weights+s) → mem a = orig a

/-- Expected stable values loaded by the physical setup. -/
def Layout.param (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1000000 | 3 => l.groups | 4 => l.axes
  | 5 => l.axis | 6 => l.rows | 7 => l.selectors | 8 => l.weights
  | 9 => l.cells | 10 => l.labels | 11 => l.demands | 12 => l.place
  | 13 => l.raw | 14 => l.groups*l.groups | _ => 0

/-- Stable register prefix for the three scans. -/
def Layout.Ready (l : Layout) (z : NatState) := ∀ j : Reg, j.val < 15 → z.reg j = l.param j.val

/-- All addresses actually touched during the public scans fit their word and the
input cells stay disjoint from the output interval. -/
structure Layout.Fits (l : Layout) (w : ℕ) (orig : ℕ → ℕ) : Prop where
  positive : 0 < l.groups
  square : l.groups*l.groups < 2^w
  weights : ∀ s < l.groups, l.weights+s < 2^w
  rows : ∀ s < l.groups, ∀ t < l.groups, l.rowAddr s t < 2^w
  labels : ∀ c < l.cells, l.labels+c < 2^w
  demands : ∀ c < l.cells, l.demands+c < 2^w
  rowSep : ∀ s < l.groups, ∀ t < l.groups, ∀ u < l.groups, l.rowAddr s t ≠ l.weights+u
  labelSep : ∀ c < l.cells, ∀ u < l.groups, l.labels+c ≠ l.weights+u
  dataSep : ∀ c < l.cells, ∀ u < l.groups, l.demands+c ≠ l.weights+u
  /-- Only the final nonnegative weight needs a separate volume bound. -/
  weightsFit : ∀ s < l.groups, l.weight orig s < 2^w

/-- Prefixes of a nonnegative histogram are bounded by the final group word. -/
theorem value_le_weight {l : Layout} {orig : ℕ → ℕ} (p : Phase) (hp : p ≠ .init)
    (i s : ℕ) (hi : i ≤ p.count l) : p.value l orig i s ≤ l.weight orig s := by
  have hs {i j : ℕ} (h : i ≤ j) : l.sharedTotal orig i s ≤ l.sharedTotal orig j s :=
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hd {i j : ℕ} (h : i ≤ j) : l.dataTotal orig i s ≤ l.dataTotal orig j s :=
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  cases p with
  | init => contradiction
  | shared =>
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add (hs hi) (Nat.zero_le _)
  | data =>
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add_left (hd hi) _

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupWeightImage
section
/-! # Exact memory image of the sparse histogram updates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

/-- Target symbol and additive increment of one public row. -/
def Phase.target (p : Phase) (l : Layout) (orig : ℕ → ℕ) (i : ℕ) := match p with
  | .init => i | .shared => i/l.groups | .data => l.symbol orig i

/-- Joint-weight increment for a declaration or incoming-cell descriptor. -/
def Phase.delta (p : Phase) (l : Layout) (orig : ℕ → ℕ) (i : ℕ) := match p with
  | .init => 0
  | .shared => 1000000*l.rowCharge orig i (i/l.groups)
  | .data => 1000000*orig (l.demands+i)

/-- Store the initial raw charge or add the incident contribution to its actual symbol. -/
def Phase.step (p : Phase) (l : Layout) (orig mem : ℕ → ℕ) (i : ℕ) :=
  let addr := l.weights + p.target l orig i
  Function.update mem addr (if p = .init then l.raw else mem addr+p.delta l orig i)

/-- Every target belongs to the actual alphabet. -/
theorem Phase.target_lt {l : Layout} {orig : ℕ → ℕ} (p : Phase) (hd : 0 < l.groups)
    {i : ℕ} (hi : i < p.count l) : p.target l orig i < l.groups := by
  cases p with
  | init => exact hi
  | shared => exact (Nat.div_lt_iff_lt_mul hd).2 hi
  | data => exact Nat.mod_lt _ hd

private theorem charge_target (p : Phase) (hp : p ≠ .init) (l : Layout)
    (orig : ℕ → ℕ) (i : ℕ) :
    p.value l orig (i+1) (p.target l orig i) =
      p.value l orig i (p.target l orig i) + p.delta l orig i := by
  cases p with
  | init => contradiction
  | shared =>
    simp [Phase.value,Phase.target,Phase.delta,TeamNative.scaledWeight,Layout.sharedTotal,
      Finset.sum_range_succ,Nat.mul_add]
    omega
  | data =>
    simp [Phase.value,Phase.target,Phase.delta,TeamNative.scaledWeight,Layout.dataTotal,
      Layout.dataCharge,Finset.sum_range_succ,Nat.mul_add]
    omega

/-- A total-word bound controls every intermediate additive update of the RAM pass. -/
theorem Image.incrementFits {p : Phase} {l : Layout} {orig mem : ℕ → ℕ} {i w : ℕ}
    (h : Image p l orig mem i) (f : l.Fits w orig) (hp : p ≠ .init) (hi : i < p.count l) :
    mem (l.weights+p.target l orig i)+p.delta l orig i < 2^w := by
  have ht := p.target_lt (orig := orig) f.positive hi
  rw [h.weights _ ht, ← charge_target p hp]
  exact (value_le_weight p hp _ _ hi).trans_lt (f.weightsFit _ ht)

/-- A single concrete store moves the exact histogram image to its next prefix. -/
theorem Image.advance {p : Phase} {l : Layout} {orig mem : ℕ → ℕ} {i : ℕ}
    (h : Image p l orig mem i) (hd : 0 < l.groups) (hi : i < p.count l) :
    Image p l orig (p.step l orig mem i) (i+1) := by
  have ht := p.target_lt (orig := orig) hd hi
  constructor
  · intro s hs
    by_cases he : s = p.target l orig i
    · subst s
      rw [Phase.step, Function.update_self]
      by_cases hp : p = .init
      · subst p
        simp [Phase.value,Phase.target]
      · rw [ite_eq_right hp, h.weights _ ht, ← charge_target p hp]
    · rw [Phase.step, Function.update_of_ne (show l.weights+s ≠ l.weights+p.target l orig i by omega),
        h.weights _ hs]
      cases p with
      | init =>
        change s ≠ i at he
        simp [Phase.value, show s < i+1 ↔ s < i by omega]
      | shared =>
        change s ≠ i/l.groups at he
        simp [Phase.value,Layout.sharedTotal,Finset.sum_range_succ,Layout.rowCharge,Ne.symm he]
      | data =>
        change s ≠ l.symbol orig i at he
        simp [Phase.value,Layout.dataTotal,Finset.sum_range_succ,Layout.dataCharge,Ne.symm he]
  · intro a ha
    rw [Phase.step,Function.update_of_ne (ha _ ht)]
    exact h.outside a ha

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupWeightSemantic
section
/-! # Physical meaning of the native group-weight histogram

The native pass reads the crossing and selector lengths of every incident shared
list. A packed cell contributes its incoming data to its grouping symbol. The
raw term counts all original padded wires in packets and singletons meeting that
symbol, including the wires pinned to zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical RoutingISA.CubeLengths Finset

variable {l : Layout} {mem : ℕ → ℕ} {n blocks K h : ℕ}

/-- Public dimensions and table contents consumed by the three weight scans. -/
structure PhysicalImage (l : Layout) (mem : ℕ → ℕ) (blocks b K h : ℕ)
    (D : LengthDeclaration n l.groups) (label : Fin l.cells → Label (n+1) l.groups)
    {A : Type*} [Fintype A] (recv : A → Fin l.cells) (w : A → ℕ) : Prop where
  /-- Number of cube coordinates and the ordinal selected in the declaration. -/
  axes : l.axes = n+1
  axis : l.axis = D.1.val
  /-- The same crossing table as the physical length checks. -/
  rows : StoredRows mem l.rows D.2
  /-- Header length of the fixed-format selectors in one strict row. -/
  selectors : l.selectors = 2*blocks*(l.groups.choose 2)^n *
    VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h
  /-- Public padding dimensions. -/
  alphabet : l.alphabet = l.groups^(n+1)
  blockCount : l.blocks = blocks
  blockWidth : l.blockWidth = h*b
  /-- The actual little-endian product label of each packed cell. -/
  labels : ∀ c, mem (l.labels+c.val) = (finFunctionFinEquiv (label c)).val
  /-- Every incoming delivery contributes its actual width at its receiving cell. -/
  demands : ∀ c : Fin l.cells, mem (l.demands+c.val) = ∑ a, if recv a = c then w a else 0

variable {A : Type*} [Fintype A] {b : ℕ} {D : LengthDeclaration n l.groups}
variable {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
variable (image : PhysicalImage l mem blocks b K h D label recv w)
include image

private theorem row_word (s t : Fin l.groups) :
    mem (l.rowAddr s.val t.val) = D.2 (Sym2.mk s t) D.1 := by
  by_cases he : s ≤ t
  · have eq := image.rows s t D.1
    rw [entryOrder_val,ite_eq_left he] at eq
    simpa only [Layout.rowAddr,Nat.add_assoc,image.axes,image.axis,min_eq_left (show s.val ≤ t.val from he),max_eq_right (show s.val ≤ t.val from he)] using eq
  · have hle := le_of_not_ge he
    have eq := image.rows t s D.1
    rw [entryOrder_val,ite_eq_left hle] at eq
    simpa only [Layout.rowAddr,Nat.add_assoc,image.axes,image.axis,min_eq_right (show t.val ≤ s.val from hle),max_eq_left (show t.val ≤ s.val from hle),
      (show Sym2.mk t s = Sym2.mk s t from Sym2.eq_swap)] using eq

private theorem selector_word (s t : Fin l.groups) (hne : s ≠ t) :
    l.selectors = rowSelectorBits n l.groups blocks K h D.1 (Sym2.mk s t) := by
  rw [image.selectors]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (Owned.strict_rowSelectorBits K h D.1 ⟨(s,t),hlt⟩).symm
  · rw [(show Sym2.mk s t = Sym2.mk t s from Sym2.eq_swap)]
    exact (Owned.strict_rowSelectorBits K h D.1 ⟨(t,s),hgt⟩).symm

/-- All ordered row reads directed into one symbol give exactly the incident lists. -/
theorem PhysicalImage.shared_eq (s : Fin l.groups) :
    l.sharedTotal mem (l.groups*l.groups) s.val = incidentWidth blocks K h D s := by
  let value := fun p : Fin l.groups × Fin l.groups => if p.1 = s ∧ s ≠ p.2 then
    D.2 (Sym2.mk s p.2) D.1 + rowSelectorBits n l.groups blocks K h D.1 (Sym2.mk s p.2) else 0
  have read (q : Fin (l.groups*l.groups)) :
      l.rowCharge mem q.val s.val = value (finProdFinEquiv.symm q) := by
    let p : Fin l.groups × Fin l.groups := finProdFinEquiv.symm q
    have hf : p.1.val = q.val / l.groups := rfl
    have hs : p.2.val = q.val % l.groups := rfl
    change _ = value p
    simp only [Layout.rowCharge,← hf,← hs,ne_eq,Fin.val_inj,value]
    split
    · exact congrArg₂ Nat.add (row_word image s p.2) (selector_word image s p.2 ‹_ ∧ _›.2)
    · rfl
  calc
    l.sharedTotal mem (l.groups*l.groups) s.val = ∑ q : Fin (l.groups*l.groups), l.rowCharge mem q.val s.val :=
      (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ p, value p := Fintype.sum_equiv finProdFinEquiv.symm _ _ read
    _ = incidentWidth blocks K h D s := by
      rw [Fintype.sum_prod_type, Fintype.sum_eq_single s]
      · apply sum_congr rfl
        intro t _
        by_cases hst : s = t <;> simp [value,hst]
      · intro t ht
        simp [value,ht]

/-- The native division and remainder read the chosen coordinate of the actual label. -/
theorem PhysicalImage.symbol_eq (c : Fin l.cells) :
    l.symbol mem c.val = (label c D.1).val := by
  rw [Layout.symbol,image.labels,Layout.place,image.axis]
  exact congrArg (fun f : Label (n+1) l.groups => (f D.1).val)
    (finFunctionFinEquiv.symm_apply_apply (label c))

/-- All cell-demand reads for a group count exactly the bits delivered to it. -/
theorem PhysicalImage.data_eq (s : Fin l.groups) :
    l.dataTotal mem l.cells s.val = incomingWidth label recv w D.1 s := by
  change (∑ c ∈ range l.cells, l.dataCharge mem c s.val) = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Layout.dataCharge,image.symbol_eq,Fin.val_inj,image.demands]
  have summands (c : Fin l.cells) :
      (if label c D.1 = s then ∑ a, if recv a = c then w a else 0 else 0) =
        ∑ a, if recv a = c then (if label (recv a) D.1 = s then w a else 0) else 0 := by
    by_cases hc : label c D.1 = s
    · rw [ite_eq_left hc]
      apply sum_congr rfl
      intro a _
      by_cases ha : recv a = c <;> simp [ha,hc]
    · rw [ite_eq_right hc]
      symm
      apply sum_eq_zero
      intro a _
      by_cases ha : recv a = c <;> simp [ha,hc]
  simp_rw [summands]
  rw [sum_comm]
  simp [incomingWidth]

/-- Closed header arithmetic counts the actual padded wires touching the symbol. -/
theorem PhysicalImage.raw_eq (s : Fin l.groups) :
    l.raw = groupRaw (blocks*(h*b)) D.1 s := by
  have hd : 0 < l.groups := Nat.zero_lt_of_lt s.isLt
  have cancel : l.groups^(n+1)/l.groups = l.groups^n := by
    rw [pow_succ, Nat.mul_div_cancel _ hd]
  rw [Layout.raw,image.alphabet,image.blockCount,image.blockWidth,cancel,groupRaw_eq]

/-- The millionfold native weight equals the paper's three actual costs. -/
theorem PhysicalImage.weight_eq (s : Fin l.groups) :
    l.weight mem s.val = TeamNative.scaledWeight (incidentWidth blocks K h D s)
      (incomingWidth label recv w D.1 s) (groupRaw (blocks*(h*b)) D.1 s) := by
  rw [Layout.weight,image.shared_eq,image.data_eq,image.raw_eq s]

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupWeightRead
section
/-! # Native reads of a declared shared row or receiving-cell demand -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM

/-- Look up a strict pair in its sorted declaration row and add the fixed selector prefix. -/
def sharedWidth : Code := .block [
  .ifLt 21 22 (.block [.binary .mul 23 21 3,.binary .add 23 23 22])
    (.block [.binary .mul 23 22 3,.binary .add 23 23 21]),
  .binary .mul 23 23 4,.binary .add 23 6 23,.binary .add 23 23 5,
  .load 26 23,.binary .add 26 26 7]

/-- Read the target group into register 21 and the unscaled increment into 26. -/
def Phase.readRow : Phase → Code
  | .init => .nop
  | .shared => .block [.binary .div 21 20 3,.binary .mod 22 20 3,
      .ifEq 21 22 (.copy 26 0) sharedWidth]
  | .data => .block [.binary .add 22 10 20,.load 21 22,.binary .div 21 21 12,
      .binary .mod 21 21 3,.binary .add 22 11 20,.load 26 22]

private theorem pairKey_lt {d s t : ℕ} (hs : s < d) (ht : t < d) :
    s*d+t < d*d := calc
  _ < s*d+d := Nat.add_lt_add_left ht _
  _ = (s+1)*d := (Nat.succ_mul _ _).symm
  _ ≤ d*d := Nat.mul_le_mul_right _ hs

private theorem sharedWidth_run {l : Layout} {orig : ℕ → ℕ} {w : ℕ} (pub : Arg → ℕ)
    (z : NatState) (ready : l.Ready z) (fit : l.Fits w orig) {s t : ℕ} (hs : s < l.groups)
    (ht : t < l.groups) (h21 : z.reg 21 = s) (h22 : z.reg 22 = t)
    (he : z.mem (l.rowAddr s t) = orig (l.rowAddr s t))
    (hwidth : orig (l.rowAddr s t)+l.selectors < 2^w) :
    sharedWidth.fixedSafe w pub z ∧
      (sharedWidth.fixedEval pub z).reg 26 = orig (l.rowAddr s t)+l.selectors ∧
      (sharedWidth.fixedEval pub z).reg 21 = s ∧ (sharedWidth.fixedEval pub z).mem = z.mem := by
  have h3 : z.reg 3 = l.groups := ready 3 (by decide)
  have h4 : z.reg 4 = l.axes := ready 4 (by decide)
  have h5 : z.reg 5 = l.axis := ready 5 (by decide)
  have h6 : z.reg 6 = l.rows := ready 6 (by decide)
  have h7 : z.reg 7 = l.selectors := ready 7 (by decide)
  have ha := fit.rows s hs t ht
  have sq := fit.square
  by_cases hst : s < t
  · have key := pairKey_lt hs ht
    simp only [Layout.rowAddr,min_eq_left hst.le,max_eq_right hst.le] at he hwidth ha ⊢
    simp (config := {decide := true}) [sharedWidth, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.evalNat,Code.safeReadOnly,addressOp,addressOpFits,h3,h4,h5,h6,h7,h21,h22,hst,he,hwidth]
    omega
  · have key := pairKey_lt ht hs
    have hts := le_of_not_gt hst
    simp only [Layout.rowAddr,min_eq_right hts,max_eq_left hts] at he hwidth ha ⊢
    simp (config := {decide := true}) [sharedWidth, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.evalNat,Code.safeReadOnly,addressOp,addressOpFits,h3,h4,h5,h6,h7,h21,h22,hst,he,hwidth]
    omega

/-- With the actual memory image, every word operation in the physical read fits
and the target and charge coincide with the semantic histogram update. -/
theorem Phase.readRow_sound (p : Phase) (hp : p ≠ .init) {w : ℕ} (pub : Arg → ℕ)
    (l : Layout) (orig : ℕ → ℕ) (z : NatState) (i : ℕ) (hi : i < p.count l)
    (fit : l.Fits w orig) (ready : l.Ready z) (im : Image p l orig z.mem i) (hc : z.reg 20 = i) :
    p.readRow.fixedSafe w pub z ∧
      (p.readRow.fixedEval pub z).reg 21 = p.target l orig i ∧
      1000000*(p.readRow.fixedEval pub z).reg 26 = p.delta l orig i ∧
      (p.readRow.fixedEval pub z).mem = z.mem := by
  have r3 : z.reg 3 = l.groups := ready 3 (by decide)
  have hd := fit.positive
  cases p with
  | init => contradiction
  | data =>
    have r10 : z.reg 10 = l.labels := ready 10 (by decide)
    have r11 : z.reg 11 = l.demands := ready 11 (by decide)
    have r12 : z.reg 12 = l.place := ready 12 (by decide)
    have hplace : 0 < l.place := pow_pos hd _
    have hl := im.outside _ (fit.labelSep i hi)
    have hw := im.outside _ (fit.dataSep i hi)
    simp (config := {decide := true}) [Phase.readRow,Phase.target,Phase.delta,Layout.symbol,
      Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,
      r3,r10,r11,r12,hc,hd,hplace,hl,hw,fit.labels i hi,fit.demands i hi]
  | shared =>
    let s := i/l.groups
    let t := i%l.groups
    have hs : s < l.groups := (Nat.div_lt_iff_lt_mul hd).2 hi
    have ht : t < l.groups := Nat.mod_lt _ hd
    let before := Code.block [.binary .div 21 20 3,.binary .mod 22 20 3]
    let mid := before.fixedEval pub z
    have mid21 : mid.reg 21 = s := by
      simp (config := {decide := true}) [mid,before,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,hc,r3,s]
    have mid22 : mid.reg 22 = t := by
      simp (config := {decide := true}) [mid,before,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,hc,r3,t]
    have midready : l.Ready mid := fun a ha =>
      (before.fixedEval_protected _ _ (by decide) a ha).trans (ready a ha)
    have beforeSafe : before.fixedSafe w pub z := by
      simp (config := {decide := true}) [before,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.evalNat,Code.safeReadOnly,addressOpFits,r3,hd]
    have he := im.outside _ (fit.rowSep s hs t ht)
    have hm : mid.mem = z.mem := rfl
    by_cases hs' : s = t
    · have r0 : mid.reg 0 = 0 := midready 0 (by decide)
      change (_ ∧ _ ∧ (Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedSafe w pub mid) ∧
        ((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).reg 21 = s ∧
        1000000*((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).reg 26 = _ ∧
        ((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).mem = _
      exact ⟨⟨beforeSafe.1,beforeSafe.2,by simp [Code.fixedSafe,Code.safeReadOnly,mid21,mid22,hs']⟩,
        by simp (config := {decide := true}) [Code.fixedEval,Code.evalNat,mid21,mid22,hs'],
        by simp [Code.fixedEval,Code.evalNat,mid21,mid22,hs',r0,Phase.delta,Layout.rowCharge,
          show i/l.groups = i%l.groups from hs'],
        by simp [Code.fixedEval,mid21,mid22,hs',hm]⟩
    · have hwidth : orig (l.rowAddr s t)+l.selectors < 2^w := by
        have inc := im.incrementFits fit (by decide) hi
        change _ + 1000000*(if s = s ∧ s ≠ t then orig (l.rowAddr s t)+l.selectors else 0) < _ at inc
        rw [ite_eq_left ⟨rfl,hs'⟩] at inc
        omega
      obtain ⟨safe,width,target,mem⟩ := sharedWidth_run pub mid midready fit hs ht mid21 mid22
        (hm ▸ he) hwidth
      change (_ ∧ _ ∧ (Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedSafe w pub mid) ∧
        ((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).reg 21 = s ∧
        1000000*((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).reg 26 = _ ∧
        ((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).mem = _
      refine ⟨⟨beforeSafe.1,beforeSafe.2,?_⟩,?_,?_,?_⟩ <;>
        simp only [Code.fixedSafe,Code.fixedEval,mid21,mid22,ite_eq_right hs']
      · exact safe
      · exact target
      · change 1000000*(sharedWidth.fixedEval pub mid).reg 26 =
          1000000*(if s = s ∧ s ≠ t then orig (l.rowAddr s t)+l.selectors else 0)
        rw [width,ite_eq_left ⟨rfl,hs'⟩]
      · exact mem.trans hm

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupWeightPass
section
/-! # Counted native loops constructing the joint group weights -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Initialize one word of the histogram. -/
def initWeight : Code := .block [.binary .add 27 8 20,.store 27 13]

/-- Scale the read width by a million and add it to its symbol's physical word. -/
def addWeight : Code := .block [.binary .mul 26 2 26,.binary .add 27 8 21,
  .load 28 27,.binary .add 28 28 26,.store 27 28]

/-- One output update and cursor advance in a public pass. -/
def Phase.body (p : Phase) : Code := .seq (if p = .init then initWeight else p.readRow.seq addWeight)
    (.binary .add 20 20 1)

/-- Register containing the actual length of a pass. -/
def Phase.boundReg : Phase → Reg | .init => 3 | .shared => 14 | .data => 9

/-- Native scan of a single input interval. -/
def Phase.scan (p : Phase) : Code := .seq (.copy 20 0) (.whileLt 20 p.boundReg p.body)

/-- Exact instruction allowance including both loop boundary guards. -/
def Phase.ticks (p : Phase) (l : Layout) := p.count l*(p.body.slots+1)+2

/-- The three pass loops read the shape registers left by the setup. -/
theorem Phase.bound {l : Layout} {z : NatState} (p : Phase) (h : l.Ready z) :
    z.reg p.boundReg = p.count l := by
  cases p <;> exact h _ (by decide)

private theorem update_run {p : Phase} {w : ℕ} (pub : Arg → ℕ) (l : Layout)
    (orig : ℕ → ℕ) (z : NatState) (i : ℕ) (hi : i < p.count l)
    (fit : l.Fits w orig) (ready : l.Ready z) (im : Image p l orig z.mem i) (hc : z.reg 20 = i) :
    let c := if p = .init then initWeight else p.readRow.seq addWeight
    c.fixedSafe w pub z ∧ (c.fixedEval pub z).mem = p.step l orig z.mem i ∧
      (c.fixedEval pub z).reg 20 = i ∧ l.Ready (c.fixedEval pub z) := by
  have r8 : z.reg 8 = l.weights := ready 8 (by decide)
  by_cases hp : p = .init
  · subst p
    have r13 : z.reg 13 = l.raw := ready 13 (by decide)
    have hw := fit.weights i hi
    refine ⟨?_,?_,?_,fun j hj => (initWeight.fixedEval_protected _ _ (by decide) j hj).trans (ready j hj)⟩ <;>
      simp (config := {decide := true}) [initWeight,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.evalNat,Code.safeReadOnly,addressOp,addressOpFits,r8,r13,hc,hw,Phase.step,Phase.target]
  · rw [ite_eq_right hp]
    obtain ⟨safe,target,delta,mem⟩ := p.readRow_sound hp pub l orig z i hi fit ready im hc
    let mid := p.readRow.fixedEval pub z
    have kept (a : Reg) (ha : a.val < 21) : mid.reg a = z.reg a :=
      p.readRow.fixedEval_protected _ z (by cases p <;> decide) a ha
    have r2 : mid.reg 2 = 1000000 := (kept 2 (by decide)).trans (ready 2 (by decide))
    have r8' : mid.reg 8 = l.weights := (kept 8 (by decide)).trans r8
    have r20 : mid.reg 20 = i := (kept 20 (by decide)).trans hc
    change mid.reg 21 = p.target l orig i at target
    change 1000000*mid.reg 26 = p.delta l orig i at delta
    change mid.mem = z.mem at mem
    have ht := p.target_lt (orig := orig) fit.positive hi
    have haddr := fit.weights _ ht
    have inc := im.incrementFits fit hp hi
    have hdelta : p.delta l orig i < 2^w := by omega
    change (_ ∧ addWeight.fixedSafe w pub mid) ∧ (addWeight.fixedEval pub mid).mem = _ ∧
      (addWeight.fixedEval pub mid).reg 20 = _ ∧ l.Ready (addWeight.fixedEval pub mid)
    refine ⟨⟨safe,?_⟩,?_,?_,fun j hj =>
      (addWeight.fixedEval_protected _ mid (by decide) j hj).trans ((kept j (by omega)).trans (ready j hj))⟩ <;>
      simp (config := {decide := true}) [addWeight,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,Phase.step,hp,r8',r20,r2,
        target,delta,mem,hdelta,haddr,inc]

/-- Execute an entire real histogram pass with its physical loop counter and bound. -/
theorem Phase.run_scan {w : ℕ} (p : Phase) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (orig : ℕ → ℕ) (s : Bank w) (m : Memory w) (fit : l.Fits w orig)
    (ready : l.Ready (.ofWords s m)) (init : Image p l orig (readings m) 0) :
    BoundedRun pub macros p.scan s m (p.ticks l)
      (fun z => l.Ready z ∧ Image p l orig z.mem (p.count l)) := by
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 20 = i ∧ Image p l orig z.mem i
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 20 = i ∧ z.reg p.boundReg = p.count l :=
    ⟨h.2.1,p.bound h.1⟩
  have step (i : ℕ) (hi : i < p.count l) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros p.body u mu p.body.slots (P (i+1)) := by
    let z := NatState.ofWords u mu
    let c := if p = .init then initWeight else p.readRow.seq addWeight
    let mid := c.fixedEval (readings pub) z
    obtain ⟨safe,mem,r20,hr⟩ := update_run (readings pub) l orig z i hi fit h.1 h.2.2 h.2.1
    change mid.reg 20 = i at r20
    have r1 : mid.reg 1 = 1 := hr 1 (by decide)
    have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi (p.bound h.1 ▸ (u p.boundReg).isLt)
    have safe' : p.body.fixedSafe w (readings pub) z :=
      ⟨safe,show mid.reg 20 + mid.reg 1 < 2^w by rwa [r20,r1]⟩
    apply (p.body.runFixed pub macros u mu safe').mono le_rfl
    rintro y rfl
    let c' := Code.binary .add 20 20 1
    change P (i+1) (c'.fixedEval (readings pub) mid)
    refine ⟨fun j hj => (c'.fixedEval_protected _ mid (by decide) j hj).trans (hr j hj), ?_, ?_⟩
    · simp [c',Code.fixedEval,Code.evalNat,addressOp,r20,r1]
    · change Image p l orig mid.mem (i+1)
      rw [mem]
      exact h.2.2.advance fit.positive hi
  have run := ((Code.copy 20 0).runFixed pub macros s m trivial).seq
    (b := .whileLt 20 p.boundReg p.body) (t := (p.count l-0)*(p.body.slots+1)+1) (Q := P (p.count l))
    (fun u mu hu => run_counted_loop pub macros 20 p.boundReg p.body (p.count l) p.body.slots P regs
      step 0 (by omega) u mu (by
        rw [hu]
        refine ⟨fun j hj => (Code.fixedEval_protected _ _ _ (by decide) j hj).trans (ready j hj),?_,init⟩
        simpa [Code.fixedEval,Code.evalNat,Layout.param] using ready 0 (by decide)))
  exact run.mono (by
    change 1+((p.count l-0)*(p.body.slots+1)+1) ≤ p.count l*(p.body.slots+1)+2
    rw [Nat.sub_zero]; omega) fun _ h => ⟨h.1,h.2.2⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamBudgetFrame
section
/-! # Exact word limits for the team budgets in Section 8.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamBudget

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Number of teams, crossing scale from (7.2), and the team-total array. -/
structure Layout where
  /-- Physical team count. -/
  teams : ℕ
  /-- Public length-dependent scale, frame 31. -/
  X₀ : ℕ
  /-- Pointer to the total weight of each team. -/
  totals : ℕ

/-- Maximum integer team weight in millionths. -/
def Layout.teamLimit (l : Layout) := 1000000*l.X₀/256

/-- Maximum aggregate integer weight in millionths. -/
def Layout.totalLimit (l : Layout) := 1000000*l.X₀*l.teams/1024

/-- The individual integer comparison expresses exactly the paper's rational limit. -/
theorem Layout.le_teamLimit (l : Layout) (v : ℕ) :
    v ≤ l.teamLimit ↔ TeamNative.unscale v ≤ (l.X₀ : ℚ)/256 := by
  rw [Layout.teamLimit,Nat.le_div_iff_mul_le (by decide),TeamNative.unscale,
    div_le_div_iff₀ (by norm_num) (by norm_num)]
  norm_cast
  rw [Nat.mul_comm 1000000 l.X₀]

/-- The aggregate integer comparison expresses the rational aggregate cap. -/
theorem Layout.le_totalLimit (l : Layout) (v : ℕ) :
    v ≤ l.totalLimit ↔ TeamNative.unscale v ≤ (l.X₀ : ℚ)*l.teams/1024 := by
  rw [Layout.totalLimit,Nat.le_div_iff_mul_le (by decide),TeamNative.unscale,
    div_le_div_iff₀ (by norm_num) (by norm_num)]
  norm_cast
  rw [mul_comm (l.X₀*l.teams) 1000000, ← Nat.mul_assoc]

/-- Public frame words read at entry. -/
structure Layout.Fields (l : Layout) (frame : ℕ) (m : ℕ → ℕ) : Prop where
  teams : m (frame+1) = l.teams
  X₀ : m (frame+31) = l.X₀
  totals : m (frame+76) = l.totals

/-- Word bounds for preparing limits and addressing all the total words. -/
structure Layout.Fits (l : Layout) (frame w : ℕ) : Prop where
  frameFit : frame+76 < 2^w
  million : 1000000 < 2^w
  scaled : 1000000*l.X₀ < 2^w
  allScaled : 1000000*l.X₀*l.teams < 2^w
  address : ∀ i < l.teams, l.totals+i < 2^w

/-- Start the two budget tests from the actual allocated frame.
Register 5 holds the remaining aggregate allowance. -/
def setup : Code := .block [.constant 0 0,.constant 1 1,
  readFrame 2 62 63 1, readFrame 3 62 63 76, readFrame 7 62 63 31,
  .constant 8 100,.binary .mul 9 8 8,.binary .mul 9 9 8,.binary .mul 9 9 7,
  .constant 10 128,.binary .add 10 10 10,.binary .div 4 9 10,
  .binary .add 10 10 10,.binary .add 10 10 10,.binary .mul 9 9 2,.binary .div 5 9 10]

/-- Sum of the initial segment of actual team-total words. -/
def Layout.prefix (l : Layout) (mem : ℕ → ℕ) (i : ℕ) := ∑ k ∈ Finset.range i, mem (l.totals+k)

/-- Successful scan state, including exact remaining budget and all memory words. -/
structure Prefix (l : Layout) (m : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop where
  mem : z.mem = m
  cursor : z.reg 0 = i
  one : z.reg 1 = 1
  teams : z.reg 2 = l.teams
  totals : z.reg 3 = l.totals
  limit : z.reg 4 = l.teamLimit
  remaining : z.reg 5 = l.totalLimit - l.prefix m i
  within : l.prefix m i ≤ l.totalLimit

/-- Actual frame reads return both integer caps and the empty prefix. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w)
    (h : l.Fields (readings pub 0) (readings m)) (fit : l.Fits (readings pub 0) w) :
    BoundedRun pub macros setup s m setup.slots (Prefix l (readings m) 0) := by
  have safe (d : Reg) (f : Word 8) (z : NatState) (hf : f.val ≤ 76) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by have := fit.frameFit; omega)
  apply (setup.runFixed pub macros s m ?_).mono le_rfl
  · rintro z rfl
    constructor <;>
      simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,readFrame_fixedEval,
        Code.evalNat,addressOp,NatState.ofWords,Layout.teamLimit,Layout.totalLimit,Layout.prefix,
        h.teams,h.totals,h.X₀]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,readFrame_fixedEval,Code.evalNat,addressOp,addressOpFits,NatState.ofWords,
      safe _ _ _ (by decide : (1:Word 8).val ≤ 76),safe _ _ _ (by decide : (76:Word 8).val ≤ 76),
      safe _ _ _ (by decide : (31:Word 8).val ≤ 76), h.teams,h.X₀,fit.million,fit.scaled,fit.allScaled]
    have hv := fit.million
    have hw : w ≠ 0 := by rintro rfl; simp at hv
    omega

end Cube.TeamBudget

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamBudgetGuard
section
/-! # Exact native rejection of team schedules exceeding their physical budgets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamBudget

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- After testing the current word against both limits, subtract it from the
remaining aggregate allowance and advance to the next team. -/
def row : Code := .block [.binary .add 21 3 0,.load 22 21,
  .ifLt 4 22 .reject (.ifLt 5 22 .reject (.block [.binary .sub 5 5 22,.binary .add 0 0 1]))]

/-- Public, memory-preserving check of all the actual team totals. -/
def check : Code := setup.seq (.whileLt 0 2 row)

/-- Both capacity checks of Section 8.2 in scaled integer units. -/
def Layout.Passes (l : Layout) (m : ℕ → ℕ) : Prop :=
  (∀ i < l.teams, m (l.totals+i) ≤ l.teamLimit) ∧ l.prefix m l.teams ≤ l.totalLimit

private theorem prefix_good {l : Layout} {m : ℕ → ℕ} :
    (∀ i, 0 ≤ i → i < l.teams →
      m (l.totals+i) ≤ l.teamLimit ∧ l.prefix m (i+1) ≤ l.totalLimit) ↔ l.Passes m := by
  constructor
  · intro h
    refine ⟨fun i hi => (h i (by omega) hi).1, ?_⟩
    cases he : l.teams with
    | zero => simp [Layout.prefix]
    | succ r => exact (h r (by omega) (by omega)).2
  · rintro ⟨h,hs⟩ i _ hi
    exact ⟨h i hi,(Finset.sum_le_sum_of_subset (Finset.range_mono hi)).trans hs⟩

private theorem row_test {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (m : ℕ → ℕ) (frame : ℕ) (fit : l.Fits frame w) (i : ℕ) (hi : i < l.teams)
    (s : Bank w) (mu : Memory w) (h : Prefix l m i (.ofWords s mu)) :
    TestRun pub macros row s mu row.slots
      (m (l.totals+i) ≤ l.teamLimit ∧ l.prefix m (i+1) ≤ l.totalLimit) (Prefix l m (i+1)) := by
  let ok := m (l.totals+i) ≤ l.teamLimit ∧ l.prefix m (i+1) ≤ l.totalLimit
  have r0 : readings s 0 = i := h.cursor
  have r1 : readings s 1 = 1 := h.one
  have r2 : readings s 2 = l.teams := h.teams
  have r3 : readings s 3 = l.totals := h.totals
  have r4 : readings s 4 = l.teamLimit := h.limit
  have r5 : readings s 5 = l.totalLimit-l.prefix m i := h.remaining
  have hm : readings mu = m := h.mem
  have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi (h.teams ▸ (s 2).isLt)
  have addr := fit.address i hi
  have old := h.within
  have next : l.prefix m (i+1) = l.prefix m i + m (l.totals+i) := Finset.sum_range_succ ..
  have res : TestRun pub macros row s mu row.slots ok (fun z => ok → Prefix l m (i+1) z) := by
    apply CubeLengths.readTest _ _ _ _ _ (by decide)
    · by_cases hp : l.teamLimit < m (l.totals+i) <;>
        by_cases ha : l.totalLimit-l.prefix m i < m (l.totals+i) <;>
        simp (config := {decide := true}) [row,Code.block,Code.relaxReject,Code.safeReadOnly,Code.evalNat,
          addressOp,addressOpFits,r0,r1,r3,r4,r5,hm,addr,inc,hp,ha]
      omega
    · by_cases hp : l.teamLimit < m (l.totals+i) <;>
        by_cases ha : l.totalLimit-l.prefix m i < m (l.totals+i) <;>
        simp (config := {decide := true}) [row,Code.block,Code.safeReadOnly,Code.evalNat,
          addressOp,addressOpFits,r0,r1,r3,r4,r5,hm,addr,inc,hp,ha,ok,next] <;> omega
    · rintro ⟨hp,ha⟩
      have hper := not_lt.mpr hp
      have hrem : ¬ l.totalLimit-l.prefix m i < m (l.totals+i) := by omega
      constructor <;>
        simp (config := {decide := true}) [row,Code.block,Code.evalNat,addressOp,r0,r1,r2,r3,r4,r5,hm,
          hper,hrem,next] <;> omega
  exact ⟨fun good => (res.complete good).mono le_rfl (fun _ h' => h' good),fun r =>
    ⟨(res.sound r).1, (res.sound r).2 (res.sound r).1⟩⟩

/-- The check returns exactly for arrays satisfying the individual and aggregate
limits. A malformed word can be rejected before any budget subtraction. -/
theorem check_test {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w)
    (fields : l.Fields (readings pub 0) (readings m)) (fit : l.Fits (readings pub 0) w) :
    TestRun pub macros check s m (setup.slots+l.teams*(row.slots+1)+1) (l.Passes (readings m))
      (fun z => z.mem = readings m) := by
  let I := Prefix l (readings m)
  let good i := readings m (l.totals+i) ≤ l.teamLimit ∧ l.prefix (readings m) (i+1) ≤ l.totalLimit
  have regs (i : ℕ) (z : NatState) (h : I i z) : z.reg 0 = i ∧ z.reg 2 = l.teams :=
    ⟨h.cursor,h.teams⟩
  have step (i : ℕ) (hi : i < l.teams) (u : Bank w) (mu : Memory w)
      (h : I i (.ofWords u mu)) : TestRun pub macros row u mu row.slots (good i) (I (i+1)) :=
    row_test pub macros l (readings m) _ fit i hi u mu h
  have start := (run_setup pub macros l s m fields fit).asTest (by decide)
  apply (start.seq fun u mu hz => test_counted_loop 0 2 row l.teams (fun _ => row.slots)
    good I regs step 0 (Nat.zero_le _) u mu hz).mono
  · simp [Finset.sum_const,Nat.add_assoc]
  · simpa only [true_and] using (show True ∧ (∀ i, 0 ≤ i → i < l.teams → good i) ↔ _ by
      rw [true_and]; exact prefix_good)
  · exact fun _ hz => hz.mem

/-- The reflected check uses the paper's rational limits on actual word totals. -/
theorem Layout.passes_iff_rational (l : Layout) (m : ℕ → ℕ) :
    l.Passes m ↔ (∀ i < l.teams, TeamNative.unscale (m (l.totals+i)) ≤ (l.X₀ : ℚ)/256) ∧
      TeamNative.unscale (l.prefix m l.teams) ≤ (l.X₀ : ℚ)*l.teams/1024 := by
  simp only [Layout.Passes,l.le_teamLimit,l.le_totalLimit]

end Cube.TeamBudget

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowScan
section
/-! # Clearing and comparing an incident declaration row

Both operations visit exactly the number of cube coordinates. Clearing precedes
each owned role, including the second role when both endpoints have one team.
Comparison uses that row's two addresses and leaves the shared table intact.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM CubeLengths

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- Clear the addressed coordinate and advance the local cursor. -/
def clearBody : Code := .block [.binary .add 62 58 56, .store 62 0, .binary .add 56 56 1]

/-- Clear one incident row of the true subtotal array before tallying it. -/
def clear : Code := .whileLt 56 57 clearBody

/-- Compare this row's local subtotal to the saved declaration at all coordinates. -/
def compare : Code := .whileLt 56 57 rowBody

/-- The physically cleared interval contains exactly the required zero initialization. -/
theorem clear_run (r : Bank w) (m : Memory w) (base a : ℕ)
    (zero : readings r 0 = 0) (one : readings r 1 = 1) (start : readings r 56 = 0)
    (dim : readings r 57 = a) (ptr : readings r 58 = base) (room : base+a ≤ 2^w) :
    BoundedRun pub mac clear r m (4*a+1) (fun z => z.mem = zeroPrefix base a (readings m)) := by
  let P (k : ℕ) (z : NatState) := z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 56 = k ∧
    z.reg 57 = a ∧ z.reg 58 = base ∧ z.mem = zeroPrefix base k (readings m)
  have step (k : ℕ) (hk : k < a) (t : Bank w) (mt : Memory w) (hs : P k (.ofWords t mt)) :
      BoundedRun pub mac clearBody t mt 3 (P (k+1)) := by
    let z := NatState.ofWords t mt
    obtain ⟨h0,h1,h56,h57,h58,hm⟩ := hs
    change z.reg 0 = 0 at h0
    change z.reg 1 = 1 at h1
    change z.reg 56 = k at h56
    change z.reg 57 = a at h57
    change z.reg 58 = base at h58
    change z.mem = _ at hm
    have inc : k+1 < 2^w := by have := (r 57).isLt; change readings r 57 < _ at this; omega
    have addr : base+k < 2^w := by omega
    have safe : clearBody.fixedSafe w (readings pub) z := by
      simp (config := {decide := true}) [clearBody,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
        Code.evalNat,addressOpFits,h56,h58,h1,addr,inc]
    apply (clearBody.runFixed pub mac t mt safe).mono (by decide)
    rintro y rfl
    change P (k+1) (clearBody.fixedEval _ z)
    simp (config := {decide := true}) [P,clearBody,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      h0,h1,h56,h57,h58,hm,extend_zeroPrefix]
  have init : P 0 (.ofWords r m) :=
    ⟨zero,one,start,dim,ptr,by funext x; simp [zeroPrefix,NatState.ofWords]⟩
  apply (run_counted_loop pub mac 56 57 clearBody a 3 P (fun _ _ h => ⟨h.2.2.1,h.2.2.2.1⟩)
    step 0 (Nat.zero_le _) r m init).mono (by omega)
  exact fun _ h => h.2.2.2.2.2

private theorem evalReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).evalNat p m s = s := by simp [requireEq,Code.evalNat]

private theorem safeReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).safeReadOnly w p m s ↔ s x = s y := by simp [requireEq,Code.safeReadOnly]

private theorem fitReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).relaxReject.safeReadOnly w p m s := by
  simp [requireEq,Code.relaxReject,Code.safeReadOnly]

/-- The local guard accepts exactly pointwise equality between the addressed
rows. The runtime scan never modifies memory or caller registers below 56. -/
theorem compare_run (r : Bank w) (m : Memory w) (A B N : ℕ)
    (cur : readings r 56 = 0) (lim : readings r 57 = N) (left : readings r 58 = A)
    (right : readings r 59 = B) (one : readings r 60 = 1)
    (fitA : A+N ≤ 2^w) (fitB : B+N ≤ 2^w) :
    TestRun pub mac compare r m (N*(rowBody.slots+1)+1)
      (∀ j : Fin N, readings m (A+j.val) = readings m (B+j.val))
      (Kept (readings r) (readings m)) := by
  let p := readings pub
  let mem := readings m
  let I := ScanState (readings r) mem N A B (readings r 61)
  let good j := mem (A+j) = mem (B+j)
  have step (i : ℕ) (hi : i < N) (t : Bank w) (mt : Memory w) (hs : I i (.ofWords t mt)) :
      TestRun pub mac rowBody t mt rowBody.slots (good i) (I (i+1)) := by
    have a : A+i < 2^w := by omega
    have b : B+i < 2^w := by omega
    have inc : i+1 < 2^w := by have := (r 57).isLt; change readings r 57 < _ at this; omega
    have h56 : readings t 56 = i := hs.cursor
    have h58 : readings t 58 = A := hs.left
    have h59 : readings t 59 = B := hs.right
    have h60 : readings t 60 = 1 := hs.one
    have hm : readings mt = mem := hs.kept.1
    apply readTest _ t mt _ _ (by decide)
    · change (Code.block [.binary .add 62 58 56, .load 62 62, .binary .add 63 59 56,
        .load 63 63, (requireEq 62 63).relaxReject, .binary .add 56 56 60]).safeReadOnly _ _ _ _
      simp (config := {decide := true}) [Code.block,Code.safeReadOnly,Code.evalNat_relaxReject,
        evalReqEq,fitReqEq,Code.evalNat,addressOp,addressOpFits,h56,h58,h59,h60,a,b,inc]
    · simp (config := {decide := true}) [rowBody,Code.block,safeReqEq,Code.safeReadOnly,evalReqEq,Code.evalNat,
        addressOp,addressOpFits,h56,h58,h59,h60,hm,a,b,inc,good]
    · refine ⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [rowBody,Code.block,evalReqEq,Code.evalNat,addressOp,
          h56,h58,h59,h60] <;> first | exact hs.limit | exact hs.value
  have init : I 0 (.ofWords r m) := ⟨⟨rfl,fun _ _ => rfl⟩,cur,lim,left,right,one,rfl⟩
  apply (test_counted_loop 56 57 rowBody N (fun _ => rowBody.slots) good I
    (fun _ _ hs => ⟨hs.cursor,hs.limit⟩) step 0 (Nat.zero_le _) r m init).mono
  · simp [Finset.sum_const]
  · simp only [Nat.zero_le, good, mem]
    exact ⟨fun h j => h j.val trivial j.isLt, fun h j _ hj => h ⟨j,hj⟩⟩
  · exact fun _ h => h.kept

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderInstall
section
/-! # Native installation of the static cube header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM Packing.Directory.ISA

/-- Retain the coordinate width and initialize the row-width computation. -/
def nextWidth : Code := .block [.copy 31 46,.binary .add 45 33 1]

/-- The fixed installation fragment reads the primary frame, calculates both
binary widths and the packet volume, then writes the thirteen consecutive cells. -/
def install (n bits : ℕ) : Code := .seq setup (.seq (volumeCode n bits)
  (.seq HeaderInstall.width (.seq nextWidth (.seq HeaderInstall.width
  (.seq (.copy 32 46) (pushWords columns))))))

/-- Opcode tick allowance, including every loop test in both binary-width computations. -/
def Inputs.cost (l : Inputs) (n bits : ℕ) : ℕ :=
  95+n+bits+4*Nat.clog 2 l.a+4*Nat.clog 2 (l.cap+1)

/-- Static installation has a unique physical execution. -/
theorem install_deterministic (n bits : ℕ) : (install n bits).deterministic = true := by
  simp only [install,volumeCode,Code.deterministic,repeatOp_deterministic,HeaderInstall.width_deterministic,
    show setup.deterministic = true by decide,show nextWidth.deterministic = true by decide,
    show (pushWords columns).deterministic = true by decide,Bool.and_true]

private theorem outsideWidth (r : Reg) (h : r.val ≤ 33) : r.val < 45 ∨ 50 < r.val := Or.inl (by omega)

/-- The unique native initializer installs exactly the specified memory image on every
fitting input, regardless of the initial register bank or initial header contents. -/
theorem install_run {w n bits : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Inputs) (loaded : l.Loaded (readings pub) (readings m))
    (fit : l.Fits w n bits (readings pub 0)) :
    BoundedRun pub mac (install n bits) s m (l.cost n bits) (fun z => z.mem = l.image n bits (readings m)) := by
  have hw : 2 < 2^w := by have h := fit.primary; omega
  let cw := Nat.clog 2 l.a
  let rw := Nat.clog 2 (l.cap+1)
  have cost : l.cost n bits = setup.slots + (((n+1)+(bits+1)) + ((12+4*cw) +
      (2 + ((12+4*rw) + (1+27))))) := by
    change 95+n+bits+4*cw+4*rw = 39+_
    omega
  rw [cost]
  apply (setup_run pub mac s m l loaded fit).seq
  rintro t mt ⟨st,h40,h36,h27,h45,m0⟩
  apply (volumeCode_run pub mac t mt l fit h40 h36 h27).seq
  rintro u mu ⟨vol,keep,m1⟩
  have su := st.congr (fun j hj j27 _ _ => keep j j27 (by intro h; subst j; contradiction))
  have a : readings u 45 = l.a := (keep 45 (by decide) (by decide)).trans h45
  have run := HeaderInstall.width_run pub mac u mu hw
  rw [a] at run
  apply run.seq
  rintro v mv ⟨width1,keepMem,keepRegs⟩
  have sv := su.congr (fun j hj _ _ _ => keepRegs j (outsideWidth _ hj))
  have v27 := (keepRegs 27 (by decide)).trans vol
  have v46 : readings v 46 = cw := width1
  have vc : readings v 33 = l.cap := sv.cap
  have vone : readings v 1 = 1 := sv.one
  have room : nextWidth.fixedSafe w (readings pub) (.ofWords v mv) := by
    simpa (config := {decide := true}) [nextWidth,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,Code.evalNat,addressOpFits,NatState.ofWords,vc,vone] using fit.cap
  apply (Code.runFixed nextWidth pub mac v mv room).seq
  rintro aBank aMem he
  let vv := (nextWidth.fixedEval (readings pub) (.ofWords v mv)).reg
  have ha : readings aBank = vv := congrArg NatState.reg he
  have am : readings aMem = readings mv := congrArg NatState.mem he
  have k (j : Reg) (h31 : j ≠ 31) (h45 : j ≠ 45) : readings aBank j = readings v j := by
    simp [ha,vv,nextWidth,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,h31,h45]
  have sa := sv.congr (fun j hj _ h31 _ => k j h31 (by intro h; subst j; contradiction))
  have a27 := (k 27 (by decide) (by decide)).trans v27
  have a31 : readings aBank 31 = cw := by
    simp (config := {decide := true}) [ha,vv,nextWidth,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,v46]
  have a45 : readings aBank 45 = l.cap+1 := by
    simp (config := {decide := true}) [ha,vv,nextWidth,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,vc,vone]
  have w2 := HeaderInstall.width_run pub mac aBank aMem hw
  rw [a45] at w2
  apply w2.seq
  rintro b mb ⟨width2,km,kr⟩
  have sb := sa.congr (fun j hj _ _ _ => kr j (outsideWidth _ hj))
  have b27 := (kr 27 (by decide)).trans a27
  have b31 := (kr 31 (by decide)).trans a31
  apply (Code.runFixed (.copy 32 46) pub mac b mb trivial).seq
  rintro c mc hc
  have cr : readings c = Function.update (readings b) 32 (readings b 46) := congrArg NatState.reg hc
  have cm : readings mc = readings mb := congrArg NatState.mem hc
  have kc (j : Reg) (j32 : j ≠ 32) : readings c j = readings b j := by simp [cr,j32]
  have sc := sb.congr (fun j _ _ _ j32 => kc j j32)
  have c32 : readings c 32 = rw := by rw [cr,Function.update_self]; exact width2
  have final := write_run pub mac c mc l fit sc ((kc 27 (by decide)).trans b27)
    ((kc 31 (by decide)).trans b31) c32
  have eq : readings mc = readings m := cm.trans (km.trans (am.trans (keepMem.trans (m1.trans m0))))
  simpa only [eq] using final

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPinIndex
section
/-! # The live and substituted columns in the physical evaluator

The identity branch compares the processor-tape index to the advised column. The
evaluation branch keeps the actual live index in H, while a separate binary guess
supplies I. All inactive substitution slots contain the encoded zero bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Pins

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

private theorem word_bit_inj {b c : Bool} (hw : 1 < 2^w) (e : TeamTapeInputEmit.word w b.toNat = TeamTapeInputEmit.word w c.toNat) :
    b = c := by
  have hv := congrArg Fin.val e
  simp only [TeamTapeInputEmit.word, Fin.val_ofNat, Nat.mod_eq_of_lt ((Bool.toNat_le b).trans_lt hw),
    Nat.mod_eq_of_lt ((Bool.toNat_le c).trans_lt hw)] at hv
  cases b <;> cases c <;> simp_all

/-- With the actual initialized processor words and advised H* in RAM, the memory
criterion for the identity branch is exactly equality of the two finite bit functions
on team zero. Other teams perform no index comparison. -/
theorem Wiring.identityMatches_iff (u : Fin (R+1)) (pin advised : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (m : Memory w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (reference : ∀ i : Fin d, m (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat)
    (hw : 1 < 2^w) (room : d ≤ r*(G.program.length+t)) :
    IdentityMatches (G.pinLayout u ibase hbase starbase) m ↔ (u = 0 → pin = advised) := by
  constructor
  · intro matched hu
    subst u
    funext i
    have e := matched rfl i.val i.isLt
    change m (livePinAddress (R+1) (G.program.length+t) link i.val) = m (starbase+i.val) at e
    rw [G.read_liveBit _ pin ext ibase hbase starbase m physical _ (i.isLt.trans_le room),
      reference i] at e
    apply word_bit_inj hw
    simpa [liveBit, i.isLt] using e
  · intro eqIndex hu x hx
    have hu' : u = 0 := Fin.ext hu
    have eq := congrFun (eqIndex hu') (⟨x,hx⟩ : Fin d)
    change m (livePinAddress (R+1) (G.program.length+t) link x) = m (starbase+x)
    rw [G.read_liveBit u pin ext ibase hbase starbase m physical _ (hx.trans_le room),
      reference ⟨x,hx⟩]
    have hx' : x < d := hx
    simpa only [liveBit, hu', ite_true, dite_eq_left hx'] using congrArg (fun b : Bool => TeamTapeInputEmit.word w b.toNat) eq

/-- The returning paths of the actual native identity branch exist precisely when the
live column equals the advised H* on its owner, with the formal width allowed to be zero. -/
theorem Wiring.identityPinIndex_iff (u : Fin (R+1)) (pin advised : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (reference : ∀ i : Fin d, m (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat)
    (frame : Frame (G.pinLayout u ibase hbase starbase) (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w)
    (hs : (G.pinLayout u ibase hbase starbase).stride < 2^w)
    (hc : r*(G.program.length+t) < 2^w) (room : d ≤ r*(G.program.length+t))
    (fit : u = 0 → IdentityFits (G.pinLayout u ibase hbase starbase) w) :
    (∃ es z mz, Runs pub macros checkIdentityPins s m es z mz) ↔ (u = 0 → pin = advised) :=
  (checkIdentityPins_iff _ pub macros m s frame hframe (Nat.zero_lt_succ _) hs hc
    (fun hu ↦ fit (Fin.ext hu))).trans
    (G.identityMatches_iff u pin advised ext ibase hbase starbase m physical reference (by omega) room)

/-- Every independently selected column gives an actual native preparation. H receives
the genuine input on every active position, and I receives the chosen bit or a clamped
zero on every physical position. The trace records exactly the real guesses. -/
theorem Wiring.preparePinIndices (u : Fin (R+1)) (pin guess : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (frame : Frame (G.pinLayout u ibase hbase starbase) (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w)
    (hs : (G.pinLayout u ibase hbase starbase).stride < 2^w)
    (hc : r*(G.program.length+t) < 2^w) (room : d ≤ r*(G.program.length+t))
    (fit : LoopFits w (G.pinLayout u ibase hbase starbase))
    (sep : Separated (G.pinLayout u ibase hbase starbase)) :
    ∃ es z mz, Runs pub macros preparePins s m es z mz ∧
      traceCost es ≤ pinSetup.slots + 17*(r*(G.program.length+t)) + 1 ∧
      es.flatMap TeamRAM.Event.choices = (if u=0 then List.ofFn guess else []) ∧
      (∀ x < r*(G.program.length+t), mz (ibase+x) = TeamTapeInputEmit.word w (liveBit u guess x).toNat) ∧
      (u = 0 → ∀ i : Fin d, mz (hbase+i.val) = TeamTapeInputEmit.word w (pin i).toNat) := by
  let L := G.pinLayout u ibase hbase starbase
  let b := liveBit u guess
  obtain ⟨es,z,run,cost,choices,_⟩ := preparePins_run L pub macros m s b frame hframe
    (Nat.zero_lt_succ _) hs hc room fit
  refine ⟨es,z,_,run,cost,?_,?_,?_⟩
  · rw [choices]
    by_cases hu : u = 0
    · subst u
      simp [L,Wiring.pinLayout,b,liveBit]
    · have hv : u.val ≠ 0 := fun he ↦ hu (Fin.ext he)
      simp [L,Wiring.pinLayout,hu,hv]
  · intro x hx
    change preparedMemory L b m L.count (L.ibase+x) = _
    rw [preparedMemory_substitute L b m sep le_rfl hx]
    by_cases ha : L.active x
    · simp [ha,b]
    · have hb : liveBit u guess x = false := by
        by_cases hu : u = 0
        · have hn : ¬ x < d := fun h ↦ ha ⟨congrArg Fin.val hu,h⟩
          simp [liveBit,hu,hn]
        · simp [liveBit,hu]
      simp [ha,hb,TeamTapeInputEmit.word]
  · intro hu i
    have ha : L.active i.val := ⟨congrArg Fin.val hu,i.isLt⟩
    have hi := i.isLt.trans_le room
    change preparedMemory L b m L.count (L.hbase+i.val) = _
    rw [preparedMemory_liveCopy L b m sep le_rfl hi ha]
    change m (livePinAddress (R+1) (G.program.length+t) link i.val) = _
    rw [G.read_liveBit u pin ext ibase hbase starbase m physical i.val hi]
    simp [liveBit,hu,i.isLt]

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeGuessImage
section
/-! # The substituted row and original live column on every pin-preparation return

The single fixed-length local choice on team zero and the empty choice on other teams
give an exact path bijection. Its memory image contains the clamped substituted row
at every physical slot and the unchanged original column at each real lead-team slot.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator

variable {w R r t d link inner n : ℕ} {Edge : Type}

/-- One actual native pin return per substituted row on the lead team, with its genuine
original column and every prescribed zero in the resulting physical RAM image. -/
theorem Wiring.guessImageEquiv (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :
    let L := G.pinLayout u ibase hbase starbase
    (G.processorFields u pin ext ibase hbase starbase).ContainsInput m →
    Frame L (readings pub) (readings m) → (pub 0).val+24 < 2^w →
    L.stride < 2^w → L.count < 2^w → L.width ≤ L.count → LoopFits w L → Separated L →
    ∃ E : (Fin L.guessWidth → Bool) ≃ Returns preparePins pub mac s m, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      traceCost (E b).val.1 ≤ pinSetup.slots+17*L.count+1 ∧
      (E b).val.2.2 = preparedMemory L (extendGuess b) m L.count ∧
      (∀ i < L.count, (E b).val.2.2 (ibase+i) = TeamTapeInputEmit.word w (extendGuess b i).toNat) ∧
      (u = 0 → ∀ i : Fin d, (E b).val.2.2 (hbase+i.val) = TeamTapeInputEmit.word w (pin i).toNat) := by
  intro L physical frame hf hs hc room fits sep
  obtain ⟨E,effects⟩ := preparePins_exact L pub mac m s frame hf (Nat.succ_pos _) hs hc room fits
  refine ⟨E,?_⟩
  intro b
  obtain ⟨bits,cost,_,_,mem⟩ := effects b
  refine ⟨bits,cost,mem,?_,?_⟩
  · intro i hi
    apply (congrFun mem (ibase+i)).trans
    change preparedMemory L (extendGuess b) m L.count (L.ibase+i) = _
    rw [preparedMemory_substitute L _ _ sep le_rfl hi]
    by_cases active : L.active i
    · rw [ite_eq_left active]
    · have outside : ¬ i < L.guessWidth := by
        unfold Layout.guessWidth
        split_ifs with hz
        · exact fun h => active ⟨hz,h⟩
        · omega
      simp [active,extendGuess,outside,TeamTapeInputEmit.word]
  · intro lead i
    apply (congrFun mem (hbase+i.val)).trans
    have live : L.active i.val := ⟨congrArg Fin.val lead,i.isLt⟩
    have inside : i.val < L.count := i.isLt.trans_le room
    change preparedMemory L (extendGuess b) m L.count (L.hbase+i.val) = _
    rw [preparedMemory_liveCopy L _ _ sep le_rfl inside live]
    change m (livePinAddress (R+1) (G.program.length+t) link i.val) = _
    rw [G.read_liveBit u pin ext ibase hbase starbase m physical i.val inside]
    simp [liveBit,lead,i.isLt]

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTeamPinChoices
section
/-! # One substituted pin in the joint product of all team prefixes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open RoutingISA RoutingISA.Pins

variable {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (ibase hbase starbase : Fin (R+1) → ℕ)

/-- Exact bit-vector type guessed by the physical preparation on this team. -/
abbrev TeamGuess (u : Fin (R+1)) :=
  Fin (G.pinLayout u (ibase u) (hbase u) (starbase u)).guessWidth → Bool

/-- At the joint preparation stage only team zero has a nonempty guess
width. All other teams have the unique empty assignment. -/
def Wiring.jointGuess : (∀ u, TeamGuess G ibase hbase starbase u) ≃ (Fin d → Bool) where
  toFun z := z 0
  invFun b u := if e : u = 0 then e ▸ (show TeamGuess G ibase hbase starbase 0 from b)
    else fun j => False.elim (by
      have ne : u.val ≠ 0 := fun h => e (Fin.ext h)
      have width : (G.pinLayout u (ibase u) (hbase u) (starbase u)).guessWidth = 0 := ite_eq_right ne
      exact (Nat.not_lt_zero j.val (width ▸ j.isLt)))
  left_inv z := by
    funext u
    by_cases h : u = 0
    · subst u; rfl
    · funext j
      exfalso
      have h' : u.val ≠ 0 := fun eq => h (Fin.ext eq)
      have width : (G.pinLayout u (ibase u) (hbase u) (starbase u)).guessWidth = 0 := ite_eq_right h'
      exact Nat.not_lt_zero j.val (width ▸ j.isLt)
  right_inv _ := rfl

/-- Separate the raw guessed pin and one native preparation return per
team. The post-pin state of each team is its actual state for this guess. -/
def Wiring.jointPrefixes (Prep : ∀ u, TeamGuess G ibase hbase starbase u → Type*) :
    (∀ u : Fin (R+1), Σ b : TeamGuess G ibase hbase starbase u, Prep u b) ≃
      (Σ b : Fin d → Bool, ∀ u, Prep u ((G.jointGuess ibase hbase starbase).symm b u)) :=
  let e := G.jointGuess ibase hbase starbase
  let a : (∀ u, Σ b, Prep u b) ≃ (Σ b : ∀ u, TeamGuess G ibase hbase starbase u, ∀ u, Prep u (b u)) :=
    { toFun := fun z => ⟨fun u => (z u).1,fun u => (z u).2⟩
      invFun := fun z u => ⟨z.1 u,z.2 u⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  a.trans (Equiv.sigmaCongrLeft' (β := fun b => ∀ u, Prep u (b u)) e)

end TeamContraction

end BorderVNP
end Computability
end OAI
end
