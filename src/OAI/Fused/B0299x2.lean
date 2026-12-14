-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0279x10
import OAI.Fused.B0268x0
import OAI.Fused.B0223
import OAI.Fused.B0212
import OAI.Fused.B0226x1
import OAI.Fused.B0280x3
import OAI.Fused.B0252x0

-- SOURCE OAI.Computability.BorderVNP.CubeGroupWeightSchedule
section
/-! # Composing the sparse weight pass with native least-load assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The fixed group schedule first computes frame 75, then assigns the groups from it. -/
def schedule : Code := program.seq TeamNative.assignGroupsNative

/-- The final physical arrays of the combined schedule. -/
structure ScheduleResult (l : Layout) (teams : TeamNative.Layout) (orig mem : ℕ → ℕ) : Prop where
  /-- Computed joint weights remain available after team assignment. -/
  weights : ∀ s < l.groups, mem (l.weights+s) = l.weight orig s
  /-- Every team holds the exact result of the greedy traversal of these actual weights. -/
  totals : ∀ j : Fin (teams.r+1), mem (teams.totals+j.val) = TeamNative.loads teams.r (l.weight orig) l.groups j
  /-- Every group has the first minimizing team in public order. -/
  owners : ∀ s < l.groups, mem (teams.owners+s) = (TeamNative.owner teams.r (l.weight orig) s).val
  /-- All addresses outside the three output arrays retain their original word. -/
  other : ∀ a, (∀ s < l.groups, a ≠ l.weights+s) → (∀ j : Fin (teams.r+1), a ≠ teams.totals+j.val) →
    (∀ s < l.groups, a ≠ teams.owners+s) → mem a = orig a

/-- The finite schedule reads the actual symbol rows and deliveries, builds each
joint group weight and writes the first-minimum owners and resulting team totals. -/
theorem run_schedule {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (teams : TeamNative.Layout) (s : Bank w) (m : Memory w) (hf : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (room : l.SetupRoom w) (fit : l.Fits w (readings m))
    (al : teams.Allocated w) (frameFit : l.frame+77 < 2^w)
    (frame : teams.Frame l.frame (readings m)) (hg : teams.groups = l.groups)
    (hw : teams.weights = l.weights)
    (sep : ∀ f ∈ ([1,74,75,76,77] : List ℕ), ∀ i < l.groups, l.frame+f ≠ l.weights+i)
    (hsum : ∑ i ∈ Finset.range l.groups, l.weight (readings m) i < 2^w) :
    BoundedRun pub macros schedule s m (ticks l+TeamNative.assignmentTicks teams)
      (fun z => ScheduleResult l teams (readings m) z.mem) := by
  apply (run_program pub macros l s m hf fields room fit).seq
  intro u mu hu
  change Result l (readings m) (readings mu) at hu
  have tf : teams.Frame (readings pub 0) (readings mu) := by
    rw [hf]
    exact ⟨(hu.outside _ (sep 1 (by decide))).trans frame.teamCount,
      (hu.outside _ (sep 74 (by decide))).trans frame.groupCount,
      (hu.outside _ (sep 75 (by decide))).trans frame.weightBase,
      (hu.outside _ (sep 76 (by decide))).trans frame.totalBase,
      (hu.outside _ (sep 77 (by decide))).trans frame.ownerBase⟩
  have run := TeamNative.run_assignGroupsNative pub macros u mu teams (l.weight (readings m))
    al (hf ▸ frameFit) tf (by rw [hg,hw]; exact hu.weights) (hg ▸ hsum)
  apply run.mono le_rfl
  intro z hz
  obtain ⟨_,ht⟩ := hz
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have hi' : i < teams.groups := hg ▸ hi
    exact (ht.other _ (hw ▸ al.weightsTotals i hi') (hw ▸ al.weightsOwners i hi')).trans (hu.weights i hi)
  · rw [← hg]
    exact ht.totals
  · rw [← hg]
    exact ht.owners
  · intro a ha ht' ho
    exact (ht.other a ht' (hg ▸ ho)).trans (hu.outside a ha)

/-- The histogram and least-load scans are entirely deterministic. -/
theorem schedule_deterministic : schedule.deterministic = true := by decide

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupWeightPhysicalSchedule
section
/-! # Physical communication loads of the native team schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical

variable {l : Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
variable {recv : A → Fin l.cells} {w : A → ℕ}

/-- Rational joint cost of a symbol, using its actual incident shared lists,
incoming deliveries and original padded wire slots. -/
def jointCost (blocks b K h : ℕ) (D : LengthDeclaration n l.groups)
    (label : Fin l.cells → Label (n+1) l.groups) (recv : A → Fin l.cells) (w : A → ℕ) (s : Fin l.groups) : ℚ :=
  (incidentWidth blocks K h D s : ℚ) + (incomingWidth label recv w D.1 s : ℚ) +
    (groupRaw (blocks*(h*b)) D.1 s : ℚ)/1000000

/-- The group-weight word is an exact representation of its physical cost. -/
theorem ScheduleResult.weight_physical (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w) (s : Fin l.groups) :
    TeamNative.unscale (mem (l.weights+s.val)) = jointCost blocks b K h D label recv w s := by
  rw [result.weights s.val s.isLt, image.weight_eq, TeamNative.unscale_scaledWeight]
  rfl

private theorem range_sum (f : ℕ → ℚ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ,Finset.sum_range_succ,ih]

/-- The rational weight held by an actual physical team is bounded by the mean
plus the maximal physical symbol weight. -/
theorem ScheduleResult.team_physical_le (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w) (M : ℚ) (hM : 0 ≤ M)
    (hgroup : ∀ s, jointCost blocks b K h D label recv w s ≤ M) (j : Fin (teams.r+1)) :
    TeamNative.unscale (mem (teams.totals+j.val)) ≤
      (∑ s, jointCost blocks b K h D label recv w s)/(teams.r+1) + M := by
  let f (k : ℕ) := TeamNative.unscale (l.weight orig k)
  have fe (s : Fin l.groups) : f s.val = jointCost blocks b K h D label recv w s := by
    simp only [f,image.weight_eq,TeamNative.unscale_scaledWeight,jointCost]
  have sum : ((List.range l.groups).map f).sum = ∑ s, jointCost blocks b K h D label recv w s := by
    rw [range_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun s _ => fe s
  rw [result.totals,congrFun (TeamNative.loads_unscale teams.r (l.weight orig) l.groups) j,← sum]
  apply assigned_weight_le _ M hM
  intro t ht
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
  exact ⟨by unfold TeamNative.unscale; positivity,
    (fe ⟨k,List.mem_range.mp hk⟩).trans_le (hgroup _)⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalGreedyTally
section
/-! # Native greedy ownership in the tagged path expansion

The owner of each symbol is computed from the actual selected cut, its crossing
lists, incoming deliveries and raw padded slots. Thus two selector tuples can
give different team allocations in the same polynomial path sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries MvPolynomial
open scoped Classical

variable {n d blocks b h K s B D r : ℕ} {Cell A : Type*} [Fintype A]

/-- The integral weight word charged to the group entering the first-minimum schedule.
Addresses outside the group list have zero weight. -/
def declarationWeight (blocks b K h : ℕ) (decl : LengthDeclaration n d)
    (label : Cell → Label (n+1) d) (recv : A → Cell) (dataWidth : A → ℕ) (k : ℕ) : ℕ :=
  if hk : k < d then TeamNative.scaledWeight (incidentWidth blocks K h decl ⟨k,hk⟩)
    (incomingWidth label recv dataWidth decl.1 ⟨k,hk⟩) (groupRaw (blocks*(h*b)) decl.1 ⟨k,hk⟩)
  else 0

/-- Group ownership in the physical schedule generated from the unique passing declaration. -/
def greedyOwner (r b s : ℕ) (label : Cell → Label (n+1) d) (recv : A → Cell) (dataWidth : A → ℕ)
    (select : Packet n d blocks → Selector n K h) (g : Fin d) : Fin (r+1) :=
  let i := chosen b s select
  let decl : LengthDeclaration n d := (i,subtotals itemRow (crossCount b s select) i)
  TeamNative.owner r (declarationWeight blocks b K h decl label recv dataWidth) g.val

private theorem loads_congr (r k : ℕ) (f g : ℕ → ℕ) (he : ∀ j < k, f j = g j) :
    TeamNative.loads r f k = TeamNative.loads r g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [TeamNative.loads,ih (fun j hj => he j (by omega)),he k (by omega)]

/-- The owner RAM word written by the native group-weight program equals the physical
least-loaded team for this very selector tuple. -/
theorem greedyOwner_stored {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    {decl : LengthDeclaration n l.groups} (select : Packet n l.groups blocks → Selector n K h)
    (pass : passesLengths b s select decl) (label : Fin l.cells → Label (n+1) l.groups)
    (recv : A → Fin l.cells) (dataWidth : A → ℕ)
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv dataWidth)
    (g : Fin l.groups) :
    mem (teams.owners+g.val) = (greedyOwner teams.r b s label recv dataWidth select g).val := by
  obtain rfl := (passesLengths_iff _ _ _ _).mp pass
  rw [result.owners g g.isLt]
  unfold greedyOwner TeamNative.owner
  apply congrArg Fin.val
  apply congrArg firstMinimum
  apply loads_congr
  intro j hj
  have hk : j < l.groups := hj.trans g.isLt
  exact (image.weight_eq ⟨j,hk⟩).trans (by simp [declarationWeight,hk])

section Network
variable {P : Type*} {bits : P → ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {Param Gadget E : Type*} [Fintype Param] [Fintype Gadget] [Field E]

set_option synthInstance.maxSize 768 in
/-- The mean-balanced physical placement and the path's own native greedy team assignment
give the original network value as the sum of the realized team tallies. -/
theorem value_eq_greedy_tallied_paths {m : ℕ} (N : Network D P bits) (cell : N.Site → C)
    (recv : A → C) (dataWidth : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List C) (nodup : cs.Nodup) (cover : cs.toFinset = Finset.univ) (hd : 0 < d) (hb : 0 < h*b)
    {W : ℝ} {M : ℕ} (budget : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : TableEntry n b h K s → Gadget) (values : Gadget → E) (valid : ValidTables (values ∘ pos))
    (words : PowerWords (Fin (r+1)) Param Gadget B N tags) :
    let slot := meanPackedEmbedding N cell recv dataWidth ord cs nodup cover n d hd hb budget
    let label := meanPackedLabel N cell recv dataWidth cs n d hd
    let record := pathTag N cell slot tags x (fun _ => pos)
    let tally (a : Path N cell n d (blocksFor W (h*b) (d^(n+1))) b h K s) :=
      pathTally slot tags x (fun _ => pos) words label (greedyOwner r b s label recv dataWidth a.2.2.2.1) a
    N.value (fun v e p => interpret values (tags v e p)) x =
      ∑ a ∈ Finset.univ.filter (fun a => record a ≠ 0), monomial (tally a).exponents ((tally a).coefficient values) := by
  intro slot label record tally
  rw [value_eq_physical_paths N cell slot tags x (fun _ => pos) values (fun _ => valid),Finset.sum_filter]
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) ?_
  intro a _
  by_cases hz : record a = 0
  · simp only [hz,ne_self_iff_false,ite_false]
    exact congrArg (interpret values) hz
  · rw [ite_eq_left hz]
    exact interpret_path_tally slot tags x (fun _ => pos) words label
      (greedyOwner r b s label recv dataWidth a.2.2.2.1) values a hz

end Network
end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupNativeRoom
section
/-! # The one-epoch team bound on the native output array

Equation (8.1) bounds the total shared widths. A fixed packet has a bounded
ratio of shared to raw width, and the balanced cell labels bound all incoming
data for each symbol. Together these give the constants on page 30 for every
word written by the verified team assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical VPVNP VPVNP.MotifBase Finset

variable {l : Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
variable {recv : A → Fin l.cells} {w : A → ℕ}

/-- The total physical load in rational word units, using the exact lengths
in a passing declaration. -/
theorem sum_jointCost_le (s : ℕ) (select : Packet n l.groups blocks → Selector n K h)
    (pass : passesLengths b s select D) :
    (∑ u, jointCost blocks b K h D label recv w u) ≤
      2*(cutWidth b s select (chosen b s select) +
        Fintype.card (Packet n l.groups blocks)*MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℕ) +
      (∑ a, w a : ℕ) + 2*(padded n l.groups blocks (h*b) : ℚ)/1000000 := by
  have raw : ((∑ u : Fin l.groups, groupRaw (blocks*(h*b)) D.1 u : ℕ) : ℚ) ≤
      2*(padded n l.groups blocks (h*b) : ℚ) := by
    unfold padded
    exact_mod_cast SharedRows.sum_groupRaw_le (d := l.groups) (blocks*(h*b)) D.1
  have eq : (∑ u, jointCost blocks b K h D label recv w u) =
      ((∑ u, incidentWidth blocks K h D u : ℕ) : ℚ) + (∑ u, incomingWidth label recv w D.1 u : ℕ) +
        ((∑ u : Fin l.groups, groupRaw (blocks*(h*b)) D.1 u : ℕ) : ℚ)/1000000 := by
    simp [jointCost,sum_add_distrib,sum_div]
  rw [eq,sum_incidentWidth b s select D pass,sum_incomingWidth]
  push_cast
  have h := div_le_div_of_nonneg_right raw (by norm_num : (0 : ℚ) ≤ 1000000)
  push_cast at h
  linarith only [h]

/-- The verified physical cut of this declaration bounds the total group load. -/
theorem sum_jointCost_le_cut (s : ℕ) (select : Packet n l.groups blocks → Selector n K h)
    (pass : passesLengths b s select D) (volume : ℕ) (η : ℝ)
    (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (dir : (cutWidth b s select (chosen b s select) : ℝ) +
      ∑ _p : Packet n l.groups blocks, (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
      padded n l.groups blocks (h*b) * (2/Real.sqrt (n+1)+(n+1)/l.groups+η))
    (groupRoom : (n+1 : ℝ)/l.groups ≤ 1/10^6)
    (paddingRoom : padded n l.groups blocks (h*b) ≤ 5*volume)
    (dataRoom : 4096*(∑ a, w a) ≤ volume) :
    (∑ u, jointCost blocks b K h D label recv w u) ≤ (volume : ℚ)/1024 := by
  let W : ℝ := volume
  let P : ℝ := padded n l.groups blocks (h*b)
  have posW : 0 ≤ W := by dsimp [W]; positivity
  have hP : P ≤ 5*W := by dsimp only [P,W]; exact_mod_cast paddingRoom
  have hdata : ((∑ a, w a : ℕ) : ℝ) ≤ W/4096 := by
    have := Nat.cast_le (α := ℝ).mpr dataRoom
    dsimp only [W]
    push_cast at this ⊢
    linarith
  simp only [sum_const,card_univ,nsmul_eq_mul] at dir
  have rate : 2/Real.sqrt (n+1)+(n+1)/l.groups+η ≤ (2 : ℝ)/10^6 := by linarith
  have dtotal : ((cutWidth b s select (chosen b s select) +
        Fintype.card (Packet n l.groups blocks)*MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℕ) : ℝ) ≤
      (5*W)*((2 : ℝ)/10^6) := by
    push_cast
    exact dir.trans ((mul_le_mul_of_nonneg_left rate (show 0 ≤ P by dsimp [P]; positivity)).trans
      (mul_le_mul_of_nonneg_right hP (by norm_num)))
  apply Rat.cast_le (K := ℝ) |>.mp
  have he := Rat.cast_le (K := ℝ) |>.mpr (sum_jointCost_le (label := label) (recv := recv) (w := w) s select pass)
  push_cast at he dtotal ⊢
  dsimp only [P,W] at hdata hP posW dtotal
  push_cast at hdata
  linarith only [he,hdata,hP,posW,dtotal]

/-- The aggregate bound only depends on the verified row declaration and physical
widths, so it can be established before allocating or running the team passes. -/
theorem sum_jointCost_le_volume (s : ℕ) (select : Packet n l.groups blocks → Selector n K h)
    (pass : passesLengths b s select D) (volume : ℕ) (hd : 0 < l.groups) (η : ℝ) (hη : 0 ≤ η)
    (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (width : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
      2*2^n*Real.sqrt (n+1)*(h*b : ℕ))
    (selector : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η*(h*b : ℕ))
    (groupRoom : (n+1 : ℝ)/l.groups ≤ 1/10^6)
    (paddingRoom : padded n l.groups blocks (h*b) ≤ 5*volume)
    (dataRoom : 4096*(∑ a, w a) ≤ volume) :
    (∑ u, jointCost blocks b K h D label recv w u) ≤ (volume : ℚ)/1024 :=
  sum_jointCost_le_cut s select pass volume η fixed (chosen_coordinate_budget b s select hd hη width selector)
    groupRoom paddingRoom dataRoom

/-- One symbol's incident, delivered and padded widths fit a single team
charge before any native schedule has been executed. -/
theorem jointCost_le_symbol_budget (s : ℕ)
    (select : Packet n l.groups blocks → Selector n K h) (pass : passesLengths b s select D)
    (X R M : ℕ) (hM : 1 ≤ M) (hd : 0 < l.groups)
    (packet : h*s + MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h ≤ M*(2^n*(h*b)))
    (balanced : ∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
      4*((X*(R+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ))
    (localRoom : 1024*(10*(M+1)+4)*(R+1) ≤ l.groups)
    (paddingRoom : padded n l.groups blocks (h*b) ≤ 5*(X*(R+1)))
    (u : Fin l.groups) : jointCost blocks b K h D label recv w u ≤ (X : ℚ)/1024 := by
  let W : ℝ := (X*(R+1) : ℕ)
  let P : ℝ := padded n l.groups blocks (h*b)
  have hP : P ≤ 5*W := by dsimp only [P,W]; exact_mod_cast paddingRoom
  apply Rat.cast_le (K := ℝ) |>.mp
  have hd' : 0 < (l.groups : ℝ) := by exact_mod_cast hd
  have hr : (groupRaw (blocks*(h*b)) D.1 u : ℝ) ≤ 2*P/l.groups := by
    apply (le_div_iff₀ hd').mpr
    dsimp only [P,padded]
    exact_mod_cast groupRaw_le (blocks*(h*b)) D.1 u
  have hi : (incidentWidth blocks K h D u : ℝ) ≤ M*(groupRaw (blocks*(h*b)) D.1 u : ℝ) := by
    exact_mod_cast incidentWidth_le_raw b s select D pass u M hM packet
  have hinc := incomingWidth_le label recv w D.1 u W balanced
  have raw : (groupRaw (blocks*(h*b)) D.1 u : ℝ) ≤ 10*W/l.groups := hr.trans
    (div_le_div_of_nonneg_right (by linarith) hd'.le)
  have rough := mul_le_mul_of_nonneg_left raw (show (0 : ℝ) ≤ M by positivity)
  have charge : (jointCost blocks b K h D label recv w u : ℝ) ≤ (10*(M+1)+4)*W/l.groups := by
    rw [jointCost]
    push_cast
    have hrpos : 0 ≤ (groupRaw (blocks*(h*b)) D.1 u : ℝ) := by positivity
    calc
      _ ≤ M*(10*W/l.groups) + 4*W/l.groups + 10*W/l.groups := by
        linarith only [hi,hinc,rough,raw,hrpos]
      _ = _ := by ring
  have cap : (10*(M+1)+4)*W/l.groups ≤ (X : ℝ)/1024 := by
    apply (div_le_iff₀ hd').mpr
    have room : 1024*(10*((M : ℝ)+1)+4)*(R+1) ≤ l.groups := by exact_mod_cast localRoom
    have := mul_le_mul_of_nonneg_left room (show (0 : ℝ) ≤ X by positivity)
    dsimp only [W]; push_cast
    nlinarith only [this]
  push_cast
  exact charge.trans cap

/-- The native schedule at the verified cut fits the total and per-team exterior budgets. -/
theorem ScheduleResult.team_le_exterior_of_cut (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w)
    (s : ℕ) (select : Packet n l.groups blocks → Selector n K h) (pass : passesLengths b s select D)
    (X M : ℕ) (hM : 1 ≤ M) (hd : 0 < l.groups) (η : ℝ)
    (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (packet : h*s + MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h ≤ M*(2^n*(h*b)))
    (dir : (cutWidth b s select (chosen b s select) : ℝ) +
      ∑ _p : Packet n l.groups blocks, (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
      padded n l.groups blocks (h*b) * (2/Real.sqrt (n+1)+(n+1)/l.groups+η))
    (balanced : ∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
      4*((X*(teams.r+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ))
    (groupRoom : (n+1 : ℝ)/l.groups ≤ 1/10^6)
    (localRoom : 1024*(10*(M+1)+4)*(teams.r+1) ≤ l.groups)
    (paddingRoom : padded n l.groups blocks (h*b) ≤ 5*(X*(teams.r+1)))
    (dataRoom : 4096*(∑ a, w a) ≤ X*(teams.r+1)) :
    (∑ u, jointCost blocks b K h D label recv w u) ≤ ((X*(teams.r+1) : ℕ) : ℚ)/1024 ∧
      ∀ j : Fin (teams.r+1), TeamNative.unscale (mem (teams.totals+j.val)) ≤ (X : ℚ)/256 := by
  have total := sum_jointCost_le_cut (label := label) (recv := recv) s select pass
    (X*(teams.r+1)) η fixed dir groupRoom paddingRoom dataRoom
  refine ⟨total,fun j => ?_⟩
  have maxGroup := jointCost_le_symbol_budget s select pass X teams.r M hM hd packet balanced localRoom paddingRoom
  have team := result.team_physical_le image ((X : ℚ)/1024) (by positivity) maxGroup j
  have hR : 0 < (teams.r : ℚ)+1 := by positivity
  have mean : (∑ u, jointCost blocks b K h D label recv w u)/(teams.r+1) ≤ (X : ℚ)/1024 := by
    apply (div_le_iff₀ hR).mpr
    push_cast at total
    linarith only [total]
  linarith only [team,mean,show (0 : ℚ) ≤ X by positivity]

/-- From the actual packet identity estimates and the balancing and padding
budgets, all native group words together use at most `X₀R/1024` units. Each
native team word uses at most `X₀/256` units. -/
theorem ScheduleResult.team_le_exterior (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w)
    (s : ℕ) (select : Packet n l.groups blocks → Selector n K h) (pass : passesLengths b s select D)
    (X M : ℕ) (hM : 1 ≤ M) (hd : 0 < l.groups) (η : ℝ) (hη : 0 ≤ η)
    (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (packet : h*s + MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h ≤ M*(2^n*(h*b)))
    (width : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
      2*2^n*Real.sqrt (n+1)*(h*b : ℕ))
    (selector : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η*(h*b : ℕ))
    (balanced : ∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
      4*((X*(teams.r+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ))
    (groupRoom : (n+1 : ℝ)/l.groups ≤ 1/10^6)
    (localRoom : 1024*(10*(M+1)+4)*(teams.r+1) ≤ l.groups)
    (paddingRoom : padded n l.groups blocks (h*b) ≤ 5*(X*(teams.r+1)))
    (dataRoom : 4096*(∑ a, w a) ≤ X*(teams.r+1)) :
    (∑ u, jointCost blocks b K h D label recv w u) ≤ ((X*(teams.r+1) : ℕ) : ℚ)/1024 ∧
      ∀ j : Fin (teams.r+1), TeamNative.unscale (mem (teams.totals+j.val)) ≤ (X : ℚ)/256 :=
  result.team_le_exterior_of_cut image s select pass X M hM hd η fixed packet
    (chosen_coordinate_budget b s select hd hη width selector) balanced groupRoom localRoom paddingRoom dataRoom

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupWeightCheckedSchedule
section
/-! # Checked native group schedules and their exact aggregate load -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem loads_sum (r : ℕ) (ws : ℕ → ℕ) (k : ℕ) :
    (∑ j, TeamNative.loads r ws k j) = ∑ i ∈ Finset.range k, ws i := by
  induction k with
  | zero => simp [TeamNative.loads]
  | succ k ih =>
    let j := TeamNative.owner r ws k
    let x := TeamNative.loads r ws k
    change (∑ i, Function.update x j (x j + ws k) i) = _
    rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
      Finset.sum_range_succ, ← ih]
    have h := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)
    change x j + ws k + ∑ u ∈ Finset.univ.erase j, x u = (∑ u, x u)+ws k
    omega

/-- The sum of the actual team-total words counts every group charge exactly once. -/
theorem ScheduleResult.aggregate {l : Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    (result : ScheduleResult l teams orig mem) :
    (∑ i ∈ Finset.range (teams.r+1), mem (teams.totals+i)) =
      ∑ i ∈ Finset.range l.groups, l.weight orig i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [result.totals, loads_sum]

/-- Aggregate physical cost represented by the written team totals. -/
theorem ScheduleResult.aggregate_physical {l : Layout} {teams : TeamNative.Layout}
    {orig mem : ℕ → ℕ} {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
    {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {w : A → ℕ} (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w) :
    TeamNative.unscale (∑ i ∈ Finset.range (teams.r+1), mem (teams.totals+i)) =
      ∑ s, jointCost blocks b K h D label recv w s := by
  rw [result.aggregate,← Fin.sum_univ_eq_sum_range,TeamNative.unscale,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  simpa [TeamNative.unscale, result.weights s.val s.isLt] using result.weight_physical image s

/-- The paper's physical aggregate and team bounds make the exact native
capacity predicates true on the output memory of an authentic schedule. -/
theorem ScheduleResult.passes_of_physical {l : Layout} {teams : TeamNative.Layout}
    {orig mem : ℕ → ℕ} {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
    {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {w : A → ℕ} (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w) (X : ℕ)
    (caps : (∑ u, jointCost blocks b K h D label recv w u) ≤ ((X*(teams.r+1) : ℕ) : ℚ)/1024 ∧
      ∀ j : Fin (teams.r+1), TeamNative.unscale (mem (teams.totals+j.val)) ≤ (X : ℚ)/256) :
    (TeamBudget.Layout.mk (teams.r+1) X teams.totals).Passes mem := by
  rw [TeamBudget.Layout.passes_iff_rational]
  refine ⟨fun i hi => caps.2 ⟨i,hi⟩,?_⟩
  change TeamNative.unscale (∑ i ∈ Finset.range (teams.r+1), mem (teams.totals+i)) ≤ _
  rw [result.aggregate_physical image]
  simpa only [Nat.cast_mul] using caps.1

/-- Actual histogram and group assignment followed by the two independent capacity checks. -/
def checkedSchedule : Code := schedule.seq TeamBudget.check

/-- The native checks on the physical arrays agree with the mathematical group weights. -/
theorem ScheduleResult.passes_iff {l : Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    (result : ScheduleResult l teams orig mem) (X₀ : ℕ) :
    let budget : TeamBudget.Layout := ⟨teams.r+1,X₀,teams.totals⟩
    budget.Passes mem ↔
      (∀ j, TeamNative.loads teams.r (l.weight orig) l.groups j ≤ budget.teamLimit) ∧
        (∑ i ∈ Finset.range l.groups, l.weight orig i) ≤ budget.totalLimit := by
  dsimp only [TeamBudget.Layout.Passes, TeamBudget.Layout.prefix]
  rw [result.aggregate]
  apply and_congr_left
  intro _
  exact ⟨fun h j => result.totals j ▸ h j.val j.isLt, fun h i hi => result.totals ⟨i,hi⟩ ▸ h ⟨i,hi⟩⟩

/-- From the verified schedule execution, the physical capacity test returns
exactly when the computed allocation obeys the per-team and aggregate bounds. -/
theorem checked_test {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (teams : TeamNative.Layout) (s : Bank w) (m : Memory w) (X₀ : ℕ)
    (hs : BoundedRun pub macros schedule s m (ticks l+TeamNative.assignmentTicks teams)
      (fun z => ScheduleResult l teams (readings m) z.mem))
    (budget : TeamBudget.Layout) (hb : budget = ⟨teams.r+1,X₀,teams.totals⟩)
    (fields : budget.Fields (readings pub 0) (readings m)) (fit : budget.Fits (readings pub 0) w)
    (separate : ∀ f ∈ ([1,31,76] : List ℕ),
      (∀ i < l.groups, readings pub 0+f ≠ l.weights+i) ∧
      (∀ j : Fin (teams.r+1), readings pub 0+f ≠ teams.totals+j.val) ∧
      (∀ i < l.groups, readings pub 0+f ≠ teams.owners+i)) :
    TestRun pub macros checkedSchedule s m
      (ticks l+TeamNative.assignmentTicks teams+(TeamBudget.setup.slots+budget.teams*(TeamBudget.row.slots+1)+1))
      ((∀ j, TeamNative.loads teams.r (l.weight (readings m)) l.groups j ≤ budget.teamLimit) ∧
        (∑ i ∈ Finset.range l.groups, l.weight (readings m) i) ≤ budget.totalLimit)
      (fun z => ScheduleResult l teams (readings m) z.mem) := by
  subst budget
  let cap : TeamBudget.Layout := ⟨teams.r+1,X₀,teams.totals⟩
  let ok := (∀ j, TeamNative.loads teams.r (l.weight (readings m)) l.groups j ≤ cap.teamLimit) ∧
    (∑ i ∈ Finset.range l.groups, l.weight (readings m) i) ≤ cap.totalLimit
  have stage (u : Bank w) (mu : Memory w) (hr : ScheduleResult l teams (readings m) (readings mu)) :
      TestRun pub macros TeamBudget.check u mu
        (TeamBudget.setup.slots+cap.teams*(TeamBudget.row.slots+1)+1) ok
        (fun z => ScheduleResult l teams (readings m) z.mem) := by
    have keep (f : ℕ) (hf : f ∈ ([1,31,76] : List ℕ)) :
        readings mu (readings pub 0+f) = readings m (readings pub 0+f) :=
      hr.other _ (separate f hf).1 (separate f hf).2.1 (separate f hf).2.2
    have fs : cap.Fields (readings pub 0) (readings mu) :=
      ⟨(keep 1 (by decide)).trans fields.teams,
       (keep 31 (by decide)).trans fields.X₀,(keep 76 (by decide)).trans fields.totals⟩
    apply (TeamBudget.check_test pub macros cap u mu fs fit).mono le_rfl (hr.passes_iff X₀)
    intro z hz
    rw [hz]
    exact hr
  exact ((hs.asTest schedule_deterministic).seq stage).mono le_rfl (Iff.of_eq (true_and ok)) (fun _ h => h)

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACellBankPhysical
section
/-! # The two-word receiving-cell directory realizes the physical team assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellBanks

open VPVNP.BurstRAM BorderVNP.Cube
open BorderVNP.Cube.GroupWeights

variable {l : Layout} {g : GroupWeights.Layout} {teams : TeamNative.Layout}
variable {old after : ℕ → ℕ} {n blocks b K h : ℕ} {D : Physical.LengthDeclaration n g.groups}
variable {label : Fin g.cells → Cube.Label (n+1) g.groups}
variable {A : Type*} [Fintype A] {recv : A → Fin g.cells} {width : A → ℕ}

/-- The bank installer consumes the actual label and owner arrays. The
three output banks of the preceding team schedule lie after the label array. -/
structure ScheduleLayout (l : Layout) (g : GroupWeights.Layout) (teams : TeamNative.Layout) : Prop where
  /-- Both passes enumerate exactly the same cells. -/
  cells : l.cells=g.cells
  /-- Both use the same coordinate alphabet. -/
  groups : l.groups=g.groups
  /-- The label word addresses agree. -/
  labels : l.labels=g.labels
  /-- The chosen positional factor agrees. -/
  place : l.place=g.place
  /-- The group-owner address is the schedule's actual output. -/
  owners : l.owners=teams.owners
  /-- All computed group weights follow the immutable labels. -/
  weightSep : g.labels+g.cells ≤ g.weights
  /-- The team totals follow the immutable labels. -/
  totalSep : g.labels+g.cells ≤ teams.totals
  /-- The emitted owners follow the immutable labels. -/
  ownerSep : g.labels+g.cells ≤ teams.owners

/-- The owner lookup in the new directory is the greedy owner of the actual
chosen digit of this cell's geometric label. -/
theorem ScheduleLayout.cell_owner (layout : ScheduleLayout l g teams)
    (res : ScheduleResult g teams old after) (image : PhysicalImage g old blocks b K h D label recv width)
    (c : Fin g.cells) :
    l.owner after c.val = (TeamNative.owner teams.r (g.weight old) (label c D.1).val).val := by
  have preserve : after (g.labels+c.val) = old (g.labels+c.val) := by
    apply res.other
    · intro t _; have := layout.weightSep; have := c.isLt; omega
    · intro t; have := layout.totalSep; have := c.isLt; omega
    · intro t _; have := layout.ownerSep; have := c.isLt; omega
  have digit : l.group after c.val = (label c D.1).val := by
    rw [Layout.group,layout.labels,layout.groups,layout.place,preserve]
    exact image.symbol_eq c
  rw [Layout.owner,layout.owners,digit]
  exact res.owners _ (label c D.1).isLt

/-- In rational units this is the first least-loaded team after all symbols
preceding the cell's chosen symbol have been assigned. -/
theorem ScheduleLayout.rational_owner (layout : ScheduleLayout l g teams)
    (res : ScheduleResult g teams old after) (image : PhysicalImage g old blocks b K h D label recv width)
    (c : Fin g.cells) :
    let t := label c D.1
    let prior := (List.finRange t.val).map (fun j ↦ jointCost blocks b K h D label recv width
      ⟨j.val, j.isLt.trans t.isLt⟩)
    l.owner after c.val = (firstMinimum (assignGroups prior (fun _ : Fin (teams.r+1) ↦ 0))).val := by
  intro t prior
  have he : ((List.range t.val).map (fun j ↦ TeamNative.unscale (g.weight old j))) = prior := by
    apply List.ext_getElem (by simp [prior])
    intro j hj hj'
    have hjt : j<t.val := by simpa using hj
    have h : TeamNative.unscale (g.weight old j) = jointCost blocks b K h D label recv width
        ⟨j,hjt.trans t.isLt⟩ := by
      rw [← res.weights j (hjt.trans t.isLt)]
      exact res.weight_physical image ⟨j,hjt.trans t.isLt⟩
    simpa only [prior,List.getElem_map,List.getElem_range,List.getElem_finRange,Fin.val_cast] using h
  rw [layout.cell_owner res image c, TeamNative.owner,← he,← TeamNative.loads_unscale,
    TeamNative.firstMinimum_unscale]

/-- The actual register-machine loop publishes the correct first-minimum
owner and the true absolute input-bank address for every cell. -/
theorem install_physical {W : ℕ} (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8)
    (s : Bank W) (m : Memory W) (frame : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (fit : l.Fits W) (layout : ScheduleLayout l g teams)
    (res : ScheduleResult g teams old (readings m)) (image : PhysicalImage g old blocks b K h D label recv width) :
    BoundedRun pub mac install s m (setup.slots+l.cells*15+1) (fun z ↦
      z.mem=l.written (readings m) l.cells ∧ ∀ c : Fin g.cells,
        z.mem (l.dest+2*c.val)=(TeamNative.owner teams.r (g.weight old) (label c D.1).val).val ∧
        z.mem (l.dest+2*c.val+1)=l.bank c.val) := by
  apply (install_run pub mac l s m frame fields fit).mono le_rfl
  intro z hz
  refine ⟨hz,?_⟩
  intro c
  rw [hz]
  have r := l.written_at (readings m) (i:=l.cells) (c:=c.val) (by rw [layout.cells]; exact c.isLt)
  exact ⟨r.1.trans (layout.cell_owner res image c),r.2⟩

end RoutingISA.CellBanks

end BorderVNP
end Computability
end OAI
end
