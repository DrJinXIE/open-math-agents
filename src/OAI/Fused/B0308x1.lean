-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0299x6
import OAI.Fused.B0223
import OAI.Fused.B0280x3
import OAI.Computability.BorderVNP.CubeTeamRowClock
import OAI.Fused.B0268x0
import OAI.Fused.B0283x0
import OAI.Fused.B0107x0
import OAI.Fused.B0296
import OAI.Fused.B0076x4
import OAI.Computability.BorderVNP.TransmissionReferencePacket
import OAI.Fused.B0226x0
import OAI.Fused.B0211
import OAI.Fused.B0297x0
import Mathlib.Data.List.NodupEquivFin

-- SOURCE OAI.Computability.BorderVNP.CubeGroupNativeCheckedRun
section
/-! # Clocked accepting execution of the native group allocation and capacity check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical RoutingISA TeamScales Filter VPVNP.BurstRAM

/-- The word and frame premises of the actual three passes: histogram, greedy
assignment, and the guard over the resulting team totals. -/
structure CheckedFrame (l : Layout) (t : TeamNative.Layout) (orig : ℕ → ℕ) (wordWidth X : ℕ) : Prop where
  /-- The histogram reads its real frame and does representable arithmetic. -/
  fields : l.Fields orig
  setup : l.SetupRoom wordWidth
  fits : l.Fits wordWidth orig
  /-- Allocation and frame read by the greedy traversal. -/
  allocated : t.Allocated wordWidth
  frameFit : l.frame+77 < 2^wordWidth
  frame : t.Frame l.frame orig
  groups : t.groups = l.groups
  weights : t.weights = l.weights
  keepAssign : ∀ f ∈ ([1,74,75,76,77] : List ℕ), ∀ i < l.groups, l.frame+f ≠ l.weights+i
  /-- Native budget fields and limit calculations fit before scanning the totals. -/
  budgetFields : (⟨t.r+1,X,t.totals⟩ : TeamBudget.Layout).Fields l.frame orig
  budgetFits : (⟨t.r+1,X,t.totals⟩ : TeamBudget.Layout).Fits l.frame wordWidth
  keepBudget : ∀ f ∈ ([1,31,76] : List ℕ),
    (∀ i < l.groups, l.frame+f ≠ l.weights+i) ∧
    (∀ j : Fin (t.r+1), l.frame+f ≠ t.totals+j.val) ∧
    (∀ i < l.groups, l.frame+f ≠ t.owners+i)

/-- The rational total bound implies word-safety of the aggregate histogram.
The guard's own scalar product must be representable before its division. -/
theorem histogram_sum_fits {l : Layout} {t : TeamNative.Layout} {orig : ℕ → ℕ} {wordWidth X : ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (image : PhysicalImage l orig blocks b K h D label recv w)
    (total : (∑ s, jointCost blocks b K h D label recv w s) ≤ ((X*(t.r+1) : ℕ) : ℚ)/1024)
    (fit : (⟨t.r+1,X,t.totals⟩ : TeamBudget.Layout).Fits l.frame wordWidth) :
    ∑ i ∈ Finset.range l.groups, l.weight orig i < 2^wordWidth := by
  let cap : TeamBudget.Layout := ⟨t.r+1,X,t.totals⟩
  let mass := ∑ i ∈ Finset.range l.groups, l.weight orig i
  have eq : TeamNative.unscale mass = ∑ s, jointCost blocks b K h D label recv w s := by
    simp only [mass,← Fin.sum_univ_eq_sum_range,TeamNative.unscale,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    change TeamNative.unscale (l.weight orig s.val) = _
    rw [image.weight_eq,TeamNative.unscale_scaledWeight]
    rfl
  have bounded : mass ≤ cap.totalLimit := (cap.le_totalLimit mass).mpr (by
    rw [eq]
    simpa only [cap,Nat.cast_mul] using total)
  exact bounded.trans_lt ((Nat.div_le_self ..).trans_lt fit.allScaled)

/-- End-to-end positive execution, with all writes and the cost of the final
memory-preserving test. -/
theorem checked_run_of_capacity {wordWidth : ℕ} (pub : Arg → Word wordWidth)
    (mac : TeamOpcode.Macros wordWidth 8) (regs : Bank wordWidth) (m : Memory wordWidth)
    (l : Layout) (t : TeamNative.Layout) (X : ℕ) (base : readings pub 0 = l.frame)
    (setup : CheckedFrame l t (readings m) wordWidth X)
    (sumFits : ∑ i ∈ Finset.range l.groups, l.weight (readings m) i < 2^wordWidth)
    (capacity : ∀ next, ScheduleResult l t (readings m) next →
      (⟨t.r+1,X,t.totals⟩ : TeamBudget.Layout).Passes next) :
    BoundedRun pub mac checkedSchedule regs m
      (ticks l+TeamNative.assignmentTicks t + (TeamBudget.setup.slots+(t.r+1)*(TeamBudget.row.slots+1)+1))
      (fun z => ScheduleResult l t (readings m) z.mem) := by
  let budget : TeamBudget.Layout := ⟨t.r+1,X,t.totals⟩
  have first := run_schedule pub mac l t regs m base setup.fields setup.setup setup.fits setup.allocated
    setup.frameFit setup.frame setup.groups setup.weights setup.keepAssign sumFits
  have test := checked_test pub mac l t regs m X first budget rfl
    (base ▸ setup.budgetFields) (base ▸ setup.budgetFits) (base ▸ setup.keepBudget)
  obtain ⟨_,_,mt,_,_,result⟩ := first
  exact test.complete ((result.passes_iff X).mp (capacity (readings mt) result))

universe u v

/-- Fix a genuine cube format. On each passing declaration at every sufficiently
large processor length, the actual public group schedule executes and accepts.
The threshold precedes the choice of team size, delivery type, layout and state. -/
theorem PacketFormat.eventually_checked_run {F : Type u} [Field F] {n : ℕ} {η α ξ : ℝ}
    (p : PacketFormat F n η) (hη : 0 < η) (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(n+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r wordWidth : ℕ) (l : Layout) (t : TeamNative.Layout) (blocks : ℕ)
      (pub : Arg → Word wordWidth) (mac : TeamOpcode.Macros wordWidth 8) (regs : Bank wordWidth) (m : Memory wordWidth)
      (A : Type v) [Fintype A] (D : LengthDeclaration n l.groups) (select : Packet n l.groups blocks → Selector n p.K p.h)
      (label : Fin l.cells → Label (n+1) l.groups) (recv : A → Fin l.cells) (w : A → ℕ),
      1 ≤ r → (t.r+1 : ℝ) ≤ (k : ℝ)^(2*α) → l.groups = alphabet α k →
      blocks = blocksFor (exterior ξ r k*(t.r+1) : ℕ) (p.h*p.b) (l.groups^(n+1)) →
      readings pub 0 = l.frame → CheckedFrame l t (readings m) wordWidth (exterior ξ r k) →
      PhysicalImage l (readings m) blocks p.b p.K p.h D label recv w → passesLengths p.b p.s select D →
      (∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
        4*((exterior ξ r k*(t.r+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ)) →
      (∑ a, w a) ≤ 3*(t.r+1)*r*literal α k →
      BoundedRun pub mac checkedSchedule regs m
        (ticks l+TeamNative.assignmentTicks t + (TeamBudget.setup.slots+(t.r+1)*(TeamBudget.row.slots+1)+1))
        (fun z => ScheduleResult l t (readings m) z.mem) := by
  have gap : 8*α*((n+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using hgap
  filter_upwards [p.eventually_budget_passes hη fixed hα hξ hgap,
    eventually_group_charge_room hα hξ (n+1) (p.h*p.b) p.expansion p.blockPositive gap] with k cap room
  intro r wordWidth l t blocks pub mac regs m A _ D select label recv w hr hR groups blockCount base frame
    image pass balanced volume
  obtain ⟨small,_,pad,data⟩ := room r (t.r+1) hr (by omega) (by exact_mod_cast hR)
  rw [← groups] at small pad
  rw [← blockCount] at pad
  have total := sum_jointCost_le_volume (label := label) (recv := recv) p.s select pass
    (exterior ξ r k*(t.r+1)) frame.fits.positive η hη.le fixed p.width p.selector
    (by simpa only [Nat.cast_add,Nat.cast_one] using small) pad (data _ volume)
  apply checked_run_of_capacity pub mac regs m l t (exterior ξ r k) base frame
    (histogram_sum_fits image total frame.budgetFits)
  exact fun next result => cap r l t blocks (readings m) next A D select label recv w hr hR groups blockCount
    result image pass balanced volume

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeBudget
section
/-! # The finite evaluator's capacity guard for its selected cube

The cube used by the field evaluator supplies the physical cut inequality for
every passing selector assignment. That inequality controls the actual team
weights written by its own verified grouping schedule.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.FixedCube

open Cube Cube.Physical Cube.GroupWeights VPVNP TeamScales Filter
open scoped BigOperators

universe u v

variable {F : Type u} [Field F] (cube : FixedCube F)

/-- The dimension encoded as a power of two has exactly the scale used by the
physical minimum-cut and group-weight estimates. -/
theorem scale_sqrt : 100*(2/Real.sqrt (cube.pred+1)+cube.tolerance) < 1/10^6 := by
  have dim : (cube.pred : ℝ)+1=(2 : ℝ)^cube.power := by exact_mod_cast cube.dimension
  rw [dim,Real.sqrt_eq_rpow,div_eq_mul_inv,← Real.rpow_neg (by positivity),
    show -(1/(2:ℝ)) = -1/2 by ring]
  exact cube.scale

/-- At every sufficiently large length the actual native capacity guard passes
on the physical schedule of this same fixed cube and its true declaration. -/
theorem eventually_budget_passes {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < α/3)
    (hgap : 8*α*(cube.pred+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r : ℕ) (l : Layout) (teams : TeamNative.Layout) (blocks : ℕ)
      (orig mem : ℕ → ℕ) (A : Type v) [Fintype A] (D : LengthDeclaration cube.pred l.groups)
      (select : Packet cube.pred l.groups blocks → Selector cube.pred cube.copies cube.h)
      (label : Fin l.cells → Label (cube.pred+1) l.groups) (recv : A → Fin l.cells) (w : A → ℕ),
      1 ≤ r → (teams.r+1 : ℝ) ≤ (k : ℝ)^(2*α) → l.groups = alphabet α k →
      blocks = blocksFor (exterior ξ r k*(teams.r+1) : ℕ) (cube.h*cube.b) (l.groups^(cube.pred+1)) →
      ScheduleResult l teams orig mem → PhysicalImage l orig blocks cube.b cube.copies cube.h D label recv w →
      passesLengths cube.b cube.width select D →
      (∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
        4*((exterior ξ r k*(teams.r+1) : ℕ) : ℝ)/((l.groups^(cube.pred+1) : ℕ) : ℝ)) →
      (∑ a, w a) ≤ 3*(teams.r+1)*r*literal α k →
      (⟨teams.r+1,exterior ξ r k,teams.totals⟩ : TeamBudget.Layout).Passes mem := by
  let M := cube.h*cube.width+MotifWidths.selectorBits cube.copies (Fintype.card (Edge (cube.pred+1))) cube.h+1
  have gap : 8*α*((cube.pred+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using hgap
  filter_upwards [eventually_group_charge_room hα hξ (cube.pred+1) (cube.h*cube.b) M cube.block_pos gap,
    eventually_ge_atTop 1] with k room hk
  intro r l teams blocks orig mem A _ D select label recv w hr hR groups blockCount result image pass balanced data
  obtain ⟨small,localCap,pad,dataCap⟩ := room r (teams.r+1) hr (by omega) (by exact_mod_cast hR)
  rw [← groups] at small localCap pad
  rw [← blockCount] at pad
  have hd : 0 < l.groups := groups ▸ Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)
  have mult : M ≤ M*(2^cube.pred*(cube.h*cube.b)) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) cube.block_pos)
  exact result.passes_of_physical image _ (result.team_le_exterior_of_cut image cube.width select pass
    (exterior ξ r k) M (Nat.succ_pos _) hd cube.tolerance cube.scale_sqrt
    ((Nat.le_succ _).trans mult) (cube.cost _ _ hd select) balanced
    (by simpa only [Nat.cast_add,Nat.cast_one] using small) localCap pad (dataCap _ data))

end Diagonal.FixedCube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteIncidentLoad
section
/-! # Charging the complete physical exterior incidence to the native team limit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA Finset Filter VPVNP.BurstRAM

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
variable {a blocks b K h : ℕ} {decl : LengthDeclaration a l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (a+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}

/-- Every shared width and every delivery into a group's cell is charged in full
to the actual team holding that group. The raw-wire contribution of the schedule
can only increase its stored load. -/
theorem charge_le_stored (sched : GroupWeights.ScheduleResult l teams orig assigned)
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (group : Fin l.groups → Fin (teams.r+1)) (owners : ∀ x : Fin l.groups, assigned (teams.owners+x.val) = (group x).val)
    (team : Fin (teams.r+1)) :
    1000000*(∑ x : Fin l.groups, if group x = team then
      SharedRows.incident blocks K h decl x + incomingWidth label recv width decl.1 x else 0) ≤
      assigned (teams.totals+team.val) := by
  rw [Finset.mul_sum,TeamRowClock.stored_team_eq sched team]
  apply Finset.sum_le_sum
  intro x _
  simp only [owners,Fin.val_inj,sched.weights x.val x.isLt,image.weight_eq,GroupWeights.incidentWidth_eq_strict]
  by_cases e : group x = team <;> simp [e,TeamNative.scaledWeight]

/-- A passing native per-team limit bounds the sum of real incident shared and
incoming widths in ordinary (unscaled) bits, with the advertised integer rounding. -/
theorem charge_le_teamLimit (sched : GroupWeights.ScheduleResult l teams orig assigned)
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (group : Fin l.groups → Fin (teams.r+1)) (owners : ∀ x : Fin l.groups, assigned (teams.owners+x.val) = (group x).val)
    (team : Fin (teams.r+1)) (X : ℕ) (cap : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256) :
    (∑ x : Fin l.groups, if group x = team then
      SharedRows.incident blocks K h decl x + incomingWidth label recv width decl.1 x else 0) ≤ X/256 := by
  have charged := charge_le_stored sched image group owners team
  have lim := (TeamBudget.Layout.le_teamLimit ⟨teams.r+1,X,teams.totals⟩ _).mpr cap
  change assigned (teams.totals+team.val) ≤ 1000000*X/256 at lim
  omega

/-- A public ordering of the emitted data records preserves their full incoming
symbol sum, even when a delivery is split across processor boundaries. -/
theorem incoming_compact {A : Type*} [Fintype A] {n d : ℕ} {C : Type*}
    (data : List Packing.Directory.Row) (order : Fin data.length ≃ A) (label : C → Label (n+1) d)
    (recv : A → C) (width : A → ℕ) (sizes : ∀ j : Fin data.length, data[j.val].width = width (order j))
    (i : Fin (n+1)) (s : Fin d) :
    (∑ j : Fin data.length, if label (recv (order j)) i = s then data[j.val].width else 0) =
      incomingWidth label recv width i s := by
  simp_rw [sizes]
  exact order.sum_comp (fun x => if label (recv x) i = s then width x else 0)

/-- Capacity estimate for one length at the manuscript's rounded literal and link scales. -/
def FitsLinksAt (α ξ : ℝ) (n : ℕ) : Prop :=
    ∀ (tab : TableLayout) (row : ℕ → TableRow),
      (∀ i < tab.count, (row i).first < tab.teams ∧ (row i).second < tab.teams) →
      ∀ (hR : 2 < tab.teams) (f : BroadcastFrame), 1 ≤ f.processors →
      (tab.teams : ℝ) ≤ (n : ℝ)^(2*α) → (f.header : ℝ) ≤ f.processors*(n : ℝ)^(24/25 : ℝ) →
      f.link = TeamScales.link ξ tab.teams n →
      (∀ u : Fin tab.teams, (∑ i ∈ range tab.count, (row i).exteriorWidth u) ≤
        3*(f.processors*TeamScales.literal α n)+TeamScales.exterior ξ f.processors n/256) →
      ∀ u v, f.header + Routing.legLoad hR (tab.widthMatrix row) u v +
        Routing.legLoad hR (tab.widthMatrix row) v u ≤ f.capacity

/-- The paper's literal scale absorbs all three outgoing source fields of a team.
Together with the checked receiving/shared load this gives the actual two-hop
capacity on every unordered team block, uniformly after a single threshold. -/
theorem eventually_leg_capacity_of_incidence {α ξ : ℝ} (hξ : 0 ≤ ξ) (literalGap : ξ < α/3) (gap : ξ+2*α < 1/25) :
    ∀ᶠ n : ℕ in atTop, FitsLinksAt α ξ n := by
  filter_upwards [TeamScales.eventually_literals_le literalGap 768,eventually_table_leg_capacity hξ gap] with n source leg
  intro tab row labels hR f hp ht hh hl bounds
  apply leg tab row labels hR f hp ht hh hl
  intro u
  have bound := bounds u
  have sent := source f.processors
  rw [Nat.mul_assoc] at sent
  omega

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteHeaderCapacity
section
/-! # Capacity of the complete emitted common header

The native prefix consists of the branch bit, the reserved profile bits, the
upper-triangle cube declaration and the team subtotal fields. The actual
reader packet bounds its word width and the subtotal tail. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical TeamScales TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots Filter

private theorem unordered_le_square (d : ℕ) : Fintype.card (Sym2 (Fin d)) ≤ d^2 := by
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using
    Fintype.card_le_of_surjective (Sym2.mk (α := Fin d)).uncurry Sym2.mk_surjective

/-- Count the actual binary positions of the compact declaration using the
word width admitted by its native decoder. -/
theorem declaration_length_le_word (a d cap w : ℕ) (fit : cap < 2^w) :
    DeclarationBits.length a d cap ≤ Nat.clog 2 (a+1) + d^2*(a+1)*w := by
  have digit := Nat.clog_le_of_le_pow (show cap+1 ≤ 2^w from fit)
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_right _ (unordered_le_square d)) digit) _

/-- The exact common header used by evaluation, with an optional fixed zero tail. -/
def emittedHeader {a d cap teams dim reserve : ℕ} (profile : Fin reserve → Bool) (raw : Broadcast a d cap)
    (tally : ℕ) (claims : Fin teams → Fin dim → ℕ) (extra : ℕ) : List Bool :=
  JointHeader.padded (evaluation (List.ofFn profile ++ DeclarationBits.spelling raw) tally claims) extra

/-- All term-dependent bit values have the same declared physical width. -/
theorem emittedHeader_length {a d cap teams dim reserve : ℕ} (profile : Fin reserve → Bool)
    (raw : Broadcast a d cap) (tally : ℕ) (claims : Fin teams → Fin dim → ℕ) (extra : ℕ) :
    (emittedHeader profile raw tally claims extra).length =
      reserve + DeclarationBits.length a d cap + (1+teams*dim*tally+extra) := by
  simp only [emittedHeader,JointHeader.padded,List.length_append,List.length_replicate,evaluation_length,List.length_ofFn,DeclarationBits.spelling_length]
  omega

/-- The actual reference packet's bit allocation and subtotal-prefix estimate
also bound the machine word width, because the packet carries all extended
frame words. -/
theorem header_room_of_packet {w pin teams dim tally r rest : ℕ} (packet : ReferencePacket w pin)
    (room : packet.bits.length+rest+1+teams*(dim*tally) ≤ r) :
    w ≤ r ∧ 1+teams*dim*tally ≤ r := by
  have hw : w ≤ packet.bits.length := by
    rw [ReferencePacket.bits_length,ReferencePacket.offset]
    exact (Nat.le_mul_of_pos_right w (by omega)).trans (Nat.le_add_right _ _)
  rw [← Nat.mul_assoc] at room
  omega

/-- At each permitted length, the combined emitted bits fit the actual real
header budget for the links; the profile can use its full stated reservation. -/
def HeaderFitsAt (α : ℝ) (a n : ℕ) : Prop :=
  ∀ {r reserve teams dim tally extra w cap : ℕ}, 1 ≤ r →
    ((reserve+extra:ℕ):ℝ) ≤ r*(n:ℝ)^(19/20:ℝ) → cap < 2^w → w ≤ r → 1+teams*dim*tally ≤ r →
    ∀ (profile : Fin reserve → Bool) (raw : Broadcast a (alphabet α n) cap) (claims : Fin teams → Fin dim → ℕ),
      ((emittedHeader profile raw tally claims extra).length:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ)

/-- A single threshold accommodates every admitted profile, cube declaration
and subtotal choice. The alphabet is the one the native label scan uses. -/
theorem eventually_emitted_headers (a : ℕ) {α : ℝ} (pos : 0 < α) (small : 8*α ≤ 19/20) :
    ∀ᶠ n : ℕ in atTop, HeaderFitsAt α a n := by
  let C := Nat.clog 2 (a+1)+(a+1)+2
  filter_upwards [eventually_labelCount_power pos 1 2,
    TeamScales.eventually_rpow_gap (by norm_num : (19/20:ℝ) < 24/25) C,eventually_ge_atTop 1]
    with n labels gap hn
  intro r reserve teams dim tally extra w cap hr profileFit capFit word subtotal profile raw claims
  let M := (n:ℝ)^(19/20:ℝ)
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rr : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Mone : 1 ≤ M := Real.one_le_rpow nn (by norm_num)
  have room : 1 ≤ (r:ℝ)*M := one_le_mul_of_one_le_of_one_le rr Mone
  have sq : ((alphabet α n:ℕ):ℝ)^2 ≤ M := by
    have h : ((alphabet α n:ℕ):ℝ)^2 ≤ (n:ℝ)^(8*α) := by
      simpa only [labelCount,pow_one,Nat.cast_one,Nat.cast_ofNat,mul_one,show 4*α*2=8*α by ring] using labels
    exact h.trans (Real.rpow_le_rpow_of_exponent_le nn small)
  have declared := declaration_length_le_word a (alphabet α n) cap w capFit
  have decl : (DeclarationBits.length a (alphabet α n) cap:ℝ) ≤
      (Nat.clog 2 (a+1):ℝ) + ((alphabet α n:ℕ):ℝ)^2*((a+1:ℕ):ℝ)*(w:ℝ) := by exact_mod_cast declared
  have cut : (DeclarationBits.length a (alphabet α n) cap:ℝ) ≤
      ((Nat.clog 2 (a+1):ℝ)+((a+1:ℕ):ℝ))*((r:ℝ)*M) := by
    have ww : (w:ℝ) ≤ r := by exact_mod_cast word
    calc
      _ ≤ _ := decl
      _ ≤ (Nat.clog 2 (a+1):ℝ)*((r:ℝ)*M) + M*((a+1:ℕ):ℝ)*r := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) room
      _ = _ := by ring
  have tail : ((1+teams*dim*tally:ℕ):ℝ) ≤ (r:ℝ)*M :=
    (show ((1+teams*dim*tally:ℕ):ℝ) ≤ (r:ℝ) by exact_mod_cast subtotal).trans
      (le_mul_of_one_le_right (by positivity) Mone)
  rw [emittedHeader_length]
  push_cast only [Nat.cast_add] at profileFit cut tail ⊢
  have sum : (reserve:ℝ) + (DeclarationBits.length a (alphabet α n) cap:ℝ) +
      ((1:ℝ)+(teams*dim*tally:ℕ)+extra) ≤ (C:ℝ)*(r*M) := by
    dsimp only [C]; push_cast
    dsimp only [M] at *
    push_cast at *
    nlinarith only [profileFit,cut,tail]
  calc
    _ ≤ (C:ℝ)*(r*M) := by simpa only [Nat.cast_one,Nat.cast_mul] using sum
    _ = (r:ℝ)*(C*M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (by positivity)

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterAssignment
section
/-! # Assigning each physical packet bit to exactly one common list or private owner

Shared positions are indexed by the unordered pair of coordinate symbols, including
when both symbols have the same team owner. Local positions are indexed by the
owning team, retaining the complete physical identity of each bit within that team.
Unused slots of the rectangular packet banks have no bit index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment

open Crossing Physical VPVNP.MotifBase
open scoped Classical

variable {n d blocks b h K s D : ℕ} {Team : Type*}

/-- One actual payload bit after fixing the selector tuple. Supply lanes use the
selector-dependent width, so unoccupied slots of the physical bank add no choices. -/
abbrev BitIndex (b s : ℕ) (u : Packet n d blocks → Selector n K h) :=
  SingleSlot n d blocks (h*b) ⊕ (Packet n d blocks × Ends n × Fin (h*b)) ⊕
    (Σ p : Packet n d blocks, Σ e : Edge (n+1), Fin (payload (onEdge s) (u p).2 e))

/-- A shared unordered symbol row or an executing private team. -/
abbrev Region (d : ℕ) (Team : Type*) := Sym2 (Fin d) ⊕ Team

/-- Select the abstract vertex at the appropriate end of an antipodal demand wire. -/
def endVertex (e : Ends n) : Vertex (n+1) := if e.2 then stop e.1 else start e.1

/-- Each bit has one routing destination. A crossing supply or singleton uses one common
list even if both endpoint groups belong to the same team. -/
def route {u : Packet n d blocks → Selector n K h} (i : Fin (n+1)) (owner : Fin d → Team) :
    BitIndex b s u → Region d Team
  | .inl z => if z.1.val.1 i = z.1.val.2 i then .inr (owner (z.1.val.1 i))
    else .inl (itemRow i (.inr z))
  | .inr (.inl (p,e,_)) => .inr (owner (vertexLabel p (endVertex e) i))
  | .inr (.inr ⟨p,e,_⟩) => if e.2 = i then .inl (itemRow i (.inl p : Item n d blocks (h*b)))
    else .inr (owner (vertexLabel p e.1 i))

/-- Payload supplied by each common row and private owner, with its exact finite physical indices. -/
abbrev Choices (b s : ℕ) (u : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (owner : Fin d → Team) :=
  (r : Region d Team) → {k : BitIndex b s u // route i owner k = r} → Bool

/-- The payload lookup always uses the unique owner of this physical bit. -/
def lookup {u : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {owner : Fin d → Team}
    (choices : Choices b s u i owner) (k : BitIndex b s u) : Bool :=
  choices (route i owner k) ⟨k,rfl⟩

/-- Distribute and recombine the finite bits without duplicating an assignment, also
when distinct group symbols or different packets have the same owner. -/
def bitEquiv (u : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (owner : Fin d → Team) :
    (BitIndex b s u → Bool) ≃ Choices b s u i owner where
  toFun f _ k := f k.val
  invFun := lookup
  left_inv _ := rfl
  right_inv f := by
    funext r ⟨k,hk⟩
    subst r
    rfl

/-- At a fixed selector tuple, flatten the singleton, demand and supply assignments
of a physical path into the disjoint sum of their true indices. -/
def payloadEquiv (u : Packet n d blocks → Selector n K h) :
    ((SingleSlot n d blocks (h*b) → Bool) × (Packet n d blocks → Ports (fun _ : Ends n => h*b)) ×
      (∀ p, (packetNetwork D b s (u p)).Assignment)) ≃ (BitIndex b s u → Bool) where
  toFun bits k := match k with
    | .inl z => bits.1 z
    | .inr (.inl (p,e,j)) => bits.2.1 p e j
    | .inr (.inr ⟨p,e,j⟩) => bits.2.2 p e j
  invFun f := (fun z => f (.inl z),fun p e j => f (.inr (.inl (p,e,j))),fun p e j => f (.inr (.inr ⟨p,e,j⟩)))
  left_inv _ := rfl
  right_inv f := by
    funext k
    rcases k with z | (⟨p,e,j⟩|⟨p,e,j⟩) <;> rfl

variable {P : Type*} {bits : P → ℕ} {Cell : Type} [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- The same choices as an entire physical path, with one selector per packet and one
payload bit at its routed common list or private team. The chosen coordinate depends
on the selectors, and the internal cell assignments are carried through unchanged. -/
abbrev DistributedPath (n d blocks b h K s : ℕ) (owner : Fin d → Team) :=
  (∀ c, N.InsideAssignment cell c) ×
    ((u : Packet n d blocks → Selector n K h) × Choices b s u (chosen b s u) owner)

/-- The same physical choices when the declaration and greedy group owners are
recomputed separately for each selector tuple. -/
abbrev AdaptiveDistributedPath (n d blocks b h K s : ℕ)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team) :=
  (∀ c, N.InsideAssignment cell c) ×
    ((u : Packet n d blocks → Selector n K h) × Choices b s u (chosen b s u) (owners u))

/-- Bijection used in the global sum over passing computations. There is one choice of
all routed and local payloads for each selector tuple and physical path, and conversely. -/
def adaptivePathEquiv (n d blocks b h K s : ℕ)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team) :
    Path N cell n d blocks b h K s ≃ AdaptiveDistributedPath N cell n d blocks b h K s owners where
  toFun a :=
    let u := a.2.2.2.1
    let f := (payloadEquiv (D := D) (b := b) (s := s) u) (a.2.1,a.2.2.1,a.2.2.2.2)
    (a.1,⟨u,bitEquiv u (chosen b s u) (owners u) f⟩)
  invFun a :=
    let u := a.2.1
    let z := (payloadEquiv (D := D) u).symm (lookup a.2.2)
    (a.1,z.1,z.2.1,⟨u,z.2.2⟩)
  left_inv a := rfl
  right_inv a := by
    rcases a with ⟨inside,u,bits⟩
    let W := payloadEquiv (D := D) (b := b) (s := s) u
    let R := bitEquiv (b := b) (s := s) u (chosen b s u) (owners u)
    change ((inside,⟨u,R (W (W.symm (R.symm bits)))⟩) : AdaptiveDistributedPath N cell n d blocks b h K s owners) = _
    rw [W.apply_symm_apply,R.apply_symm_apply]

/-- Specialization to a fixed grouping of symbols into physical teams. -/
def pathEquiv (n d blocks b h K s : ℕ) (owner : Fin d → Team) :
    Path N cell n d blocks b h K s ≃ DistributedPath N cell n d blocks b h K s owner :=
  adaptivePathEquiv N cell n d blocks b h K s (fun _ => owner)

end Cube.Scatter.Assignment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterAssignmentViews
section
/-! # Reading routed choices in the native singleton and packet banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment

open Physical Physical.VertexIndex Tally VPVNP.BurstRAM VPVNP.MotifBase
open private vertex_iff from OAI.Fused.B0211

variable {n d blocks b h K s : ℕ} {Team : Type*} {u : Packet n d blocks → Selector n K h}
variable {i : Fin (n+1)} {owner : Fin d → Team}

/-- The owner-side demand lookup reads the unique private bit assigned to that end. -/
def demands (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Ends n) (j : Fin (h*b)) : Bool :=
  lookup bits (.inr (.inl (p,e,j)))

/-- The supply lookup reads the single common bit for a cut edge and the unique
private bit of its tail's team for each other edge. -/
def supplies (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Edge (n+1))
    (j : Fin (payload (onEdge s) (u p).2 e)) : Bool := lookup bits (.inr (.inr ⟨p,e,j⟩))

/-- The actual word on a locally selected side is a complete input to the vertex-table lookup. -/
theorem owned_vertexAt {w : ℕ} (hw : 0 < w) (base : ℕ) (m : Memory w)
    (bits : Choices b s u i owner) (p : Packet n d blocks) (high : Bool) (v : Vertex (n+1))
    (owned : vertexLabel p v i = groupSymbol p i high) :
    let sel := image (selectorPositions (u p)) base m
    let out := image (bodyPositions (u p) i (ownerBit i p.1.2 high) (demands bits p) (supplies bits p))
      (base + selectorWidth n K h) sel
    VertexAt out base (u p) v (demands bits p) (supplies bits p) :=
  image_vertexAt hw base m (u p) i _ v ((vertex_iff ..).mp owned) _ _

/-- The singletons of a diagonal group consume private choices. Every strict row consumes
one shared bit, including when the two groups are assigned to the same executing team. -/
theorem singleton_view (bits : Choices b s u i owner) (k : SingleSlot n d blocks (h*b)) :
    let same := decide (k.1.val.1 i = k.1.val.2 i)
    let bit := lookup bits (.inl k)
    (singlePositions same [bit]).map Position.digit =
      [if same then Digit.privateBit bit else Digit.crossing] ∧
    route (b := b) (s := s) (u := u) i owner (.inl k) =
      if same then Sum.inr (owner (k.1.val.1 i)) else Sum.inl (itemRow i (.inr k)) := by
  by_cases eq : k.1.val.1 i = k.1.val.2 i <;> simp [singlePositions,route,eq,Position.digit]

/-- Two copies of the chosen-axis supply access the very same bit on their two physical sides. -/
theorem crossing_views (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Edge (n+1))
    (cut : e.2 = i) (j : Fin (payload (onEdge s) (u p).2 e)) (high : Bool) :
    let lane : Fin (h*s) := ⟨j.val,j.isLt.trans_le (supplyWidth_le (u p) e s)⟩
    ownedPosition (u p) i (ownerBit i p.1.2 high) (demands bits p) (supplies bits p) (.inr (e,lane)) =
        Position.crossing (supplies bits p e j) ∧
      route (b := b) (s := s) (u := u) i owner (.inr (.inr ⟨p,e,j⟩)) =
        Sum.inl (itemRow (width := h*b) i (.inl p)) := by
  simp only [ownedPosition,route,dite_eq_left j.isLt,cut,ite_true, and_self]

/-- A demand lane occurs on the group symbol of its physical end. -/
theorem demand_view (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Ends n)
    (j : Fin (h*b)) (high : Bool) (owned : vertexLabel p (endVertex e) i = groupSymbol p i high) :
    ownedPosition (u p) i (ownerBit i p.1.2 high) (demands bits p) (supplies bits p) (.inl (e,j)) =
        Position.localBit (demands bits p e j) ∧
      route (b := b) (s := s) (u := u) i owner (.inr (.inl (p,e,j))) =
        Sum.inr (owner (groupSymbol p i high)) := by
  have eq := (vertex_iff ..).mp owned
  simp only [ownedPosition,← show endVertex e = (if e.2 then stop e.1 else start e.1) from rfl,
    eq,ite_true,route,owned,and_self]

/-- An internal supply lane occurs on the group symbol of its tail. -/
theorem internal_view (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Edge (n+1))
    (internal : e.2 ≠ i) (j : Fin (payload (onEdge s) (u p).2 e)) (high : Bool)
    (owned : vertexLabel p e.1 i = groupSymbol p i high) :
    let lane : Fin (h*s) := ⟨j.val,j.isLt.trans_le (supplyWidth_le (u p) e s)⟩
    ownedPosition (u p) i (ownerBit i p.1.2 high) (demands bits p) (supplies bits p) (.inr (e,lane)) =
        Position.localBit (supplies bits p e j) ∧
      route (b := b) (s := s) (u := u) i owner (.inr (.inr ⟨p,e,j⟩)) =
        Sum.inr (owner (groupSymbol p i high)) := by
  have eq := (vertex_iff ..).mp owned
  simp only [ownedPosition,route,dite_eq_left j.isLt,ite_eq_right internal,eq,ite_true,owned,and_self]

end Cube.Scatter.Assignment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamPrivateKeysView
section
/-! # Directed group views owning the private bits of a selected packet row

The two views of an increasing pair have distinct first symbols. A private
demand end or a non-cut supply belongs to the view at its own vertex. A
same-symbol singleton belongs to the repeated-symbol view. These addresses
are defined before mapping symbols to teams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.VertexIndex

variable {n d blocks b h K s : ℕ} {select : Packet n d blocks → Selector n K h}

/-- Directed endpoint view of a strict unordered symbol pair. -/
def symbolView (pair : Symbols d) (high : Bool) : Fin d × Fin d :=
  if high then (pair.val.2,pair.val.1) else pair.val

/-- The packet and side of a genuine private packet bit. A cut bit is carried
on the common stream and therefore has no private packet view. -/
def packetBitView (i : Fin (n+1)) : Assignment.BitIndex b s select → Option (Packet n d blocks × Bool)
  | .inl _ => none
  | .inr (.inl (p,e,_)) => some (p,cornerBits p (Assignment.endVertex e) i)
  | .inr (.inr ⟨p,e,_⟩) => if e.2 = i then none else some (p,cornerBits p e.1 i)

/-- Directed scan address of any private key, including diagonal singleton slots. -/
def privateView (i : Fin (n+1)) (k : Assignment.BitIndex b s select) : Option (Fin d × Fin d) :=
  match k with
  | .inl z => if z.1.val.1 i = z.1.val.2 i then some (z.1.val.1 i,z.1.val.2 i) else none
  | .inr _ => (packetBitView i k).map (fun ph => symbolView (ph.1.1.1 i) ph.2)

private theorem symbolView_first (pair : Symbols d) (high : Bool) :
    (symbolView pair high).1 = (if high then pair.val.2 else pair.val.1) := by cases high <;> rfl

private theorem symbolView_ne (pair : Symbols d) (high : Bool) :
    (symbolView pair high).1 ≠ (symbolView pair high).2 := by
  cases high <;> first | exact pair.property.ne | exact pair.property.ne'

/-- The numerical order of the two symbols determines both the strict pair and its side. -/
theorem symbolView_inj {a c : Symbols d} {x y : Bool} (eq : symbolView a x = symbolView c y) :
    a = c ∧ x = y := by
  have hf := congrArg Prod.fst eq
  have hs := congrArg Prod.snd eq
  have ha := a.property
  have hc := c.property
  cases x <;> cases y <;> simp only [symbolView,Bool.false_eq_true,ite_false,ite_true] at hf hs ⊢
  · exact ⟨Subtype.ext (Prod.ext hf hs),trivial⟩
  · rw [hf,hs] at ha; exact (hc.not_gt ha).elim
  · rw [hf,hs] at ha; exact (hc.not_gt ha).elim
  · exact ⟨Subtype.ext (Prod.ext hs hf),trivial⟩

/-- The first symbol of the unique directed view has exactly the team prescribed
by the physical assignment. Shared keys satisfy neither side of this equivalence. -/
theorem route_private_iff_view {T : Type*} (i : Fin (n+1)) (owner : Fin d → T)
    (k : Assignment.BitIndex b s select) (team : T) :
    Assignment.route i owner k = .inr team ↔ ∃ v, privateView i k = some v ∧ owner v.1 = team := by
  rcases k with z | (⟨p,e,j⟩|⟨p,e,j⟩)
  · by_cases hz : z.1.val.1 i = z.1.val.2 i <;> simp [Assignment.route,privateView,hz]
  · simp [Assignment.route,privateView,packetBitView,symbolView_first,vertexLabel]
  · by_cases cut : e.2 = i <;> simp [Assignment.route,privateView,packetBitView,cut,symbolView_first,vertexLabel]

/-- Exactly the diagonal singletons can occur in the view of a repeated symbol. -/
theorem privateView_diagonal (i : Fin (n+1)) (k : Assignment.BitIndex b s select) (a : Fin d) :
    privateView i k = some (a,a) ↔
      ∃ z : SingleSlot n d blocks (h*b), k = .inl z ∧ z.1.val.1 i = a ∧ z.1.val.2 i = a := by
  cases k with
  | inl z =>
    by_cases eq : z.1.val.1 i = z.1.val.2 i
    · simp [privateView,eq]
    · simp [privateView,eq]
      intro ha hb
      exact eq (ha.trans hb.symm)
  | inr other =>
    simp only [privateView,Sum.inr_ne_inl,false_and,exists_false,iff_false]
    cases he : packetBitView i (.inr other) with
    | none => simp
    | some ph =>
      simp only [Option.map_some,Option.some.injEq]
      intro e
      exact symbolView_ne (ph.1.1.1 i) ph.2 ((congrArg Prod.fst e).trans (congrArg Prod.snd e).symm)

/-- A key of a strict view has that row's packet and the advertised endpoint side. -/
theorem privateView_strict (i : Fin (n+1)) (k : Assignment.BitIndex b s select) (pair : Symbols d) (high : Bool) :
    privateView i k = some (symbolView pair high) ↔
      ∃ p : Packet n d blocks, p.1.1 i = pair ∧ packetBitView i k = some (p,high) := by
  cases k with
  | inl z =>
    simp [privateView,packetBitView]
    intro equal he
    have left := congrArg Prod.fst he
    have right := congrArg Prod.snd he
    exact symbolView_ne pair high (left.symm.trans (equal.trans right))
  | inr other =>
    simp only [privateView]
    cases e : packetBitView i (.inr other) with
    | none => simp
    | some ph =>
      simp only [Option.map_some,Option.some.injEq]
      constructor
      · intro eq
        obtain ⟨hp,hh⟩ := symbolView_inj eq
        exact ⟨ph.1,hp,Prod.ext rfl hh⟩
      · rintro ⟨p,hrow,hp⟩
        rw [hp]
        exact congrArg (fun sym => symbolView sym high) hrow

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamPrivateKeysPacket
section
/-! # The private keys of an owned packet in native body order

Each owned antipodal endpoint supplies its demand lanes. An active supply
lane belongs to the tail side only when its edge avoids the chosen cut.
The slot order is the order of the finite native demand and supply rectangles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.VertexIndex Tally VPVNP.MotifBase

open scoped Classical

variable {n d blocks h K : ℕ}

/-- Decode the private key of a physical body slot, skipping unused lanes,
crossing supplies and slots assigned to the opposite symbol group. -/
def packetPrivateKey (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))
    (p : Packet n d blocks) (high : Bool) : BodySlot n b h s → Option (Assignment.BitIndex b s select)
  | .inl (e,j) =>
    if cornerBits p (Assignment.endVertex e) i = high then some (.inr (.inl (p,e,j))) else none
  | .inr (e,j) =>
    if hj : j.val < payload (onEdge s) (select p).2 e then
      if e.2 ≠ i ∧ cornerBits p e.1 i = high then some (.inr (.inr ⟨p,e,⟨j.val,hj⟩⟩)) else none
    else none

/-- Ordered keys for one high or low packet view in the actual physical body traversal. -/
def packetPrivateKeys (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))
    (p : Packet n d blocks) (high : Bool) : List (Assignment.BitIndex b s select) :=
  (List.finRange (bodyWidth n b h s)).filterMap fun j =>
    packetPrivateKey b s select i p high ((bodyOrder n b h s).symm j)

private def keySlot {b s : ℕ} {select : Packet n d blocks → Selector n K h} :
    Assignment.BitIndex b s select → Option (BodySlot n b h s)
  | .inl _ => none
  | .inr (.inl (_,e,j)) => some (.inl (e,j))
  | .inr (.inr ⟨p,e,j⟩) => some (.inr (e,⟨j.val,j.isLt.trans_le (supplyWidth_le (select p) e s)⟩))

private theorem successful {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    {p : Packet n d blocks} {high : Bool} {x : BodySlot n b h s} {k : Assignment.BitIndex b s select}
    (hk : packetPrivateKey b s select i p high x = some k) :
    packetBitView i k = some (p,high) ∧ keySlot k = some x := by
  rcases x with ⟨e,j⟩ | ⟨e,j⟩
  · simp only [packetPrivateKey] at hk
    split_ifs at hk with side
    · obtain rfl := Option.some.inj hk
      exact ⟨by simp [packetBitView,side],rfl⟩
  · simp only [packetPrivateKey] at hk
    split_ifs at hk with live side
    · obtain rfl := Option.some.inj hk
      exact ⟨by simp [packetBitView,side.1,side.2],rfl⟩

/-- The private list contains precisely the active packet bits assigned to this oriented view. -/
theorem packetPrivateKeys_mem (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (p : Packet n d blocks) (high : Bool) (k : Assignment.BitIndex b s select) :
    k ∈ packetPrivateKeys b s select i p high ↔ packetBitView i k = some (p,high) := by
  constructor
  · intro hk
    obtain ⟨j,_,eq⟩ := List.mem_filterMap.mp hk
    exact (successful eq).1
  · intro hv
    have emit (x : BodySlot n b h s) (hx : packetPrivateKey b s select i p high x = some k) :
        k ∈ packetPrivateKeys b s select i p high := by
      exact List.mem_filterMap.mpr ⟨bodyOrder n b h s x,List.mem_finRange _,by rw [Equiv.symm_apply_apply,hx]⟩
    rcases k with z | (⟨p',e,j⟩ | ⟨p',e,j⟩)
    · cases hv
    · obtain ⟨rfl,side⟩ := Prod.mk.inj (Option.some.inj hv)
      apply emit (.inl (e,j))
      simp only [packetPrivateKey,ite_eq_left side]
    · by_cases cut : e.2 = i
      · simp [packetBitView,cut] at hv
      · rw [packetBitView,ite_eq_right cut] at hv
        obtain ⟨rfl,side⟩ := Prod.mk.inj (Option.some.inj hv)
        let lane : Fin (h*s) := ⟨j.val,j.isLt.trans_le (supplyWidth_le (select p') e s)⟩
        apply emit (.inr (e,lane))
        simp only [packetPrivateKey,lane,dite_eq_left j.isLt,ite_eq_left (And.intro cut side)]

/-- Every private key occurs once, since it recovers its own physical body address. -/
theorem packetPrivateKeys_nodup (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (p : Packet n d blocks) (high : Bool) :
    (packetPrivateKeys b s select i p high).Nodup := by
  apply (List.pairwise_lt_finRange _).filterMap
  intro j l lt k hk k' hk' eq
  subst k'
  exact lt.ne ((bodyOrder n b h s).symm.injective
    (Option.some.inj ((successful hk).2.symm.trans (successful hk').2)))

/-- Positions in the native private tape are in bijection with the bits of this packet and side. -/
noncomputable def packetPrivateKeysEquiv (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (p : Packet n d blocks) (high : Bool) :
    Fin (packetPrivateKeys b s select i p high).length ≃
      {k : Assignment.BitIndex b s select // packetBitView i k = some (p,high)} :=
  (List.Nodup.getEquiv _ (packetPrivateKeys_nodup ..)).trans
    (Equiv.subtypeEquivProp (funext fun k => propext (packetPrivateKeys_mem b s select i p high k)))

/-- The actual private tape length counts exactly its assigned physical bits. -/
theorem packetPrivateKeys_length (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (p : Packet n d blocks) (high : Bool) :
    (packetPrivateKeys b s select i p high).length =
      Fintype.card {k : Assignment.BitIndex b s select // packetBitView i k = some (p,high)} := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (packetPrivateKeysEquiv b s select i p high)

private theorem corner_eq (p : Packet n d blocks) (v : Vertex (n+1)) (i : Fin (n+1)) (high : Bool) :
    finTwoEquiv (v i) = ownerBit i p.1.2 high ↔ cornerBits p v i = high := by
  by_cases zero : i = 0
  · subst i
    cases hor : p.1.2 <;> cases hbit : finTwoEquiv (v 0) <;> cases high <;> simp [cornerBits,ownerBit,hor,hbit]
  · simp [cornerBits,ownerBit,zero]

/-- The native body consumes exactly the prescribed bits looked up in private key order. -/
theorem packetPrivateKeys_choices {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (p : Packet n d blocks) (high : Bool) {owner : Fin d → Team}
    (bits : Assignment.Choices b s select i owner) :
    ((bodyPositions (select p) i (ownerBit i p.1.2 high) (Assignment.demands bits p)
      (Assignment.supplies bits p)).map Position.digit).flatMap Digit.choices =
      (packetPrivateKeys b s select i p high).map (Assignment.lookup bits) := by
  rw [bodyPositions,List.ofFn_eq_map,List.map_map,List.flatMap_map,packetPrivateKeys,
    List.map_filterMap,List.filterMap_eq_flatMap_toList]
  apply List.flatMap_congr
  intro l _
  dsimp only [Function.comp_apply]
  cases hx : (bodyOrder n b h s).symm l with
  | inl z =>
    rcases z with ⟨e,j⟩
    simp only [ownedPosition,← show Assignment.endVertex e = (if e.2 then stop e.1 else start e.1) from rfl,
      corner_eq,packetPrivateKey]
    split_ifs <;> rfl
  | inr z =>
    rcases z with ⟨e,j⟩
    simp only [ownedPosition,packetPrivateKey,corner_eq]
    split_ifs <;> simp_all [Position.digit,Digit.choices,Assignment.supplies]

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end
