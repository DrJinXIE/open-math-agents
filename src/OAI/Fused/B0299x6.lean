-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0179
import OAI.Fused.B0299x2
import OAI.Fused.B0199
import OAI.Fused.B0115

-- SOURCE OAI.Computability.BorderVNP.CubeGroupNativeEventually
section
/-! # Eventual acceptance of the physical team-weight guard

Fix the packet format over the field before taking the processor length large.
The same threshold works for every team multiplicity, passing selector
declaration, balanced labeling, and admissible delivery inventory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical TeamScales Filter

universe u v

/-- At the paper's rounded dimensions, a verified group schedule satisfies both
native capacity tests on its actual output memory. -/
theorem PacketFormat.eventually_budget_passes {F : Type u} [Field F] {n : ℕ} {η α ξ : ℝ}
    (p : PacketFormat F n η) (hη : 0 < η) (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(n+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r : ℕ) (l : Layout) (teams : TeamNative.Layout) (blocks : ℕ)
      (orig mem : ℕ → ℕ) (A : Type v) [Fintype A] (D : LengthDeclaration n l.groups)
      (select : Packet n l.groups blocks → Selector n p.K p.h)
      (label : Fin l.cells → Label (n+1) l.groups) (recv : A → Fin l.cells) (w : A → ℕ),
      1 ≤ r → (teams.r+1 : ℝ) ≤ (k : ℝ)^(2*α) → l.groups = alphabet α k →
      blocks = blocksFor (exterior ξ r k*(teams.r+1) : ℕ) (p.h*p.b) (l.groups^(n+1)) →
      ScheduleResult l teams orig mem → PhysicalImage l orig blocks p.b p.K p.h D label recv w →
      passesLengths p.b p.s select D →
      (∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
        4*((exterior ξ r k*(teams.r+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ)) →
      (∑ a, w a) ≤ 3*(teams.r+1)*r*literal α k →
      (⟨teams.r+1,exterior ξ r k,teams.totals⟩ : TeamBudget.Layout).Passes mem := by
  have gap : 8*α*((n+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using hgap
  filter_upwards [eventually_group_charge_room hα hξ (n+1) (p.h*p.b) p.expansion p.blockPositive gap,
    eventually_ge_atTop 1] with k room hk
  intro r l teams blocks orig mem A _ D select label recv w hr hR groups blockCount result image pass balanced data
  obtain ⟨small,localCap,pad,dataCap⟩ := room r (teams.r+1) hr (by omega) (by exact_mod_cast hR)
  rw [← groups] at small localCap pad
  rw [← blockCount] at pad
  have hd : 0 < l.groups := by
    rw [groups]
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hk : (0:ℝ) < k) _)
  have cap := result.team_le_exterior image p.s select pass (exterior ξ r k) p.expansion
    (by dsimp [PacketFormat.expansion]; omega) hd η hη.le fixed p.expansion_le p.width p.selector balanced
    (by simpa only [Nat.cast_add,Nat.cast_one] using small) localCap pad (dataCap _ data)
  exact result.passes_of_physical image (exterior ξ r k) cap

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupWeightClock
section
/-! # The sparse public clock for the actual group scheduler -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Filter

/-- Tick allowance of the histogram, first-minimum assignment and capacity check. -/
def checkedTicks (l : Layout) (teams : TeamNative.Layout) :=
  ticks l + TeamNative.assignmentTicks teams +
    (TeamBudget.setup.slots+(teams.r+1)*(TeamBudget.row.slots+1)+1)

/-- Exact native instruction accounting for the three consecutive stages. -/
theorem checkedTicks_eq (l : Layout) (teams : TeamNative.Layout) (hg : teams.groups = l.groups) :
    checkedTicks l teams = 124+13*l.groups+21*(l.groups*l.groups)+13*l.cells+
      13*(teams.r+1)+12*(l.groups*(teams.r+1)) := by
  change 66+(l.groups*4+2+(l.groups*l.groups*21+2+(l.cells*13+2)))+
    (22+(4*(teams.r+1)+2+(teams.groups*(12*(teams.r+1)+9)+2)))+
    (25+(teams.r+1)*9+1) = _
  rw [hg]
  ring

/-- The native group scheduler fits the public descriptor envelope from Section 8.1. -/
theorem checkedTicks_le_envelope (l : Layout) (teams : TeamNative.Layout) (Z : ℕ)
    (hg : teams.groups = l.groups) (hr : teams.r+1 ≤ l.groups) (hd : l.groups ≤ Z) :
    checkedTicks l teams ≤ MeanChoice.scanEnvelope 256 l.cells 0 Z := by
  let A := (l.cells+1)*(Z+1)^6
  have pos : 0 < (Z+1)^6 := pow_pos (Nat.zero_lt_succ _) _
  have one : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero _) pos.ne')
  have cells : l.cells ≤ A := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ pos)
  have power : (Z+1)^2 ≤ (Z+1)^6 := Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide)
  have room : (Z+1)^2 ≤ A := power.trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
  rw [pow_two] at room
  have dz : l.groups*l.groups ≤ A := (Nat.mul_self_le_mul_self (hd.trans (Nat.le_succ _))).trans room
  have dr : l.groups*(teams.r+1) ≤ A := (Nat.mul_le_mul_left _ hr).trans dz
  have gd : l.groups ≤ A := (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ teams.r)).trans dr
  have rd : teams.r+1 ≤ A := hr.trans gd
  rw [checkedTicks_eq _ _ hg,MeanChoice.scanEnvelope]
  change _ ≤ 256*(l.cells+1)*(0+1)*(Z+1)^6
  rw [Nat.mul_one,Nat.mul_assoc]
  change _ ≤ 256*A
  omega

/-- The threshold is chosen before team size, cell count and the actual RAM layout.
Together with the grouping-room bounds this puts the full checked schedule
strictly below the public term `r n^0.95` of (8.3). -/
theorem eventually_checkedTicks {α : ℝ} (hα : 0 < α) (a B : ℕ) (small : α*a < 1/10^6) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (l : Layout) (teams : TeamNative.Layout),
      1 ≤ r → teams.groups = l.groups → teams.r+1 ≤ l.groups → l.groups ≤ labelCount α a n →
      (l.cells : ℝ) ≤ B*r*(n : ℝ)^(9/10 : ℝ) → (checkedTicks l teams : ℝ) < r*(n : ℝ)^(95/100 : ℝ) := by
  filter_upwards [MeanChoice.eventually_scanEnvelope hα a small 256 B] with n hn
  intro r l teams hr hg hR hd hc
  have bound := checkedTicks_le_envelope l teams (labelCount α a n) hg hR hd
  exact (Nat.cast_le (α := ℝ).2 bound).trans_lt (hn r l.cells 0 hr hc (by
    simpa using Real.rpow_nonneg (Nat.cast_nonneg n) (1/100 : ℝ)))

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end
