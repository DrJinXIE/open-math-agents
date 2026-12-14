-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0380x1
import OAI.Fused.B0381x0
import OAI.Fused.B0248x0

-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockLocalRoles
section
/-! # The native clock of arbitrary local row returns

A different team may reject its own row. The local bound follows from
the actual scatter trace and this row's checked words alone.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube BorderVNP.Cube.Tally Physical Physical.Owned Scatter TeamRows TeamRowClock
open Padding.Banks TeamRowSources RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM DiagonalResidueRAM

variable {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem returning_test_cost {c : Code} {regs m es t mt} {ticks : ℕ} {ok : Prop} {P : NatState → Prop}
    (checked : TestRun pub mac c regs m ticks ok P) (det : c.deterministic=true)
    (run : Runs pub mac c regs m es t mt) : traceCost es ≤ ticks := by
  obtain ⟨fs,u,mu,other,bound,_⟩ := checked.complete (checked.sound run).1
  rw [(run.unique_of_deterministic det other).1]
  exact bound

/-- Arbitrary returned strict role, including both differently owned
endpoint views. No assumption is made on any unvisited declaration row. -/
theorem strictRole_return_cost (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
    {r m es t mt} {src : Set ℕ} (ready : SideReady D A pub src r m) (actual claimed : ℕ)
    (rows : Sym2 (Fin d) → Fin (n+1) → ℕ)
    (input : CheckImage (OwnedStages.layout D A.power A.header) src n actual claimed rows m)
    (space : LocalRow.Space (OwnedStages.layout D A.power A.header) w n b h K s (readings pub 0) actual claimed)
    (labels : d^(n+1) ≤ 2^w) (packets : packetTrials n d blocks*(h*s) < 2^w)
    (cap : declarationCap n d blocks b h s < 2^w)
    (separate : ∀ x ∈ src, x<A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ x)
    (run : Runs pub mac (strictRole n b h K s) r m es t mt) :
    traceCost es ≤ physicalRoleTicks blocks b h K s D.axis
      (TeamRowSources.oriented D.pair D.high).1 (TeamRowSources.oriented D.pair D.high).2 := by
  obtain ⟨gs,u,mu,hs,rfl,side,check⟩ := CellDispatch.seq_split run
  obtain ⟨_,_,_,_,_,sideCap,_⟩ := strictSide_recover D A pub mac src r m ready side
  obtain ⟨v,z,stored⟩ := strict_check_words D A actual claimed rows ready input space separate side
  have test := LocalRow.strictChecked_run pub mac u mu (v.layout d blocks b h) D.axis D.pair b h K s
    v.actual v.claimed D.select rows z.loaded z.actual z.claimed z.table z.space rfl labels packets cap
    stored z.entry.zero z.entry.one z.entry.axis z.entry.left z.entry.right
  have cost := returning_test_cost test (LocalRow.strictChecked_deterministic ..) check
  rw [strictRole_ticks D A]
  exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add sideCap cost)

/-- Returning repeated-symbol role, using only the actual singleton bank
and the checker's own computed subtotals. -/
theorem diagonalRole_return_cost {l : TeamRowPrepare.Layout} (A : Padding.Banks.Data n l.d blocks b h K s)
    (power actual claimed : ℕ) (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ) (g : Fin l.d) {r m es t mt}
    (ready : DiagonalReady A l power g pub r m)
    (protection : OwnedStages.Protected (rowLayout A l power) n (pub 0).val (source l power n))
    (input : CheckImage (rowLayout A l power) (source l power n) n actual claimed rows m)
    (space : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed)
    (labels : l.d^(n+1) ≤ 2^w) (cap : declarationCap n l.d blocks b h s < 2^w)
    (run : Runs pub mac (diagonalRole n b h K s) r m es t mt) :
    traceCost es ≤ physicalRoleTicks blocks b h K s A.axis g g := by
  let key := TeamRowSources.key (g,g)
  let D := A.single g g (l.view key) (l.crossing key)
  let L := rowLayout A l power
  obtain ⟨gs,u,mu,hs,rfl,stage,checker⟩ := CellDispatch.seq_split run
  have hist := singleStage_recover pub mac L D (source l power n) r m
    ready.entry ready.selector ready.crossing ready.loaded ready.fit ready.prepared ready.fields.1 ready.fields.2
    ready.labels ready.bank ready.room.frameFit ready.room.keys ready.room.allocation stage
  let recovered := D.withTape (ChoiceTape.extend (gs.flatMap TeamRAM.Event.choices))
  have after : mu=(recovered.before m (singlePairTrials n l.d)).2 := hist.2.2.2.2.2
  have prepared := D.prepared_withTape (ChoiceTape.extend (gs.flatMap TeamRAM.Event.choices)) m ready.prepared
  have same x (hx : x ∈ source l power n) : mu x=m x :=
    (congrFun after x).trans (recovered.before_source m prepared _ x hx)
  have im := input.transfer same
  have en := ready.entry.keep hist.2.2.1
  have test := LocalRow.diagonalChecked_run pub mac u mu L A.axis g b h K s actual claimed A.select rows
    (protection.loaded ready.loaded same) im.actualAt im.claimedAt im.table space rfl labels cap
    en.zero en.one en.axis en.left en.right
  have cost := returning_test_cost test (LocalRow.diagonalChecked_deterministic ..) checker
  have eq := TeamRows.physicalCostAt_diagonal l A rfl g (l.view key) (l.crossing key)
  rw [TeamRows.physicalCostAt_key l blocks b h K s A.axis rfl (g,g)] at eq
  rw [eq]
  exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hist.2.1 cost)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockRowFold
section
/-! # Local clocks on the chronological owned-row history

The physical owner word and the two symbols determine which callback runs
at each ordinal. Each claimed row is read only on its own visited side.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube BorderVNP.Cube.TeamRows TeamRowPrepare VPVNP.BurstRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {l : TeamRowPrepare.Layout}

private def rowBudget (l : TeamRowPrepare.Layout) (owner cost : ℕ → ℕ) (q : ℕ) :=
  TeamRowPrepare.prepare.slots+5+if owner (q/l.d)=l.teamID then cost q else 0

/-- Fold a measured local visit on the actual intermediate states and owner
words. The reachable-state predicate can track the live vertex cursor and
the exact source addresses for the next role. -/
theorem rows_traceCost {strict diagonal : Code} {q s m rows es t mt}
    (history : ReturnedRows pub mac l strict diagonal q s m rows es t mt)
    (owner cost : ℕ → ℕ) (I : ℕ → Word w → Memory w → Prop)
    (entry : I q (s 7) m)
    (skip : ∀ j < l.d*l.d, ∀ k mem, I j k mem → owner (j/l.d) ≠ l.teamID → I (j+1) k mem)
    (words : ∀ j < l.d*l.d, ∀ k mem, I j k mem → readings mem (l.ownerBase+j/l.d)=owner (j/l.d))
    (visitCost : ∀ j < l.d*l.d, ∀ u mu ys v mv, I j (u 7) mu → owner (j/l.d)=l.teamID →
      ReadyRow l (readings mu) j (.ofWords u mu) →
      Runs pub mac (if j/l.d=j%l.d then diagonal else strict) u mu ys v mv →
      traceCost ys ≤ cost j ∧ I (j+1) (v 7) mv) :
    traceCost es ≤ (∑ j ∈ Ico q (l.d*l.d),rowBudget l owner cost j)+1 := by
  induction history with
  | done => simp only [Ico_self,sum_empty,zero_add]; rfl
  | @row q s m ps ys a bs b mt c rs gs t mz more prep ready visit bump rest ih =>
    have control : a 7 = s 7 := prep.keepsReg prepare_keeps
    have after : c 7 = b 7 := bump.keepsReg (by decide)
    have entered : I q (a 7) m := control ▸ entry
    have word := words q more _ _ entered
    have role :
        traceCost ys ≤ (if owner (q/l.d)=l.teamID then cost q else 0) ∧ I (q+1) (b 7) mt := by
      cases visit with
      | skip miss =>
        have off : owner (q/l.d) ≠ l.teamID := word ▸ miss
        exact ⟨by simp [off,traceCost,VPVNP.RAMBuckets.cost],skip q more _ _ entered off⟩
      | offDiagonal on diff run =>
        have owned : owner (q/l.d) = l.teamID := word ▸ on
        rw [ite_eq_left owned]
        exact visitCost q more a m _ _ _ entered owned ready (by rwa [ite_eq_right diff])
      | onDiagonal on same run =>
        have owned : owner (q/l.d) = l.teamID := word ▸ on
        rw [ite_eq_left owned]
        exact visitCost q more a m _ _ _ entered owned ready (by rwa [ite_eq_left same])
    have tail := ih (after ▸ role.2)
    have cp := prep.cost_le_slots (by decide)
    have cb : traceCost bs ≤ 2 := bump.cost_le_slots (by decide)
    rw [sum_eq_sum_Ico_succ_bot more]
    dsimp only [rowBudget] at tail ⊢
    have tickCost {x : List (TeamRAM.Event w)} : traceCost (tick w::x)=1+traceCost x := rfl
    rw [tickCost,Transmission.cost_append,Transmission.cost_append,Transmission.cost_append,tickCost,tickCost]
    omega

/-- Charge all four portions of a returning owned-group program, even when
other teams' declaration rows have yet to be checked. -/
theorem ownedHistory_traceCost {n b h K sym : ℕ} {r m es t mt} (owner cost : ℕ → ℕ)
    (H : OwnedReturnTrace pub mac l n b h K sym r m es t mt)
    (I : ℕ → Word w → Memory w → Prop) (entry : I 0 (H.scanStart 7) m)
    (skip : ∀ j < l.d*l.d, ∀ k mem, I j k mem → owner (j/l.d) ≠ l.teamID → I (j+1) k mem)
    (words : ∀ j < l.d*l.d, ∀ k mem, I j k mem → readings mem (l.ownerBase+j/l.d)=owner (j/l.d))
    (visitCost : ∀ j < l.d*l.d, ∀ u mu ys v mv, I j (u 7) mu → owner (j/l.d)=l.teamID →
      ReadyRow l (readings mu) j (.ofWords u mu) →
      Runs pub mac (if j/l.d=j%l.d then diagonalRole n b h K sym else strictRole n b h K sym) u mu ys v mv →
      traceCost ys ≤ cost j ∧ I (j+1) (v 7) mv) :
    traceCost es ≤ 4+(TeamRows.ticks l owner cost+11) := by
  have start : traceCost H.startEvents ≤ 4 := H.start.cost_le_slots (by decide)
  have init := H.setup.cost_le_slots (by decide)
  have endCost : traceCost H.finishEvents ≤ 11 := H.finish.cost_le_slots (by decide)
  have rows := rows_traceCost H.history owner cost I entry skip words visitCost
  rw [H.chronology,Transmission.cost_append,Transmission.cost_append,Transmission.cost_append]
  rw [Nat.Ico_zero_eq_range] at rows
  unfold TeamRows.ticks
  dsimp only [rowBudget] at rows
  omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end
