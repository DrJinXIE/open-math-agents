-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0368x0
import OAI.Fused.B0367x2
import OAI.Fused.B0323x1
import OAI.Fused.B0221
import OAI.Fused.B0336
import OAI.Fused.B0280x0
import OAI.Fused.B0322x3
import OAI.Fused.B0353x2

-- SOURCE OAI.Computability.BorderVNP.CubeTeamVertexDirectoryFrame
section
/-! # Retention of earlier native vertex triples at strict and diagonal visits

The packet and singleton stores lie below the directory's starting address.
The subsequent checker touches only its local subtotal and descriptor regions.
At a strict visit the vertex append begins at the current cursor, so every
previous record remains available without including it in the routed source set.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.OwnedStages Physical Physical.Owned Scatter Padding.Banks Tally VPVNP.BurstRAM

variable {w n d blocks b h K s : ℕ}

/-- The concrete packet scatter and the two oriented singleton scatters all leave
addresses past the singleton allocation alone. -/
theorem scattered_after_singletons (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
    (m : Memory w) (x : ℕ) (stride : bankWidth n b h K s ≤ D.stride)
    (pack : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.bank)
    (singles : A.bank+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ x) : scattered D A m x = m x := by
  let st := D.before m (packetTrials n d blocks)
  let lo := D.singletonRow D.pair.val.1 D.pair.val.2 A.bank st.sel st.cross A.value
  let next := lo.before st.mem (singlePairTrials n d)
  let hi := D.singletonRow D.pair.val.2 D.pair.val.1 A.bank st.sel next.1 A.value
  change (hi.before next.2 _).2 x = _
  rw [hi.final_outside _ _ x (.inr singles)]
  change (lo.before st.mem _).2 x = _
  rw [lo.final_outside _ _ x (.inr singles)]
  apply D.before_invariant m (fun u => u x = m x) rfl _ _ le_rfl
  intro p _ z old
  apply (D.visit_outside p z x (.inr ?_)).trans old
  have endBound := Nat.mul_le_mul_right D.stride (LocalRow.index_lt p)
  rw [Nat.succ_mul] at endBound
  have upper := pack.trans ((Nat.le_add_right ..).trans singles)
  change D.base + packetIndex p*D.stride + bankWidth n b h K s ≤ x
  omega

/-- A word of an already emitted triple survives both the actual strict-side
scatter/append and the subsequent native declaration check. -/
theorem StrictReturn.directory_word {D : PacketRowData n d blocks b h K s} {A : SideData n d blocks b h}
    {pub : Arg → Word w} {src : Set ℕ} {actual : ℕ} {r t : Bank w} {m mt : Memory w}
    (ready : SideReady D A pub src r m) (ret : StrictReturn D A src actual r m t mt) (x : ℕ)
    (singles : A.bank+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ x) (old : x < A.out)
    (subtotal : actual+(n+1) ≤ x) (scratch : LocalRow.head (layout D A.power A.header) n b h K s+8+h ≤ x) :
    mt x = m x := by
  obtain ⟨u,mu,side,check⟩ := ret.stages
  have eqCheck := check.outside x ⟨.inr subtotal,.inr scratch⟩
  have eqAppend := (OwnedVertex.rowImage_frame (blocks := blocks) D.axis D.pair D.high D.base D.stride
    (selectorWidth n K h) A.out (readings (scattered D A m)) (packetTrials n d blocks)).2 x old
  have eqScatter := scattered_after_singletons D A m x ready.stride.ge ready.packetsBeforeSingletons singles
  exact Fin.ext (eqCheck.trans (((congrFun side.image x).trans eqAppend).trans (congrArg Fin.val eqScatter)))

/-- On the allocated team frame every past triple is protected. The bound follows
from the native allocation and checker layout even for addresses outside the input source set. -/
theorem PhysicalSetup.strict_directory_word {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
    {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
    {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {original m mt : Memory w}
    {r t : Bank w} {src : Set ℕ} (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (pair : Symbols l.d) (high : Bool) (sel cross out : ℕ)
    (ready : SideReady (A.packet pair high sel cross) (A.side power l.header out) pub src r m)
    (ret : StrictReturn (A.packet pair high sel cross) (A.side power l.header out) src actual r m t mt)
    {x : ℕ} (past : base ≤ x) (below : x < out) : mt x = m x := by
  have highBank := P.allocation.orderSingles.trans past
  have scratch := P.afterScratch.trans ((Nat.le_add_right ..).trans highBank)
  have subtotal : actual+(n+1) ≤ A.packetBase :=
    P.checker.beforeClaim.trans ((Nat.le_add_right ..).trans P.checker.beforeBank)
  have packet : A.packetBase ≤ LocalRow.head (TeamRowSources.rowLayout A l power) n b h K s :=
    LocalRow.bank_le_head (TeamRowSources.rowLayout A l power) n b h K s
  exact ret.directory_word ready x highBank below
    (subtotal.trans (packet.trans ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans scratch)))) scratch

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedDiagonalSound
section
/-! # Reading the actual private choices of an arbitrary returned diagonal role

Only the singleton scatter can draw private bits. Its actual chronological event
word determines the scattered bank even if it differs from the supplied witness.
The unsigned checker reads the declaration and preserves the recovered bank,
previous vertex records and the source words of later roles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages Physical Physical.Owned Scatter Padding.Banks
open TeamRowSources VPVNP.BurstRAM DiagonalResidueRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}
variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
variable {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {original m mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}

/-- The complete return has precisely its recovered private singleton word. Its checker
proves the claimed row, retains the true bank and leaves every previous vertex address alone.
The argument uses only the decoded declaration and native readiness conditions. -/
theorem diagonal_role_recover (g : Fin l.d)
    (ready : DiagonalReady A l power g pub r m)
    (protection : OwnedStages.Protected (rowLayout A l power) n (pub 0).val (source l power n))
    (input : CheckImage (rowLayout A l power) (source l power n) n actual claimed rows m)
    (space : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed)
    (labelsFit : l.d^(n+1) ≤ 2^w) (capFit : declarationCap n l.d blocks b h s < 2^w)
    (afterScratch : LocalRow.head (rowLayout A l power) n b h K s+8+h ≤ A.singleBase)
    (afterSingles : A.singleBase+l.d^(n+1)*l.d^(n+1)*(blocks*(h*b)) ≤ base)
    (checkSafe : ∀ x ∈ source l power n, LocalRow.Protected n h actual
      (LocalRow.head (rowLayout A l power) n b h K s) x)
    (run : Runs pub mac (diagonalRole n b h K s) r m es t mt) :
    let q := key (g,g)
    let D := A.single g g (l.view q) (l.crossing q)
    let E := D.withTape (ChoiceTape.extend (es.flatMap TeamRAM.Event.choices))
    TraceOK es (rowChoices E.selected E.localBits) es.length ∧
      readings t 7 = readings r 7 ∧ readings t 22 = readings r 22 ∧ readings t 23 = readings r 23 ∧
      (∀ j, subtotals itemRow (crossCount b s A.select) A.axis (Sym2.mk g g) j = rows (Sym2.mk g g) j) ∧
      (∀ x, A.BankWord x → mt x = (E.before m (singlePairTrials n l.d)).2 x) ∧
      (∀ x ∈ source l power n, mt x = m x) ∧ ∀ x ≥ base, mt x = m x := by
  intro q D E
  obtain ⟨gs,u,mu,hs,rfl,stage,checker⟩ := CellDispatch.seq_split run
  have unsigned := checker.unsigned_events (LocalRow.diagonalChecked_unsigned n b h K s)
  have quiet : TraceOK hs [] hs.length :=
    ⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (unsigned e he).1,fun e he => (unsigned e he).2⟩
  have tape : (gs++hs).flatMap TeamRAM.Event.choices = gs.flatMap TeamRAM.Event.choices := by
    simp only [List.flatMap_append,quiet.2.1,List.append_nil]
  let L := rowLayout A l power
  let rowBits := gs.flatMap TeamRAM.Event.choices
  let recovered := D.withTape (ChoiceTape.extend rowBits)
  have identified : E = recovered := congrArg (fun bits => D.withTape (ChoiceTape.extend bits)) tape
  obtain ⟨trace,_,held,_,_,image⟩ := singleStage_recover pub mac L D (source l power n) r m
    ready.entry ready.selector ready.crossing ready.loaded ready.fit ready.prepared ready.fields.1 ready.fields.2
    ready.labels ready.bank ready.room.frameFit ready.room.keys ready.room.allocation stage
  change mu = (recovered.before m (singlePairTrials n l.d)).2 at image
  have prep : recovered.PreparedRow (source l power n) m := D.prepared_withTape _ m ready.prepared
  have keep x (hx : x ∈ source l power n) : mu x = m x :=
    (congrFun image x).trans (recovered.before_source m prep _ x hx)
  have im := input.transfer keep
  have en := ready.entry.keep held
  have checked := (LocalRow.diagonalChecked_run pub mac u mu L A.axis g b h K s actual claimed A.select rows
    (protection.loaded ready.loaded keep) im.actualAt im.claimedAt im.table space rfl labelsFit capFit
    en.zero en.one en.axis en.left en.right).sound checker
  obtain ⟨truth,ret⟩ := checked
  rw [identified]
  refine ⟨?_,ret.vertex.trans (congrArg Fin.val (held 7 (by decide))),
    ret.cursor.trans (congrArg Fin.val (held 22 (by decide))),
    ret.bound.trans (congrArg Fin.val (held 23 (by decide))),truth,?_,?_,?_⟩
  · have joined := trace.append quiet
    rw [List.append_nil] at joined
    refine ⟨rfl,joined.2.1.trans ?_,joined.2.2⟩
    congr! 1
  · intro x word
    exact (Fin.ext (ret.outside x (checker_bank_protected A power l.header actual claimed (readings pub 0)
      space afterScratch x word))).trans (congrFun image x)
  · intro x hx
    exact (Fin.ext (ret.outside x (checkSafe x hx))).trans (keep x hx)
  · intro x hx
    have above := afterSingles.trans hx
    have single : A.singleBase ≤ x := (Nat.le_add_right ..).trans above
    have low : actual+(n+1) ≤ L.bank :=
      space.beforeClaim.trans ((Nat.le_add_right ..).trans space.beforeBank)
    have head := LocalRow.bank_le_head L n b h K s
    have hi : LocalRow.head L n b h K s+8+h ≤ x := afterScratch.trans single
    have check := ret.outside x ⟨.inr (by omega),.inr hi⟩
    exact (Fin.ext check).trans ((congrFun image x).trans (recovered.final_outside m _ x (.inr above)))

/-- The physical setup and actual outer prepare supply all the operands for inverting
an arbitrary normal return, including the true grouping coordinate and public owner cursor. -/
theorem PhysicalSetup.diagonal_role_sound (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (g : Fin l.d) (same : ∀ x ∈ source l power n, m x = original x)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m))
    (run : Runs pub mac (diagonalRole n b h K s) r m es t mt) :
    let q := key (g,g)
    let D := A.single g g (l.view q) (l.crossing q)
    let E := D.withTape (ChoiceTape.extend (es.flatMap TeamRAM.Event.choices))
    TraceOK es (rowChoices E.selected E.localBits) es.length ∧
      readings t 7 = readings r 7 ∧ readings t 22 = q ∧ readings t 23 = l.d*l.d ∧
      (∀ j, subtotals itemRow (crossCount b s A.select) A.axis (Sym2.mk g g) j = rows (Sym2.mk g g) j) ∧
      (∀ x, A.BankWord x → mt x = (E.before m (singlePairTrials n l.d)).2 x) ∧
      (∀ x ∈ source l power n, mt x = m x) ∧ ∀ x ≥ base, mt x = m x := by
  have before : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  have ready := diagonal_ready P.seed P.allocation g r before same prep
  have protect : OwnedStages.Protected (rowLayout A l power) n (pub 0).val (source l power n) := by
    change OwnedStages.Protected _ _ (readings pub 0) _
    rw [P.seed.frame]
    exact frame_protected
  obtain ⟨trace,vert,cur,bound,rest⟩ := diagonal_role_recover g ready protect (P.image.transfer same) P.checker
    P.labelsFit P.capFit P.afterScratch P.allocation.orderSingles P.checkSafe run
  exact ⟨trace,vert,cur.trans prep.cursor,bound.trans prep.bound,rest⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedRoleCosts
section
/-! # Charging the row programs at their actual dispatch keys

The quotient and remainder of the native counter select an ordered endpoint
view. Its physical role allowance is exactly the sum used by the scatter,
vertex emission and declaration check on that side. The same keys occur in
the linear team clock and in its sum over ordered symbol pairs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.OwnedStages Physical Scatter Padding.Banks TeamRowSources TeamRowClock

variable {n d blocks b h K s : ℕ}

/-- Physical role allowance for the native outer row cursor, with zero outside
the allocated table of ordered pairs. -/
def physicalCostAt (l : TeamRowPrepare.Layout) (blocks b h K s : ℕ) (axis : Fin (n+1)) (q : ℕ) :=
  roleAt (physicalRoleTicks blocks b h K s axis : Fin l.d → Fin l.d → ℕ) q

/-- A valid outer cursor retrieves the two symbols of its finite product index. -/
theorem physicalCostAt_pair (l : TeamRowPrepare.Layout) (blocks b h K s : ℕ) (axis : Fin (n+1))
    (q : Fin (l.d*l.d)) :
    physicalCostAt l blocks b h K s axis q.val =
      physicalRoleTicks blocks b h K s axis (pairAt l.d q).1 (pairAt l.d q).2 := by
  simp only [physicalCostAt,roleAt,dite_eq_left q.isLt,Fin.eta,pairAt]

/-- The key of an oriented pair addresses its exact charged role. -/
theorem physicalCostAt_key (l : TeamRowPrepare.Layout) (blocks b h K s : ℕ) (axis : Fin (n+1))
    (alphabet : l.d = d) (p : Fin d × Fin d) :
    physicalCostAt l blocks b h K s axis (key p) = physicalRoleTicks blocks b h K s axis p.1 p.2 := by
  subst d
  exact roleAt_pair _ p.1 p.2

private theorem strict_check (i : Fin (n+1)) (pair : Symbols d) :
    strictCheckTicks i pair blocks b h K s = LocalRow.strictTicks n b h K s blocks i pair := by
  simp only [strictCheckTicks,LocalRow.strictTicks,show LocalRow.finish.slots = 5 from rfl,Nat.add_assoc]

private theorem diagonal_check (i : Fin (n+1)) (g : Fin d) :
    diagonalCheckTicks i g blocks b h K s = LocalRow.diagonalTicks n b h K s blocks i g := by
  simp only [diagonalCheckTicks,LocalRow.diagonalTicks,show LocalRow.finish.slots = 5 from rfl,Nat.add_assoc]

/-- Both possible endpoint orders of a strict row charge the physical packet,
the two singleton orientations, the directory pass and the strict checker. -/
theorem strictRole_ticks (D : PacketRowData n d blocks b h K s) (S : SideData n d blocks b h) :
    physicalRoleTicks blocks b h K s D.axis (oriented D.pair D.high).1 (oriented D.pair D.high).2 =
      sideCost D S + LocalRow.strictTicks n b h K s blocks D.axis D.pair := by
  let first := D.singletonRow D.pair.val.1 D.pair.val.2 S.bank 0 0 S.value
  let second := D.singletonRow D.pair.val.2 D.pair.val.1 S.bank 0 0 S.value
  have cost := strict_stage_cost (K := K) (s := s) D.axis D.pair first second
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  dsimp only at cost
  rw [strict_check] at cost
  cases high : D.high
  · exact cost.1
  · exact cost.2

/-- On the actual directed key, the physical cost equals the allowance of
`strictRole_run` for the real packet and singleton bank data. -/
theorem physicalCostAt_strict (l : TeamRowPrepare.Layout) (A : Data n d blocks b h K s)
    (alphabet : l.d = d) (pair : Symbols d) (high : Bool) (sel cross power header out : ℕ) :
    physicalCostAt l blocks b h K s A.axis (key (oriented pair high)) =
      sideCost (A.packet pair high sel cross) (A.side power header out) +
        LocalRow.strictTicks n b h K s blocks A.axis pair := by
  rw [physicalCostAt_key l blocks b h K s A.axis alphabet]
  exact strictRole_ticks (A.packet pair high sel cross) (A.side power header out)

/-- A repeated-symbol dispatch key pays exactly one singleton pass and the
actual diagonal declaration checker. -/
theorem physicalCostAt_diagonal (l : TeamRowPrepare.Layout) (A : Data n d blocks b h K s)
    (alphabet : l.d = d) (g : Fin d) (sel cross : ℕ) :
    physicalCostAt l blocks b h K s A.axis (key (g,g)) =
      singleStageCost (A.single g g sel cross) + LocalRow.diagonalTicks n b h K s blocks A.axis g := by
  rw [physicalCostAt_key l blocks b h K s A.axis alphabet,← diagonal_check]
  exact diagonal_stage_cost _ _ _ rfl rfl rfl

/-- The linear native scan charges each role exactly when the physical owner
table assigns its first symbol to the team. Setup and the final guard occur once. -/
theorem ticks_physicalCostAt (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ)
    (blocks b h K s : ℕ) (axis : Fin (n+1)) :
    ticks l owner (physicalCostAt l blocks b h K s axis) =
      TeamRowPrepare.setup.slots + teamClock (fun u : Fin l.d => owner u.val) l.teamID
        (TeamRowPrepare.prepare.slots+5) (physicalRoleTicks blocks b h K s axis) + 1 := by
  rw [ticks,linear_teamClock]
  simp only [physicalCostAt,roleAt_pair]

/-- Changing from the dispatch alphabet to the schedule's equal alphabet gives
the exact clock used by `checkedTeamTicks_le_sq` and its eventual exterior bound. -/
theorem ticks_at_scheduled_alphabet (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ)
    (blocks b h K s : ℕ) (axis : Fin (n+1)) (alphabet : l.d = d) :
    ticks l owner (physicalCostAt l blocks b h K s axis) =
      ticks l owner (roleAt (physicalRoleTicks blocks b h K s axis : Fin d → Fin d → ℕ)) := by
  subst d
  rfl

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalRoles
section
/-! # Genuine native role histories for every physical row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Physical.Owned Scatter Padding.Banks TeamRowSources Tally
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}

/-- The two possible verified native role histories on a directed symbol row. -/
inductive PhysicalStages (A : Data n l.d blocks b h K s) (power actual : ℕ)
    (pub : Arg → Word w) (r : Bank w) (m : Memory w) (t : Bank w) (mt : Memory w) :
    Fin l.d × Fin l.d → Prop
  | strict (p : Symbols l.d) (high : Bool) (out : ℕ)
      (ready : SideReady (A.packet p high (l.view (key (oriented p high))) (l.crossing (key (oriented p high))))
        (A.side power l.header out) pub (source l power n) r m)
      (result : StrictReturn (A.packet p high (l.view (key (oriented p high))) (l.crossing (key (oriented p high))))
        (A.side power l.header out) (source l power n) actual r m t mt) : PhysicalStages A power actual pub r m t mt
        (oriented p high)
  | diagonal (g : Fin l.d)
      (verified : LocalRow.Return h actual (LocalRow.head (rowLayout A l power) n b h K s)
        (readings r) (readings (A.rowMem g g (l.view (key (g,g))) (l.crossing (key (g,g))) m))
        (subtotals itemRow (crossCount b s A.select) A.axis (Sym2.mk g g)) (.ofWords t mt)) :
        PhysicalStages A power actual pub r m t mt (g,g)

/-- The native return carries the real bank writes, source preservation, all
three loop cursors, and the concrete scatter/checker stages. -/
structure PhysicalReturn (A : Data n l.d blocks b h K s) (power actual : ℕ)
    (pub : Arg → Word w) (v : Fin l.d × Fin l.d) (r : Bank w) (m : Memory w) (t : Bank w) (mt : Memory w) : Prop where
  vertex : readings t 7 = readings r 7 + (if v.1 = v.2 then 0 else 3*strictVertices n l.d blocks)
  cursor : readings t 22 = key v
  bound : readings t 23 = l.d*l.d
  sourceWords : ∀ x ∈ source l power n, mt x = m x
  bankWords : ∀ x, A.BankWord x → mt x = A.rowMem v.1 v.2 (l.view (key v)) (l.crossing (key v)) m x
  stages : PhysicalStages A power actual pub r m t mt v

variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
variable {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {original m : Memory w}

private theorem strict_ne (p : Symbols l.d) (high : Bool) : (oriented p high).1 ≠ (oriented p high).2 := by
  cases high
  · exact p.property.ne
  · exact p.property.ne'

private theorem strictTape (A : Data n l.d blocks b h K s) (p : Symbols l.d) (high : Bool) :
    let v := oriented p high
    let q := key v
    A.privateTapeAt l q = rowChoices packetTrialValid (A.packet p high (l.view q) (l.crossing q)).choices := by
  intro v q
  have hq : q < l.d*l.d := (finProdFinEquiv v).isLt
  have pair : pairAt l.d ⟨q,hq⟩ = v := finProdFinEquiv.symm_apply_apply v
  rw [Data.privateTapeAt,dite_eq_left hq,pair,Data.privateRowBits]
  cases high
  · exact dite_eq_left p.property
  · simp only [v,oriented,ite_true,Prod.fst_swap,Prod.snd_swap,Prod.swap_swap,
      dite_eq_right (not_lt_of_ge p.property.le),dite_eq_left p.property]

private theorem strictBank (A : Data n l.d blocks b h K s) (p : Symbols l.d) (high : Bool)
    (sel cross : ℕ) (m : Memory w) :
    A.rowMem (oriented p high).1 (oriented p high).2 sel cross m = A.strictMem p high sel cross m := by
  cases high
  · exact dite_eq_left p.property
  · simp only [Data.rowMem,oriented,ite_true,Prod.fst_swap,Prod.snd_swap,
      dite_eq_right (not_lt_of_ge p.property.le),dite_eq_left p.property]

/-- Execute an authentic strict row starting from the actual prepared registers and resident delivered streams. -/
theorem PhysicalSetup.strictRun (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (mac : TeamOpcode.Macros w 8) (p : Symbols l.d) (high : Bool) (owned : owner (oriented p high).1 = l.teamID)
    (r : Bank w) (same : ∀ x ∈ source l power n, m x = original x)
    (output : readings r 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key (oriented p high)))
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (oriented p high)) (.ofWords r m)) :
    let v := oriented p high
    let q := key v
    TraceRun pub mac (strictRole n b h K s) r m (A.privateTapeAt l q) (physicalCostAt l blocks b h K s A.axis q)
      (PhysicalReturn A power actual pub v r m) := by
  intro v q
  let out := base+3*vertexPrefix l (wordOwner owner) n blocks q
  have before : base ≤ out := Nat.le_add_right ..
  have room := P.strictRoom p high owned
  have ready := strict_ready P.seed P.allocation p high r out output before room same prep
    (P.selectorWords p high owned) (P.crossingWords p high owned)
  have dir (x : ℕ) (hx : x ∈ source l power n) : x < out ∨ out+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ x := by
    rcases P.allocation.outside hx with low | hi
    · have packet : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans P.allocation.orderPackets
      have single : A.singleBase ≤ base := (Nat.le_add_right ..).trans P.allocation.orderSingles
      exact Or.inl (low.trans_le (packet.trans (single.trans before)))
    · exact Or.inr (room.trans hi)
  have run := strictRole_run (mac := mac) (A.packet p high (l.view q) (l.crossing q)) (A.side power l.header out) r m ready
    actual claimed rows (P.image.transfer same) P.checker P.labelsFit P.packetFit P.capFit P.authentic dir P.checkSafe
  rw [strictTape A p high,physicalCostAt_strict l A rfl p high (l.view q) (l.crossing q) power l.header out]
  apply run.mono le_rfl
  intro t mt ht
  have vertex : readings t 7 = out+(2*blocks*(l.d.choose 2)^n)*(3*2^n) := ht.vertex
  obtain ⟨u,mu,side,verified⟩ := ht.stages
  refine ⟨?_,ht.cursors.1.trans prep.cursor,ht.cursors.2.trans prep.bound,ht.source,?_,.strict p high out ready ht⟩
  · rw [ite_eq_right (strict_ne p high),output,vertex]
    simp only [strictVertices,out,q,v,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  · intro x hx
    rw [strictBank A p high]
    exact (Fin.ext (verified.outside x (checker_bank_protected A power l.header actual claimed _
      P.checker P.afterScratch x hx))).trans (A.strictSide_words p high _ _ power l.header out ready side x hx)

/-- Execute the one-family diagonal callback, using the empty common crossing stream and the local private bits. -/
theorem PhysicalSetup.diagonalRun (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (mac : TeamOpcode.Macros w 8) (g : Fin l.d) (r : Bank w) (same : ∀ x ∈ source l power n, m x = original x)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m)) :
    let q := key (g,g)
    TraceRun pub mac (diagonalRole n b h K s) r m (A.privateTapeAt l q) (physicalCostAt l blocks b h K s A.axis q)
      (PhysicalReturn A power actual pub (g,g) r m) := by
  intro q
  have room : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  have run := diagonalRole_dispatch_framed mac P.seed P.allocation g r room same prep P.image P.authentic
    P.checker P.labelsFit P.capFit P.afterScratch P.checkSafe
  rw [physicalCostAt_diagonal l A rfl g (l.view q) (l.crossing q)]
  apply run.mono le_rfl
  rintro t mt ⟨⟨vertex,cursor,bound,_,bank,src⟩,checked⟩
  exact ⟨by simpa only [ite_true,Nat.add_zero] using vertex,cursor,bound,src,bank,.diagonal g checked⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalRun
section
/-! # Native execution of every owned row and publication of the verified banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Physical.Owned Scatter Padding.Banks TeamRowSources Tally
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}
variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
variable {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {original m : Memory w}

/-- Choose the physical role by the two actual symbols returned by the native preparation. -/
theorem PhysicalSetup.roleRun (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (mac : TeamOpcode.Macros w 8) (v : Fin l.d × Fin l.d) (owned : owner v.1 = l.teamID)
    (r : Bank w) (same : ∀ x ∈ source l power n, m x = original x)
    (output : readings r 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key v) (.ofWords r m)) :
    TraceRun pub mac (if v.1 = v.2 then diagonalRole n b h K s else strictRole n b h K s) r m
      (A.privateTapeAt l (key v)) (physicalCostAt l blocks b h K s A.axis (key v))
      (PhysicalReturn A power actual pub v r m) := by
  rcases v with ⟨a,e⟩
  change TraceRun pub mac (if a = e then _ else _) _ _ _ _ _
  rcases lt_trichotomy a e with lo | eq | hi
  · rw [ite_eq_right lo.ne]
    exact P.strictRun mac ⟨(a,e),lo⟩ false owned r same output prep
  · subst e
    rw [ite_eq_left rfl]
    exact P.diagonalRun mac a r same prep
  · rw [ite_eq_right hi.ne']
    exact P.strictRun mac ⟨(e,a),hi⟩ true owned r same output prep

/-- Native completion carries the real vertex count, every local packet and singleton read,
and the preserved source words. The pre-publication memory is the genuine return of the row scan. -/
structure PhysicalCompletion (A : Data n l.d blocks b h K s) (owner : Fin l.d → ℕ)
    (power base : ℕ) (original : Memory w) (J : ℕ → Memory w → Prop) (t : Bank w) (mt : Memory w) : Prop where
  vertex : readings t 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (l.d*l.d)
  views : ∀ x : View n l.d blocks (h*b), owner (x.row A.axis).1 = l.teamID → A.Holds mt x
  count : readings mt (l.frame+46) = vertexPrefix l (wordOwner owner) n blocks (l.d*l.d)
  sourceWords : ∀ a ∈ source l power n, a ≠ l.frame+46 → mt a = original a
  publication : ∃ pre : Memory w, J (l.d*l.d) pre ∧ mt = publishVertexCount pre l.frame
    (vertexPrefix l (wordOwner owner) n blocks (l.d*l.d))

/-- Execute the complete native program. An additional property of the returned memory
can be propagated by inspecting its genuine scatter and checker histories on each owned row. -/
theorem PhysicalSetup.physical_run_induction (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (mac : TeamOpcode.Macros w 8) (r : Bank w) (J : ℕ → Memory w → Prop) (start : J 0 original)
    (skip : ∀ v : Fin l.d × Fin l.d, owner v.1 ≠ l.teamID → ∀ mu, J (key v) mu → J (key v+1) mu)
    (step : ∀ v : Fin l.d × Fin l.d, owner v.1 = l.teamID → ∀ u mu t mt,
      J (key v) mu → readings u 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key v) →
      PhysicalStages A power actual pub u mu t mt v → J (key v+1) mt) :
    TraceRun pub mac (ownedGroups n b h K s) r original (choices l (wordOwner owner) (A.privateTapeAt l))
      (4+(ticks l (wordOwner owner) (physicalCostAt l blocks b h K s A.axis)+11))
      (PhysicalCompletion A owner power base original J) := by
  let I (q : ℕ) (mu : Memory w) := (∀ a ∈ source l power n, mu a = original a) ∧ A.Past (l := l) owner q mu ∧ J q mu
  have first : I 0 original := ⟨fun _ _ => rfl,A.past_zero owner original,start⟩
  have inventory (q : ℕ) (mu : Memory w) (hi : I q mu) := P.inventory hi.1
  have pairKey (q : Fin (l.d*l.d)) : key (pairAt l.d q) = q.val :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
  have ownerEq (q : Fin (l.d*l.d)) : wordOwner owner (q.val/l.d) = owner (pairAt l.d q).1 := by
    have digit := (key_digits (pairAt l.d q)).1
    rw [pairKey q] at digit
    rw [digit,wordOwner,dite_eq_left (pairAt l.d q).1.isLt]
  have miss (q : ℕ) (hq : q < l.d*l.d) (ho : wordOwner owner (q/l.d) ≠ l.teamID)
      (mu : Memory w) (hi : I q mu) : I (q+1) mu := by
    let f : Fin (l.d*l.d) := ⟨q,hq⟩
    have foreign : owner (pairAt l.d f).1 ≠ l.teamID := (ownerEq f) ▸ ho
    have old : J (key (pairAt l.d f)) mu := (pairKey f).symm ▸ hi.2.2
    have vk : key (pairAt l.d f) = q := pairKey f
    exact ⟨hi.1,Data.Past.skip f hi.2.1 foreign,by simpa only [vk] using skip _ foreign mu old⟩
  have visit (q : ℕ) (hq : q < l.d*l.d) (ho : wordOwner owner (q/l.d) = l.teamID)
      (u : Bank w) (mu : Memory w) (hi : I q mu)
      (output : readings u 7 = base+3*vertexPrefix l (wordOwner owner) n blocks q)
      (prep : TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu)) :
      TraceRun pub mac (if q/l.d = q%l.d then diagonalRole n b h K s else strictRole n b h K s) u mu
        (A.privateTapeAt l q) (physicalCostAt l blocks b h K s A.axis q) (fun t mt =>
          I (q+1) mt ∧ readings t 7 = readings u 7+(if q/l.d = q%l.d then 0 else 3*strictVertices n l.d blocks) ∧
          readings t 22 = q ∧ readings t 23 = l.d*l.d) := by
    let f : Fin (l.d*l.d) := ⟨q,hq⟩
    let v := pairAt l.d f
    have vk : key v = q := pairKey f
    have owned : owner v.1 = l.teamID := (ownerEq f) ▸ ho
    have digits := key_digits v
    rw [vk] at digits
    have eq : (q/l.d = q%l.d) ↔ (v.1 = v.2) := by rw [digits.1,digits.2]; exact ⟨Fin.ext,congrArg Fin.val⟩
    have branch {α : Type} (x y : α) : (if q/l.d = q%l.d then x else y) = (if v.1 = v.2 then x else y) := by
      by_cases hd : q/l.d = q%l.d
      · simp only [ite_eq_left hd,ite_eq_left (eq.mp hd)]
      · simp only [ite_eq_right hd,ite_eq_right (fun hv => hd (eq.mpr hv))]
    have output' : readings u 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key v) := vk.symm ▸ output
    have run := P.roleRun mac v owned u hi.1 output' (vk.symm ▸ prep)
    rw [branch,branch]
    rw [vk] at run
    apply run.mono le_rfl
    intro t mt ret
    have next : A.Past (l := l) owner (q+1) mt := P.past_step f hi.2.1 (by simpa only [vk] using ret.bankWords)
    exact ⟨⟨fun x hx => (ret.sourceWords x hx).trans (hi.1 x hx),next,
      by simpa only [vk] using step v owned u mu t mt (vk.symm ▸ hi.2.2) output' ret.stages⟩,
      ret.vertex,ret.cursor.trans vk,ret.bound⟩
  have run := ownedGroups_run pub mac n blocks b h K s l (wordOwner owner) (physicalCostAt l blocks b h K s A.axis)
    (A.privateTapeAt l) I base r original P.fits P.seed.frame first inventory miss visit
  apply run.mono le_rfl
  rintro t mt ⟨vertex,pre,hi,published⟩
  obtain ⟨views,count,src⟩ := P.publish_readback hi.2.1 hi.1 published
  exact ⟨vertex,views,count,src,pre,hi.2.2,published⟩

/-- All owned row inputs are correct in the final returned memory of the assembled native evaluator. -/
theorem ownedGroups_physical_run (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (mac : TeamOpcode.Macros w 8) (r : Bank w) :
    TraceRun pub mac (ownedGroups n b h K s) r original (choices l (wordOwner owner) (A.privateTapeAt l))
      (4+(ticks l (wordOwner owner) (physicalCostAt l blocks b h K s A.axis)+11))
      (PhysicalCompletion A owner power base original (fun _ _ => True)) :=
  P.physical_run_induction mac r (fun _ _ => True) trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedReturn
section
/-! # Reconstructing the native group traversal and vertex publication

The row induction starts at the vertex pointer read from field 78 and visits
the actual branches in order. Each returning branch sees the vertex cursor for
its own prefix. The final store publishes the number of those vertex triples
in field 46.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CellDispatch VPVNP.BurstRAM TeamRowPrepare

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The exact four portions of a returning group program, including their
chronological events and the physical memory immediately before publication. -/
structure OwnedReturnTrace (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) (n b h K s : ℕ) (r : Bank w) (original : Memory w)
    (es : List (TeamRAM.Event w)) (t : Bank w) (mt : Memory w) where
  /-- Register bank after loading the directory pointer from frame field 78. -/
  initial : Bank w
  /-- Bank at ordinal zero after calculating the square row bound. -/
  scanStart : Bank w
  /-- Bank after the final ordered pair and the terminating loop guard. -/
  afterScan : Bank w
  /-- Complete memory image at entry to the count publication routine. -/
  pre : Memory w
  /-- Actual events of the initial pointer load. -/
  startEvents : List (TeamRAM.Event w)
  /-- Actual events of the row ordinal and bound initialization. -/
  setupEvents : List (TeamRAM.Event w)
  /-- One inner role history for each row ordinal, empty for an unowned row. -/
  rows : List (List (TeamRAM.Event w))
  /-- Complete row-loop trace, including preparation, dispatch, and cursor increments. -/
  rowEvents : List (TeamRAM.Event w)
  /-- Actual events computing and storing the final count in frame field 46. -/
  finishEvents : List (TeamRAM.Event w)
  start : Runs pub mac startVertices r original startEvents initial original
  setup : Runs pub mac TeamRowPrepare.setup initial original setupEvents scanStart original
  history : ReturnedRows pub mac l (strictRole n b h K s) (diagonalRole n b h K s)
    0 scanStart original rows rowEvents afterScan pre
  finish : Runs pub mac finishVertices afterScan pre finishEvents t mt
  chronology : es = startEvents ++ ((setupEvents ++ rowEvents) ++ finishEvents)

variable {l : Layout} {n blocks b h K s : ℕ} {r : Bank w} {original : Memory w}
variable {es : List (TeamRAM.Event w)} {t : Bank w} {mt : Memory w}

/-- Replay all four pieces of the recovered history. -/
theorem OwnedReturnTrace.runs (H : OwnedReturnTrace pub mac l n b h K s r original es t mt) :
    Runs pub mac (ownedGroups n b h K s) r original es t mt := by
  rw [H.chronology]
  exact H.start.seq ((H.setup.seq H.history.runs).seq H.finish)

/-- The private tape is the chronological concatenation of just the inner
role words. All events, including the final public count store, have positive sign. -/
theorem OwnedReturnTrace.traceOK (H : OwnedReturnTrace pub mac l n b h K s r original es t mt) :
    DiagonalResidueRAM.TraceOK es (H.rows.flatMap (List.flatMap TeamRAM.Event.choices)) es.length := by
  refine ⟨rfl,?_,H.runs.positive (ownedGroups_positive ..)⟩
  have zero {c : Code} {a ma fs z mz} (run : Runs pub mac c a ma fs z mz) (u : c.unsigned = true) :
      fs.flatMap TeamRAM.Event.choices = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => (run.unsigned_events u e he).1
  apply (congrArg (List.flatMap TeamRAM.Event.choices) H.chronology).trans
  simp only [List.flatMap_append,zero H.start (by decide),zero H.setup (by decide),zero H.finish (by decide),
    List.nil_append,List.append_nil,H.history.choices]

/-- Invert every actual return of the finite owned-group program. The
induction hypothesis may describe the entire private memory image and the
immutable deck. At each owned row the callback receives the true directory
cursor and a run of the concrete branch selected by the two symbols. -/
theorem ownedGroups_return_induction (n blocks b h K s : ℕ) (l : Layout) (owner : ℕ → ℕ)
    (I : ℕ → Memory w → Prop) (base : ℕ) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    (initial : I 0 original)
    (inventory : ∀ q mu, I q mu → l.Fields (readings mu) ∧ readings mu (l.frame+78) = base ∧
      ∀ g < l.d, readings mu (l.ownerBase+g) = owner g)
    (skip : ∀ q < l.d*l.d, owner (q/l.d) ≠ l.teamID → ∀ mu, I q mu → I (q+1) mu)
    (visit : ∀ q < l.d*l.d, owner (q/l.d) = l.teamID → ∀ u mu, I q mu →
      readings u 7 = base+3*vertexPrefix l owner n blocks q →
      ReadyRow l (readings mu) q (.ofWords u mu) → ∀ ys v mv,
      Runs pub mac (if q/l.d = q%l.d then diagonalRole n b h K s else strictRole n b h K s) u mu ys v mv →
      I (q+1) mv ∧ readings v 7 = readings u 7+(if q/l.d = q%l.d then 0 else 3*strictVertices n l.d blocks) ∧
        readings v 22 = q ∧ readings v 23 = l.d*l.d)
    (run : Runs pub mac (ownedGroups n b h K s) r original es t mt) :
    let N := l.d*l.d
    let count := vertexPrefix l owner n blocks N
    ∃ H : OwnedReturnTrace pub mac l n b h K s r original es t mt,
      readings H.scanStart 7 = base ∧ I N H.pre ∧ readings t 7 = base+3*count ∧
        mt = publishVertexCount H.pre l.frame count ∧ readings mt (l.frame+46) = count := by
  let J (q : ℕ) (v : Word w) (m : Memory w) := I q m ∧ v.val = base+3*vertexPrefix l owner n blocks q
  have room : l.frame+78 < 2^w := by have := fit.frameFit; omega
  have step {q : ℕ} {a : Bank w} {ma ys v mv} (hq : q < l.d*l.d) (hj : J q (a 7) ma)
      (rd : ReadyRow l (readings ma) q (.ofWords a ma))
      (actual : Visit pub mac l (strictRole n b h K s) (diagonalRole n b h K s) q a ma ys v mv) :
      Next l J q v mv := by
    have gd : q/l.d < l.d := (pairAt l.d ⟨q,hq⟩).1.isLt
    have word := (inventory q ma hj.1).2.2 _ gd
    cases actual with
    | skip miss =>
      have other : owner (q/l.d) ≠ l.teamID := word ▸ miss
      refine ⟨⟨skip q hq other ma hj.1,?_⟩,rd.cursor,rd.bound⟩
      simpa only [vertexPrefix,Finset.sum_range_succ,other,false_and,ite_false,Nat.add_zero] using hj.2
    | offDiagonal owned different role =>
      have own : owner (q/l.d) = l.teamID := word ▸ owned
      have hc := visit q hq own a ma hj.1 hj.2 rd _ _ _ (by simpa only [ite_eq_right different] using role)
      refine ⟨⟨hc.1,?_⟩,hc.2.2⟩
      change readings _ 7 = _
      have cursor : readings a 7 = _ := hj.2
      simp [hc.2.1,cursor,vertexPrefix,Finset.sum_range_succ,own,different,Nat.mul_add,Nat.add_assoc]
    | onDiagonal owned equal role =>
      have own : owner (q/l.d) = l.teamID := word ▸ owned
      have hc := visit q hq own a ma hj.1 hj.2 rd _ _ _ (by simpa only [ite_eq_left equal] using role)
      refine ⟨⟨hc.1,?_⟩,hc.2.2⟩
      change readings _ 7 = _
      have cursor : readings a 7 = _ := hj.2
      simp only [hc.2.1,cursor,vertexPrefix,Finset.sum_range_succ,equal,ne_self_iff_false,and_false,ite_false,
        ite_true,Nat.add_zero]
  obtain ⟨startEvents,init,mi,tail,rfl,start,rest⟩ := seq_split run
  obtain ⟨_,_,beginning,sameMem⟩ := startVertices_return frame room (inventory 0 original initial).2.1 start
  subst mi
  obtain ⟨scanEvents,afterScan,pre,finishEvents,rfl,scanRun,finishRun⟩ := seq_split rest
  have atZero : J 0 (init 7) original := ⟨initial,by simpa [vertexPrefix,readings] using beginning⟩
  obtain ⟨setupEvents,a,rows,rowEvents,rfl,setupRun,history,hj,_,_⟩ := scan_decode_indexed J fit frame
    (fun h => (inventory _ _ h.1).1) step atZero scanRun
  have countAt : readings afterScan 7 = _ := hj.2
  obtain ⟨_,_,same,published⟩ := finishVertices_return frame room (inventory _ pre hj.1).2.1 countAt finishRun
  have fits : vertexPrefix l owner n blocks (l.d*l.d) < 2^w := by
    have : readings afterScan 7 < 2^w := (afterScan 7).isLt
    omega
  refine ⟨⟨init,a,afterScan,pre,startEvents,setupEvents,rows,rowEvents,finishEvents,
    start,setupRun,history,finishRun,rfl⟩,(congrArg Fin.val (setupRun.keepsReg setup_keeps)).trans beginning,
    hj.1,same.trans countAt,published,?_⟩
  rw [published,publishVertexCount_here _ _ _ fits]

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeTripleFold
section
/-! # Complete chronological owned-vertex triple column

The prefix ends at precisely the physical cursor used by the native owned-group
program. A strict role appends its dense selected records, a diagonal role
preserves the existing column, and a foreign row performs no writes. Publication
of the resulting count preserves every completed record.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA
open DiagonalTallyPacketEmit (Visit)
open scoped Classical

variable {w n d blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}

/-- Emitted vertices from the first `q` positions of the native square-table loop. -/
noncomputable def visited (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → ℕ) (team q : ℕ) :=
  ((List.finRange (d*d)).take q).flatMap (CubeVisits.teamRow axis blocks owner team)

private theorem prefix_step (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → ℕ) (team : ℕ) (q : Fin (d*d)) :
    visited axis blocks owner team (q.val+1) = visited axis blocks owner team q.val ++ CubeVisits.teamRow axis blocks owner team q := by
  unfold visited
  rw [List.take_succ_eq_append_getElem (by simpa only [List.length_finRange] using q.isLt)]
  simp only [List.flatMap_append,List.getElem_finRange,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

private theorem length_row (axis : Fin (n+1)) (blocks : ℕ) (i j : Fin d) :
    (CubeVisits.orderedRow axis blocks i j).length = if i=j then 0 else strictVertices n d blocks := by
  rcases lt_trichotomy i j with lo | rfl | hi
  · simp only [CubeVisits.orderedRow,dite_eq_left lo,ite_eq_right lo.ne,CubeVisits.row,List.length_ofFn]; rfl
  · simp only [CubeVisits.orderedRow,dite_eq_right (lt_irrefl i),List.length_nil,ite_true]
  · simp only [CubeVisits.orderedRow,dite_eq_right hi.not_gt,dite_eq_left hi,ite_eq_right hi.ne',CubeVisits.row,List.length_ofFn]; rfl

/-- The physical counter's prefix size is the actual number of entries in the
semantically ordered team directory, including both roles of a co-located pair. -/
theorem prefix_length (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin l.d → ℕ) (q : ℕ) (bound : q ≤ l.d*l.d) :
    (visited axis blocks owner l.teamID q).length = vertexPrefix l (wordOwner owner) n blocks q := by
  induction q with
  | zero => simp [visited,vertexPrefix]
  | succ q ih =>
    let k : Fin (l.d*l.d) := ⟨q,bound⟩
    let p := pairAt l.d k
    rw [prefix_step axis blocks owner l.teamID k,List.length_append,ih (by omega)]
    have hx : wordOwner owner (q/l.d) = owner p.1 := by
      have lo : q/l.d < l.d := p.1.isLt
      simp only [wordOwner,lo,dite_true]; rfl
    have eq : q/l.d = q%l.d ↔ p.1=p.2 := by
      change p.1.val = p.2.val ↔ p.1 = p.2
      exact Fin.val_inj
    simp only [vertexPrefix,Finset.sum_range_succ,hx]
    change _ + (if owner p.1=l.teamID then CubeVisits.orderedRow axis blocks p.1 p.2 else []).length = _
    by_cases o : owner p.1=l.teamID <;> by_cases same : p.1=p.2 <;>
      simp [o,same,length_row,eq] <;> simp [CubeVisits.orderedRow]

variable (A : Data n l.d blocks b h K s)

local notation "reading" => visit A.packetBase (bankWidth n b h K s) A.select A.demand A.supply

/-- The physical triplets for all already visited owned vertices are resident
at the actual consecutive addresses of the team's output column. -/
def Past (owner : Fin l.d → ℕ) (base q : ℕ) (mem : Memory w) : Prop :=
  Stored (readings mem) base ((visited A.axis blocks owner l.teamID q).map reading)

theorem past_zero (owner : Fin l.d → ℕ) (base : ℕ) (mem : Memory w) : Past (l := l) A owner base 0 mem := by
  intro i
  exact Fin.elim0 (by simpa only [visited,List.take_zero,List.flatMap_nil,List.map_nil,List.length_nil] using i)

variable {A} {owner : Fin l.d → ℕ} {base : ℕ} {m mt : Memory w}

/-- The excluded foreign row contributes no slots. -/
theorem Past.skip (q : Fin (l.d*l.d)) (old : Past (l := l) A owner base q.val m)
    (miss : owner (pairAt l.d q).1 ≠ l.teamID) : Past (l := l) A owner base (q.val+1) m := by
  simpa only [Past,prefix_step,CubeVisits.teamRow,ite_eq_right miss,List.append_nil] using old

/-- An owned native role appends the physical column for its ordered row. -/
theorem Past.extend (q : Fin (l.d*l.d)) (old : Past (l := l) A owner base q.val m)
    (keep : ∀ a, base ≤ a → a < base+3*vertexPrefix l (wordOwner owner) n blocks q.val → mt a=m a)
    (appended : Stored (readings mt) (base+3*vertexPrefix l (wordOwner owner) n blocks q.val)
      ((CubeVisits.teamRow A.axis blocks owner l.teamID q).map reading)) : Past (l := l) A owner base (q.val+1) mt := by
  have count := prefix_length A.axis blocks owner q.val q.isLt.le
  unfold Past at old ⊢
  rw [prefix_step,List.map_append]
  apply Stored.append
  · apply old.preserve
    intro a lo hi
    simp only [List.length_map,count] at hi
    exact congrArg Fin.val (keep a lo hi)
  · simpa only [List.length_map,count] using appended

/-- A strict directed role appends the actual selected packet/vertex ranks
certified by `strict_stored`. -/
theorem Past.strict (q : Fin (l.d*l.d)) (old : Past (l := l) A owner base q.val m)
    (pair : Symbols l.d) (high : Bool) (atRole : pairAt l.d q = if high then pair.val.swap else pair.val)
    (own : owner (pairAt l.d q).1 = l.teamID)
    (keep : ∀ a, base ≤ a → a < base+3*vertexPrefix l (wordOwner owner) n blocks q.val → mt a=m a)
    (appended : Stored (readings mt) (base+3*vertexPrefix l (wordOwner owner) n blocks q.val)
      ((CubeVisits.row A.axis pair high blocks).map reading)) : Past (l := l) A owner base (q.val+1) mt := by
  apply old.extend q keep
  rw [CubeVisits.teamRow,ite_eq_left own,atRole]
  have lt := pair.property
  cases high
  · simpa only [Bool.false_eq_true,ite_false,CubeVisits.orderedRow,dite_eq_left lt] using appended
  · simpa only [ite_true,Prod.fst_swap,Prod.snd_swap,CubeVisits.orderedRow,dite_eq_right lt.not_gt,dite_eq_left lt] using appended

/-- A diagonal role keeps the already emitted records and appends no vertices. -/
theorem Past.diagonal (q : Fin (l.d*l.d)) (old : Past (l := l) A owner base q.val m)
    (same : (pairAt l.d q).1 = (pairAt l.d q).2)
    (keep : ∀ a, base ≤ a → a < base+3*vertexPrefix l (wordOwner owner) n blocks q.val → mt a=m a) :
    Past (l := l) A owner base (q.val+1) mt := by
  apply old.extend q keep
  intro i
  have empty : CubeVisits.teamRow A.axis blocks owner l.teamID q=[] := by
    dsimp only [CubeVisits.teamRow]
    split
    · simp only [CubeVisits.orderedRow,same,dite_eq_right (lt_irrefl _)]
    · rfl
  exact Fin.elim0 (by simpa only [empty,List.map_nil,List.length_nil] using i)

variable (A)

/-- After the true directory publication, frame word 46 is the length of the
owned semantic visit list, frame word 78 is its physical base, and every
published row has the exact three native words expected by the lookup. -/
theorem published (owner : Fin l.d → ℕ) (base : ℕ) (pre : Memory w) (r : Bank w)
    (past : Past (l := l) A owner base (l.d*l.d) pre)
    (ptr : readings pre (l.frame+78) = base) (frameBefore : l.frame+46 < base)
    (cursor : readings r 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (l.d*l.d)) :
    let xs := CubeVisits.teamList A.axis blocks owner l.teamID
    let mt := publishVertexCount pre l.frame (vertexPrefix l (wordOwner owner) n blocks (l.d*l.d))
    readings mt (l.frame+46)=xs.length ∧ readings mt (l.frame+78)=base ∧
      ∀ i : Fin xs.length, (reading (xs.get i)).tripleAt (readings mt) (base+3*i.val) := by
  intro xs mt
  have full : visited A.axis blocks owner l.teamID (l.d*l.d)=xs := by
    simp only [visited,List.take_of_length_le (show (List.finRange (l.d*l.d)).length ≤ l.d*l.d by simp),xs,CubeVisits.teamList]
  have count := prefix_length A.axis blocks owner (l.d*l.d) le_rfl
  rw [full] at count
  have size : readings r 7 < 2^w := (r 7).isLt
  have fit : vertexPrefix l (wordOwner owner) n blocks (l.d*l.d) < 2^w := by omega
  refine ⟨(publishVertexCount_here _ _ _ fit).trans count.symm,
    (congrArg Fin.val (publishVertexCount_other _ _ _ _ (by omega))).trans ptr,?_⟩
  unfold Past at past
  rw [full] at past
  have final := past.preserve (y := readings mt) (fun a lo _ =>
    congrArg Fin.val (publishVertexCount_other _ _ _ _ (by omega)))
  intro i
  simpa only [List.getElem_map,List.get_eq_getElem] using final ⟨i.val,by simpa only [List.length_map] using i.isLt⟩

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeTripleStages
section
/-! # Directory progress at the genuine allocated row endpoints -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA RoutingISA.OwnedStages

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {original m mt : Memory w} {r t : Bank w}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
include P

/-- Each concrete callback of the allocated scanner extends the full chronological
triple column. Separation from previous triples follows from the actual bank,
checker and cursor allocation and does not require them in the immutable inputs. -/
theorem stage (v : Fin l.d × Fin l.d) (owned : owner v.1 = l.teamID)
    (cursor : readings r 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
    (old : Past (l := l) A owner base (key v) m)
    (done : PhysicalStages A power actual pub r m t mt v) : Past (l := l) A owner base (key v+1) mt := by
  cases done with
  | strict p high out ready result =>
    let q := finProdFinEquiv (oriented p high)
    have atPair : pairAt l.d q = oriented p high := finProdFinEquiv.symm_apply_apply _
    have actualCursor : out = base+3*vertexPrefix l (wordOwner owner) n blocks q.val :=
      ready.output.symm.trans cursor
    let D := A.packet p high (l.view q.val) (l.crossing q.val)
    let S := A.side power l.header out
    have subtotal : actual+(n+1) ≤ A.packetBase := P.checker.beforeClaim.trans ((Nat.le_add_right ..).trans P.checker.beforeBank)
    have packets : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans P.allocation.orderPackets
    have singles : A.singleBase ≤ base := (Nat.le_add_right ..).trans P.allocation.orderSingles
    have room : base ≤ out := actualCursor ▸ Nat.le_add_right ..
    apply old.strict q p high atPair (atPair ▸ owned)
    · intro x lo hi
      exact P.strict_directory_word p high _ _ out ready result lo (hi.trans_eq actualCursor.symm)
    · rw [← actualCursor]
      exact strict_stored D S ready result (subtotal.trans (packets.trans (singles.trans room)))
        (P.afterScratch.trans (singles.trans room))
  | diagonal g verified =>
    let q := finProdFinEquiv (g,g)
    have atPair : pairAt l.d q = (g,g) := finProdFinEquiv.symm_apply_apply _
    apply old.diagonal q (by rw [atPair])
    intro x lo _
    exact diagonalRole_directory g (l.view q.val) (l.crossing q.val) P.allocation P.checker P.afterScratch verified lo

/-- Every actual strict or diagonal callback keeps all words beyond the reserved
vertex column. A fixed deck placed there survives both scatters and the two
temporary arrays of the local declaration verifier. -/
theorem stage_above (v : Fin l.d × Fin l.d) (owned : owner v.1 = l.teamID)
    (cursor : readings r 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
    (done : PhysicalStages A power actual pub r m t mt v) (a : ℕ) (upper : stop ≤ a) : mt a=m a := by
  have finalRoom : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  have singleRoom := P.allocation.orderSingles.trans (finalRoom.trans upper)
  have singles : A.singleBase ≤ a := (Nat.le_add_right ..).trans singleRoom
  have subtotal : actual+(n+1) ≤ A.packetBase := P.checker.beforeClaim.trans ((Nat.le_add_right ..).trans P.checker.beforeBank)
  have packets : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans P.allocation.orderPackets
  cases done with
  | strict p high out ready ret =>
    let q := key (oriented p high)
    let D := A.packet p high (l.view q) (l.crossing q)
    let S := A.side power l.header out
    have outEq : out=base+3*vertexPrefix l (wordOwner owner) n blocks q := ready.output.symm.trans cursor
    have ends : out+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ a := by
      rw [outEq]
      exact (P.strictRoom p high owned).trans upper
    obtain ⟨u,mu,side,check⟩ := ret.stages
    have above := OwnedVertex.rowImage_above (blocks := blocks) A.axis p high A.packetBase
      (bankWidth n b h K s) (selectorWidth n K h) out (readings (scattered D S m)) (Physical.Owned.packetTrials n l.d blocks)
    dsimp only at above
    rw [OwnedVertex.rowImage_cursor,OwnedVertex.selectedPrefix_end] at above
    have unchanged := scattered_after_singletons D S m a ready.stride.ge ready.packetsBeforeSingletons singleRoom
    exact Fin.ext ((check.outside a ⟨.inr (subtotal.trans (packets.trans singles)),.inr (P.afterScratch.trans singles)⟩).trans
      ((congrFun side.image a).trans ((above a ends).trans (congrArg Fin.val unchanged))))
  | diagonal g verified =>
    exact diagonalRole_directory g _ _ P.allocation P.checker P.afterScratch verified (finalRoom.trans upper)

/-- The machine-word count slot precedes the whole vertex directory in this
actual physical setup. -/
theorem frame_before : l.frame+46 < base := by
  have h₁ := P.allocation.frame
  have h₂ := P.allocation.orderPackets
  have h₃ := P.allocation.orderSingles
  omega

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI
end
