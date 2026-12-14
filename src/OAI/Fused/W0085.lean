-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0061
import OAI.Fused.W0043
import OAI.Fused.W0018a
import OAI.Fused.B0382x1
import OAI.Fused.B0368x2
import OAI.Fused.W0068
import OAI.Fused.W0073
import OAI.Fused.W0019
import OAI.Fused.W0045
import OAI.Fused.W0055
import OAI.Fused.W0072a
import OAI.Fused.B0369x1
import OAI.Computability.BorderVNP.PackedSelectedTreeWork
import OAI.Fused.B0346
import OAI.Fused.B0331
import OAI.Fused.B0239
import OAI.Fused.W0001b
import OAI.Fused.B0370x0
import OAI.Fused.B0376x1

-- SOURCE OAI.Computability.BorderVNP.DiagonalJointProfileRouteClock
section
/-! # Joint profile publication and four-pass transmission on the same native execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator Transmission
open PackedHistoryCircuit Packing BorderVNP.Cube BorderVNP.Cube.Physical LocalRow
open private groups_deterministic from OAI.Fused.W0018a

/-- The actual boot, substituted pin, reconstructed geometry, demand publication and
group schedule lead directly into the real send/receive passes. The startup and the
sparse-literal scan are charged once even though their code occurs in the profile
reader and the route estimate uses the same allowances. -/
theorem profile_route_visit_charge {w k : ℕ} (f : BroadcastFrame) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {bank : Bank w} {initial : Memory w} {es z saved}
    (boot : Runs pub mac JointHeader.bootHeader bank initial es z saved) (stable : f.Stable (readings z))
    (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update z 10 (saved f.dst)) saved)
    (streams : ∀ b, (pins b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac bank initial)
    (guesses : ∀ b, (profile b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (b : Fin k → Bool) (geometry count teams sites : ℕ) (ar : CubeArena.Layout) (dir : Directory.Layout)
    {R : ℕ} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)} (layout : Pins.Layout) (scheduled : ℕ) {pass : Prop}
    (paid : traceCost (profile b).val.1 ≤ jointBudget count w+f.readTicks+2+
      (pinSetup.slots+17*(f.processors*f.literal)+1)+geometry)
    (directory : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac
      (profile b).val.2.1 (profile b).val.2.2)
    (scan : traceCost directory.val.1 ≤ deliveryScanTicks dir.entries teams sites)
    (clocked : PublicSchedule ar dir pp lp owner decl group layout pub mac directory.val.2.1 directory.val.2.2 scheduled pass)
    (before : Returns (beforeRoute epochPlacement (scheduleGroups ar.n (Tally.selectorWidth ar.n ar.K ar.h))) pub mac
      (pins b).val.2.1 (pins b).val.2.2)
    (routed : Returns route pub mac before.val.2.1 before.val.2.2)
    (l : TableLayout) (row : ℕ → TableRow) (al : l.Allocated w) (ordered : l.Ordered) (rows : l.RowsFit w row)
    (frame : (pub 0).val=l.frame) (loaded : l.frameFields (readings before.val.2.2))
    (original : l.recordsMatch row (readings before.val.2.2)) (atFrame : f.At (readings pub) (readings before.val.2.2))
    (fit : f.Fits w (pub 0).val) (size : f.teams=l.teams)
    (capacity : ∀ u v, f.header+Routing.legLoad al.teamCount (l.widthMatrix row) u v+
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (ranges : ∀ mt : Memory w, l.Image row (readings before.val.2.2) (readings mt) → RouteRanges l pub mt) :
    ∃ mt : Memory w, l.Image row (readings before.val.2.2) (readings mt) ∧
      traceCost es+2+traceCost (pins b).val.1+traceCost before.val.1+traceCost routed.val.1 ≤
        coreTicks count f l row (tableRange l mt) (directoryFrame pub mt 0) +
          (geometry+ScheduleClock.beforeDirectory teams sites dir.entries+scheduled) := by
  let upperFront := traceCost es+2+traceCost (pins b).val.1+traceCost before.val.1
  let groupTicks := geometry+ScheduleClock.beforeDirectory teams sites dir.entries+scheduled
  obtain ⟨actual,groupRun,_,cost⟩ := beforeRoute_after_profile f boot stable positive pins streams profile guesses b
    ar.n (Tally.selectorWidth ar.n ar.K ar.h) before
  obtain ⟨esame,bsame,msame⟩ := actual.property.unique_of_deterministic (by decide) directory.property
  have identical : actual = directory := Subtype.ext (Prod.ext esame (Prod.ext bsame msame))
  subst actual
  obtain ⟨_,_,_,actualSchedule,_,groupCost⟩ := clocked.1 (clocked.2 groupRun.property).1
  have groupBound : traceCost groupRun.val.1 ≤ scheduled := by
    rw [(groupRun.property.unique_of_deterministic (groups_deterministic ..) actualSchedule.runs).1]
    exact groupCost
  have scanBound : traceCost directory.val.1 ≤ ScheduleClock.beforeDirectory teams sites dir.entries := by
    simpa only [deliveryScanTicks,ScheduleClock.beforeDirectory,Nat.add_assoc] using scan
  change upperFront = _ at cost
  have prior : upperFront ≤ (jointBudget count w+f.readTicks+2)+(pinSetup.slots+17*(f.processors*f.literal)+1)+groupTicks := by
    dsimp only [groupTicks]
    omega
  obtain ⟨mt,image,physical⟩ := coreTicks_covers_profile_route l row pub mac before.val.2.1 before.val.2.2
    al ordered rows frame loaded original f atFrame fit size capacity ranges count upperFront groupTicks prior
  exact ⟨mt,image,physical routed⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointRouteCore
section
/-! # Actual core charge from the endpoint counts of the physically written route table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM TeamScales Transmission TeamContraction ProcessorSlots Filter Finset
open scoped BigOperators

/-- On a real native scheduler image, charge the actual active role (including a
co-located row) using the two physical endpoints read at that row. The source bound
uses the sent original bits and the per-team receiving and shared reservation. -/
theorem eventually_core_of_scheduled_endpoints {α ξ : ℝ} (gap : ξ < α/3) :
    ∀ᶠ n : ℕ in atTop, ∀ {w : ℕ} (base count : ℕ) (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow)
      (orig : ℕ → ℕ) (m : Memory w) (self : Word w) (u : Fin l.teams),
      l.Image row orig (readings m) → l.Allocated w → l.recordsMatch row orig →
      (∀ i < l.count, (row i).first<l.teams ∧ (row i).second<l.teams) →
      self.val=u.val → f.Fits w base → f.teams=l.teams → f.link=TeamScales.link ξ f.teams n →
      f.literal ≤ literal α n → w≤count → count≤f.processors →
      (∀ v : Fin l.teams, (∑ i ∈ range l.count, endpointWidth (row i) v.val) ≤
        3*f.processors*literal α n+exterior ξ f.processors n/256) →
      coreTicks count f l row (tableRange l m) self ≤ 2048*(exterior ξ f.processors n+(l.teams+1)^3+l.count+f.processors+1) := by
  filter_upwards [TeamScales.eventually_literals_le gap 768] with n small
  intro w base count f l row orig m self u image al initial labels same fit teams link lit wc cr ends
  let X := exterior ξ f.processors n
  let actual := tableRange l m
  have send : 768*f.processors*literal α n ≤ X := by simpa only [Nat.mul_assoc] using small f.processors
  have traffic (v : Fin l.teams) : ∑ j, Routing.demand (l.widthMatrix row) v j ≤ X/64 := by
    rw [l.demand_sum_eq row labels]
    have cut : (∑ i ∈ range l.count, (row i).exteriorWidth v.val) ≤ ∑ i ∈ range l.count, endpointWidth (row i) v.val := by
      apply sum_le_sum
      intro i _
      unfold TableRow.exteriorWidth endpointWidth
      split_ifs <;> omega
    have cap := ends v
    change _ ≤ 3*f.processors*literal α n+X/256 at cap
    rw [show 768*f.processors*literal α n = 256*(3*f.processors*literal α n) by ring] at send
    omega
  have cost : (∑ i ∈ range l.count, (actual i).teamCost self) ≤ 107*∑ i ∈ range l.count, endpointWidth (row i) u.val := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨_,first,second,wd,_⟩ := tableRange_fields image al initial (mem_range.mp hi)
    have charge := (actual i).teamCost_le_roleBits self
    simpa only [actual,←Fin.val_inj,same,first,second,wd,endpointWidth,eq_comm] using charge
  have router := routingCheckTicks_le f l row fit teams ξ n link traffic
  have recv := ends u
  change _ ≤ 3*f.processors*literal α n+X/256 at recv
  have initialWork : 17*(f.processors*f.literal) ≤ 17*(f.processors*literal α n) :=
    Nat.mul_le_mul_left 17 (Nat.mul_le_mul_left _ lit)
  have sumCap : 256*(3*f.processors*literal α n) ≤ X := by
    rw [←show 768*f.processors*literal α n = 256*(3*f.processors*literal α n) by ring]
    exact send
  rw [Nat.mul_assoc] at send sumCap recv
  change routingCheckTicks f l row ≤ 768*(X+(l.teams+1)^3+l.count+1) at router
  unfold coreTicks jointBudget
  change 126+(41+count*10+1)+(19+8*81*(w+1)+8)+2+(44+17*(f.processors*f.literal)+1)+
    routingCheckTicks f l row+(19+24*l.count+(∑ i ∈ range l.count, (actual i).teamCost self)+1) ≤
      2048*(X+(l.teams+1)^3+l.count+f.processors+1)
  omega

end RoutingISA.Evaluator.ScheduleClock

namespace Cube.RouteRecords

open VPVNP.BurstRAM Physical RoutingISA RoutingISA.Evaluator.ScheduleClock TeamScales Finset

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig : ℕ → ℕ}
    {a blocks b K h : ℕ} {decl : LengthDeclaration a l.groups}
    {A : Type*} [Fintype A] {label : Fin l.cells → Label (a+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}

/-- A true returning team-budget guard bounds the data and shared work of the native
route on every participating team, including rows whose endpoints coincide. -/
theorem clock_endpoints_of_budget {n w : ℕ} {α ξ : ℝ}
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (sched : GroupWeights.ScheduleResult l teams orig (readings m))
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (order : Fin (dir.directory pp lp).length ≃ A)
    (sizes : ∀ j : Fin (dir.directory pp lp).length, (dir.directory pp lp)[j.val].width=width (order j))
    (owner : ℕ → Fin (teams.r+1)) (group : Fin l.groups → Fin (teams.r+1))
    (cells : ∀ j : Fin (dir.directory pp lp).length, owner (dir.directory pp lp)[j.val].cell=group (label (recv (order j)) decl.1))
    (owners : ∀ x : Fin l.groups, readings m (teams.owners+x.val)=(group x).val)
    (procs : 0<dir.processors) (fields : 0<dir.fields) (two : dir.fields≤2) (block : 0<dir.block)
    (lit : dir.literal ≤ literal α n) :
    let X := exterior ξ dir.processors n
    let budget : TeamBudget.Layout := ⟨teams.r+1,X,teams.totals⟩
    budget.Fields (readings pub 0) (readings m) → budget.Fits (readings pub 0) w →
    ∀ {es z mt}, Runs pub mac TeamBudget.check bank m es z mt →
    ∀ u : Fin (teams.r+1),
      (∑ i ∈ range ((dir.directory pp lp).length+l.groups.choose 2),
        endpointWidth (combinedRow (dir.directory pp lp) owner blocks K h decl group i) u.val) ≤
        3*dir.processors*literal α n+X/256 := by
  intro X budget loaded fit es z mt run u
  have cap := HostScatter.teamCap_of_budget_run pub mac budget bank m loaded fit run u
  have bounds := scheduled_endpointWidths sched image dir pp lp order sizes owner group cells owners procs fields block X u cap
  have out : (dir.fields+1)*(dir.processors*dir.literal) ≤ 3*dir.processors*literal α n := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ lit)
  exact bounds.trans (Nat.add_le_add_right out _)

end Cube.RouteRecords

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.Transmission
open Routing TeamScales Filter Finset ProcessorSlots

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w} {before : Fin (R+1) → Memory w}
    {dst ib hb sb : Fin (R+1) → ℕ} {guess : Fin (R+1) → ℕ → Bool}

/-- On the actual jointly prepared exterior, the scheduler's returned RAM has the
literal team at frame zero. This supplies the time bound on the same image used to
realize the native routing trace. -/
theorem SharedRoutePrepared.eventually_core {α ξ : ℝ} (gap : ξ < α/3) :
    ∀ᶠ length : ℕ in atTop, ∀ (_ready : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before
      dst ib hb sb guess) (u : Fin (R+1)) (count : ℕ) (mt : Memory w),
      tab.Image row (readings (before u)) (readings mt) → link=TeamScales.link ξ (R+1) length →
      G.program.length+t ≤ literal α length → w≤count → count≤r →
      (∀ v : Fin (R+1), (∑ i ∈ range tab.count, endpointWidth (row i) v.val) ≤
        3*r*literal α length+exterior ξ r length/256) →
      coreTicks count (G.transferFrame u L.header (dst u)) tab row (tableRange tab mt) (directoryFrame (pub u) mt 0) ≤
        2048*(exterior ξ r length+(R+1+1)^3+tab.count+r+1) := by
  filter_upwards [eventually_core_of_scheduled_endpoints gap] with length fit
  intro ready u count mt image linkEq lit wc cr load
  let frame := G.transferFrame u L.header (dst u)
  let team : Fin tab.teams := Fin.cast ready.teams u
  have state := image.broadcast_of_ordered ready.ordered (ready.base u) (ready.frame u)
  have teamNum : (directoryFrame (pub u) mt 0).val=team.val := by
    simpa [directoryFrame,frameField,team,readings,Wiring.transferFrame] using state.1
  have bounds := fit (pub u 0).val count frame tab row (readings (before u)) mt (directoryFrame (pub u) mt 0) team
    image ready.allocated (ready.records u) (fun i hi => (ready.rowFit.labels i hi).2) teamNum
    (ready.fit u) ready.teams linkEq lit wc cr (fun v => load (Fin.cast ready.teams.symm v))
  simpa only [frame,Wiring.transferFrame,←ready.teams] using bounds

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCanonicalFinishImage
section
/-! # Concrete signed finish receipts for canonical common fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM DiagonalTallyRAM DiagonalTallyAllocation
open scoped BigOperators

variable {T dim digits w reserve axes groups cap : ℕ} (fields : PositiveFields reserve axes groups cap T dim digits)
    {t : Fin T} {rows : Fin T → Fin dim → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {state : Bank w} {mem : Memory w} (receipt : FinishInput t rows digits pub mac state mem fields.tallyWords)

/-- The actual native serializer destination, common to every accepted
operand list fitting the reserved arena. -/
def FinishInput.outputBase := receipt.post.localBase+dim+T*dim+dim+dim+1

/-- For canonical transmitted subtotals, the real native suffix has one
chronological positive return and writes the true current-owner totals. -/
theorem FinishInput.canonical_run (honest : fields.subtotals=canonicalSubtotals digits rows)
    (small : ∀ i c, rows i c < 2^digits) (sumFit : ∀ c,(∑ i, rows i c) < 2^w) :
    ∃ z : Returns (finishExpansion signedOccurrences) pub mac state mem,
      let arena := receipt.post.arenaFor receipt.operands.length receipt.raw dim T t.val digits
      traceCost z.val.1 ≤ traceCost receipt.earlier+(alignTallies.slots+allocateTallies.slots+arena.work w receipt.operands) ∧
      (∀ e∈z.val.1,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin dim, ∀ j<w, z.val.2.2 (receipt.outputBase fields+(c.val*w+j)) =
        word w (((∑ i,rows i c).testBit j).toNat) := by
  have canonical : fields.tallyWords=broadcast digits rows := by
    change splitFields digits (T*dim) (List.ofFn fields.subtotals)=_
    rw [honest,ofFn_canonicalSubtotals,splitFields_broadcast]
  exact receipt.complete canonical small sumFit


/-- Chronological successful execution with its real signed event trace, cost,
fixed output address and specified natural column values. -/
def FinishInput.ColumnRun (column : Fin dim → ℕ) : Prop :=
    ∃ z : Returns (finishExpansion signedOccurrences) pub mac state mem,
      let arena := receipt.post.arenaFor receipt.operands.length receipt.raw dim T t.val digits
      traceCost z.val.1 ≤ traceCost receipt.earlier+(alignTallies.slots+allocateTallies.slots+arena.work w receipt.operands) ∧
      (∀ e∈z.val.1,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin dim, ∀ j<w, z.val.2.2 (receipt.outputBase fields+(c.val*w+j)) =
        word w (((column c).testBit j).toNat)

/-- The selected returned memory reads the binary digit of its real column
at the fixed address reserved by the input arena. -/
def FinishInput.ColumnBit (column : Fin dim → ℕ) (z : Returns (finishExpansion signedOccurrences) pub mac state mem)
    (c : Fin dim) (j : ℕ) : Prop :=
  z.val.2.2 (receipt.outputBase fields+(c.val*w+j)) = word w (((column c).testBit j).toNat)

/-- The canonical native return written at its exact fixed address, with a
caller-specified column total proved equal to the actual current-owner sum. -/
theorem FinishInput.column_run (honest : fields.subtotals=canonicalSubtotals digits rows)
    (small : ∀ i c, rows i c < 2^digits) (sumFit : ∀ c,(∑ i, rows i c) < 2^w)
    (column : Fin dim → ℕ) (totals : ∀ c, (∑ i,rows i c)=column c) :
    receipt.ColumnRun fields column := by
  obtain ⟨z,cost,positive,out⟩ := receipt.canonical_run fields honest small sumFit
  exact ⟨z,cost,positive,fun c j hj => (out c j hj).trans (congrArg (fun x : ℕ => word w (x.testBit j).toNat) (totals c))⟩

/-- A caller's arbitrary returned suffix has the same serialized columns as
the canonical native run from its initial post-cell state. -/
theorem FinishInput.column_bits (honest : fields.subtotals=canonicalSubtotals digits rows)
    (small : ∀ i c, rows i c < 2^digits) (sumFit : ∀ c,(∑ i, rows i c) < 2^w)
    (column : Fin dim → ℕ) (totals : ∀ c, (∑ i,rows i c)=column c)
    (z : Returns (finishExpansion signedOccurrences) pub mac state mem) (c : Fin dim) (j : ℕ) (hj : j<w) :
    receipt.ColumnBit fields column z c j := by
  obtain ⟨u,_,_,out⟩ := receipt.column_run fields honest small sumFit column totals
  exact (finish_eq u z) ▸ out c j hj

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalUniformPostReceipt
section
/-! # Uniform phase windows of actual local post-call receipts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyCellReports DiagonalResidueRAM
open TeamContraction.ProcessorSlots RoutingISA.SignedTaskArena

variable {teams dim subt w : ℕ} {team : Fin teams} {rows : Fin teams → Fin dim → ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {pre : Bank w} {mem : Memory w} {claim : List (List Bool)}
    (h : FinishInput team rows subt pub mac pre mem claim)

/-- All returning nonlead teams read their original team guard from the actual
post-call directory. Only the six-instruction branch is traversed by the reader. -/
theorem FinishInput.nonleadTicks (l : SignedTaskArena.Layout) (A : StartupArena)
    (arena : h.post=l.after) (protect : ∀ k<l.after.start, k≠(pub 0).val+35 → h.selected k=mem k)
    (frame : (pub 0).val=A.frame) (placement : A.next≤l.cube.header.header)
    (teamWord : (mem (pub 0).val).val = team.val) (off : team.val≠0)
    (z : Returns (finishExpansion signedOccurrences) pub mac pre mem)
    (v : Returns leadEntry pub mac z.val.2.1 z.val.2.2) : traceCost v.val.1≤7 := by
  have alloc := h.allocation
  have cap := h.capacity
  rw [arena] at alloc cap
  have initial : ReaderKept A 0 0 mem mem mem := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  have kept := ReaderKept.after_finish A 0 0 l h.raw dim teams team.val subt pub mac pre h.bank mem mem mem
    h.selected h.earlier h.operands claim h.prepare protect alloc z.property frame (by simp) (Nat.zero_le _) placement cap initial
  have saved := kept.control 0 (by decide)
  rw [Nat.add_zero,←frame] at saved
  have other : z.val.2.2 (pub 0).val ≠ 0 := fun eqn => off (teamWord.symm.trans ((congrArg Fin.val saved).symm.trans (congrArg Fin.val eqn)))
  exact (lead_other_ticks other v.property).1 |>.le.trans (by decide)

/-- Convert the separately measured finish costs on an actual team to the
uniform physical phase. The complete rectangle shares the batch allowance
with the actual selected reader. -/
theorem uniform_finish_of_packet {batch R X P L fixed K F H units words powers rectangle cost : ℕ}
    (source : cost ≤ F*units+64*(words+powers+H*units)+rectangle)
    (global : words≤P) (localSize : powers≤L) (cube : units≤2*L) (bank : rectangle≤batch) :
    cost ≤ (uniformWindows batch R X P L K fixed F H).finish := by
  have paidF := Nat.mul_le_mul_left F cube
  have paidH := Nat.mul_le_mul_left H cube
  change cost ≤ 65*P+(64+2*F+128*H)*L+batch
  calc
    cost ≤ F*(2*L)+64*(P+L+H*(2*L))+batch :=
      source.trans (by gcongr)
    _ ≤ _ := by ring_nf; omega

end TeamContraction.JointHeader.PositiveFields

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM TeamContraction.JointHeader.PositiveFields
variable {w : ℕ}

/-- Local tagged rows and the true post-call accumulator at the end of a
returning team's fragment and typed private writer. The measured bound
uses this team's actual report cells, power slots and owned vertices. -/
structure PhysicalPost {teams d width : ℕ} (team : Fin teams) (l : SignedTaskArena.Layout)
    (P L F H : ℕ) (pub : Arg → Word w) (rt : TeamOpcode.Macros w 8)
    (pre : Bank w) (m : Memory w) (z : Returns (finishExpansion signedOccurrences) pub rt pre m) where
  /-- Bit fields of the shared subtotal claim presented to the tally suffix. -/
  claims : List (List Bool)
  /-- Natural subtotal in each team and coordinate, with the local row certified by `receipt`. -/
  rows : Fin teams → Fin d → ℕ
  /-- Inputs and execution witnessing the local operand counts and allocation for the tally suffix. -/
  receipt : FinishInput team rows width pub rt pre m claims
  location : receipt.post=l.after
  retained : ∀ k<l.after.start,k≠(pub 0).val+35 → receipt.selected k=m k
  /-- Allowance for the public gadget report fields in the finish cost. -/
  words : ℕ
  /-- Allowance for the weighted power slots in the team’s cell reports. -/
  powers : ℕ
  /-- Allowance for the cube work and the team’s owned vertex visits in the finish cost. -/
  units : ℕ
  occupied : words ≤ P
  slots : powers ≤ L
  localUnits : units ≤ 2*L
  measured : traceCost z.val.1 ≤ F*units+64*(words+powers+H*units)+512*(teams+1)*(d+1)*(w+1)

/-- Read the same local receipt at its canonical original team and coordinate
cardinalities. This changes indices only after proving both size identities. -/
def PhysicalPost.reindex {T T' d d' width P L F H : ℕ} {i : Fin T} {u : Fin T'}
    {l : SignedTaskArena.Layout} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {pre : Bank w} {m : Memory w} {z : Returns (finishExpansion signedOccurrences) pub mac pre m}
    (data : PhysicalPost (d:=d) (width:=width) i l P L F H pub mac pre m z)
    (count : T=T') (dimension : d=d') (slot : i.val=u.val) :
    PhysicalPost (d:=d') (width:=width) u l P L F H pub mac pre m z := by
  subst T'
  subst d'
  obtain rfl : i=u := Fin.ext slot
  exact data

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalLocalPacketFinish
section
/-! # A returning team's signed finish from its own received packet and reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks RoutingISA.Evaluator FiniteEvaluator
open TeamContraction TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields TeamContraction.ProcessorSlots
open Evaluator.ScheduleClock
open DiagonalTallyAllocation DiagonalTallyCellReports DiagonalTallyMaterialize DiagonalTallyRAM

variable {w reserve axes groups cap width : ℕ} (l : Layout) (A : StartupArena)
    (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)
    (pub : Arg → Word w) (owner : Fin l.cube.header.d → ℕ) (team : Fin l.cube.teams) (demand : ℕ)
    (data : Data l.cube.n l.cube.header.d l.cube.header.blocks l.cube.b l.cube.h l.cube.K l.cube.s)
    {banks : CellBanks.Layout} {rf : ReportLayout} (cs : List (ReportCell rf)) (q : ReportCursor)
    (allocation : ReportAllocation l.before l.after banks rf cs q)
    (mac : TeamOpcode.Macros w 8) (state : Bank w) (mem : Memory w)
local notation3 (prettyPrint := false) "X" => gadgetLookup l pub owner team.val demand data
local notation3 (prettyPrint := false) "raw" => rawAddress A reserve axes groups cap
local notation3 (prettyPrint := false) "suffix" => l.after.suffixFrame (cellOperands cs q).length (X).frame.count rf.zeroAddr rf.parameters
local notation3 (prettyPrint := false) "os" => cellOperands cs q++(suffix).packetOperands rf.frame (l.cube.stop+1)
  (fun i => l.id (((X).visits i).entry demand))
local notation3 (prettyPrint := false) "ar" => l.after.arenaFor (os).length raw l.dim l.cube.teams team.val width
local notation3 (prettyPrint := false) "claims" => fun (i : Fin l.cube.teams) (c : Fin l.dim) =>
  (claimWord (w:=w) (ar).frame p.tallyWords i.val c.val).val

include allocation

/-- On every locally accepting finish, the actual cube table and owned report
arrays first write their complete operand list. These operands and the checked
public header produce a local receipt, fixed output location and measured
write cost before the truth of any other team's private checks is known. -/
theorem localPacketFinish
    (bankStart : banks.bankStart=l.cube.cellBank) (bankCount : banks.cells=l.cube.cells)
    (bankStride : banks.stride=l.cube.cellStride) (zeroAddr : rf.zeroAddr=l.cube.stop)
    (frame : rf.frame=(pub 0).val) (parameter : rf.parameters=l.p.parameters)
    (frameAddr : (pub 0).val=A.frame) (gadget : rf.gadgets=l.p.report.gadgets)
    (header : HeaderSeed l p pub raw team.val mem) (packet : CubePacket.WordPrepared X l.id pub mem)
    (report : supplied mem (cellEnd cs q) q.descriptors (cellOperands cs q))
    (prior : (mem (rf.frame+35)).val=(cellOperands cs q).length)
    (vertices : (X).frame.count≤l.p.report.vertices)
    (digits : argumentWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s≤l.p.report.cubeWidth)
    (idCap : ∀ i, l.id (((X).visits i).entry demand)<rf.gadgets)
    (headerWidth : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width)
    (placed : A.next≤l.cube.header.header) {u v k : ℕ} (endFit : l.endAddress w u v k<2^w)
    (teamsFit : l.cube.teams<2^w) (widthFit : width≤w) (wpos : 0<w)
    (z : Returns (finishExpansion signedOccurrences) pub mac state mem) :
    ∃ receipt : FinishInput team claims width pub mac state mem p.tallyWords,
      receipt.post=l.after ∧ receipt.raw=raw ∧ receipt.operands=os ∧
      (∀ k < l.after.start, k≠(pub 0).val+35 → receipt.selected k=mem k) ∧
      traceCost receipt.earlier ≤ selectedOperandsTicks (X).frame.count (X).frame.width ∧
      ∀ pubWords powers units, cs.length*(rf.gadgets+rf.gadgets*rf.countWidth) ≤ pubWords →
        teamWeighted cs ≤ powers → 1 ≤ units →
        (X).frame.count ≤ TeamRowClock.physicalCoefficient l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s * units →
        traceCost z.val.1 ≤ cubeCoefficient l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s (X).frame.width*units +
          64*(pubWords+powers+TeamRowClock.physicalCoefficient l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s*units)+
          512*(l.cube.teams+1)*(l.dim+1)*(w+1) := by
  obtain ⟨frameFit,rawLo,rawHi,room,dimFit,localFit,_⟩ := finishSeedRoom l A headerWidth placed endFit
  rw [←frameAddr] at frameFit rawLo
  have fresh : l.after.fresh<2^w := (Nat.le_add_right l.after.fresh (2*l.after.bound.operands)).trans_lt localFit
  obtain ⟨es,s,mt,prepare,cost,_,source,count,fit,sep,kept⟩ :=
    gadgetOperands l pub owner team.val demand data allocation bankStart bankCount bankStride zeroAddr frame.symm
      mac state mem packet report prior (frame ▸ header.seed.words.1) (by rw [frame,parameter]; exact header.parameters)
      vertices digits (frame ▸ frameFit) fresh idCap (by rw [parameter,gadget]; exact dimFit.le)
  obtain ⟨r,post,base,ops,trace,stored⟩ := localFinishOfReturn team l.after pub mac state s mem mt es os p.tallyWords
    prepare header.seed (frame ▸ kept) frameFit rawLo rawHi room teamsFit widthFit wpos source (frame ▸ count)
    fit (frame ▸ sep) header.subtotal p.tallyWords_length p.tallyWords_width z
  refine ⟨r,post,base,ops,?_,trace ▸ cost,?_⟩
  · simpa only [stored,frame] using kept
  · intro pubWords powers units countFields weighted nonempty visited
    exact r.returned_phase cs q _ ops (fun _ => rfl) (trace ▸ cost) countFields weighted widthFit nonempty visited z

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedReaderClock
section
/-! # Charging the actual lead reader before agreement of all shared tallies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open RoutingISA.Evaluator DiagonalTallyRAM
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)

local notation "par" => pairedTableParameters (k+1) s
local notation "J" => G.Entry ⊕ ι
local notation "query" => Board.Physical par pin w J
local notation "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local notation "bits" => (par+2)*pin

/-- On a returning lead-team finish the serialized sums of the actual common
claims supply binary inputs to this chosen reader. Its charged clock covers
every return, including a subtotal which a different team rejects. -/
theorem ChosenReader.leadTicks_after_finish {sites t link inner length : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (teams : l.cube.teams=T+1)
    (subt : ℕ) (extension : Fin 81 → Word w)
    (W : Wiring T sites t bits link inner length Edge) (star : ℕ) (ext : Exterior T sites link → Bool)
    (row col : Fin bits → Bool) (f : BroadcastFrame) (off copied : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (hdr : List Bool) (bank : Bank w) {loadedBank : Bank w} (boot : Memory w)
    (selected : Pins.Return pub mac bank boot) (tape : selected.val.1.flatMap TeamRAM.Event.choices=List.ofFn row)
    {pre : Bank w} {postCells : Memory w} (claims : List (List Bool))
    (rows : Fin (T+1) → Fin (par+Fintype.card J) → ℕ)
    (h : PositiveFields.FinishInput 0 rows subt pub mac pre postCells claims) (arena : h.post=l.after)
    (z : Returns (finishExpansion signedOccurrences) pub mac pre postCells) :
    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let source := W.processorFields 0 col ext A.ibase A.hbase star
    let pins := W.pinLayout 0 A.ibase A.hbase star
    BootHeaderState source f ⟨off,copied,A.dense⟩ packet pub hdr loadedBank boot →
    pub 20=word w start → (pub 0).val=A.frame →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    A.next ≤ l.cube.header.header → bits ≤ A.count → packet.entry.length*w ≤ A.copied →
    l.endAddress w u v reader.gates < 2^w →
    (∀ k < l.after.start, k≠(pub 0).val+35 → h.selected k=postCells k) →
    ReaderKept A packet.entry.length bits boot selected.val.2.2 postCells →
    ∀ ret : Returns leadEntry pub mac z.val.2.1 z.val.2.2, traceCost ret.val.1 ≤ 7+reader.charge := by
  intro u v start packet source pins loaded op frame stride total width fits sep geometry index advice endFit protect before ret
  have packetLen : packet.entry.length=6+3*reader.gates+u := payload_length ..
  have room := l.reader_room A geometry index (packetLen ▸ advice) endFit
  have alloc := h.allocation
  have cap := h.capacity
  rw [arena] at alloc cap
  have kept := ReaderKept.after_finish A packet.entry.length bits l h.raw (par+Fintype.card J) (T+1) 0 subt pub mac pre h.bank
    boot selected.val.2.2 postCells h.selected h.earlier h.operands claims h.prepare protect alloc z.property frame advice
    index geometry cap before
  have dimEq : l.dim=par+Fintype.card J := by rw [Layout.dim,pdim,←gdim]
  exact reader.returnedClaimTicks l A pdim gdim extension W star ext row col f off copied pub mac hdr bank boot
    z.val.2.2 selected tape h z rfl loaded op frame room.1 stride total width fits sep kept room.2.1 room.2.2.1
    room.2.2.2 endFit (by rw [arena,Layout.tallyBits,dimEq,teams]) ret

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenCarryCost
section
/-! # Cost of moving complete immutable tapes through the true history

The batched translation looks up one public owner per reserved prior row.
The slots include every old endpoint, subdivision relay, seed program and
terminal hook in the copy tree. Source widths and payload values never affect
the number of owner translations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicCapacity Diagonal Filter TeamScales
open PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork
open CellPacketGeometry.LiveWords
open private epoch_le_logWidth from OAI.Fused.B0076x4
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Fresh frozen endpoint/relay rows allocated at an epoch's input. -/
noncomputable def subdividedSlots (start t : ℕ) :=
  let s := epochRows e S.fanIn S.rounds (interiors S) (seedCount S start) (bottom (D := D) start) t
  Fintype.card (Subdivision.Gates.Row s.edges (portSlots S start t 0) (interiors S))

/-- The fixed combining block includes all retained interval candidates,
paid seed templates and terminal hooks before the geometry guard is applied. -/
noncomputable def freshSlots (start t j : ℕ) :=
  let old := (before S start t j).parallel S.fanIn
  Fintype.card (RoundRows e (0,false) (Fin (seedCount S start t j)) old.edges (portSlots S start t (j+1)))

/-- Actual number of reserved earlier record rows in one child of a public combining node. -/
noncomputable def priorSlots (start base t j : ℕ) :=
  let subdiv := subdividedSlots S start
  let fresh := freshSlots S start
  let outer := epochSlots S.fanIn S.rounds subdiv fresh base t
  combineSlots S.fanIn (fresh t) (outer+subdiv t) j

/-- The real cumulative public slots, including all padded candidates, occupy
at most a linear number of physical rows per preceding stage. -/
theorem priorSlots_le (start base C : ℕ) (hb : base ≤ C*physicalRows (bottom (D := D) start))
    (hsub : 2≤C) (hf : roundSlots e (0,false) ≤ C) (t j : ℕ) :
    priorSlots S start base t j ≤ ((t*(S.rounds+1)+j+2)*C)*physicalRows (before S start t j) := by
  have sub (t : ℕ) := (actual_subdivisionSlots S start t).trans (Nat.mul_le_mul_right _ hsub)
  have fresh (t j : ℕ) :=
    ((actual_roundSlots S start t j 0 (Fin (seedCount S start t j)) (Fintype.card_fin _)).1).trans
      (Nat.mul_le_mul_right _ hf)
  exact (historySlots_le S start base C (subdividedSlots S start) (freshSlots S start) hb sub fresh).2 t j

/-- The Batcher owner-key pass costs a cubic logarithmic factor per physical
input or lookup request, for arbitrary payload bits kept in the same frame. -/
theorem lookupCost_cubic (slots queries d d' W : ℕ) (hb : Nat.clog 2 (slots+queries) ≤ W)
    (hd : d ≤ W) (hd' : d' ≤ W) :
    lookupCost slots queries d d' ≤ 1000*(slots+queries+1)*(W+1)^3 := by
  change histogramBudget slots queries d d' ≤ _
  apply (histogram_cubic hb hd hd').trans
  exact (Nat.mul_le_mul_right _ (pow_clog_le (slots+queries))).trans_eq (by ring)

private theorem logRows (slots L C : ℕ) (hL : 1≤L) (fit : slots ≤ C*L*2^(60*L)) :
    Nat.clog 2 slots ≤ (Nat.clog 2 C+61)*L := by
  apply Nat.clog_le_of_le_pow
  have hC : C ≤ 2^(Nat.clog 2 C*L) := (Nat.le_pow_clog (by decide) C).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hL))
  have hL' : L ≤ 2^L := (Nat.lt_two_pow_self (n := L)).le
  exact fit.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul hC hL')).trans_eq (by
    rw [←pow_add,←pow_add]; congr 1; ring))

/-- The public numerical lookup cost at every attained height, including all prior row slots. -/
theorem eventually_carry_cost {a x : ℕ} (s : EpochScales S a x) (C₀ : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let w := 60*logWidth r n
      ∀ base : ℕ, base ≤ C₀*physicalRows (bottom (D := D) start) →
      ∀ t < epochs s.τ n, ∀ j : Fin S.rounds,
        let shape := before S start t j
        ∀ requests ≤ priorSlots S start base t j,
          1+S.fanIn*lookupCost shape.sites requests w w ≤ rowWork C V (logWidth r n) 4 (shape.parallel S.fanIn) := by
  let C := max C₀ (max 2 (roundSlots e (0,false)))
  let Z := (2*S.rounds+3)*C
  let F := 2*(Z+1)
  let Y := Nat.clog 2 F+62
  let A := 1+1000*(Z+2)*(Y+1)^3*S.fanIn
  refine ⟨A,?_⟩
  have τ : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have τ1 : (s.τ:ℝ) ≤ 1 := by linarith [s.tau_small,s.alpha_small]
  filter_upwards [eventually_ranges S s (fun _ => 0) (fun _ => 0),eventually_ge_atTop 1] with n rang hn
  intro r hr start V w base hb t ht j shape requestCount count
  let L := logWidth r n
  let N := physicalRows shape
  let joined := shape.parallel S.fanIn
  have hL : 1 ≤ L := by
    rw [show L=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  have et : epochs s.τ n ≤ L := by exact_mod_cast epoch_le_logWidth τ τ1 hn hr
  have stage : t*(S.rounds+1)+j.val+2 ≤ (2*S.rounds+3)*L := by
    have hi := Nat.mul_le_mul_right (S.rounds+1) (ht.le.trans et)
    have hj := j.isLt.le.trans (Nat.le_mul_of_pos_right S.rounds hL)
    nlinarith only [hi,hj,hL]
  have hc := priorSlots_le S start base C (hb.trans (Nat.mul_le_mul_right _ (le_max_left ..)))
    ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..)) t j
  have query : requestCount ≤ Z*L*N := count.trans (hc.trans (by
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ stage)).trans_eq (by dsimp only [Z]; ring)))
  have small : shape.sites ≤ N := Nat.le_add_right _ _
  have small' : N ≤ 2*2^(60*L) := by
    have q := (rang r hr).2 t ht j
    have hs := (Nat.le_mul_of_pos_left shape.sites S.positiveFanIn).trans q.words.2.2.2.1
    have he := (Nat.le_mul_of_pos_left shape.edges S.positiveFanIn).trans q.words.2.2.2.2.1
    change shape.sites ≤ 2^(60*L) at hs
    change shape.edges ≤ 2^(60*L) at he
    change shape.sites+shape.edges ≤ _
    omega
  have requests : shape.sites+requestCount ≤ (Z+1)*L*N := by
    have nL := Nat.le_mul_of_pos_left N hL
    nlinarith only [small,query,nL]
  have index : Nat.clog 2 (shape.sites+requestCount) ≤ Y*L := by
    apply (logRows _ L F hL (requests.trans ((Nat.mul_le_mul_left _ small').trans_eq (by dsimp only [F]; ring)))).trans
    exact Nat.mul_le_mul_right L (by dsimp only [Y]; omega)
  have code : w ≤ Y*L := by
    change 60*L ≤ _
    exact Nat.mul_le_mul_right L (by dsimp only [Y]; omega)
  have lookup := lookupCost_cubic shape.sites (requestCount) w w (Y*L) index code code
  have joint : N ≤ joined.volume V := by
    have hr : N ≤ physicalRows joined := (Nat.le_mul_of_pos_left N S.positiveFanIn).trans_eq (parallel_physicalRows shape S.fanIn).symm
    exact hr.trans (by unfold physicalRows Shape.volume; omega)
  have one : 1 ≤ joined.volume V := by unfold Shape.volume; omega
  have req : shape.sites+requestCount+1 ≤ (Z+2)*L*joined.volume V := by
    have r₁ := requests.trans (Nat.mul_le_mul_left _ joint)
    have c := Nat.mul_pos hL one
    nlinarith only [r₁,c]
  have cap : Y*L+1 ≤ (Y+1)*L := by nlinarith only [hL]
  have unit : 1 ≤ joined.volume V*L^4 := Nat.mul_pos one (Nat.one_le_pow _ _ hL)
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left S.fanIn lookup) 1).trans
  change _ ≤ A*joined.volume V*L^4
  calc
    _ ≤ joined.volume V*L^4 + S.fanIn*(1000*((Z+2)*L*joined.volume V)*((Y+1)*L)^3) :=
      Nat.add_le_add unit (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ req) (Nat.pow_le_pow_left cap _)))
    _ = _ := by dsimp only [A]; ring

/-- An actual owner-translation circuit for the complete prior tape. -/
theorem eventually_carry_work {a x : ℕ} (s : EpochScales S a x) (C₀ : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let w := 60*logWidth r n
      ∀ base : ℕ, base ≤ C₀*physicalRows (bottom (D := D) start) →
      ∀ t < epochs s.τ n, ∀ j : Fin S.rounds,
        let shape := before S start t j
        ∀ (R B : Type*) [Fintype R] [Fintype B],
          Fintype.card R ≤ priorSlots S start base t j →
          ∀ (old : Fin shape.sites ↪ Fin (2^w)) (next : Fin (S.fanIn*shape.sites) ↪ Fin (2^w)),
            ∃ f : Frame (Fin S.fanIn × Pins R B w) (Fin S.fanIn × Pins R B w),
              Carries old next f ∧ f.size ≤ rowWork C V (logWidth r n) 4 (shape.parallel S.fanIn) := by
  obtain ⟨C,cost⟩ := eventually_carry_cost S s C₀
  refine ⟨C,?_⟩
  filter_upwards [cost] with n hcost
  intro r hr start V w base hb t ht j shape R B instR instB count old next
  obtain ⟨f,hf,correct⟩ := exists_carry (Row := R) (Payload := B) old next
  exact ⟨f,correct,hf.trans (hcost r hr base hb t ht j (Fintype.card R) count)⟩

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryOpaqueSlots
section
/-! # Original description addresses from public terminal geometry

Each original row contributes one description width to a segmented scan keyed by
its terminal site. Two terminal markers delimit the supplied bank in each cell.
The sparse lookup reads that cell's absolute receive base and the final word adder
places the description after all preceding descriptions owned by the same cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.OpaqueSlots

open Crossing Packing Packing.Inherited.FrozenTape CellAddressCircuit CellAddresses
open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork RoutingISA
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private formula eval_formula formula_size from OAI.Fused.B0290
open private prefix_univ from OAI.Fused.B0315x1

variable {J C k w : ℕ} {σ A : Type*} [Fintype σ] [Fintype A]

private noncomputable def arithmetic (op : Word.Op) (arg : A → Fin w ⊕ Fin w → Expr σ) : Frame σ (A × Fin w) :=
  (Frame.initial id).step fun ij => plugExpr (arg ij.1) (formula w op ij.2)

private theorem arithmetic_value (op : Word.Op) (arg : A → Fin w ⊕ Fin w → Expr σ)
    (x : σ → Bool) (i : A) (a b : ℕ)
    (left : wordValue x (arg i ∘ Sum.inl) = a) (right : wordValue x (arg i ∘ Sum.inr) = b)
    (room : op.apply a b < 2^w) : value (fun j => (arithmetic op arg).eval x (i,j)) = op.apply a b := by
  let v := fun t => (arg i t).eval x
  have ha : value (v ∘ Sum.inl) = a := left
  have hb : value (v ∘ Sum.inr) = b := right
  simp only [arithmetic,Frame.step_eval,show (Frame.initial (id : σ → σ)).eval x = x from funext (Frame.initial_eval id x),plugExpr_eval]
  exact (eval_formula w op v (by rwa [ha,hb])).trans (by rw [ha,hb])

private theorem arithmetic_size (op : Word.Op) (arg : A → Fin w ⊕ Fin w → Expr σ)
    (tiny : ∀ i j, (arg i j).size ≤ 1) : (arithmetic op arg).size ≤ Fintype.card A*w*(100*(w+1)) := by
  unfold arithmetic
  have size (ij : A × Fin w) := (plugExpr_size (arg ij.1) (formula w op ij.2) le_rfl (tiny ij.1)).trans
    (by simpa only [mul_one] using formula_size w op ij.2)
  simpa only [Frame.initial_size,Fintype.card_prod,Fintype.card_fin,zero_add] using Frame.step_size_le (Frame.initial (id : σ → σ)) _ _ size

/-- Raw terminal key per original entry and the two public region markers per cell. -/
abbrev Input (J C k w : ℕ) := (Fin J × Fin k) ⊕ (Fin C × Bool × Fin w)

private def marker (c : Fin C) : Fin w ⊕ Fin w → Expr (Input J C k w)
  | .inl j => .input (.inr (c,true,j))
  | .inr j => .input (.inr (c,false,j))

private noncomputable def cellArg (base : Fin C → ℕ) (c : Fin C) : Fin w ⊕ Fin w → Expr (Fin C × Fin w)
  | .inl j => fixed (Fin.ofNat (2^w) (base c)) j
  | .inr j => .input (c,j)

private noncomputable def starts (base : Fin C → ℕ) : Frame (Input J C k w) (Fin C × Fin w) :=
  (arithmetic .add (cellArg base)).subst (arithmetic .sub marker)

private noncomputable def weights (desc : ℕ) : Frame (Input J C k w) (BankBoxOrdinal.Input J k w) :=
  (Frame.initial id).step fun ij => ij.2.elim (fun j => .input (.inl (ij.1,j))) (fixed (Fin.ofNat (2^w) desc))

private noncomputable def rank (desc : ℕ) : Frame (Input J C k w) (Fin J × Fin w) :=
  (BankBoxOrdinal.frame J k w).subst (weights desc)

private abbrev Pins (J C k w : ℕ) := Input J C k w ⊕ (Fin C × Fin w)

private def request (i : Fin J) (j : Fin k) : Expr (Pins J C k w) := .input (.inl (.inl (i,j)))
private def payload (c : Fin C) (j : Fin w) : Expr (Pins J C k w) := .input (.inr (c,j))

private noncomputable def fetch (codes : Fin C ↪ Fin (2^k)) : Frame (Pins J C k w) (Fin J × Fin w) :=
  PackedLookup.lookup (layout (Fin C) (Fin J)) codes payload request

private def lastArg (i : Fin J) : Fin w ⊕ Fin w → Expr ((Fin J × Fin w) ⊕ (Fin J × Fin w))
  | .inl j => .input (.inl (i,j))
  | .inr j => .input (.inr (i,j))

/-- Batched absolute opaque-pointer column. The cell bases include the fixed gap. -/
noncomputable def frame (codes : Fin C ↪ Fin (2^k)) (base : Fin C → ℕ) (desc : ℕ) :
    Frame (Input J C k w) (Fin J × Fin w) :=
  (arithmetic .add lastArg).subst (parallelFrame ((fetch codes).subst (starts base).withInput) (rank desc))

private def key (x : Input J C k w → Bool) (i : Fin J) := value (fun j => x (.inl (i,j)))
/-- Width between the supplied start and external end markers of the terminal cell. -/
def extent (x : Input J C k w → Bool) (c : Fin C) :=
  value (fun j => x (.inr (c,true,j))) - value (fun j => x (.inr (c,false,j)))

private theorem starts_value (base : Fin C → ℕ) (x : Input J C k w → Bool) (c : Fin C)
    (fit : base c+extent x c < 2^w) : value (fun j => (starts base).eval x (c,j)) = base c+extent x c := by
  have extentFit : extent x c < 2^w := by omega
  have diff := arithmetic_value .sub (marker (J:=J) (C:=C) (k:=k) (w:=w)) x c _ _ rfl rfl extentFit
  let y := (arithmetic .sub marker).eval x
  have a : wordValue y (cellArg base c ∘ Sum.inl) = base c :=
    (fixed_value y (Fin.ofNat (2^w) (base c))).trans (Nat.mod_eq_of_lt (by omega))
  have b : wordValue y (cellArg base c ∘ Sum.inr) = extent x c := diff
  simpa only [starts,y,Word.Op.apply,Frame.subst_eval] using arithmetic_value .add (cellArg base) y c _ _ a b fit

private theorem rank_value (x : Input J C k w → Bool) (desc : ℕ) (hd : desc < 2^w)
    (room : ∀ c : ℕ, (∑ i, if key x i=c then desc else 0) < 2^w) (i : Fin J) :
    value (fun j => (rank desc).eval x (i,j)) = BankBoxOrdinal.base (key x) (fun _ => desc) i := by
  let z := (weights desc).eval x
  have ho (j : Fin J) : BankBoxOrdinal.ownerWord z j = key x j := by
    simp only [z,weights,BankBoxOrdinal.ownerWord,key,Frame.step_eval,Sum.elim_inl,StatementCircuit.Expr.eval,Frame.initial_eval,id_eq]
  have hw (j : Fin J) : BankBoxOrdinal.countWord z j = desc := by
    simp only [z,weights,BankBoxOrdinal.countWord,Frame.step_eval,Sum.elim_inr,fixed,StatementCircuit.Expr.eval,value_encode,Fin.val_ofNat,Nat.mod_eq_of_lt hd]
  have fits (c : ℕ) : (∑ j, if BankBoxOrdinal.ownerWord z j=c then BankBoxOrdinal.countWord z j else 0) < 2^w := by
    simpa only [ho,hw] using room c
  simpa only [rank,Frame.subst_eval,z,funext ho,funext hw] using BankBoxOrdinal.frame_value z fits i

/-- Real decoded cells determine each original row's native ordered prefix even
if the terminal circuit uses nonconsecutive binary keys for the cell names. -/
theorem value_at (codes : Fin C ↪ Fin (2^k)) (base : Fin C → ℕ) (desc : ℕ) (x : Input J C k w → Bool)
    (cell : Fin J → Fin C) (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell i).val)
    (physical : ∀ i, value (fun j => x (.inl (i,j))) = (codes (cell i)).val)
    (hd : desc < 2^w) (room : ∀ c : Fin C, (∑ i : Fin J, if cell i=c then desc else 0) < 2^w)
    (i : Fin J) (fits : base (cell i)+extent x (cell i)+PrivatePlacement.prefixCounts old desc i.val (cell i).val < 2^w) :
    value (fun j => (frame codes base desc).eval x (i,j)) =
      base (cell i)+extent x (cell i)+PrivatePlacement.prefixCounts old desc i.val (cell i).val := by
  have bucket (c : ℕ) : (∑ j, if key x j=c then desc else 0) < 2^w := by
    by_cases used : ∃ u, (codes u).val=c
    · obtain ⟨u,rfl⟩ := used
      simpa only [key,physical,Fin.val_inj,codes.injective.eq_iff] using room u
    · have miss (j : Fin J) : key x j ≠ c := fun h => used ⟨cell j,(physical j).symm.trans h⟩
      simp [miss]
  have agree : BankBoxOrdinal.base (key x) (fun _ => desc) i = PrivatePlacement.prefixCounts old desc i.val (cell i).val := by
    rw [BankBoxOrdinal.base,PrivatePlacement.prefixCounts,prefix_univ i.isLt]
    apply Finset.sum_congr rfl
    intro j _
    rw [owners j]
    simp only [key,physical,Fin.val_inj,codes.injective.eq_iff]
    by_cases h : j < i <;> simp [h,show (j.val < i.val) ↔ j < i from Iff.rfl]
  let y := (starts base).withInput.eval x
  have addr : wordValue y (request i) = (codes (cell i)).val := by
    simpa only [wordValue,request,y,StatementCircuit.Expr.eval,Frame.withInput_eval_inl] using physical i
  have read := PackedLookup.lookup_value (layout (Fin C) (Fin J)) codes payload request y i (cell i) addr
  let up := parallelFrame ((fetch (J:=J) (w:=w) codes).subst (starts base).withInput) (rank desc)
  have a : wordValue (up.eval x) (lastArg i ∘ Sum.inl) = base (cell i)+extent x (cell i) := by
    simp only [wordValue,lastArg,Function.comp_apply,StatementCircuit.Expr.eval,up,parallelFrame_eval_inl,Frame.subst_eval,fetch]
    exact read.trans (by simpa only [wordValue,y,payload,StatementCircuit.Expr.eval,Frame.withInput_eval_inr] using starts_value base x (cell i) (by omega))
  have b : wordValue (up.eval x) (lastArg i ∘ Sum.inr) = PrivatePlacement.prefixCounts old desc i.val (cell i).val := by
    simpa only [wordValue,lastArg,Function.comp_apply,StatementCircuit.Expr.eval,up,parallelFrame_eval_inr] using (rank_value x desc hd bucket i).trans agree
  simpa only [frame,up,Word.Op.apply,Frame.subst_eval] using arithmetic_value .add lastArg (up.eval x) i _ _ a b fits


/-- Total Boolean gates for the scan, lookup and three word operations. The
description length affects the values of fixed pins and contributes zero additional gates. -/
theorem frame_cubic (codes : Fin C ↪ Fin (2^k)) (base : Fin C → ℕ) (desc R W : ℕ)
    (rows : C+J+1 ≤ R) (widths : k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (frame (J:=J) (w:=w) codes base desc).size ≤ 2500*R*(W+1)^3 := by
  obtain ⟨hk,hw,hlog⟩ := widths
  let u := R*(W+1)^3
  have common : w*(100*(w+1)) ≤ 100*(W+1)^3 := by
    calc
      _ ≤ W*(100*(W+1)) := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have scaled (r : ℕ) (hr : r≤R) : r*w*(100*(w+1)) ≤ 100*u := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul hr common).trans_eq (by unfold u; ring)
  have s₁ := arithmetic_size .sub (marker (J:=J) (C:=C) (k:=k) (w:=w)) (fun _ t => by cases t <;> rfl)
  have s₂ := arithmetic_size .add (cellArg (w:=w) base) (fun _ t => by cases t <;> rfl)
  have s₃ := arithmetic_size .add (lastArg (J:=J) (w:=w)) (fun _ t => by cases t <;> rfl)
  simp only [Fintype.card_fin] at s₁ s₂ s₃
  have sc := scaled C (by omega)
  have sj := scaled J (by omega)
  have raw := Frame.step_size_le (Frame.initial (id : Input J C k w → _))
    (fun ij : BankBoxOrdinal.Input J k w => ij.2.elim (fun j => .input (.inl (ij.1,j))) (fixed (Fin.ofNat (2^w) desc))) 1
    (fun ⟨_,t⟩ => by cases t <;> rfl)
  have weight : (weights (J:=J) (C:=C) (k:=k) (w:=w) desc).size ≤ J*(k+w) := by
    simpa only [weights,Frame.initial_size,zero_add,BankBoxOrdinal.Input,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,mul_one] using raw
  have small := (Nat.mul_le_mul (show J≤R by omega) (show k+w≤2*(W+1)^3 by nlinarith [Nat.zero_le (W^3),Nat.zero_le (W^2)])).trans_eq
    (show R*(2*(W+1)^3) = 2*u by unfold u; ring)
  have hl := (Nat.clog_mono_right 2 (by omega : J≤R)).trans hlog
  have lane : BankBoxOrdinal.laneCost (Nat.clog 2 J) k w ≤ 500*(W+1)^3 := by
    unfold BankBoxOrdinal.laneCost
    calc
      _ ≤ ((W+W)+1+W)+W^2*(24*((W+W)+1+W)+1)+W*(60*W+40*W+63)+W^2*(24*(W+W)+1) := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have scaledLane := (Nat.mul_le_mul (show 2*(J+1)≤2*R by omega) lane).trans_eq
    (show 2*R*(500*(W+1)^3) = 1000*u by unfold u; ring)
  have scan := BankBoxOrdinal.frame_size J k w
  have query := queries_size (layout (Fin C) (Fin J)) (fun c => fixed (σ:=Pins J C k w) (codes c)) payload request
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have get : (fetch (J:=J) (w:=w) codes).size ≤ lookupCost C J k w := by
    simpa only [fetch,PackedLookup.lookup,lookupCost,Fintype.card_fin,mul_one] using query
  have lookup := (lookupCost_cubic C J k w W ((Nat.clog_mono_right 2 (by omega : C+J≤R)).trans hlog) hk hw).trans
    (Nat.mul_le_mul_right ((W+1)^3) (Nat.mul_le_mul_left 1000 rows))
  have pos : 1 ≤ u := Nat.mul_le_mul (by omega : 1≤R) (Nat.one_le_pow 3 (W+1) (by omega))
  simp only [frame,Frame.subst_size,parallelFrame_size,Frame.withInput_size,starts,rank]
  change _ ≤ 2500*R*(W+1)^3
  rw [show 2500*R*(W+1)^3 = 2500*u by unfold u; ring]
  rw [show 1000*R*(W+1)^3 = 1000*u by unfold u; ring] at lookup
  omega

end CellPacketGeometry.History.Native.OpaqueSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenLayerCost
section
/-! # Sparse gate budget of the retained interval tape

The two virtual incidence scans, two shared prefix reads, all interval commands and
the successor-key lookup have linear cost in the sewn rectangle times a cubic polynomial
in the largest word and sorting depth. The shared clip pass is charged separately.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.LayerRows

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals CellAddressCircuit CellAddressViews
open PackedHistogram VPVNP.VerifierNetwork
open private sort_poly padded from OAI.Fused.B0370x0

variable {s old np C d k w R W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s old np C d k w σ)

private theorem addressBound_cubic (rows : 1+CellAddressCircuit.count s old np C ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    2+gateBound s old np C d k w+labelBound s old np d k+Fintype.card (View s old np C)*w*(60*k+16) ≤
      3200*R*(W+1)^3 := by
  obtain ⟨hd,hk,hw,hl⟩ := widths
  let unit := R*(W+1)^3
  have ar : 1+((old+C)+(s+C))+(((old+old)+np)+C) ≤ R := by simpa [CellAddressCircuit.count,Nat.add_assoc] using rows
  have hr : 0 < R := by omega
  have hu : 0 < unit := Nat.mul_pos hr (by positivity)
  have logBound (x : ℕ) (hx : x ≤ R) := (Nat.clog_mono_right 2 hx).trans hl
  have label : labelBound s old np d k ≤ 1000*unit := by
    change lookupCost s (old+old+np) d k ≤ _
    apply (lookupCost_cubic _ _ _ _ W (logBound _ (by omega)) hd hk).trans
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 (by omega : s+(old+old+np)+1 ≤ R))).trans_eq (by ring)
  have cap : CellAddressCircuit.count s old np C ≤ R := by omega
  have part := Nat.mul_le_mul (padded cap hr) (sort_poly hk hw (logBound _ cap))
  rw [show 2*R*(500*(W+1)^3) = 1000*unit by dsimp [unit]; ring] at part
  have gate : gateBound s old np C d k w ≤ 2001*unit := by dsimp only [gateBound]; omega
  have per : w*(60*k+16) ≤ 100*(W+1)^3 := by
    calc _ ≤ W*(60*W+16) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have tail := Nat.mul_le_mul (show old+old+np+(s+3*C) ≤ R by omega) per
  rw [show R*(100*(W+1)^3) = 100*unit by dsimp [unit]; ring] at tail
  simp only [View,End,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [Nat.mul_assoc (old+old+np+(s+3*C)),Nat.mul_assoc 3200 R]
  omega

private theorem view_cubic (rows : 1+CellAddressCircuit.count s old np s ≤ R) (widths : d ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (Views.frame F).size ≤ 3200*R*(W+1)^3 :=
  (Views.frame_size F).trans (addressBound_cubic rows ⟨widths.1,widths.1,widths.2⟩)

/-- A physical cell allocation scan fits the same cubic word budget as a virtual-site scan. -/
theorem cellView_cubic (rows : 1+CellAddressCircuit.count s old np C ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (CellAddressViews.frame F).size ≤ 3200*R*(W+1)^3 := by
  have bound := addressBound_cubic rows widths
  exact (CellAddressViews.frame_size F).trans (by omega)

private theorem prefix_size (col : Fin s → Fin w → σ) :
    (Layer.prefixFrame F col).size ≤ lookupCost s (old+old+np) d w := by
  have h := queries_size (layout (Fin s) (End old np)) (fun i => fixed (σ := σ) (F.sites i))
    (fun i j => .input (col i j)) (fun r j => .input (F.ptr r j))
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [Layer.prefixFrame,PackedLookup.lookup,lookupCost,End,Fintype.card_sum,Fintype.card_fin,Nat.mul_one] using h

variable {D m seeds C' d' k' : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable (newF : Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (work extent : Fin s → Fin w → σ)
local notation3 "V" => siteCapacity e s seeds
local notation3 "E" => edgeCapacity e old seeds
local notation3 "Q" => Fintype.card (Layer.Row old D np)

/-- Each of the sorting and lookup rectangles is bounded by the actual sewn sparse dimensions.
This includes every clipped interval row and every port even when its word width is zero. -/
theorem volume (ports : np ≤ s) :
    1+CellAddressCircuit.count s old np s+CellAddressCircuit.count V E np V+Q ≤ 12*(V+E+1) := by
  have hs : s ≤ V := Nat.le_add_right _ _
  have he : old ≤ E := by
    rw [edgeCapacity_eq]
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3*(2*D+1))).trans (Nat.le_add_right _ _)
  have band : 2*(2*D+1)*old ≤ E := by
    rw [edgeCapacity_eq]
    nlinarith only [Nat.zero_le ((2*D+1)*old),Nat.zero_le (Fintype.card (TemplateEdge e)*seeds)]
  have q : Q ≤ E+s := by
    simp only [Layer.Row,Band,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_bool,Fintype.card_fin]
    nlinarith only [band,ports]
  unfold CellAddressCircuit.count
  omega

/-- Complete gate bound for the physical retained commands, including translation to the
successor's actual keys, linear in the sparse sewn site and edge dimensions. -/
theorem budget_cubic (ports : np ≤ s)
    (widths : d ≤ W ∧ d' ≤ W ∧ w ≤ W ∧ Nat.clog 2 (12*(V+E+1)) ≤ W) :
    budget e F newF cut work extent + lookupCost s Q d d' ≤ cut.size + 20000*(12*(V+E+1))*(W+1)^3 := by
  let R := 12*(V+E+1)
  let unit := R*(W+1)^3
  have hr : 0 < R := by unfold R; positivity
  have hu : 0 < unit := Nat.mul_pos hr (by positivity)
  obtain ⟨hd,hd',hw,hl⟩ := widths
  have vol := volume (old := old) (seeds := seeds) e ports
  change 1+CellAddressCircuit.count s old np s+CellAddressCircuit.count V E np V+Q ≤ R at vol
  have vo := view_cubic F (by omega : 1+CellAddressCircuit.count s old np s ≤ R) ⟨hd,hw,hl⟩
  have vn := view_cubic newF (by omega : 1+CellAddressCircuit.count V E np V ≤ R) ⟨hd',hw,hl⟩
  have big : 1+((old+s)+(s+s))+(((old+old)+np)+s)+CellAddressCircuit.count V E np V+Q ≤ R := by
    simpa only [CellAddressCircuit.count,Nat.add_assoc] using vol
  have bound (a z : ℕ) (cap : s+a+1 ≤ R) (fit : z ≤ W) : lookupCost s a d z ≤ 1000*unit := by
    apply (lookupCost_cubic _ _ _ _ W ((Nat.clog_mono_right 2 (by omega : s+a ≤ R)).trans hl) hd fit).trans
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)).trans_eq (by dsimp [unit]; ring)
  have work' := (prefix_size F work).trans (bound _ _ (by omega) hw)
  have extent' := (prefix_size F extent).trans (bound _ _ (by omega) hw)
  have keys := bound Q d' (by omega) hd'
  have cost (a c : ℕ) (cap : a ≤ c*(W+1)^3) : Q*a ≤ c*unit :=
    (Nat.mul_le_mul (by omega : Q ≤ R) cap).trans_eq (by dsimp [unit]; ring)
  have coord : (1+d+6*w)*(30*d+16) ≤ 500*(W+1)^3 := by
    calc _ ≤ (1+W+6*W)*(30*W+16) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have words : 4500*(w+1)^2 ≤ 4500*(W+1)^3 := by
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2≤3))
  have hc := cost _ _ coord
  have hw' := cost _ _ words
  unfold budget
  rw [Layer.table_size,Nat.mul_assoc Q (1+d+6*w)]
  change _ ≤ cut.size+20000*R*(W+1)^3
  simp only [Nat.mul_assoc 3200 R] at vo vn
  rw [Nat.mul_assoc 20000 R,←show unit = R*(W+1)^3 from rfl]
  omega

end Packing.Inherited.FrozenTape.LayerRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleHeaderBankCost
section
/-! # Cubic gate bound for the physical original-report header banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open RoutingISA CellAddressCircuit CellPacketGeometry CellPacketGeometry.LiveWords
open Inherited Inherited.FrozenTape ParseBatchSort PackedHistogram VPVNP.VerifierNetwork

variable {s m n C d k w J W R : ℕ} {σ : Type*} [Fintype σ]

/-- The public description scan includes the actual power-of-two padding,
both Batcher passes and the per-key prefix additions. -/
private theorem descriptionPrefix_cubic (desc : ℕ) (rows : J+1≤R)
    (widths : k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (descriptionPrefix J k w desc).size ≤ 1001*R*(W+1)^3 := by
  obtain ⟨hk,hw,hl⟩ := widths
  let b := Nat.clog 2 J
  have hb : b ≤ W := (Nat.clog_mono_right 2 (show J≤R by omega)).trans hl
  have padded : 2^b ≤ 2*R := (pow_clog_le J).trans (Nat.mul_le_mul_left 2 rows)
  let per := (k+w)+(((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) +
    w*(60*k+40*w+63) + b^2*(24*(w+b)+1))
  have bound : per ≤ 500*(W+1)^3 := by
    calc
      _ ≤ (W+W)+(((W+W)+1+W) + W^2*(24*((W+W)+1+W)+1) +
        W*(60*W+40*W+63) + W^2*(24*(W+W)+1)) := by dsimp only [per]; gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have src := descriptionPrefix_size J k w desc
  have h : (descriptionPrefix J k w desc).size ≤ 2^b*per+1 := src.trans_eq (by dsimp only [b,per]; ring)
  have charge := Nat.mul_le_mul padded bound
  have pos : 0 < R*(W+1)^3 := Nat.mul_pos (by omega) (by positivity)
  calc
    _ ≤ 2^b*per+1 := h
    _ ≤ 2*R*(500*(W+1)^3)+1 := Nat.add_le_add_right charge 1
    _ ≤ _ := by simp only [Nat.mul_assoc,Nat.mul_left_comm R 500]; omega

private theorem viewOffsets_cubic (F : Fields s m n C d k w σ)
    (rows : 1+CellAddressCircuit.count s m n C≤R) (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (CellAddressViews.frame F).size + (SuppliedOffsets.frame F).size ≤ 8500*R*(W+1)^3 := by
  obtain ⟨hd,hk,hw,hl⟩ := widths
  have views := LayerRows.cellView_cubic F rows ⟨hd,hk,hw,hl⟩
  have labelRows : s+(m+m+n)+1 ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have ptrRows : C+(m+m+n)+1 ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have logAt (v : ℕ) (fit : v ≤ R) := (Nat.clog_mono_right 2 fit).trans hl
  have label : (labels F).size ≤ 1000*R*(W+1)^3 := by
    apply (labels_size F).trans
    apply (lookupCost_cubic s (m+m+n) d k W (logAt _ (by omega)) hd hk).trans
    gcongr
  have ptr : histogramBudget C (m+m+n) k w ≤ 1000*R*(W+1)^3 := by
    apply (lookupCost_cubic C (m+m+n) k w W (logAt _ (by omega)) hk hw).trans
    gcongr
  have bit : w*(100*(w+1)) ≤ 100*(W+1)^3 := by
    calc
      _ ≤ W*(100*(W+1)) := by gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have word := Nat.mul_le_mul (show (m+m+n)+C ≤ R by omega) bit
  have off := SuppliedOffsets.frame_size F
  change (SuppliedOffsets.frame F).size ≤ (CellAddressViews.frame F).size + (labels F).size +
    histogramBudget C (m+m+n) k w + ((m+m+n)+C)*w*(100*(w+1)) at off
  rw [Nat.mul_assoc ((m+m+n)+C)] at off
  rw [show R*(100*(W+1)^3)=100*R*(W+1)^3 by ring] at word
  simp only [Nat.mul_assoc] at views label ptr word ⊢
  omega

variable (banks : CellBanks.Layout) (F : Fields s m n banks.cells d k w σ)

/-- The installed header banks include the cell views, marker source,
original relative and absolute pointers, actual per-row fields, and both
stable-sort output banks. The supplied validity frame is shared once. -/
theorem headerBanks_cubic (old : Fin J → Fin s) (desc gap : ℕ) (shape : Fin J → Shape)
    (valid : Frame σ Unit) (rows : 1+CellAddressCircuit.count s m n banks.cells+J+n ≤ R)
    (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    let b := Nat.clog 2 (banks.cells+6*J+banks.cells)
    (headerBanks banks F b old desc gap shape valid).size ≤ valid.size+1000000*R*(W+1)^3 := by
  intro b
  obtain ⟨hd,hk,hw,hl⟩ := widths
  let C := banks.cells
  let U := R*(W+1)^3
  have raw : 1+CellAddressCircuit.count s m n C ≤ R := by change 1+CellAddressCircuit.count s m n C+J+n≤R at rows; omega
  have rc : C+J+1≤R := by change 1+CellAddressCircuit.count s m n C+J+n≤R at rows; unfold CellAddressCircuit.count at rows; omega
  have hr : 0<R := by omega
  have hu : 0<U := Nat.mul_pos hr (by positivity)
  have sc (a : ℕ) : a*R*(W+1)^3 = a*U := Nat.mul_assoc ..
  have cfg := bankConfig_size (w:=w) banks gap valid
  have pre := descriptionPrefix_cubic desc (show J+1≤R by omega) ⟨hk,hw,hl⟩
  have views := viewOffsets_cubic F raw ⟨hd,hk,hw,hl⟩
  have inputWords : C*w ≤ U := by
    have word : w ≤ (W+1)^3 := by nlinarith only [hw,Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
    exact Nat.mul_le_mul (by omega) word
  have terms (j c : ℕ) (jr : j≤R) (cr : c≤R) :
      (j*(k+6*w)+(c*w+1))*(100*(w+1)) ≤ 1000*U := by
    calc
      _ ≤ (R*(W+6*W)+(R*W+R))*(100*(W+1)) := by gcongr; omega
      _ = R*((W+6*W+W+1)*(100*(W+1))) := by ring
      _ ≤ R*(1000*(W+1)^3) := by apply Nat.mul_le_mul_left; nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
      _ = _ := by unfold U; ring
  have ops := geometryOperands_size F old desc (bankConfig banks gap valid)
  have inner := terms J C (by omega) (by omega)
  have short : (J*(k+2*w)+(C*w+1))*(100*(w+1)) ≤ 1000*U := by apply le_trans _ inner; gcongr; omega
  have headers := headerFrame_size F.cells shape (geometryOperands F old desc (bankConfig banks gap valid))
  have hist : histogramBudget C J k w ≤ 1000*U := by
    apply (lookupCost_cubic C J k w W ((Nat.clog_mono_right 2 (by omega : C+J≤R)).trans hl) hk hw).trans
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 rc)).trans_eq (sc _)
  have tail := terms J 0 (by omega) (by omega)
  have heads : (geometryHeaders F old desc (bankConfig banks gap valid) shape).size ≤ valid.size+14000*U := by
    change (headerFrame F.cells shape _).size ≤ _
    rw [sc] at pre views
    change _ ≤ valid.size+C*w+1 at cfg
    dsimp only [C] at hist short
    simp only [Nat.zero_mul,Nat.zero_add] at tail
    omega
  have marker : C+6*J+C+1 ≤ 8*R := by omega
  have pad : 2^b ≤ 16*R := (pow_clog_le _).trans ((Nat.mul_le_mul_left 2 marker).trans_eq (by ring))
  have hb : b ≤ W+3 := by
    apply Nat.clog_le_of_le_pow
    have rp := (Nat.le_pow_clog (by decide : 1<2) R).trans (Nat.pow_le_pow_right (by decide) hl)
    exact (by simpa only [pow_add,show (2:ℕ)^3=8 by decide,Nat.mul_comm 8] using
      (show C+6*J+C ≤ 8*2^W from (by omega : C+6*J+C≤8*R).trans (Nat.mul_le_mul_left 8 rp)))
  let h := geometryHeaders F old desc (bankConfig banks gap valid) shape
  have rawSource := source_size C b h
  have stage := sort_cubic (k:=k) (w:=w) hb (by omega) (by omega)
  have cube : (W+3+1)^3 ≤ 64*(W+1)^3 := (Nat.pow_le_pow_left (by omega : W+3+1≤4*(W+1)) 3).trans_eq (by ring)
  have net := (Nat.mul_le_mul pad (Nat.mul_le_mul_left 500 cube)).trans_eq
    (by unfold U; ring : 16*R*(500*(64*(W+1)^3)) = 512000*U)
  have small : k+w≤2*(W+1)^3 := by nlinarith only [hk,hw,Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have wiring := (Nat.mul_le_mul pad small).trans_eq (by unfold U; ring : 16*R*(2*(W+1)^3)=32*U)
  rw [sc]
  change (geometry (source C b h)).size ≤ valid.size+1000000*U
  rw [geometry_size]
  change h.size ≤ valid.size+14000*U at heads
  omega

/-- Emitting the two complete banks charges all their physical word bits,
including the rows beyond the final real header marker. -/
theorem headerBanks_bits (old : Fin J → Fin s) (desc gap : ℕ) (shape : Fin J → Shape)
    (valid : Frame σ Unit) (rows : 1+CellAddressCircuit.count s m n banks.cells+J+n ≤ R)
    (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    let b := Nat.clog 2 (banks.cells+6*J+banks.cells)
    (headerBanks banks F b old desc gap shape valid).size + (2^b+2^b)*w ≤
      valid.size + 1000032*R*(W+1)^3 := by
  intro b
  have gates := headerBanks_cubic banks F old desc gap shape valid rows widths
  have marker : banks.cells+6*J+banks.cells+1 ≤ 8*R := by unfold CellAddressCircuit.count at rows; omega
  have pad : 2^b ≤ 16*R := (pow_clog_le _).trans ((Nat.mul_le_mul_left 2 marker).trans_eq (by ring))
  have word : w ≤ (W+1)^3 := by nlinarith only [widths.2.2.1,Nat.zero_le (W^2),Nat.zero_le (W^3),Nat.zero_le W]
  have bits := Nat.mul_le_mul (show 2^b+2^b≤32*R by omega) word
  change (headerBanks banks F b old desc gap shape valid).size ≤ _ at gates
  simp only [Nat.mul_assoc] at gates bits ⊢
  omega

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI
end
