-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0368x1
import OAI.Fused.B0283x0
import OAI.Fused.B0308x1
import OAI.Computability.BorderVNP.CubeHostScatterTeamClock
import OAI.Fused.B0341

-- SOURCE OAI.Computability.BorderVNP.CubeRouteIncidentSum
section
/-! # The exterior width charged to one native team by the compact routing table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA Finset
open Packing.Directory (Row)
open private atOrdinal from OAI.Fused.B0368x1

variable {q a R : ℕ}

set_option maxHeartbeats 900000 in
/-- The actual compact ordinal charges each remote row to this team only if it
sends or receives that row. The outgoing data charge is taken in physical
directory order; shared and incoming charges are collected over its owned groups. -/
theorem incident_le (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
    (D : LengthDeclaration a q) (group : Fin q → Fin (R+1)) (recvGroup : Fin data.length → Fin q)
    (matchOwner : ∀ i : Fin data.length, owner data[i.val].cell = group (recvGroup i))
    (team : Fin (R+1)) :
    (∑ i : Fin (data.length+q.choose 2), (combinedRow data owner blocks K h D group i.val).exteriorWidth team.val) ≤
      (data.map (fun r => if r.team = team.val then r.width else 0)).sum +
        ∑ x : Fin q, if group x = team then SharedRows.incident blocks K h D x +
          (∑ i : Fin data.length, if recvGroup i = x then data[i.val].width else 0) else 0 := by
  let sent (i : Fin data.length) := if data[i.val].team = team.val then data[i.val].width else 0
  let recv (x : Fin q) (i : Fin data.length) := if group x = team then
    if recvGroup i = x then data[i.val].width else 0 else 0
  let shared (x : Fin q) (p : Symbols q) := if group x = team then
    if x = p.val.1 ∨ x = p.val.2 then SharedRows.reserved blocks K h D p else 0 else 0
  have sends : (data.map (fun r => if r.team = team.val then r.width else 0)).sum = ∑ i, sent i := by
    conv_lhs => rw [← List.ofFn_get data,List.map_ofFn,List.sum_ofFn]
    rfl
  have chargeData (i : Fin data.length) : (dataRow owner data[i.val]).exteriorWidth team.val ≤ sent i+∑ x, recv x i := by
    have credit : (∑ x : Fin q, recv x i) = if group (recvGroup i) = team then data[i.val].width else 0 := by
      rw [sum_eq_single (recvGroup i)]
      · simp [recv]
      · intro x _ ne
        simp [recv,Ne.symm ne]
      · simp
    rw [credit]
    by_cases sender : data[i.val].team = team.val <;> by_cases receiver : group (recvGroup i) = team
    all_goals simp [dataRow,TableRow.exteriorWidth,sent,matchOwner,sender,receiver,Fin.val_inj]
    all_goals split_ifs <;> omega
  have chargeShared (p : Symbols q) : (sharedRow blocks K h D group p).exteriorWidth team.val ≤ ∑ x, shared x p := by
    unfold TableRow.exteriorWidth
    split
    next test =>
      have hit : group p.val.1 = team ∨ group p.val.2 = team := by simpa [sharedRow,Fin.val_inj] using test.2
      rcases hit with left | right
      · calc
          _ = shared p.val.1 p := by simp [sharedRow,shared,left]
          _ ≤ ∑ x, shared x p := single_le_sum (f := fun x => shared x p) (fun _ _ => Nat.zero_le _) (mem_univ _)
      · calc
          _ = shared p.val.2 p := by simp [sharedRow,shared,right]
          _ ≤ ∑ x, shared x p := single_le_sum (f := fun x => shared x p) (fun _ _ => Nat.zero_le _) (mem_univ _)
    · exact Nat.zero_le _
  let f (e : Fin data.length ⊕ Symbols q) :=
    (e.elim (fun i => dataRow owner data[i.val]) (sharedRow blocks K h D group)).exteriorWidth team.val
  calc
    _ = ∑ e, f e := ((ordinal data.length q).sum_comp _).symm.trans
      (sum_congr rfl fun e _ => congrArg (fun r : TableRow => r.exteriorWidth team.val) (atOrdinal ..))
    _ = (∑ i, (dataRow owner data[i.val]).exteriorWidth team.val) +
        ∑ p, (sharedRow blocks K h D group p).exteriorWidth team.val := Fintype.sum_sum_type f
    _ ≤ (∑ i, (sent i+(∑ x, recv x i))) + ∑ p, ∑ x, shared x p :=
      Nat.add_le_add (sum_le_sum fun i _ => chargeData i) (sum_le_sum fun p _ => chargeShared p)
    _ = (∑ i, sent i) + ∑ x, ((∑ p, shared x p) + ∑ i, recv x i) := by
      rw [sum_add_distrib,sum_comm (f := fun i x => recv x i),sum_comm (f := fun p x => shared x p),sum_add_distrib]
      omega
    _ = _ := by
      rw [sends]
      congr 1
      apply sum_congr rfl
      intro x _
      by_cases hit : group x = team <;> simp [shared,recv,SharedRows.incident,hit]

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteIncidentCapacity
section
/-! # The physical two-hop link capacity at the signed evaluator's routing seam -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA Finset Filter VPVNP.BurstRAM

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
variable {a blocks b K h : ℕ} {decl : LengthDeclaration a l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (a+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}

/-- At any team the real data and shared table has at most its outgoing literal
allocation plus one checked load of incident shared and incoming bits. -/
theorem table_exterior_le (sched : GroupWeights.ScheduleResult l teams orig assigned)
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (order : Fin (dir.directory pp lp).length ≃ A)
    (sizes : ∀ j : Fin (dir.directory pp lp).length, (dir.directory pp lp)[j.val].width = width (order j))
    (owner : ℕ → Fin (teams.r+1)) (group : Fin l.groups → Fin (teams.r+1))
    (cells : ∀ j : Fin (dir.directory pp lp).length, owner (dir.directory pp lp)[j.val].cell = group (label (recv (order j)) decl.1))
    (owners : ∀ x : Fin l.groups, assigned (teams.owners+x.val) = (group x).val)
    (procs : 0 < dir.processors) (fields : 0 < dir.fields) (block : 0 < dir.block)
    (X : ℕ) (team : Fin (teams.r+1)) (cap : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256) :
    let data := dir.directory pp lp
    (∑ i ∈ range (data.length+l.groups.choose 2),
      (combinedRow data owner blocks K h decl group i).exteriorWidth team.val) ≤
      (dir.fields+1)*(dir.processors*dir.literal)+X/256 := by
  intro data
  rw [← Fin.sum_univ_eq_sum_range]
  have bound := incident_le data owner blocks K h decl group (fun j => label (recv (order j)) decl.1) cells team
  apply bound.trans
  apply Nat.add_le_add (dir.populated_outgoing pp lp team.val procs fields block)
  simp_rw [incoming_compact data order label recv width sizes decl.1]
  exact charge_le_teamLimit sched image group owners team X cap

/-- The successful native budget check, the literal source layout and the
rounded link scale furnish the capacity required by every physical scheduler
pair, using the actual published data and strict-row table. -/
theorem capacity_of_budget_return {α ξ : ℝ} {n w : ℕ}
    (calibrated : FitsLinksAt α ξ n) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (regs : Bank w) (m : Memory w) (sched : GroupWeights.ScheduleResult l teams orig (readings m))
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (order : Fin (dir.directory pp lp).length ≃ A)
    (sizes : ∀ j : Fin (dir.directory pp lp).length, (dir.directory pp lp)[j.val].width = width (order j))
    (owner : ℕ → Fin (teams.r+1)) (group : Fin l.groups → Fin (teams.r+1))
    (cells : ∀ j : Fin (dir.directory pp lp).length, owner (dir.directory pp lp)[j.val].cell = group (label (recv (order j)) decl.1))
    (owners : ∀ x : Fin l.groups, readings m (teams.owners+x.val) = (group x).val)
    (tab : TableLayout) (total : tab.count = (dir.directory pp lp).length+l.groups.choose 2)
    (teamCount : teams.r+1 = tab.teams) (hR : 2 < tab.teams) (f : BroadcastFrame)
    (procs : 0 < dir.processors) (fields : 0 < dir.fields) (fields_le : dir.fields ≤ 2) (block : 0 < dir.block)
    (proc_eq : dir.processors = f.processors) (literal : dir.literal ≤ TeamScales.literal α n)
    (teamRoom : (tab.teams : ℝ) ≤ (n:ℝ)^(2*α)) (headerRoom : (f.header : ℝ) ≤ f.processors*(n:ℝ)^(24/25:ℝ))
    (link : f.link = TeamScales.link ξ tab.teams n) :
    let X := TeamScales.exterior ξ f.processors n
    let budget : TeamBudget.Layout := ⟨teams.r+1,X,teams.totals⟩
    let rows := combinedRow (dir.directory pp lp) owner blocks K h decl group
    tab.RowsFit w rows → budget.Fields (readings pub 0) (readings m) → budget.Fits (readings pub 0) w →
    ∀ {es t mt}, Runs pub mac TeamBudget.check regs m es t mt →
      ∀ u v, f.header + Routing.legLoad hR (tab.widthMatrix rows) u v +
        Routing.legLoad hR (tab.widthMatrix rows) v u ≤ f.capacity := by
  intro X budget rows fitted guardFields guardFit es t mt run
  apply calibrated tab rows (fun i hi => (fitted.labels i hi).2) hR f (proc_eq ▸ procs) teamRoom headerRoom link
  intro u
  let j : Fin (teams.r+1) := Fin.cast teamCount.symm u
  have cap := HostScatter.teamCap_of_budget_run pub mac budget regs m guardFields guardFit run j
  have amount := table_exterior_le sched image dir pp lp order sizes owner group cells owners procs fields block X j cap
  have source : (dir.fields+1)*(dir.processors*dir.literal) ≤ 3*(f.processors*TeamScales.literal α n) :=
    Nat.mul_le_mul (by omega) (proc_eq ▸ Nat.mul_le_mul_left dir.processors literal)
  rw [total]
  exact amount.trans (Nat.add_le_add_right source _)

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionRealization
section
/-! # Complete native route histories realizing prescribed cube row words

The starting state is the populated pre-scheduler RAM. Each team runs the
actual scheduler, relay checks, padding checks and transmission traversal. The
prescribed row payload selects exactly one chronological return on that
team. Both views of every strict pair read the assigned row word, and the
complete positive physical cost is retained. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
variable {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}

/-- Genuine inputs to the route, including both descriptor writers' placement,
the actual physical processor words and the already made pin substitutions. -/
structure SharedRoutePrepared (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (origin stride : ℕ) (tab : TableLayout)
    (row : ℕ → TableRow) (pub : Fin (R+1) → Arg → Word w) (before : Fin (R+1) → Memory w)
    (dst ib hb sb : Fin (R+1) → ℕ) (guess : Fin (R+1) → ℕ → Bool) : Prop where
  teams : R+1 = tab.teams
  widths : L.width = tableWidth tab row teams
  allocated : tab.Allocated w
  ordered : tab.Ordered
  rowFit : tab.RowsFit w row
  base : ∀ u, (pub u 0).val = tab.frame
  fields : ∀ u, tab.frameFields (readings (before u))
  records : ∀ u, tab.recordsMatch row (readings (before u))
  frame : ∀ u, (G.transferFrame u L.header (dst u)).At (readings (pub u)) (readings (before u))
  fit : ∀ u, (G.transferFrame u L.header (dst u)).Fits w (pub u 0).val
  capacity : ∀ u x y, L.header+legLoad allocated.teamCount (tab.widthMatrix row) x y+
    legLoad allocated.teamCount (tab.widthMatrix row) y x ≤ (G.transferFrame u L.header (dst u)).capacity
  physical : ∀ u, (G.processorFields u pin ext (ib u) (hb u) (sb u)).ContainsInput (before u)
  inputBefore : ∀ u, (G.processorFields u pin ext (ib u) (hb u) (sb u)).header.length ≤ tab.records
  written : ∀ u, WrittenPlacement tab row (before u) (pub u) D pp lp (fun c => (owner c).val)
    origin stride (G.pinLayout u (ib u) (hb u) (sb u))
  substituted : ∀ u, Pins.SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (guess u) (before u)
  subBefore : ∀ u, ib u+(G.pinLayout u (ib u) (hb u) (sb u)).count ≤ tab.records

/-- Chronological subword of an assigned table containing exactly the
co-located slots selected by this team's traversal. -/
def assignedLocalSlots (rows : ℕ → Range w) (p : Arg → Word w) (m : Memory w) (bit : ℕ → ℕ → Bool) :
    LocalSlots rows p m :=
  let bs := tableChoiceBits rows (directoryFrame p m 0) bit (directoryFrame p m 13).val
  fun j => bs[j.val]'(j.isLt.trans_eq (tableChoiceBits_length ..).symm)

private theorem listOfDigits (xs : List Bool) (k : ℕ) (len : xs.length = k) :
    List.ofFn (fun j : Fin k => xs[j.val]'(j.isLt.trans_eq len.symm)) = xs := by
  subst k
  exact List.ofFn_getElem

/-- Enumerating the local slot function reproduces the event stream. -/
theorem assignedLocalSlots_word (rows : ℕ → Range w) (p : Arg → Word w) (m : Memory w) (bit : ℕ → ℕ → Bool) :
    List.ofFn (assignedLocalSlots rows p m bit) = tableChoiceBits rows (directoryFrame p m 0) bit (directoryFrame p m 13).val := by
  exact listOfDigits _ _ (tableChoiceBits_length ..)

variable {a q blocks K h : ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

/-- Run all teams on the prescribed shared payload and its physically assigned
exterior. Every local guess appears at its genuine chronological offset, each
positive return is unique for that tape, and the exact same raw word is read
back from the completed joint delivery. -/
theorem SharedRoutePrepared.realize
    (input : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)
    (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (raw : Symbols q → List Bool) (lengths : ∀ p, (raw p).length = SharedRows.reserved blocks K h decl p)
    {fixed : Block (R+1)} {header : Fin L.header → Bool} {high : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high
      (tab.recordPayload row (G.assignedRows guess D pp lp fun i => assignedShared g raw i.val)) (L.exteriorEquiv ext)) :
    ∃ (z : ∀ u, Returns route (pub u) (mac u) (regs u) (before u)) (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H (fun u => G.pinLayout u (ib u) (hb u) (sb u))),
      f.table = tab ∧ f.row = row ∧ SharedWriters f g src ∧ f.receivedRows g group = raw ∧
      ∀ u, (H u).history.val.2 = (z u).val.2 ∧
        (z u).val.1.flatMap TeamRAM.Event.choices = tableChoiceBits (H u).rows (H u).team (assignedShared g raw) (H u).count ∧
        (∀ alt : Returns route (pub u) (mac u) (regs u) (before u),
          alt.val.1.flatMap TeamRAM.Event.choices = (z u).val.1.flatMap TeamRAM.Event.choices → alt = z u) ∧
        traceCost (z u).val.1 ≤ routeSetupBudget tab row (G.transferFrame u L.header (dst u)) +
          256*(1+tab.count+∑ i ∈ Finset.range tab.count, ((H u).rows i).incident (H u).team) ∧
        ∀ e ∈ (z u).val.1, e.sign = .plus := by
  choose m sched _image E effects using fun u => assigned_route_from_input u (ib u) (hb u) (sb u) (dst u)
    (pub u) (mac u) (regs u) (before u) tab row input.teams input.widths input.allocated input.ordered input.rowFit
    (input.base u) (input.fields u) (input.records u) (input.frame u) (input.fit u) (input.capacity u)
    (input.physical u) (input.inputBefore u) (input.written u) guess (fun i => assignedShared g raw i.val)
    (input.substituted u) (input.subBefore u) checks
  let slots u := assignedLocalSlots (tableRange tab (m u)) (pub u) (m u) (assignedShared g raw)
  let z u := E u (slots u)
  obtain ⟨H,f,ft,fr,fb,real⟩ := exists_delivery_of_routes tab row pub mac regs before _ z input.allocated input.ordered
    input.rowFit input.teams input.widths input.base input.fields input.records dst ib hb sb input.frame input.fit
    input.capacity input.physical input.inputBefore input.written
  let writer : SharedWriters f g src :=
    ⟨fun u => fb ▸ emitted u,fitted,ft ▸ records,ft ▸ count,room⟩
  have initial (u : Fin (R+1)) : (H u).initial = m u := by
    obtain ⟨log,t',run⟩ := (real u).2.2.2.2.2.2.1
    obtain ⟨log',t'',run'⟩ := sched u
    exact (run.unique_of_deterministic (by decide) run').2.2
  have rows (u : Fin (R+1)) : (H u).rows = tableRange tab (m u) := (real u).2.2.2.1.trans (congrArg _ (initial u))
  have p (u : Fin (R+1)) := (real u).2.2.2.2.1
  have word (u : Fin (R+1)) : (z u).val.1.flatMap TeamRAM.Event.choices =
      tableChoiceBits (H u).rows (H u).team (assignedShared g raw) (H u).count := by
    rw [TeamHistory.team,TeamHistory.count,rows,p,initial]
    exact (effects u (slots u)).1.trans (assignedLocalSlots_word ..)
  have checked : Checks L.three L.width fixed header high
      (f.table.recordPayload f.row (G.assignedRows guess D pp lp fun i => assignedShared g raw i.val)) (L.exteriorEquiv ext) := by
    let ok (table : TableLayout) (rs : ℕ → TableRow) := Checks L.three L.width fixed header high
      (table.recordPayload rs (G.assignedRows guess D pp lp fun i => assignedShared g raw i.val)) (L.exteriorEquiv ext)
    change ok f.table f.row
    rw [ft,fr]
    exact checks
  have recovered := writer.received_assigned frame raw lengths dataCount guess checked
    (fun u => (real u).2.1.trans (word u))
  refine ⟨z,H,f,ft,fr,writer,recovered,fun u => ⟨(real u).1,word u,?_,?_,(effects u _).2.2.2⟩⟩
  · intro alt tape
    obtain ⟨v,rfl⟩ := (E u).surjective alt
    exact congrArg (E u) (List.ofFn_injective ((effects u v).1.symm.trans (tape.trans (effects u (slots u)).1)))
  · rw [TeamHistory.team,rows,p,initial]
    exact (effects u (slots u)).2.2.1

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionReverse
section
/-! # The prescribed value of every shared or data hop on a returning route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open private hop_relay from OAI.Fused.B0269x1
open private index_covered from OAI.Fused.B0301x0
open private receivedWord_at from OAI.Fused.B0368x1

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {a q blocks K h : ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

private theorem hop_ext {N : ℕ} {three : 2 < N} {width : Fin N → Fin N → ℕ}
    {u v : Fin N} {p p' : Hop three width u v} (peer : p.1 = p'.1) (ordinal : p.2.val = p'.2.val) :
    p = p' := by
  obtain ⟨z,k,hk⟩ := p
  obtain ⟨z',k',hk'⟩ := p'
  change z = z' at peer
  change k = k' at ordinal
  subst z'; subst k'; rfl

/-- The outgoing hop of any strict row contains the digit of that same row's
reconstructed ordered bank. No agreement with a preassigned expansion is assumed. -/
theorem SharedWriters.remote_shared_hop (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) (sym : Symbols q)
    {u v : Fin (R+1)} (p : Hop L.three L.width u v) (j : ℕ) (inside : j < (f.row (sharedIndex g sym)).width)
    (first : (f.row (sharedIndex g sym)).first = u.val) (second : (f.row (sharedIndex g sym)).second = p.1.val)
    (ord : p.2.val = f.table.ordinal f.row (sharedIndex g sym)+j) :
    (L.exteriorEquiv ext).hop u v p = assignedShared g (f.receivedRows g group) (sharedIndex g sym) j := by
  obtain ⟨z,k,hk⟩ := p
  let hop : Hop L.three L.width u v := ⟨z,⟨k,hk⟩⟩
  obtain ⟨diff,hv⟩ := hop_relay hop
  change u ≠ z at diff
  change Routing.relay L.three diff k = v at hv
  clear hop
  subst v
  change k = f.table.ordinal f.row (sharedIndex g sym)+j at ord
  subst k
  let y := sym.val.2
  have bg : y.val < g.groups := frame.groups ▸ y.isLt
  obtain ⟨p',peer,ordinal,digit⟩ := writer.remote_digit u z diff sym.property bg first second inside
  have he : p' = ⟨z,⟨f.table.ordinal f.row (sharedIndex g sym)+j,hk⟩⟩ := hop_ext peer ordinal
  rw [he] at digit
  have ueq : group sym.val.1 = u := Fin.ext ((writer.declaredRows frame sym).1.symm.trans first)
  have len : j < (f.receivedRows g group sym).length := by
    simpa only [ReturnedDelivery.receivedRows,receivedWord_length,sharedIndex] using inside
  rw [assignedShared_at _ _ _ _ len]
  have read := receivedWord_at (H (group sym.val.1)).history.val.2.2 (g.view sym.val.1 y)
    (f.row (sharedIndex g sym)).width j len
  exact digit.symm.trans ((congrArg (fun t => decide (((H t).history.val.2.2 (g.view sym.val.1 y+j)).val=1)) ueq.symm).trans read.symm)

/-- The same reconstructed digit occurs on either leg of an arbitrary shared
table bit, including every position of the compact triangular suffix. -/
theorem SharedWriters.shared_pair_value (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) {u v : Fin (R+1)} (p : Hop L.three L.width u v)
    (i : Fin f.table.count) (shared : g.dataCount ≤ i.val) (j : ℕ) (inside : j < (f.row i).width)
    (ends : (f.row i).first = u.val ∧ (f.row i).second = p.1.val ∨
      (f.row i).first = p.1.val ∧ (f.row i).second = u.val)
    (ord : p.2.val = f.table.ordinal f.row i+j) :
    (L.exteriorEquiv ext).hop u v p = assignedShared g (f.receivedRows g group) i j := by
  obtain ⟨y,hy,x,hxy,index⟩ := index_covered g shared (writer.count ▸ i.isLt)
  let sym : Symbols q := ⟨(⟨x,frame.groups ▸ hxy.trans hy⟩,⟨y,frame.groups ▸ hy⟩),hxy⟩
  have idx : i.val = sharedIndex g sym := index
  rw [idx] at inside ends ord ⊢
  rcases ends with ⟨first,second⟩ | ⟨first,second⟩
  · exact writer.remote_shared_hop frame sym p j inside first second ord
  · exact (((f.relay v).relay_hop_iff f.word p).mp (f.checked u v p)).trans
      (writer.remote_shared_hop frame sym (otherHop L.three L.width p) j inside first second ord)

variable {ib hb sb : Fin (R+1) → ℕ}
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)

/-- For every actually scheduled nonlocal bit, the returned exterior gives
exactly the recovered shared bit or the literal/substitution forced by its data
record. The value is the one used by the forward transmission constructor. -/
theorem SharedWriters.returned_record_value {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H PL}
    (writer : SharedWriters f g src) (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (dataCount : (D.directory pp lp).length = g.dataCount) (guess : Fin (R+1) → ℕ → Bool)
    (sub : ∀ u, Pins.SubstitutionAt (PL u) (guess u) (H u).initial)
    {u v : Fin (R+1)} (p : Hop L.three L.width u v) (i : Fin f.table.count) (j : ℕ) (inside : j < (f.row i).width)
    (ends : (f.row i).first = u.val ∧ (f.row i).second = p.1.val ∨
      (f.row i).first = p.1.val ∧ (f.row i).second = u.val)
    (ord : p.2.val = f.table.ordinal f.row i+j) :
    (L.exteriorEquiv ext).hop u v p =
      G.assignedRows guess D pp lp (fun k => assignedShared g (f.receivedRows g group) k.val) i j := by
  by_cases data : i.val < (D.directory pp lp).length
  · let k : Fin (D.directory pp lp).length := ⟨i.val,data⟩
    obtain ⟨_,_,_,width,_⟩ := tableRange_fields (f.image u) f.allocated (f.records u) i.isLt
    rw [← f.ranges u] at width
    have fit : j < (D.directory pp lp)[k.val].width :=
      inside.trans_eq (width.symm.trans ((f.placed u).columns.width k))
    rw [Wiring.assignedRows,dite_eq_left data]
    exact f.data_pair_value guess sub p k ⟨j,fit⟩ ends ord
  · rw [Wiring.assignedRows,dite_eq_right data]
    exact writer.shared_pair_value frame p i (dataCount ▸ Nat.le_of_not_gt data) j inside ends ord

end TeamContraction

end BorderVNP
end Computability
end OAI
end
