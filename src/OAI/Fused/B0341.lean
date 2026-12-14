-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0320x1
import OAI.Fused.B0324
import OAI.Fused.B0325
import OAI.Fused.B0326
import OAI.Fused.B0257x0
import OAI.Fused.B0197x1
import OAI.Fused.B0239
import OAI.Fused.B0211
import OAI.Fused.B0323x1
import OAI.Fused.B0261x1
import OAI.Fused.B0294x2
import OAI.Fused.B0298x0
import OAI.Fused.B0309x1

-- SOURCE OAI.Computability.BorderVNP.TransmissionSenderHop
section
/-! # The genuine exterior coordinate compared by a native data sender -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- The native sender's team word is the team at its populated scheduling bank. -/
theorem TransferBank.teamWord {u : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u) :
    (directoryFrame A.pub A.mem 0).val = u.val := by
  simpa [directoryFrame,frameField,Wiring.transferFrame,readings] using A.schedule.frame.1

/-- A source leg lies inside the original physical input tape on the sending
team, with no assumption about local choices or sender equality. -/
theorem TransferBank.source_address_lt {u v : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u)
    (p : Hop L.three L.width u v) :
    routedAddress (readings A.pub) (readings A.mem) u v p.1 (p.2.val/(R+1-2)) <
      (G.processorFields u pin ext A.ibase A.hbase A.starbase).header.length := by
  have ne := hop_ne_relay p
  have neq : v.val ≠ u.val := fun h => ne (Fin.ext h.symm)
  obtain ⟨f0,f1,_,f3,f4,f5,_⟩ := A.schedule.frame
  let pos := (legEquiv L.three L.width u v p).val + L.header + (if v < u then legLoad L.three L.width v u else 0)
  have addr : legPosition (readings A.pub) (readings A.mem) u v p.1 (p.2.val/(R+1-2)) = pos :=
    (A.schedule.table.legPosition_eq p).trans (show
    (legEquiv L.three L.width u v p).val + frameField (readings A.pub) (readings A.mem) 5 +
      (if v < u then legLoad L.three L.width v u else 0) = pos from by rw [f5]; rfl)
  have cap := A.schedule.capacity v neq
  change L.header+legLoad L.three L.width u v+legLoad L.three L.width v u ≤ link*r at cap
  have room : pos < r*link := by
    have lim := (legEquiv L.three L.width u v p).isLt
    dsimp only [pos]
    rw [Nat.mul_comm r link]
    split <;> omega
  simp only [routedAddress,f0,f1,f3,f4,addr,Wiring.transferFrame,ite_true]
  exact (G.processorFields u pin ext A.ibase A.hbase A.starbase).exterior_address_lt_header
    v.val pos u.isLt v.isLt neq room

/-- The source comparison's addressed word is precisely the exterior value on the
scheduled hop of this row. Its physical address precedes the end of the processor
input segment. Both the remote endpoint and relay ordinal are fixed by the row. -/
theorem TransferBank.sender_hop (hw : 0 < w) {u : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header u) (row : Range w)
    (span : ScheduledRange (G.transferFrame u L.header A.dst) L.width row)
    (sel : row.selected (directoryFrame A.pub A.mem 0) = some (some .sendData))
    {j : ℕ} (hj : j < row.width.val) :
    ∃ z : Fin (R+1), ∃ different : u ≠ z,
      let k := row.ordinal.val+j
      let v := Routing.relay L.three different k
      ∃ p : Hop L.three L.width u v, row.teamB.val = z.val ∧ p.1=z ∧ p.2.val=k ∧
        row.senderAddress A.pub A.mem j < (G.processorFields u pin ext A.ibase A.hbase A.starbase).header.length ∧
        (A.mem (row.senderAddress A.pub A.mem j)).val = ((L.exteriorEquiv ext).hop u v p).toNat := by
  obtain ⟨own,remote⟩ := row.sender_endpoints sel
  let z : Fin (R+1) := ⟨row.teamB.val,span.second⟩
  have first : row.teamA.val = u.val := (congrArg Fin.val own.symm).trans A.teamWord
  have diff : u ≠ z := fun e => remote (Fin.ext (first.trans (congrArg Fin.val e)))
  let k := row.ordinal.val+j
  let v := Routing.relay L.three diff k
  have bounds := span.demand remote
  have sa : (⟨row.teamA.val,span.first⟩ : Fin (R+1)) = u := Fin.ext first
  change row.ordinal.val+row.width.val ≤ demand L.width ⟨row.teamA.val,_⟩ z at bounds
  rw [sa] at bounds
  have valid : k < demand L.width u z := (Nat.add_lt_add_left hj _).trans_le bounds
  let p : Hop L.three L.width u v := ⟨z,⟨k,by simp [v,pairBits,diff,valid]⟩⟩
  have own0 : frameField (readings A.pub) (readings A.mem) 0 = u.val := A.schedule.frame.1
  have teams1 : frameField (readings A.pub) (readings A.mem) 1 = R+1 := A.schedule.frame.2.1
  have addr : row.senderAddress A.pub A.mem j =
      routedAddress (readings A.pub) (readings A.mem) u v z (k/(R+1-2)) := by
    change routedAddress _ _ _ (endpointRelay _ _ z.val k) z.val (k/(_-2)) = _
    rw [own0,teams1,endpointRelay_eq L.three diff]
  refine ⟨z,diff,p,rfl,rfl,rfl,?_,?_⟩
  · rw [addr]; exact A.source_address_lt p
  · rw [addr]; exact A.read_source_hop hw p

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionForwardSend
section
/-! # Every genuine data comparison passes on the exterior assigned to the expansion term -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → ℕ} {origin stride : ℕ}

private theorem not_sender_of_shared (a : Range w) (team : Word w) (tag : a.kind = 0) :
    a.selected team ≠ some (some .sendData) := by
  simp (config := {decide := true}) only [Range.selected,decision,Decision.role,Range.bank,tag]
  split_ifs <;> simp_all

/-- In every reached sender comparison the literal/substituted input and the
routed physical word agree with the assigned record payload. Both read addresses
are protected by every earlier store, for arbitrary locally shared guesses. -/
theorem TransferBank.assigned_senders {u : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u)
    {tab : TableLayout} {row : ℕ → TableRow} {before : Memory w} (teams : R+1 = tab.teams)
    (widths : L.width = tableWidth tab row teams) (al : tab.Allocated w) (fit : tab.RowsFit w row)
    (base : (A.pub 0).val = tab.frame) (fields : tab.frameFields (readings before))
    (records : tab.recordsMatch row (readings before)) (im : tab.Image row (readings before) (readings A.mem))
    (written : WrittenPlacement tab row before A.pub D pp lp owner origin stride (G.pinLayout u A.ibase A.hbase A.starbase))
    (_inputRoom : (G.processorFields u pin ext A.ibase A.hbase A.starbase).header.length ≤ origin)
    (guess : Fin (R+1) → ℕ → Bool) (shared : Fin tab.count → ℕ → Bool)
    (sub : Pins.SubstitutionAt (G.pinLayout u A.ibase A.hbase A.starbase) (guess u) A.mem)
    {fixed : Block (R+1)} {header : Fin L.header → Bool} {high : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high (tab.recordPayload row (G.assignedRows guess D pp lp shared))
      (L.exteriorEquiv ext)) :
    let rows := tableRange tab A.mem
    let team := directoryFrame A.pub A.mem 0
    SendersMatch rows A.pub A.mem ∧ ∀ k < (directoryFrame A.pub A.mem 13).val,
      (rows k).selected team = some (some .sendData) → ∀ j < (rows k).width.val, ∀ i < k,
        (rows i).protectsCell team ((rows k).source.val+j) ∧ (rows i).protectsCell team ((rows k).senderAddress A.pub A.mem j) := by
  let rows := tableRange tab A.mem
  let team := directoryFrame A.pub A.mem 0
  have count := image_count im al A.pub base fields
  obtain ⟨cols,sources⟩ := written.columns A.mem im
  have one (k : ℕ) (hk : k < (directoryFrame A.pub A.mem 13).val) (sel : (rows k).selected team = some (some .sendData))
      (j : ℕ) (hj : j < (rows k).width.val) :
      A.mem ((rows k).source.val+j) = A.mem ((rows k).senderAddress A.pub A.mem j) ∧
      ∀ i < k, (rows i).protectsCell team ((rows k).source.val+j) ∧ (rows i).protectsCell team ((rows k).senderAddress A.pub A.mem j) := by
    let idx : Fin tab.count := ⟨k,count ▸ hk⟩
    have data : k < (D.directory pp lp).length := by
      by_contra! earlier
      exact not_sender_of_shared _ _ (written.sharedTag A.mem im k earlier idx.isLt) sel
    let i : Fin (D.directory pp lp).length := ⟨k,data⟩
    let raw := (D.directory pp lp)[i.val]
    let a := rows k
    have hr : raw ∈ D.directory pp lp := List.getElem_mem i.isLt
    have src : a.source.val = raw.sourceBase (G.pinLayout u A.ibase A.hbase A.starbase) := sources.source i
    have ej : j < raw.width := (cols.width i) ▸ hj
    obtain ⟨hp,ho⟩ := D.populated_source_bounds pp lp hr written.positive ej
    have proc : D.processors = r := written.dimensions.1
    have lit : D.literal = G.program.length+t := written.dimensions.2
    have own : a.teamA.val = u.val := (congrArg Fin.val (a.sender_endpoints sel).1.symm).trans A.teamWord
    have fromTeam : raw.team = u.val := (sources.team i).symm.trans own
    have bits := G.read_dataBit guess u pin ext A.ibase A.hbase A.starbase A.mem A.physical sub raw fromTeam
      (proc ▸ hp) j (lit ▸ ho)
    let frame := G.transferFrame u L.header A.dst
    have span : ScheduledRange frame L.width a :=
      widths.symm ▸ ScheduledRange.of_table im al fit records frame teams idx.isLt
    obtain ⟨z,ne,p,peer,target,offset,addr,peek⟩ := A.sender_hop written.word a span sel hj
    obtain ⟨_,ha,hb,hw,hord⟩ := tableRange_fields im al records idx.isLt
    have first : (row idx).first = u.val := ha.symm.trans own
    have second : (row idx).second = z.val := hb.symm.trans peer
    have value := checks.hop_payload u _ p
    let pay := tab.recordPayload (N := R+1) row (G.assignedRows guess D pp lp shared)
    have off : p.2.val = tab.ordinal row idx+j := offset.trans (congrArg (·+j) hord)
    have rowVal := (congrArg (fun k => pay (min u p.1) (max u p.1) k) off).trans
      ((congrArg (fun peer => pay (min u peer) (max u peer) (tab.ordinal row idx+j)) target).trans
        (tab.recordPayload_eq row _ u z ne idx first second j (hw ▸ hj)))
    have assigned := value.trans rowVal
    rw [Wiring.assignedRows,dite_eq_left (show idx.val < (D.directory pp lp).length from data)] at assigned
    have matchWord : (A.mem (a.senderAddress A.pub A.mem j)).val = (G.dataBit guess raw j).toNat :=
      peek.trans (congrArg Bool.toNat assigned)
    constructor
    · change A.mem (a.source.val+j) = A.mem (a.senderAddress A.pub A.mem j)
      rw [src,bits]
      exact Fin.ext ((Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le (Nat.one_lt_pow written.word.ne' (by decide : 1<2)))).trans matchWord.symm)
    · have sourceLow := D.source_below pp lp hr written.positive ej _ written.dimensions.1 written.dimensions.2 (tab.readExtent _)
          (tab.readExtent_bounds _).2.1 (tab.readExtent_bounds _).2.2
      intro k' hk'
      exact ⟨written.protects A.mem im k' (hk'.trans idx.isLt) team _ (src ▸ sourceLow),
        written.protects A.mem im k' (hk'.trans idx.isLt) team _ (addr.trans_le (by rw [Pins.ProcessorFields.header_length]; exact (tab.readExtent_bounds _).2.1))⟩
  exact ⟨fun k hk sel j hj => (one k hk sel j hj).1,fun k hk sel j hj => (one k hk sel j hj).2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionAssignedReturns
section
/-! # Complete native route histories for a fully assigned expansion term -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → ℕ} {origin stride : ℕ}

/-- The actual post-scheduler relay and padding predicates hold on the prescribed
exterior without assuming successful route execution. -/
theorem TransferBank.routing_of_checks (hw : 0 < w) {u : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u)
    (tab : TableLayout) (row : ℕ → TableRow) (teams : R+1 = tab.teams) (widths : L.width = tableWidth tab row teams)
    {fixed : Block (R+1)} {header : Fin L.header → Bool} {high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high payload (L.exteriorEquiv ext)) :
    routingChecks tab row (G.transferFrame u L.header A.dst) A.pub A.schedule.fit teams A.mem := by
  constructor
  · intro v hv
    have ne : u ≠ v := fun h => hv (congrArg Fin.val h.symm)
    have zero := (A.padding_iff hw v ne).mpr (fun x => checks.2.2.2.2 ⟨blockOf u v ne,x⟩)
    exact widths ▸ zero
  · obtain ⟨frame,T,c,rec,width,off,used,ord⟩ := tab
    change R+1 = T at teams
    subst T
    let l : TableLayout := ⟨frame,R+1,c,rec,width,off,used,ord⟩
    have mat : L.width = l.widthMatrix row := widths
    apply (relayChecks_iff_hops l row L.three u (readings A.pub) (readings A.mem)).mpr
    rw [← mat]
    intro x p
    exact (A.relay_hop_iff hw p).mpr (checks.2.2.2.1 x u p)

/-- Every fixed chronological local slot word has precisely one complete native
route return on the assigned exterior. All sender, relay and padding predicates are
derived from the actual physical inputs and populated row ordinals. The true final
memory, positive sign, exact local word and sparse cost are retained. -/
theorem TransferBank.assigned_slot_returns {u : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u)
    {tab : TableLayout} {row : ℕ → TableRow} {before : Memory w} (teams : R+1 = tab.teams)
    (widths : L.width = tableWidth tab row teams) (al : tab.Allocated w) (ordered : tab.Ordered) (fit : tab.RowsFit w row)
    (base : (A.pub 0).val = tab.frame) (fields : tab.frameFields (readings before))
    (records : tab.recordsMatch row (readings before))
    (frame : (G.transferFrame u L.header A.dst).At (readings A.pub) (readings before))
    (capacity : ∀ x y, L.header+legLoad al.teamCount (tab.widthMatrix row) x y+
      legLoad al.teamCount (tab.widthMatrix row) y x ≤ (G.transferFrame u L.header A.dst).capacity)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) {log t'}
    (scheduled : Runs A.pub mac scheduleTable s before log t' A.mem)
    (written : WrittenPlacement tab row before A.pub D pp lp owner origin stride (G.pinLayout u A.ibase A.hbase A.starbase))
    (inputRoom : (G.processorFields u pin ext A.ibase A.hbase A.starbase).header.length ≤ origin)
    (guess : Fin (R+1) → ℕ → Bool) (shared : Fin tab.count → ℕ → Bool)
    (sub : Pins.SubstitutionAt (G.pinLayout u A.ibase A.hbase A.starbase) (guess u) A.mem)
    {fixed : Block (R+1)} {header : Fin L.header → Bool} {high : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high (tab.recordPayload row (G.assignedRows guess D pp lp shared))
      (L.exteriorEquiv ext)) :
    let rows := tableRange tab A.mem
    let team := directoryFrame A.pub A.mem 0
    ∃ E : LocalSlots rows A.pub A.mem ≃ Returns route A.pub mac s before, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      (E b).val.2.2 = tableMemory rows team A.pub A.mem (decodeChoices rows team (List.ofFn b)) tab.count ∧
      traceCost (E b).val.1 ≤ routeSetupBudget tab row (G.transferFrame u L.header A.dst) +
        256*(1+tab.count+∑ i ∈ Finset.range tab.count, (rows i).incident team) ∧
      ∀ e ∈ (E b).val.1, e.sign = .plus := by
  intro rows team
  obtain ⟨_,_,mt,canonical,image,_,all⟩ := route_image_returns tab row A.pub mac s before al ordered fit base fields records
    _ frame A.schedule.fit teams capacity
  obtain ⟨_,_,hm⟩ := canonical.unique_of_deterministic (by decide) scheduled
  subst mt
  have pass := A.routing_of_checks written.word tab row teams widths checks
  have ranges := written.route A.mem image
  obtain ⟨E,eff⟩ := all pass ranges
  obtain ⟨passing,kept⟩ := A.assigned_senders teams widths al fit base fields records image written inputRoom guess shared sub checks
  have count := image_count image al A.pub base fields
  have span {i : ℕ} (hi : i < (directoryFrame A.pub A.mem 13).val) :=
    ScheduledRange.of_table image al fit records (G.transferFrame u L.header A.dst) teams (count ▸ hi)
  have tr : (G.transferFrame u L.header A.dst).teams = tab.teams := teams
  let slots := localSlotsEquiv rows A.pub A.mem A.schedule.frame A.schedule.fit
    (fun i hi => tr ▸ Range.scheduleSeparated_of_ordered image ordered A.pub base fields _ _ (ranges.destinations i (count ▸ hi)))
    (fun _ hi => (span hi).second) kept passing
  exact ⟨slots.trans E,fun b => eff (slots b)⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionAssignedProgram
section
/-! # Forward routing from the populated pre-scheduler RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → ℕ} {origin stride : ℕ}

/-- The real scheduler supplies its own image and initialized physical bank. On the
assigned exterior every local slot word then indexes exactly one return of the whole
route, including the two validation stages and every remote data comparison. -/
theorem assigned_route_from_input (u : Fin (R+1)) (ib hb sb dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (before : Memory w)
    (tab : TableLayout) (row : ℕ → TableRow) (teams : R+1 = tab.teams)
    (widths : L.width = tableWidth tab row teams) (al : tab.Allocated w) (ordered : tab.Ordered) (fit : tab.RowsFit w row)
    (base : (pub 0).val = tab.frame) (fields : tab.frameFields (readings before)) (records : tab.recordsMatch row (readings before))
    (frame : (G.transferFrame u L.header dst).At (readings pub) (readings before))
    (fitFrame : (G.transferFrame u L.header dst).Fits w (pub 0).val)
    (capacity : ∀ x y, L.header+legLoad al.teamCount (tab.widthMatrix row) x y+
      legLoad al.teamCount (tab.widthMatrix row) y x ≤ (G.transferFrame u L.header dst).capacity)
    (physical : (G.processorFields u pin ext ib hb sb).ContainsInput before)
    (inputBefore : (G.processorFields u pin ext ib hb sb).header.length ≤ tab.records)
    (written : WrittenPlacement tab row before pub D pp lp owner origin stride (G.pinLayout u ib hb sb))
    (guess : Fin (R+1) → ℕ → Bool) (shared : Fin tab.count → ℕ → Bool)
    (sub : Pins.SubstitutionAt (G.pinLayout u ib hb sb) (guess u) before)
    (subBefore : ib+(G.pinLayout u ib hb sb).count ≤ tab.records)
    {fixed : Block (R+1)} {header : Fin L.header → Bool} {high : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high (tab.recordPayload row (G.assignedRows guess D pp lp shared))
      (L.exteriorEquiv ext)) :
    ∃ mt : Memory w, (∃ log t', Runs pub mac scheduleTable s before log t' mt) ∧
      tab.Image row (readings before) (readings mt) ∧
      let rows := tableRange tab mt
      let team := directoryFrame pub mt 0
      ∃ E : LocalSlots rows pub mt ≃ Returns route pub mac s before, ∀ b,
        (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
        (E b).val.2.2 = tableMemory rows team pub mt (decodeChoices rows team (List.ofFn b)) tab.count ∧
        traceCost (E b).val.1 ≤ routeSetupBudget tab row (G.transferFrame u L.header dst) +
          256*(1+tab.count+∑ i ∈ Finset.range tab.count, (rows i).incident team) ∧
        ∀ e ∈ (E b).val.1, e.sign = .plus := by
  obtain ⟨log,t',mt,scheduled,_,_,image⟩ := scheduleTable_image pub mac s before tab row al fit base fields records
  change tab.Image row (readings before) (readings mt) at image
  let A := TransferBank.ofScheduled pub u ib hb sb dst teams widths image al ordered base fields frame fitFrame capacity
    physical inputBefore
  have room : (G.processorFields u pin ext ib hb sb).header.length ≤ origin := by
    obtain ⟨_,rec,ws,off,use⟩ := ordered
    have after := written.after
    omega
  have prepared : Pins.SubstitutionAt (G.pinLayout u ib hb sb) (guess u) mt := by
    intro x hx
    have h := image.before_records ordered (by omega : ib+x < tab.records)
    exact (Fin.ext h).trans (sub x hx)
  exact ⟨mt,⟨log,t',scheduled⟩,image,A.assigned_slot_returns teams widths al ordered fit base fields records frame capacity mac s scheduled
    written room guess shared prepared checks⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionReverseSend
section
/-! # Every actual hop of a returned nonlocal data row carries the forced input bit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open private sendingData from OAI.Fused.B0320x1
open private hop_relay from OAI.Fused.B0269x1

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "Delivery" => ReturnedDelivery G pin ext L D pp lp owner origin stride H PL

/-- A returning sender's actual comparison forces the originally programmed literal
or prepared substitute on the precisely identified exterior hop. The argument is
an arbitrary hop with the scheduled endpoints and ordinal, as needed to invert
`TableLayout.recordBitsEquiv` on all exterior positions. -/
theorem ReturnedDelivery.remote_data_hop (f : Delivery) (guess : Fin (R+1) → ℕ → Bool)
    {u v : Fin (R+1)} (p : Hop L.three L.width u v) (sub : Pins.SubstitutionAt (PL u) (guess u) (H u).initial)
    (i : Fin (D.directory pp lp).length) (j : Fin (D.directory pp lp)[i.val].width)
    (first : (f.row i).first = u.val) (second : (f.row i).second = p.1.val)
    (ord : p.2.val = f.table.ordinal f.row i+j.val) :
    (L.exteriorEquiv ext).hop u v p = G.dataBit guess (D.directory pp lp)[i.val] j.val := by
  let raw := (D.directory pp lp)[i.val]
  let a := (H u).rows i
  have reach := i.isLt.trans_le (f.placed u).count
  obtain ⟨_,ha,hpeer,_,ho⟩ := tableRange_fields (f.image u) f.allocated (f.records u) (i.isLt.trans_le f.prefixCount)
  rw [← f.ranges u] at ha hpeer ho
  have srcTeam : a.teamA.val = u.val := ha.trans first
  have dstTeam : a.teamB.val = p.1.val := hpeer.trans second
  have own : (H u).team = a.teamA := Fin.ext ((f.bank u).team.trans srcTeam.symm)
  obtain ⟨ne,relay⟩ := hop_relay p
  have remote : a.teamA ≠ a.teamB := fun h => ne (Fin.ext (srcTeam.symm.trans ((congrArg Fin.val h).trans dstTeam)))
  have sel : a.selected (H u).team = some (some .sendData) :=
    own ▸ sendingData f.word ((f.placed u).columns.kind i) remote
  have hj : j.val < a.width.val := ((f.placed u).columns.width i).symm ▸ j.isLt
  have checked := (H u).word.property i reach sel j hj
  let A := (f.bank u).before (f.placed u) reach.le
  have args : A.pub = (H u).pub := (f.bank u).args
  have offset : a.ordinal.val+j.val = p.2.val := (congrArg (·+j.val) ho).trans ord.symm
  have own0 : frameField (readings A.pub) (readings A.mem) 0 = u.val := A.schedule.frame.1
  have num : frameField (readings A.pub) (readings A.mem) 1 = R+1 := A.schedule.frame.2.1
  have addr : a.senderAddress (H u).pub A.mem j = routedAddress (readings A.pub) (readings A.mem) u v p.1
      (p.2.val/(R+1-2)) := by
    calc _ = a.senderAddress A.pub A.mem j := congrArg (fun x => a.senderAddress x A.mem j) args.symm
         _ = _ := by simp only [Range.senderAddress,own0,num,dstTeam,offset,endpointRelay_eq L.three ne,relay]
  change A.mem (a.source.val+j.val) = A.mem (a.senderAddress (H u).pub A.mem j.val) at checked
  rw [addr] at checked
  have physical := A.read_source_hop f.word p
  have source : a.source.val = raw.sourceBase (PL u) := (f.placed u).sources.source i
  have hteam : raw.team = u.val := ((f.placed u).sources.team i).symm.trans srcTeam
  have low := D.source_below pp lp (List.getElem_mem i.isLt) f.positive j.isLt (PL u) (f.dimensions u).1 (f.dimensions u).2
    (f.table.readExtent (PL u)) (f.table.readExtent_bounds _).2.1 (f.table.readExtent_bounds _).2.2
  obtain ⟨hp,hbit⟩ := D.populated_source_bounds pp lp (List.getElem_mem i.isLt) f.positive j.isLt
  have pc : D.processors = r := (f.dimensions u).1
  have lc : D.literal = G.program.length+t := (f.dimensions u).2
  have bit := G.read_dataBit guess u pin ext (ib u) (hb u) (sb u) (H u).initial (f.loaded u) sub raw hteam
    (pc ▸ hp) j (lc ▸ hbit)
  have initial : A.mem (a.source.val+j.val) = (H u).initial (raw.sourceBase (PL u)+j.val) := by
    rw [source]; exact (f.placed u).before_low reach.le low
  have compare := (congrArg Fin.val checked).symm.trans (congrArg Fin.val (initial.trans bit))
  rw [Fin.val_ofNat,Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le (Nat.one_lt_pow f.word.ne' (by decide : 1<2)))] at compare
  exact (show Function.Injective Bool.toNat by decide) (physical.symm.trans compare)

/-- Either endpoint of any data descriptor forces the same concrete input bit.
The reversed leg follows from the successful native relay comparison. -/
theorem ReturnedDelivery.data_pair_value (f : Delivery) (guess : Fin (R+1) → ℕ → Bool)
    (sub : ∀ u, Pins.SubstitutionAt (PL u) (guess u) (H u).initial)
    {u v : Fin (R+1)} (p : Hop L.three L.width u v)
    (i : Fin (D.directory pp lp).length) (j : Fin (D.directory pp lp)[i.val].width)
    (ends : (f.row i).first = u.val ∧ (f.row i).second = p.1.val ∨
      (f.row i).first = p.1.val ∧ (f.row i).second = u.val)
    (ord : p.2.val = f.table.ordinal f.row i+j.val) :
    (L.exteriorEquiv ext).hop u v p = G.dataBit guess (D.directory pp lp)[i.val] j.val := by
  rcases ends with ⟨first,second⟩ | ⟨first,second⟩
  · exact f.remote_data_hop guess p (sub u) i j first second ord
  · exact (((f.relay v).relay_hop_iff f.word p).mp (f.checked u v p)).trans
      (f.remote_data_hop guess (otherHop L.three L.width p) (sub p.1) i j first second ord)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionEarlyWorkspace
section
/-! # The actual demand directory before the geometry output and cell-placement tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open Filter TeamScales Packing.Directory
open GeometryAdviceRate (packetWords)

/-- A private site contributes two slice records. The initial site block width `g`
satisfies `r*t₀ ≤ V*g` since the initial slot sequence contains the literal field of
every processor. This bounds all live slices by their actual site count. -/
theorem demand_reserve_le {D : Packing.Directory.Layout} {packs V r : ℕ}
    (procs : D.processors = r) (count : D.entries = packs*V)
    (fields : D.fields = 2) (block : 0 < D.block) (slots : r*D.literal ≤ V*D.block) :
    7*D.candidates ≤ 14*(packs*V+D.teams*(V+2*r)) := by
  have h : r*(D.literal/D.block) ≤ V := by
    apply Nat.le_of_mul_le_mul_right (c := D.block) _ block
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)).trans slots
  calc
    _ = 14*(packs*V+D.teams*(r*(D.literal/D.block)+2*r)) := by
      rw [Layout.candidates,procs,count,fields]; ring
    _ ≤ _ := by gcongr

/-- The initial site count and the pack growth from (7.1) give sublinear space per
processor for all seven words of every unfiltered demand candidate. -/
theorem eventually_raw_demand {α τ : ℝ} (ha : 0 < α) (ha' : α < 1/1000) (ht : 0 ≤ τ)
    {K : ℕ} (hK : 1 ≤ K) (growth : τ*Real.logb 2 K ≤ α) (A : ℝ) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r V : ℕ) (D : Packing.Directory.Layout),
      D.teams = teams α τ K n → D.processors = r → D.entries = K^epochs τ n*V → D.fields = 2 →
      0 < D.block → r*D.literal ≤ V*D.block → (V:ℝ) ≤ A*r*(n:ℝ)^(9/10:ℝ) →
      factor*(7*D.candidates) ≤ r*n := by
  have gap := eventually_rpow_gap (by linarith : 2*α+(9/10:ℝ) < 1) ((factor:ℝ)*14*(2*(abs A)+2))
  filter_upwards [gap,eventually_ge_atTop 1] with n large hn
  intro r V D ts ps cnt fs bk slots cap
  let low : ℝ := (n:ℝ)^(9/10:ℝ)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n:ℝ) := by linarith
  have one : 1 ≤ low := Real.one_le_rpow hn' (by norm_num)
  have small : 1 ≤ width n α := Nat.le_floor (by simpa using Real.one_le_rpow hn' ha.le)
  have room : (D.teams:ℝ) ≤ (n:ℝ)^(2*α) := ts ▸ teams_le hK hn ht growth
  have packs : K^epochs τ n ≤ D.teams := ts ▸ Nat.le_mul_of_pos_left _ small
  have copies : (↑(K^epochs τ n):ℝ) ≤ (n:ℝ)^(2*α) := (show (↑(K^epochs τ n):ℝ) ≤ D.teams by exact_mod_cast packs).trans room
  have hv : (V:ℝ) ≤ (abs A)*r*low := cap.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self A) (Nat.cast_nonneg r)) (by positivity : 0 ≤ (n:ℝ)^(9/10:ℝ)))
  have vr : (V:ℝ)+2*r ≤ ((abs A)+2)*r*low := by
    calc
      _ ≤ (abs A)*r*low+2*r*low := add_le_add hv (le_mul_of_one_le_right (by positivity) one)
      _ = _ := by ring
  have raw := demand_reserve_le ps cnt fs bk slots
  have hraw : (7*D.candidates : ℝ) ≤ 14*((K^epochs τ n:ℕ)*(V:ℝ)+D.teams*(V+2*(r:ℝ))) := by exact_mod_cast raw
  rw [Real.rpow_one] at large
  have target : (factor:ℝ)*(7*D.candidates) ≤ (r:ℝ)*n := by
    calc
      _ ≤ (factor:ℝ)*(14*((K^epochs τ n:ℕ)*(V:ℝ)+D.teams*(V+2*(r:ℝ)))) := mul_le_mul_of_nonneg_left hraw (Nat.cast_nonneg factor)
      _ ≤ (factor:ℝ)*(14*((n:ℝ)^(2*α)*((abs A)*r*low)+(n:ℝ)^(2*α)*(((abs A)+2)*r*low))) := by gcongr
      _ = (r:ℝ)*(((factor:ℝ)*14*(2*(abs A)+2))*(n:ℝ)^(2*α+(9/10:ℝ))) := by
        dsimp only [low]; rw [Real.rpow_add hnpos]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left large (Nat.cast_nonneg r)
  exact_mod_cast target

/-- The end of the real packed-word geometry allocation consumes at most six times
its serialized bit count after the unfiltered demand reserve. -/
theorem geometry_stop_le (base rows u k o b w : ℕ) (hb : 1 ≤ b) (hw : 1 ≤ w) :
    GeometryAdvice.Allocation.stop (base+7*rows) u k o b w ≤
      base+7*rows+6*(packetWords k u o b*w) := by
  have ho : o ≤ o*b := Nat.le_mul_of_pos_right _ hb
  have n : 8+4*k+2*u+o*(b+1) ≤ 2*packetWords k u o b := by
    rw [Nat.mul_add,Nat.mul_one]; unfold packetWords; omega
  apply (GeometryAdvice.Allocation.stop_le ..).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ (2*packetWords k u o b)*(3*w) := by gcongr; omega
    _ = _ := by ring

/-- With the directory at the first free address and geometry placed immediately
after its maximum capacity, their combined end and all intervening writes fit below
the machine word modulus. The remaining interval beyond this end can be made any
fixed fraction of the reserved `r*n` words. -/
theorem eventually_geometry_stop {α τ : ℝ} (ha : 0 < α) (ha' : α < 1/1000) (ht : 0 ≤ τ)
    {K : ℕ} (hK : 1 ≤ K) (growth : τ*Real.logb 2 K ≤ α) (A : ℝ) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r V base u k o b w : ℕ) (D : Packing.Directory.Layout),
      D.teams = teams α τ K n → D.processors = r → D.entries = K^epochs τ n*V → D.fields = 2 →
      0 < D.block → r*D.literal ≤ V*D.block → (V:ℝ) ≤ A*r*(n:ℝ)^(9/10:ℝ) →
      1 ≤ b → 1 ≤ w → packetWords k u o b*w ≤ r*width n (95/100:ℝ) →
      let stop := GeometryAdvice.Allocation.stop (base+7*D.candidates) u k o b w
      factor*(stop-base) ≤ r*n ∧ (0 < factor → base+r*n < 2^w → stop < 2^w) := by
  have geom := eventually_rpow_gap (by norm_num : (95/100:ℝ) < 1) ((factor:ℝ)*12)
  filter_upwards [eventually_raw_demand ha ha' ht hK growth A (2*factor),geom] with n raw room
  intro r V base u k o b w D ts ps cnt fs bk lit cap hb hw serialized stop
  have rc := raw r V D ts ps cnt fs bk lit cap
  rw [Real.rpow_one] at room
  have half : 12*factor*width n (95/100:ℝ) ≤ n := by
    have round : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(95/100:ℝ) := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [Nat.mul_comm 12 factor]
    exact_mod_cast (mul_le_mul_of_nonneg_left round (show 0 ≤ (factor:ℝ)*12 by positivity)).trans room
  have gc : 2*factor*(6*(packetWords k u o b*w)) ≤ r*n := by
    calc
      _ ≤ 2*factor*(6*(r*width n (95/100:ℝ))) := by gcongr
      _ = r*(12*factor*width n (95/100:ℝ)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ half
  have endRoom := geometry_stop_le base D.candidates u k o b w hb hw
  change stop ≤ base+7*D.candidates+6*(packetWords k u o b*w) at endRoom
  have scale : 2*factor*(stop-base) ≤ 2*(r*n) := by
    calc
      _ ≤ 2*factor*(7*D.candidates+6*(packetWords k u o b*w)) := by gcongr; omega
      _ = 2*factor*(7*D.candidates)+2*factor*(6*(packetWords k u o b*w)) := Nat.mul_add ..
      _ ≤ _ := by omega
  have bound : factor*(stop-base) ≤ r*n := by rw [Nat.mul_assoc] at scale; omega
  exact ⟨bound,fun pos fit => by have h := (Nat.le_mul_of_pos_left (stop-base) pos).trans bound; omega⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionCoverWorkspace
section
/-! # Demand and geometry scratch for the actual rounded initial product cover -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open Filter TeamScales Packing
open GeometryAdviceRate (packetWords)

/-- The unfiltered demand rows are placed at the true startup end. The subsequent
geometry packet and its outputs therefore stay addressable at the actual initial
cover depth and ceiling block width. The estimate uses the full count of occupied
processor slots, including at least all literal slots. -/
theorem eventually_cover_workspace (I : Type) [Fintype I] [Nonempty I]
    {α τ : ℝ} (ha : 0 < α) (ha' : α < 1/1000) (ht : 0 < τ) (hts : τ < α/100)
    {K : ℕ} (hK : 1 ≤ K) (fan : τ*Real.logb 2 K ≤ α) (factor : ℕ) (positive : 0 < factor) :
    ∀ᶠ n : ℕ in atTop, ∀ (r header copied w slots u k o b : ℕ) (D : Directory.Layout),
      0 < r → 0 < slots → r*literal α n ≤ slots → slots ≤ r*n →
      let N := teams α τ K n
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      let arena : StartupArena := ⟨N,r,literal α n,link (τ/5) N n,header,copied⟩
      D.teams = N → D.processors = r → D.entries = K^epochs τ n*V → D.fields = 2 →
      D.block = blockWidth slots V → D.literal = literal α n →
      header ≤ r*arena.link → copied ≤ r*block (τ/5) n → logWidth r n ≤ w → 1 ≤ b → 1 ≤ w →
      packetWords k u o b*w ≤ r*width n (95/100:ℝ) →
      let fresh := arena.next+7*D.candidates
      let stop := GeometryAdvice.Allocation.stop fresh u k o b w
      arena.frame+112 ≤ arena.next ∧ arena.next+7*D.candidates = fresh ∧
      factor*(stop-arena.next) ≤ r*n ∧ stop < 2^w := by
  have cover := eventually_rpow_gap (by norm_num : (0:ℝ) < 9/10) (CoverScale.sites I 1)
  have stages := eventually_geometry_stop ha ha' ht.le hK fan 1 factor
  have blocks := Diagonal.ExternalSew.eventually_block_fields I ha ha' ht.le hts hK fan
  have arenas := StartupArena.eventually_fits (by linarith : 0<τ/5) (by linarith : τ/5≤α)
  filter_upwards [cover,stages,blocks,arenas,eventually_many_teams ha τ hK 3] with n cn ns nb na three
  intro r header copied w slots u k o b D hr hs enough short N V arena team procs entries fields width lit
    hdr packet wide hb hw data fresh stop
  have ci : (CoverScale.sites I 1 : ℝ) ≤ (r:ℝ)*(n:ℝ)^(9/10:ℝ) := by
    rw [Real.rpow_zero,mul_one] at cn
    exact cn.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hr))
  have cap := (CoverScale.initial_sites I ci).2
  obtain ⟨gpos,blockFits,_,_⟩ := nb r hr slots hs short
  have a := na r N header copied w hr three hdr packet wide
  have cost := ns r V arena.next u k o b w D team procs entries fields (width ▸ gpos)
    (lit ▸ (enough.trans (width ▸ blockFits))) (by simpa only [one_mul] using cap) hb hw data
  refine ⟨?_,rfl,cost.1,cost.2 positive a.2⟩
  dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
  omega

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderInstallExtension
section
/-! # Pinned operands for the cube's secondary-header constructor

The additional three scalar words in the ordinary 81-word extension hold
the block count, the length of the geometry profile, and the physical
declaration cap. The cube uses its existing alphabet, dimension, block
width and header-pointer words. The geometry reader installs its own
disjoint fields on the same extension.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM DiagonalResidueRAM TeamContraction.JointHeader
open TeamContraction.ProcessorSlots

/-- Scalar values used by the secondary header bootstrap, indexed by their
absolute primary frame field. -/
def operand (header d a bc blocks profile cap field : ℕ) : Option ℕ :=
  match field with
  | 59 => some d
  | 60 => some a
  | 61 => some bc
  | 63 => some header
  | 109 => some blocks
  | 110 => some profile
  | 111 => some cap
  | _ => none

/-- Fill the seven cube scalar fields, retaining all other physical operands
including the power table in field 62. -/
def pinFields {w : ℕ} (old : Fin 81 → Word w) (header d a bc blocks profile cap : ℕ)
    (j : Fin 81) : Word w :=
  match operand header d a bc blocks profile cap (j.val+31) with
  | some v => word w v
  | none => old j

/-- All other extension slots, including the power table and placement arrays,
retain the values supplied by the caller. -/
theorem pinFields_other {w : ℕ} (old : Fin 81 → Word w) (header d a bc blocks profile cap : ℕ)
    (j : Fin 81) (outside : j.val+31 ∉ [59,60,61,63,109,110,111]) :
    pinFields old header d a bc blocks profile cap j = old j := by
  have h : operand header d a bc blocks profile cap (j.val+31) = none := by
    unfold operand
    split <;> simp_all
  simp [pinFields,h]

/-- Put the secondary header immediately after the geometry allocation and
fill both parts of the actual processor's extended frame. -/
def jointFields {w : ℕ} (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    (d n blocks b h s : ℕ) : Fin 81 → Word w :=
  GeometryAdvice.Allocation.fields
    (pinFields old (GeometryAdvice.Allocation.stop fresh profile gates outputs width w)
      d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h s))
    fresh profile gates outputs width off ell

/-- Any resident copy of the chosen joint extension supplies the prescribed cube scalars. -/
theorem resident_operand_at {w : ℕ} (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    {field value : ℕ}
    (installed : ∀ j : Fin 81, 31+j.val=field → m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    (chosen : operand (GeometryAdvice.Allocation.stop fresh profile gates outputs width w)
      d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h s) field = some value)
    (fit : value < 2^w) : readings m ((pub 0).val+field) = value := by
  have hfield : field ∈ [59,60,61,63,109,110,111] := by
    unfold operand at chosen
    split at chosen <;> simp_all
  have fieldBounds : 31 ≤ field ∧ field ≤ 111 := by simp at hfield; omega
  let j : Fin 81 := ⟨field-31,by omega⟩
  have e : j.val+31 = field := by dsimp [j]; omega
  have hgeo : j.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108] := by
    simp [e] at hfield ⊢
    omega
  have raw := installed j (by omega)
  unfold jointFields at raw
  rw [GeometryAdvice.Allocation.fields_other _ _ _ _ _ _ _ _ j hgeo] at raw
  simp only [pinFields,e,chosen] at raw
  have eqn : (pub 0).val+31+j.val = (pub 0).val+field := by omega
  rw [eqn] at raw
  exact (congrArg Fin.val raw).trans (word_val w value fit)

/-- Read from a complete freshly installed extension. -/
theorem resident_operand {w : ℕ} (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    (installed : ∀ j : Fin 81, m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    {field value : ℕ} (chosen : operand (GeometryAdvice.Allocation.stop fresh profile gates outputs width w)
      d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h s) field = some value)
    (fit : value < 2^w) : readings m ((pub 0).val+field) = value :=
  resident_operand_at pub m old fresh profile gates outputs width off ell d n blocks b h s (fun j _ => installed j) chosen fit

/-- Readback of any pinned cube scalar from the real processor startup,
after the residue, reference and geometry extensions have been jointly installed. -/
theorem boot_operand {w D : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L}
    {f : BroadcastFrame} {A : AdviceLayout} {p : ReferencePacket w D}
    {pub : Arg → Word w} {bits : List Bool} {reg : Bank w} {m : Memory w}
    (boot : BootHeaderState F f A p pub bits reg m)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    (pins : p.extension = jointFields old fresh profile gates outputs width off ell d n blocks b h s)
    {field value : ℕ} (chosen : operand (GeometryAdvice.Allocation.stop fresh profile gates outputs width w)
      d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h s) field = some value)
    (fit : value < 2^w) : readings m ((pub 0).val+field) = value := by
  exact resident_operand pub m old fresh profile gates outputs width off ell d n blocks b h s
    (fun j => (boot.extension j).trans (congrFun pins j)) chosen fit

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderInstallBoot
section
/-! # Physical cube-header inputs at the end of the booted geometry allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM TeamContraction.JointHeader TeamContraction.ProcessorSlots

/-- Place the cube's secondary header after every geometry gate, gathered
output, deinterleaved bit, and packed program word. -/
def geometryInputs (fresh profile gates outputs width w d n blocks b h s : ℕ) : Inputs :=
  ⟨GeometryAdvice.Allocation.stop fresh profile gates outputs width w, d, n+1, blocks,
    profile, Cube.Physical.declarationCap n d blocks b h s⟩

/-- The loaded constructor state from the jointly placed 81-word extension. -/
theorem resident_inputs {w : ℕ} (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    (installed : ∀ j : Fin 81, m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    {selectorBits : ℕ} (room : (geometryInputs fresh profile gates outputs width w d n blocks b h s).Fits
      w n selectorBits (pub 0).val)
    (profileFit : profile < 2^w) (blockFit : h*b < 2^w) :
    (geometryInputs fresh profile gates outputs width w d n blocks b h s).Loaded (readings pub) (readings m) ∧
    frameField (readings pub) (readings m) 61 = h*b := by
  let l := geometryInputs fresh profile gates outputs width w d n blocks b h s
  have h0 : l.header < 2^w := by have := room.bank; dsimp only [Inputs.packetBase] at this; exact (by dsimp [l]; omega)
  have hD : d < 2^w := by
    have hs : d*d < 2^w := room.square
    by_cases hd : d = 0
    · simp [hd]
    · exact (Nat.le_mul_of_pos_right d (Nat.zero_lt_of_ne_zero hd)).trans_lt hs
  have ha : n+1 < 2^w := by
    have ha := room.bank
    dsimp [Inputs.packetBase,geometryInputs] at ha
    omega
  have hb : blocks < 2^w := by
    have hh : 2*blocks*max 1 (d.choose 2^n) < 2^w := room.packets
    have := Nat.le_mul_of_pos_right (2*blocks) (show 0 < max 1 (d.choose 2^n) by omega)
    omega
  have hc : Cube.Physical.declarationCap n d blocks b h s < 2^w := Nat.lt_of_succ_lt room.cap
  have take (field value : ℕ) := resident_operand pub m old fresh profile gates outputs width off ell d n blocks b h s installed (field := field) (value := value)
  constructor
  · exact ⟨take 63 _ rfl h0, take 59 _ rfl hD,
      take 60 _ rfl ha,take 109 _ rfl hb,
      take 110 _ rfl profileFit,take 111 _ rfl hc⟩
  · exact take 61 _ rfl blockFit

/-- All six native constructor inputs, and the physical scalar-block width,
come from the actual pin-decoded processor extension. -/
theorem boot_inputs {w D : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L}
    {f : BroadcastFrame} {A : AdviceLayout} {p : ReferencePacket w D}
    {pub : Arg → Word w} {bits : List Bool} {reg : Bank w} {m : Memory w}
    (boot : BootHeaderState F f A p pub bits reg m)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    (pins : p.extension = jointFields old fresh profile gates outputs width off ell d n blocks b h s)
    {selectorBits : ℕ} (room : (geometryInputs fresh profile gates outputs width w d n blocks b h s).Fits
      w n selectorBits (pub 0).val)
    (profileFit : profile < 2^w) (blockFit : h*b < 2^w) :
    (geometryInputs fresh profile gates outputs width w d n blocks b h s).Loaded (readings pub) (readings m) ∧
    frameField (readings pub) (readings m) 61 = h*b := by
  exact resident_inputs pub m old fresh profile gates outputs width off ell d n blocks b h s
    (fun j => (boot.extension j).trans (congrFun pins j)) room profileFit blockFit

/-- The initialized shared-list prefix is the exact physical selector count
for a distinct symbol row. -/
theorem geometry_selector_length (fresh profile gates outputs width w d n blocks b h s K : ℕ)
    (i : Fin (n+1)) (pair : Cube.Symbols d) :
    (geometryInputs fresh profile gates outputs width w d n blocks b h s).volume n
      (VPVNP.MotifWidths.selectorBits K (Fintype.card (Cube.Edge (n+1))) h) =
    Cube.Physical.rowSelectorBits n d blocks K h i (Sym2.mk pair.val.1 pair.val.2) :=
  (Cube.Physical.Owned.strict_rowSelectorBits K h i pair).symm

/-- The full packet bank and its end sentinel lie beyond both square row
arrays and the directional totals. -/
def bankStop (l : Inputs) (n bankWidth : ℕ) : ℕ :=
  l.packetBase + (l.d*l.d)^(n+1)*2*l.blocks*bankWidth

/-- All global packet-bank blocks use addresses in this one fixed allocation. -/
theorem bankAt_room (l : Inputs) {n w bankWidth : ℕ} (i : Fin (n+1)) (pair : Cube.Symbols l.d)
    (t : Fin (Cube.Physical.Owned.packetTrials n l.d l.blocks)) (positive : 0 < bankWidth)
    (room : bankStop l n bankWidth ≤ 2^w) :
    l.packetBase + Cube.Physical.Owned.trialPacketIndex l.d ((l.d*l.d)^i.val) l.blocks
      pair.val.1.val pair.val.2.val t.val * bankWidth < 2^w :=
  Cube.Physical.Owned.trialPacketBase_lt i pair t positive room

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowGeometrySpace
section
/-! # Native row workspace and arithmetic bounds from the actual geometric arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally CubeHeaderInstall

/-- Row setup fields after the secondary header installation and power-table boot. -/
def rowLayout (stat : Inputs) (b h power : ℕ) : OwnedRowSetup.Layout :=
  ⟨stat.d,stat.blocks,h*b,power,stat.header,stat.packetBase⟩

/-- All fixed scalar template words that must fit regardless of the length-dependent geometry. -/
def templateLimit (n b h K s : ℕ) : ℕ :=
  max (max (n+1) s) (max (bankWidth n b h K s) (max (Fintype.card (Selector n K h)) (Fintype.card (Edge (n+1)))))

private theorem payload_room (n b h K s : ℕ) : h*b ≤ bankWidth n b h K s ∧ h*s ≤ bankWidth n b h K s := by
  have ep : 0 < Fintype.card (Ends n) := Fintype.card_pos
  have eg : 0 < Fintype.card (Edge (n+1)) := Fintype.card_pos
  have eb := Nat.mul_le_mul_right (h*b) ep
  have es := Nat.mul_le_mul_right (h*s) eg
  change 1*(h*b) ≤ _ at eb
  change 1*(h*s) ≤ _ at es
  rw [one_mul] at eb es
  unfold bankWidth supplyBase
  omega

/-- The complete concrete bank reservation and its scratch sentinel dominate
the variable machine counters, the full label count, and the padded selector
tally. The only additional numeric bound concerns the fixed cube template. -/
theorem space_of_bankStop (stat : Inputs) (w n b h K s power frame : ℕ)
    (axes : stat.a = n+1) (alphabet : 0 < stat.d) (blocks : 0 < stat.blocks)
    (primary : frame+63 < stat.header) (powerEnd : power+n < 2^w)
    (endRoom : bankStop stat n (bankWidth n b h K s)+8+h < 2^w)
    (fixedFit : templateLimit n b h K s < 2^w) (positive : 0 < bankWidth n b h K s) :
    let l := rowLayout stat b h power
    Space l w n b h K s frame (stat.header+13) (stat.header+13+stat.entries) ∧
    stat.d^(n+1) < 2^w ∧ packetTrials n stat.d stat.blocks*(h*s) < 2^w := by
  intro l
  let stride := bankWidth n b h K s
  let radix := stat.d*stat.d
  let cells := radix^(n+1)
  let volume := cells*2*stat.blocks*stride
  have hp : 0 < radix := Nat.mul_pos alphabet alphabet
  have hp' : 0 < cells := pow_pos hp _
  have dims : n+1 < 2^w ∧ s < 2^w ∧ stride < 2^w ∧
      Fintype.card (Selector n K h) < 2^w ∧ Fintype.card (Edge (n+1)) < 2^w := by
    unfold templateLimit at fixedFit
    dsimp only [stride]
    omega
  have arena : stat.packetBase+volume+8+h < 2^w := endRoom
  have volumeFit : volume < 2^w := by omega
  have cellsBound : cells ≤ volume := by
    change cells ≤ cells*2*stat.blocks*stride
    calc cells ≤ cells*2 := by omega
         _ ≤ cells*2*stat.blocks := Nat.le_mul_of_pos_right _ blocks
         _ ≤ cells*2*stat.blocks*stride := Nat.le_mul_of_pos_right _ positive
  have radices : radix^n ≤ cells := Nat.pow_le_pow_right hp (Nat.le_succ _)
  have raw : packetTrials n stat.d stat.blocks ≤ cells*2*stat.blocks :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ radices)
  have allPackets : cells*2*stat.blocks ≤ volume := Nat.le_mul_of_pos_right _ positive
  have bCount : stat.blocks ≤ cells*2*stat.blocks := by
    have u : 1 ≤ cells*2 := by omega
    simpa only [one_mul] using Nat.mul_le_mul_right stat.blocks u
  have fitsB := (Nat.mul_le_mul bCount (payload_room n b h K s).1).trans_lt volumeFit
  have fitsS := (Nat.mul_le_mul raw (payload_room n b h K s).2).trans_lt volumeFit
  have square : radix ≤ cells := by simpa only [pow_one] using Nat.pow_le_pow_right hp (by omega : 1 ≤ n+1)
  have tail : stat.d^n*stat.d^n < 2^w := by
    rw [← mul_pow]
    exact radices.trans_lt (cellsBound.trans_lt volumeFit)
  have hd : stat.d ≤ radix := Nat.le_mul_of_pos_right _ alphabet
  have label : stat.d^(n+1) < 2^w :=
    (Nat.pow_le_pow_left hd (n+1)).trans_lt (cellsBound.trans_lt volumeFit)
  have countA : n+1 ≤ stat.entries := by
    have hh : 1*(n+1) ≤ radix*(n+1) := Nat.mul_le_mul_right (n+1) hp
    simpa only [Inputs.entries,axes,one_mul,radix] using hh
  have afterHead : stat.header+13 ≤ stat.packetBase := by unfold Inputs.packetBase; omega
  have low : stat.header+8 < 2^w := by omega
  have fits : l.Fits w n frame := ⟨by omega,low,powerEnd,square.trans_lt (cellsBound.trans_lt volumeFit),tail,fitsB⟩
  refine ⟨⟨fits,primary,by dsimp only [l,rowLayout]; omega,by omega,?_,?_,
    raw.trans_lt (allPackets.trans_lt volumeFit),(selector_room n b h K s).trans_lt dims.2.2.1,
    dims.2.2.2.1,dims.2.2.1,positive,dims.2.2.2.2,dims.1,dims.2.1⟩,label,fitsS⟩
  · change stat.header+13+stat.entries+stat.d*stat.d*(n+1) ≤ stat.packetBase
    have eq : stat.d*stat.d*(n+1) = stat.entries := by simp only [Inputs.entries,axes]
    rw [eq]
    unfold Inputs.packetBase
    omega
  · rw [head_eq]
    exact endRoom

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeArena
section
/-! # One length-only address allocation for the public and routed cube computation

The secondary header starts at the end of the emitted geometry. The packet and
singleton bits and the directory of owned vertex triples precede all public
tables and ordered pair views. The sparse receiving cell banks follow the
transmission directory and the pair views. Reservation of an unused word
incurs no time cost in the sparse RAM model.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- Length-only cube, geometric directory, and physical receiving-bank dimensions. -/
structure Layout where
  /-- Secondary header placed by the geometry allocator. -/
  header : CubeHeaderInstall.Inputs
  /-- One fewer than the fixed cube dimension. -/
  n : ℕ
  /-- Physical base demand width. -/
  b : ℕ
  /-- Number of edge slots in the fixed identity. -/
  h : ℕ
  /-- Fixed library of cube selectors. -/
  K : ℕ
  /-- Fixed relative supply width. -/
  s : ℕ
  /-- Number of allocated packed cell rows. -/
  cells : ℕ
  /-- Number of geometric cable slots, including empty rows. -/
  cables : ℕ
  /-- Capacity for emitted data and shared-range descriptors. -/
  maxRows : ℕ
  /-- Number of actual communicating teams. -/
  teams : ℕ
  /-- Spacing between the physical cell-input banks. -/
  cellStride : ℕ

/-- Product alphabet cardinality. -/
def Layout.alphabet (l : Layout) := l.header.d^(l.n+1)

/-- The high-water word of the native packet bank, including unused trials. -/
def Layout.packetEnd (l : Layout) :=
  CubeHeaderInstall.bankStop l.header l.n (bankWidth l.n l.b l.h l.K l.s)

/-- Raw singleton bits begin after the row checker’s descriptor and its edge-digit workspace. -/
def Layout.singleBank (l : Layout) := l.packetEnd+8+l.h

/-- Address of the directory of local packet vertices. -/
def Layout.vertexBase (l : Layout) :=
  l.singleBank+l.alphabet^2*(l.header.blocks*(l.h*l.b))

/-- The directory reserves every packet candidate at each outer role and
every binary corner. The accepted traversal writes only owned, valid triples. -/
def Layout.vertexCap (l : Layout) :=
  l.header.d^2*Physical.Owned.packetTrials l.n l.header.d l.header.blocks*2^(l.n+1)

/-- Base of the native label chooser's six arrays, after the vertex triples. -/
def Layout.publicBase (l : Layout) := l.vertexBase+3*l.vertexCap

/-- Head pointers in the public sparse cable incidence lists. -/
def Layout.heads (l : Layout) := l.publicBase+l.cells

/-- Two four-word adjacency nodes per cable slot. -/
def Layout.nodes (l : Layout) := l.heads+l.cells

/-- Delivery totals at each actual receiving cell. -/
def Layout.demands (l : Layout) := l.nodes+8*l.cables

/-- Ordered-pair mean accumulators used in the label chooser. -/
def Layout.cableMean (l : Layout) := l.demands+l.cells

/-- One mean for incoming literal width per label. -/
def Layout.dataMean (l : Layout) := l.cableMean+l.alphabet^2

/-- Directed label-pair widths computed from the chosen labels and physical cables. -/
def Layout.widthBase (l : Layout) := l.dataMean+l.alphabet

/-- One ordinal within a directed pair per geometric cable. -/
def Layout.ordinalBase (l : Layout) := l.widthBase+l.alphabet^2

/-- Little-endian digit place values for each axis. -/
def Layout.powerBase (l : Layout) := l.ordinalBase+l.cables

/-- Team-load histogram starts after the powers. -/
def Layout.groupWeights (l : Layout) := l.powerBase+(l.n+1)

/-- Accumulated group weights for each team. -/
def Layout.teamTotals (l : Layout) := l.groupWeights+l.header.d

/-- Greedy owner numbers for each grouping symbol. -/
def Layout.ownerBase (l : Layout) := l.teamTotals+l.teams

/-- Classification and packet family index of every ordered pair of product labels. -/
def Layout.pairDirectory (l : Layout) := l.ownerBase+l.header.d

/-- Two-word rows giving each cell's assigned team and absolute physical bank. -/
def Layout.hostDirectory (l : Layout) := l.pairDirectory+3*l.alphabet^2

/-- Seven-word transmission rows begin after the physical receiving-cell directory. -/
def Layout.records (l : Layout) := l.hostDirectory+2*l.cells

/-- View of the actual routing table at a particular realized row count. -/
def Layout.table (l : Layout) (frame count : ℕ) :=
  TableLayout.reserve frame l.records l.teams l.maxRows count

/-- Pair views start after all four compiled routing-address arrays. -/
def Layout.pairBase (l : Layout) := TableLayout.reserveEnd l.records l.teams l.maxRows

/-- Each oriented group-pair view has room for its entire transmitted selector
prefix and the largest legal declared crossing suffix. -/
def Layout.pairStride (l : Layout) :=
  l.header.volume l.n (selectorWidth l.n l.K l.h)+l.header.cap+1

/-- First opaque receiving-cell bank. -/
def Layout.cellBank (l : Layout) := l.pairBase+l.header.d^2*l.pairStride

/-- First free address available for the static cube tables or subsequent tasks. -/
def Layout.stop (l : Layout) := l.cellBank+l.cells*l.cellStride

/-- The bounds between the actual computation, singleton bits, vertex triples,
public tables, and ordered streams hold for all dimensions and lengths. -/
theorem Layout.separated (l : Layout) :
    l.packetEnd+8+l.h = l.singleBank ∧ l.singleBank ≤ l.vertexBase ∧
    l.vertexBase+3*l.vertexCap = l.publicBase ∧ l.publicBase ≤ l.pairBase ∧
    l.pairBase+l.header.d^2*l.pairStride = l.cellBank ∧ l.cellBank ≤ l.stop := by
  refine ⟨rfl,Nat.le_add_right ..,rfl,?_,rfl,Nat.le_add_right ..⟩
  simp only [pairBase,TableLayout.reserveEnd,records,hostDirectory,pairDirectory,ownerBase,teamTotals,
    groupWeights,powerBase,ordinalBase,widthBase,dataMean,cableMean,demands,nodes,heads,Nat.add_assoc]
  exact Nat.le_add_right ..

/-- The true routing allocation uses exactly the announced pointers and lies
completely below every ordered pair view. -/
theorem Layout.table_allocated (l : Layout) {w frame count : ℕ} (R : 2 < l.teams)
    (low : frame+31 ≤ l.records) (rows : count ≤ l.maxRows) (high : l.stop < 2^w) :
    (l.table frame count).Allocated w ∧
      (l.table frame count).ordinals+(l.table frame count).count ≤ l.pairBase := by
  have near : l.pairBase ≤ l.stop := by unfold stop cellBank; omega
  exact ⟨TableLayout.reserve_allocated R low rows (near.trans_lt high),TableLayout.reserve_extent rows⟩

/-- Upper bound for every bit in a valid ordered pair view, including a
selector-length prefix and a declared crossing count. -/
theorem Layout.view_lt_cellBank (l : Layout) (x y : Fin l.header.d) {j : ℕ}
    (hj : j < l.pairStride) :
    l.pairBase+l.pairStride*(x.val*l.header.d+y.val)+j < l.cellBank := by
  have ix := x.isLt
  have iy := y.isLt
  have row : x.val*l.header.d+y.val < l.header.d^2 := by
    calc
      _ < (x.val+1)*l.header.d := by rw [Nat.add_mul]; omega
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ ix
  have step := Nat.mul_le_mul_left l.pairStride row
  unfold cellBank
  rw [Nat.mul_comm (l.header.d^2) l.pairStride]
  rw [Nat.mul_succ] at step
  omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeArenaPreserve
section
/-! # Reading the original cube tables after emitting and routing physical rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM Transmission Evaluator

/-- The actual cube allocation places the shared views before the opaque
cell inputs. Both lie above every word of the live scheduler and its sources. -/
theorem Layout.bank_bounds (a : Layout) (frame count w : ℕ) (pins : Pins.Layout)
    (rows : count ≤ a.maxRows) (input : pins.processors*pins.stride ≤ a.pairBase)
    (sub : pins.ibase+pins.count ≤ a.pairBase) (fit : a.stop ≤ 2^w) :
    a.pairBase+a.pairStride*a.header.d^2 ≤ a.cellBank ∧
    a.cellBank+a.cells*a.cellStride ≤ 2^w ∧
    (a.table frame count).readExtent pins ≤ a.pairBase := by
  have table := TableLayout.reserve_extent (frame := frame) (records := a.records)
    (R := a.teams) rows
  refine ⟨?_,fit,?_⟩
  · unfold Layout.cellBank
    rw [Nat.mul_comm]
  · change max ((a.table frame count).ordinals+count)
      (max (pins.processors*pins.stride) (pins.ibase+pins.count)) ≤ a.pairBase
    exact max_le table (max_le input sub)

/-- Both true native row writers preserve every earlier word except the
single frame field where they publish the evolving transmission count. -/
theorem emitted_before_records {w : ℕ} (emit : DataWriter.Layout) (pub : Arg → Word w) (m : Memory w)
    {g : BorderVNP.Cube.SharedRows.Layout} {after : ℕ → ℕ}
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) after)
    (frame : g.frame=(pub 0).val) (records : g.records=emit.output) (x : ℕ)
    (lo : x < emit.output) (field : x ≠ (pub 0).val+13) : after x = readings m x := by
  rw [shared.outside x (frame ▸ field) (Or.inl (by unfold BorderVNP.Cube.SharedRows.Layout.address; omega))]
  exact congrArg Fin.val (show DataWriter.publish emit pub m x = m x by
    rw [DataWriter.publish,Function.update_of_ne field,Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl lo)])

/-- Each actual selected transfer protects all words preceding the public
records, including in the shared-first physical allocation. -/
theorem routeRanges_before_records {w : ℕ} {tab : TableLayout} {pub : Arg → Word w} {mt : Memory w}
    (ordered : tab.Ordered) (ranges : RouteRanges tab pub mt) {x i : ℕ} (hx : x < tab.records)
    (hi : i < tab.count) : (tableRange tab mt i).protectsCell (directoryFrame pub mt 0) x := by
  intro mode hs reg hd
  obtain ⟨lo,fit⟩ := ranges.destinations i hi mode hs reg hd
  obtain ⟨_,rec,ws,off,use⟩ := ordered
  exact ⟨fit,Or.inl (by omega)⟩

/-- Preservation for an arbitrary real return of the four-stage native
program. The scheduler image and the sequence of writes are obtained
from the return itself. -/
theorem route_before_records {w : ℕ} (tab : TableLayout) (row : ℕ → TableRow) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (before : Memory w)
    (al : tab.Allocated w) (ordered : tab.Ordered) (rowFit : tab.RowsFit w row)
    (base : (pub 0).val=tab.frame) (fields : tab.frameFields (readings before))
    (records : tab.recordsMatch row (readings before)) (f : BroadcastFrame)
    (im : f.At (readings pub) (readings before)) (fit : f.Fits w (pub 0).val)
    (teams : f.teams=tab.teams) (cap : ∀ u v, f.header+
      Routing.legLoad al.teamCount (tab.widthMatrix row) u v+
      Routing.legLoad al.teamCount (tab.widthMatrix row) v u ≤ f.capacity)
    (safe : ∀ mt, tab.Image row (readings before) (readings mt) → RouteRanges tab pub mt)
    (z : Returns route pub mac s before) {x : ℕ} (hx : x < tab.records) :
    z.val.2.2 x = before x := by
  obtain ⟨h,hpub,_,rows,count,image,_,final,_⟩ := route_history_of_return tab row pub mac s before
    al ordered rowFit base fields records f im fit teams cap safe z
  have written := safe h.initial image
  rw [← final,h.output]
  apply (tableMemory_protected h.rows h.team h.pub h.initial _ h.count x ?_).trans
    (Fin.ext (image.before_records ordered hx))
  intro i hi
  rw [rows]
  change (tableRange tab h.initial i).protectsCell (directoryFrame h.pub h.initial 0) x
  rw [hpub]
  exact routeRanges_before_records ordered written hx (count ▸ hi)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeArenaFields
section
/-! # Length-only literal fields for the joint cube, routing and lookup allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- Scalar installed at an absolute extended-frame position. The geometric
reconstruction fields, actual header and report-scan controls have their own
encoders and remain available through the caller's vector. -/
noncomputable def Layout.operand (l : Layout) : ℕ → Option ℕ
  | 47 => some (CubeConstants.idBase l.stop l.n l.b l.h l.K l.s)
  | 48 => some l.publicBase
  | 49 => some l.heads
  | 50 => some l.nodes
  | 51 => some l.demands
  | 52 => some l.cableMean
  | 53 => some l.dataMean
  | 56 => some l.alphabet
  | 57 => some l.widthBase
  | 58 => some l.ordinalBase
  | 62 => some l.powerBase
  | 72 => some l.hostDirectory
  | 74 => some l.header.d
  | 75 => some l.groupWeights
  | 76 => some l.teamTotals
  | 77 => some l.ownerBase
  | 78 => some l.vertexBase
  | 79 => some (l.stop+2)
  | 81 => some l.stop
  | 82 => some (l.stop+1)
  | 83 => some (argumentWidth l.n l.b l.h l.K l.s)
  | 84 => some (Fintype.card (Vertex (l.n+1)))
  | 85 => some l.pairBase
  | 86 => some l.pairStride
  | 88 => some l.singleBank
  | 91 => some l.pairDirectory
  | 93 => some (bankWidth l.n l.b l.h l.K l.s)
  | 94 => some (selectorWidth l.n l.K l.h)
  | _ => none

/-- Pack the address choices into the true 81-word literal extension. -/
noncomputable def Layout.extension {w : ℕ} (l : Layout) (old : Fin 81 → Word w) (j : Fin 81) : Word w :=
  (l.operand (31+j.val)).elim (old j) (TeamTapeInputEmit.word w)

/-- The actual memory left by the distributed literal copy and native unpacking
contains the intended operand, provided this particular scalar fits. -/
theorem Layout.read_operand {w : ℕ} (l : Layout) (old : Fin 81 → Word w)
    (m : ℕ → ℕ) (frame : ℕ) (resident : ∀ i : Fin 81, m (frame+31+i.val) = (l.extension old i).val)
    {k x : ℕ} (bounds : 31 ≤ k ∧ k ≤ 111) (operand : l.operand k=some x) (fit : x<2^w) :
    m (frame+k)=x := by
  let i : Fin 81 := ⟨k-31,by omega⟩
  have eq : 31+i.val=k := by dsimp [i]; omega
  have r := resident i
  rw [Nat.add_assoc,eq] at r
  simpa [extension,eq,operand,TeamTapeInputEmit.word,Nat.mod_eq_of_lt fit] using r

/-- Fields outside the joint cube allocation still come from their own
geometry, tally or host-task address vector. -/
theorem Layout.extension_other {w : ℕ} (l : Layout) (old : Fin 81 → Word w) (i : Fin 81)
    (h : l.operand (31+i.val)=none) : l.extension old i = old i := by
  simp [extension,h]

/-- Ordinary public operands controlling the actual contiguous routing table.
A native table starts at its true frame-12 pointer and computes its row count
before using these four address banks. -/
def Layout.bootOperand (l : Layout) (frame : ℕ) : ℕ → Option ℕ
  | 13 => some l.records
  | 14 => some 0
  | 17 => some (l.table frame 0).widths
  | 18 => some (l.table frame 0).offsets
  | 19 => some (l.table frame 0).used
  | 21 => some (l.table frame 0).ordinals
  | _ => none

/-- The six operand values are length-only, including when the emitted
descriptor count differs from the reserved row capacity. -/
theorem Layout.boot_table (l : Layout) (frame count : ℕ) :
    l.bootOperand frame 13=some (l.table frame count).records ∧
    l.bootOperand frame 14=some 0 ∧
    l.bootOperand frame 17=some (l.table frame count).widths ∧
    l.bootOperand frame 18=some (l.table frame count).offsets ∧
    l.bootOperand frame 19=some (l.table frame count).used ∧
    l.bootOperand frame 21=some (l.table frame count).ordinals := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowArena
section
/-! # Local declaration workspace within the full concrete evaluation arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally CubeHeaderInstall

/-- The power-table extent follows the entire local checker and lies within
the actual post-geometry cube allocation. -/
theorem arenaExtents (a : CubeArena.Layout) :
    a.header.packetBase ≤ a.packetEnd ∧ a.singleBank ≤ a.powerBase ∧
    a.powerBase+(a.n+1) ≤ a.stop := by
  refine ⟨by simp [CubeArena.Layout.packetEnd,bankStop],?_,?_⟩
  · dsimp [CubeArena.Layout.powerBase,CubeArena.Layout.ordinalBase,CubeArena.Layout.widthBase,
      CubeArena.Layout.dataMean,CubeArena.Layout.cableMean,CubeArena.Layout.demands,
      CubeArena.Layout.nodes,CubeArena.Layout.heads,CubeArena.Layout.publicBase,CubeArena.Layout.vertexBase]
    omega
  · dsimp [CubeArena.Layout.stop,CubeArena.Layout.cellBank,CubeArena.Layout.pairBase,
      TableLayout.reserveEnd,CubeArena.Layout.records,CubeArena.Layout.hostDirectory,
      CubeArena.Layout.pairDirectory,CubeArena.Layout.ownerBase,CubeArena.Layout.teamTotals,
      CubeArena.Layout.groupWeights]
    omega

/-- A single high-water word bound and the fixed-template fit place all local
roles. The same bound covers both the fixed selector loops and the variable
product-label endpoint and trial counters. -/
theorem space_of_arena (a : CubeArena.Layout) (w frame : ℕ)
    (axes : a.header.a = a.n+1) (alphabet : 0 < a.header.d) (blocks : 0 < a.header.blocks)
    (primary : frame+63 < a.header.header) (endRoom : a.stop < 2^w)
    (fixedFit : templateLimit a.n a.b a.h a.K a.s < 2^w)
    (positive : 0 < bankWidth a.n a.b a.h a.K a.s) :
    let stat := a.header
    let l := rowLayout stat a.b a.h a.powerBase
    Space l w a.n a.b a.h a.K a.s frame (stat.header+13) (stat.header+13+stat.entries) ∧
    stat.d^(a.n+1) < 2^w ∧ packetTrials a.n stat.d stat.blocks*(a.h*a.s) < 2^w := by
  obtain ⟨_,ab,high⟩ := arenaExtents a
  apply space_of_bankStop a.header w a.n a.b a.h a.K a.s a.powerBase frame axes alphabet blocks primary
    (by omega)
  · change a.singleBank < 2^w
    omega
  · exact fixedFit
  · exact positive

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostSource
section
/-! # Packed ordinal and source addresses of an owned host-scatter row

A positive-width cable with distinct endpoints has a unique location among the
physical crossings, even when the cable table has holes. Its last occupied slot
bounds the entire copied interval. Every individual source lies in the packet
or singleton allocation below the first vertex triple.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube BorderVNP.Crossing Physical Physical.Owned NativeIntervals Tally
open HostAddress RoutingISA VPVNP.MotifBase
open private key_lt from OAI.Fused.B0297x0

variable (a : CubeArena.Layout)
variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable {N : Network D P bits} {cell : N.Site → Cell} {l : HostScatter.Layout}
variable {il : NativeIntervals.Layout} {before dir mem : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {cells : Cell ↪ ℕ} {label : Cell → Label (a.n+1) a.header.d}
variable {hz : a.header.d^(a.n+1) = il.alphabet}
variable (data : HostScatter.ResidentRows l il before dir mem a.n a.header.d a.header.blocks a.b a.h a.K a.s)
variable (rows : PhysicalRows N cell il before ord row cells label (productCode a.n a.header.d il.alphabet hz))
variable (img : il.Image before il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
    (crossWidth N cell ∘ ord.symm) u ≤ a.header.blocks*(a.h*a.b))

include data rows in
private theorem owned_crossing {i : ℕ} (hi : i < l.count) {side : Bool} (own : l.Owned mem i side) :
    ∃ e : N.CrossingEdge cell, (row (ord e)).val = i ∧ l.width mem i = N.width e.val := by
  let r : Fin il.count := ⟨i,data.count ▸ hi⟩
  obtain ⟨src,dst,width⟩ := data.endpoints r
  have active : ¬ (il.src before r = il.dst before r ∨ il.width before r = 0) :=
    fun h => h.elim (fun same => own.2.1 (src.trans (same.trans dst.symm)))
      (fun zero => own.1 (width.trans zero))
  have present : r ∈ Set.range row := by
    by_contra missing
    exact active (rows.holes r missing)
  obtain ⟨k,hk⟩ := present
  have columns := rows.cable k
  rw [hk] at columns
  refine ⟨ord.symm k,?_,width.trans ((columns.resolve_right (fun empty => active empty.1)).2.2)⟩
  rw [ord.apply_symm_apply, hk]

include data rows img cap in
/-- The last bit of each positive-width owned crossing is in its padded label-pair interval. -/
theorem host_ordinal (i : ℕ) (hi : i < l.count) (side : Bool) (own : l.Owned mem i side) :
    mem (l.ordinals+i)+l.width mem i ≤ l.blocks*l.bc := by
  obtain ⟨e,atRow,width⟩ := owned_crossing a data rows hi own
  have live : N.width e.val ≠ 0 := width ▸ own.1
  let last : Fin (N.width e.val) := ⟨N.width e.val-1,by omega⟩
  let slot := packedSlotEmbedding N cell ord label a.header.blocks (a.h*a.b) cap ⟨e,last⟩
  have off : slot.2.val = dir (il.ordinals+(row (ord e)).val)+last.val :=
    (rows.packedSlot img _ _ cap e last).2
  have word := data.ordinals (row (ord e))
  rw [atRow] at off word
  have lim := slot.2.isLt
  change slot.2.val < a.header.blocks*(a.h*a.b) at lim
  rw [data.bankShape.1,data.bankShape.2.1,width,word]
  dsimp only [last] at off
  omega

/-- Each packed endpoint address is strictly below the vertex-triple directory. -/
theorem host_address_lt (u v : Label (a.n+1) a.header.d)
    (j : Fin (a.header.blocks*(a.h*a.b))) (side : Bool) :
    address a.header.d (a.n+1) a.header.blocks (a.h*a.b) a.header.packetBase
      (bankWidth a.n a.b a.h a.K a.s) (selectorWidth a.n a.K a.h)
      a.singleBank (code u) (code v) j.val side < a.vertexBase := by
  rw [address_eq_split]
  cases splitSlot a.n a.header.d a.header.blocks (a.h*a.b) ((u,v),j) with
  | inr single =>
    have lim := Nat.mul_le_mul_right (a.header.blocks*(a.h*a.b))
      (key_lt single.1.val.1 single.1.val.2)
    rw [Nat.succ_mul] at lim
    have within := single.2.isLt
    simp only [CubeArena.Layout.vertexBase,CubeArena.Layout.alphabet,pow_two]
    omega
  | inl z =>
    obtain ⟨p,x,k⟩ := z
    have lim := Nat.mul_le_mul_right (bankWidth a.n a.b a.h a.K a.s) (LocalRow.index_lt p)
    rw [Nat.succ_mul] at lim
    have slot := (demandOffset_range (K := a.K) (x,side) k).2
    have within : demandOffset a.n a.b a.h a.K (x,side) k < bankWidth a.n a.b a.h a.K a.s := by
      unfold bankWidth
      omega
    have past : a.packetEnd ≤ a.vertexBase := by
      have gap := a.separated
      omega
    unfold CubeArena.Layout.packetEnd CubeHeaderInstall.bankStop at past
    simp only
    omega

include data rows img cap in
/-- Every source bit of the native host copy lies strictly below the first vertex triple. -/
theorem host_source (packet : l.packets = a.header.packetBase) (single : l.singles = a.singleBank)
    (i : ℕ) (hi : i < l.count) (side : Bool) (own : l.Owned mem i side)
    (j : ℕ) (hj : j < l.width mem i) : l.source mem i side j < a.vertexBase := by
  obtain ⟨e,atRow,width⟩ := owned_crossing a data rows hi own
  let bit : Fin (N.width e.val) := ⟨j,width ▸ hj⟩
  have src := data.source_eq rows img cap e bit side
  dsimp only at src
  rw [atRow,packet,single] at src
  exact src.trans_lt (host_address_lt a _ _ _ side)

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAFragmentArena
section
/-! # Address reservations for sparse external-input transport

The emitted quad rows comprise both ends of each geometric cable plus the
genuine surviving free-data intervals. The native bucket groups them by
receiving cell and preserves their order. The length-only compact output
windows may be larger than the streams actually written.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentArena

/-- Scalar input sizes, all fixed before decoding a geometry history. -/
structure Layout where
  /-- First free address after the immutable cube tables. -/
  start : ℕ
  /-- Number of geometric cable slots. -/
  cables : ℕ
  /-- Upper bound on raw literal delivery rows. -/
  deliveries : ℕ
  /-- Number of possible receiving cells. -/
  cells : ℕ
  /-- Address stride between two compressed external streams. -/
  stride : ℕ

/-- Capacity for both cable ends, all literal delivery spans and a terminal word. -/
def Layout.capacity (l : Layout) := 2*l.cables+l.deliveries+1

/-- Absolute address of each physical region, in allocation order. -/
def Layout.quads (l : Layout) := l.start

/-- Two grouping prefix words per cell, after the four-word emitted descriptors. -/
def Layout.pairs (l : Layout) := l.quads+4*l.capacity

/-- Compacted logical-start, actual-source and width triples. -/
def Layout.triples (l : Layout) := l.pairs+2*l.cells

/-- Grouped insertion cursors for the stable bucket pass. -/
def Layout.cursors (l : Layout) := l.triples+3*l.capacity

/-- One variable-length compressed output at each fixed-stride start. -/
def Layout.external (l : Layout) := l.cursors+l.cells

/-- Actual compressed bit count for each owned cell. -/
def Layout.counts (l : Layout) := l.external+l.cells*l.stride

/-- First subsequent memory reservation. -/
def Layout.limit (l : Layout) := l.counts+l.cells+1

/-- Actual scalar words reconstructed at frame-92 controls 28 through 36.
The emitter replaces the initial capacity by the populated row count. -/
def Layout.controls (l : Layout) (old : ℕ → ℕ) : ℕ → ℕ
  | 28 => l.quads | 29 => l.capacity | 30 => l.cells | 31 => l.pairs | 32 => l.triples
  | 33 => l.cursors | 34 => l.external | 35 => l.stride | 36 => l.counts | i => old i

/-- The complete numerical memory span. -/
theorem Layout.footprint (l : Layout) : l.limit = l.start+7*l.capacity+4*l.cells+l.cells*l.stride+1 := by
  simp only [limit,counts,external,cursors,triples,pairs,quads]
  ring

/-- The address allocation, including all unfilled per-cell windows, is
polynomial in the length-only scalar maxima. -/
theorem Layout.polynomial_room (l : Layout) {q : ℕ} (m : l.cables ≤ q) (d : l.deliveries ≤ q)
    (c : l.cells ≤ q) (s : l.stride ≤ q) : l.limit ≤ l.start+32*(q+1)^2 := by
  rw [l.footprint,capacity]
  have prod := Nat.mul_le_mul c s
  nlinarith

end RoutingISA.FragmentArena

end BorderVNP
end Computability
end OAI
end
