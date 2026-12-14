-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.CubeScatterTransmissionViews
import OAI.Fused.B0354
import OAI.Fused.B0299x2
import OAI.Fused.B0320x1
import OAI.Fused.B0298x0
import OAI.Fused.B0236x3
import OAI.Fused.B0323x1
import OAI.Fused.B0301x0
import OAI.Fused.B0280x3
import OAI.Fused.B0346

-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionPayload
section
/-! # Decoding the actual transmitted words of the cube declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
local notation "Delivery" => ReturnedDelivery G pin ext L D pp lp owner origin stride H pins
variable {a q blocks K h b s : ℕ}

/-- The physical declaration and owner words in the actual shared writer's
input memory. One team suffices because the common scheduler agrees on rows. -/
structure SymbolFrame (g : SharedRows.Layout) (mem : ℕ → ℕ) (blocks K h : ℕ)
    (decl : LengthDeclaration a q) (group : Fin q → Fin (R+1)) : Prop
    extends SharedRows.DeclarationFields g mem blocks K h decl where
  /-- The owner word for every group is the one read by the emitter. -/
  owners : ∀ x : Fin q, mem (g.owners+x.val) = (group x).val

/-- Before validating a selector, the owners are already the exact greedy
assignment on the advertised weights read by the native group schedule. -/
theorem SymbolFrame.of_schedule {g : SharedRows.Layout} {l : GroupWeights.Layout} {teams : TeamNative.Layout}
    {before mem : ℕ → ℕ} {decl : LengthDeclaration a l.groups}
    (result : GroupWeights.ScheduleResult l teams before mem)
    (declared : SharedRows.DeclarationFields g mem blocks K h decl) (aligned : g.owners = teams.owners) :
    SymbolFrame g mem blocks K h decl (fun x => TeamNative.owner teams.r (l.weight before) x.val) :=
  ⟨declared,fun x => aligned ▸ result.owners x.val x.isLt⟩

/-- The actual native group-weight and least-load schedule supplies the owners
of the specific passing packet selector tuple. -/
theorem SymbolFrame.of_greedy {g : SharedRows.Layout} {l : GroupWeights.Layout} {teams : TeamNative.Layout}
    {before mem : ℕ → ℕ} {decl : LengthDeclaration a l.groups} {A : Type*} [Fintype A]
    (result : GroupWeights.ScheduleResult l teams before mem)
    (select : Packet a l.groups blocks → Selector a K h) (pass : passesLengths b s select decl)
    (label : Fin l.cells → Label (a+1) l.groups) (recv : A → Fin l.cells) (dataWidth : A → ℕ)
    (image : GroupWeights.PhysicalImage l before blocks b K h decl label recv dataWidth)
    (declared : SharedRows.DeclarationFields g mem blocks K h decl) (aligned : g.owners = teams.owners) :
    SymbolFrame g mem blocks K h decl (greedyOwner teams.r b s label recv dataWidth select) :=
  ⟨declared, fun x => aligned ▸ greedyOwner_stored result select pass label recv dataWidth image x⟩

/-- One raw word per strict unordered pair, read from its lower group's actual
returned memory using the physical scheduler's original width and address. -/
def ReturnedDelivery.receivedRows (f : Delivery) (g : SharedRows.Layout)
    (group : Fin q → Fin (R+1)) (p : Symbols q) : List Bool :=
  receivedWord (H (group p.val.1)).history.val.2.2 (g.view p.val.1 p.val.2)
    (f.row (g.rowIndex p.val.1 p.val.2)).width

variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- The actual original table row has the declaration's two owners and exact
selector-plus-cut width, and both ordered banks contain its complete raw word. -/
theorem SharedWriters.declaredRows (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) (p : Symbols q) :
    let x := p.val.1
    let y := p.val.2
    let row := f.row (g.rowIndex x y)
    let raw := f.receivedRows g group p
    row.first = (group x).val ∧ row.second = (group y).val ∧
    raw.length = SharedRows.reserved blocks K h decl p ∧
    Resident (pairRegion g) (H (group x)).history.val.2.2 (g.view x y) raw ∧
    Resident (pairRegion g) (H (group y)).history.val.2.2 (g.view y x) raw := by
  intro x y row raw
  have ylt : y.val < g.groups := frame.groups ▸ y.isLt
  obtain ⟨first,second,width⟩ := writer.fields anchor p.property ylt
  have fx := first.trans (frame.owners x)
  have fy := second.trans (frame.owners y)
  exact ⟨fx,fy,(receivedWord_length ..).trans (width.trans (frame.toDeclarationFields.width p)),
    writer.pair_resident (group x) (group y) p.property ylt fx fy⟩

/-- The checked selector prefixes and pair declarations force a unique physical
payload for all received RAM words simultaneously. No choice is made per
ordered endpoint. -/
theorem SharedWriters.decode_received (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (selectors : ∀ p : Symbols q, (decodeSelectors a K h (packetVisits blocks decl.1 p).length
      ((f.receivedRows g group p).take (rowSelectorBits a q blocks K h decl.1 (Sym2.mk p.val.1 p.val.2)))).isSome)
    (declaration : ∀ select : Packet a q blocks → Selector a K h,
      (∀ p : Symbols q, (f.receivedRows g group p).take
        (rowSelectorBits a q blocks K h decl.1 (Sym2.mk p.val.1 p.val.2)) = commonSelectors select decl.1 p) →
      passesLengths b s select decl) :
    ∃! x : DeclaredShared blocks b h K s decl, sharedWords decl x = f.receivedRows g group := by
  apply (sharedWords_iff decl _).mp
  exact ⟨fun p => (writer.declaredRows frame p).2.2.1,selectors,declaration⟩

/-- The two successive inputs to an owned strict-row packet and singleton
scatter are resident at their actual ordered pair address in its team's RAM.
The supplied and singleton words may contain arbitrary private values. -/
theorem SharedWriters.physical_streams (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (select : Packet a q blocks → Selector a K h) (pass : passesLengths b s select decl)
    (supply : (p : Packet a q blocks) → (e : Cube.Edge (a+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot a q blocks (h*b) → Bool)
    (emits : sharedWords decl ⟨⟨select,pass⟩,fun _ => rowCrossValue supply single⟩ = f.receivedRows g group)
    (p : Symbols q) (high : Bool) :
    let x := p.val.1
    let y := p.val.2
    let u := if high then group y else group x
    let base := if high then g.view y x else g.view x y
    let sel := commonSelectors select decl.1 p
    Resident (pairRegion g) (H u).history.val.2.2 base sel ∧
      Resident (pairRegion g) (H u).history.val.2.2 (base+sel.length)
        (commonCrossings b decl.1 p select supply single) := by
  intro x y u base sel
  let cross := commonCrossings b decl.1 p select supply single
  have resident : Resident (pairRegion g) (H u).history.val.2.2 base (f.receivedRows g group p) := by
    have pair := (writer.declaredRows frame p).2.2.2
    cases high
    · exact pair.1
    · exact pair.2
  have raw : sel++cross = f.receivedRows g group p := by
    rw [show cross = (rowCrossKeys b s select decl.1 p).map (rowCrossValue supply single) from commonCrossings_eq_keys ..]
    exact congrFun emits p
  rw [← raw] at resident
  constructor
  · simpa only [List.length_nil,Nat.add_zero] using
      Resident.slice [] sel cross (by simpa only [List.nil_append] using resident :
        Resident (pairRegion g) (H u).history.val.2.2 base ([]++sel++cross))
  · exact Resident.slice sel cross [] (by simpa only [List.append_nil] using resident)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionAssigned
section
/-! # Reading an assigned cube payload back from the physical transmission

A prescribed strict-row word is scattered into the compact triangular
descriptor table. The chronological local guesses and the assigned exterior
supply complementary positions. Consequently the native pair-bank reads
recover that prescribed word on every row. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open private shared_info from OAI.Fused.B0320x1

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
variable {a q blocks K h : ℕ} {decl : LengthDeclaration a q}
variable {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- Compact native table index of a strict physical symbol pair. -/
def sharedIndex (g : SharedRows.Layout) (p : Symbols q) := g.rowIndex p.val.1 p.val.2

private theorem sharedIndex_injective (g : SharedRows.Layout) : Function.Injective (sharedIndex (q := q) g) := by
  intro p v eq
  have h := g.rowIndex_inj p.property v.property eq
  exact Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2))

/-- The bit assignment for the compact shared records, extended by zero off the
actual rows and beyond the length of the provided word. -/
noncomputable def assignedShared (g : SharedRows.Layout) (raw : Symbols q → List Bool) : ℕ → ℕ → Bool :=
  Function.extend (sharedIndex g) (fun p j => ((raw p)[j]?).getD false) (fun _ _ => false)

/-- Each prescribed digit belongs to exactly one shared row of the native table. -/
theorem assignedShared_at (g : SharedRows.Layout) (raw : Symbols q → List Bool)
    (p : Symbols q) (j : ℕ) (inside : j < (raw p).length) :
    assignedShared g raw (sharedIndex g p) j = (raw p)[j] := by
  rw [assignedShared,(sharedIndex_injective g).extend_apply,List.getElem?_eq_getElem inside]
  rfl

private theorem receivedWord_at (m : Memory w) (base width j : ℕ) (hj : j < (receivedWord m base width).length) :
    (receivedWord m base width)[j] = decide ((m (base+j)).val = 1) := by
  simp only [receivedWord,List.getElem_ofFn]

/-- Replaying a prescribed complete chronological stream determines each
co-located bit at its actual table position. -/
private theorem TeamHistory.local_bit_of_choices (h : TeamHistory w) (bit : ℕ → ℕ → Bool)
    (stream : h.history.val.1.flatMap TeamRAM.Event.choices = tableChoiceBits h.rows h.team bit h.count)
    {i j : ℕ} (hi : i < h.count) (mode : (h.rows i).selected h.team = some (some .sharedHere))
    (hj : j < (h.rows i).width.val) : h.bits i j = bit i j := by
  have round : tableChoiceBits h.rows h.team h.bits h.count = List.ofFn h.word.val :=
    tableChoiceBits_decodeChoices h.rows h.team (List.ofFn h.word.val) (by simp)
  exact (tableChoiceBits_eq_iff_slot_eq h.rows h.team h.bits bit h.count).mp
    (round.trans (h.stream.symm.trans stream)) i hi mode j hj

/-- On the exterior assigned to these very data and shared words, the actual
forward pair-bank readback recovers all prescribed words. Co-located pairs use
the true native event stream, and remote pairs use the routed physical hop.
The criterion applies before any private scatter reads these buffers. -/
theorem SharedWriters.received_assigned (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (raw : Symbols q → List Bool) (lengths : ∀ p, (raw p).length = SharedRows.reserved blocks K h decl p)
    (dataCount : (D.directory pp lp).length = g.dataCount)
    (guess : Fin (R+1) → ℕ → Bool) {fixed : Block (R+1)} {header : Fin L.header → Bool}
    {high : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high (f.table.recordPayload f.row
      (G.assignedRows guess D pp lp (fun i => assignedShared g raw i.val))) (L.exteriorEquiv ext))
    (streams : ∀ u, (H u).history.val.1.flatMap TeamRAM.Event.choices =
      tableChoiceBits (H u).rows (H u).team (assignedShared g raw) (H u).count) :
    f.receivedRows g group = raw := by
  funext p
  let u := group p.val.1
  let z := group p.val.2
  let a := p.val.1.val
  let b := p.val.2.val
  let i := sharedIndex g p
  have ab : a < b := p.property
  have bg : b < g.groups := frame.groups ▸ p.val.2.isLt
  have idx : i < f.table.count := writer.count ▸ g.index_lt ab bg
  obtain ⟨first,second,len,_,_⟩ := writer.declaredRows frame p
  apply List.ext_getElem (len.trans (lengths p).symm)
  intro j hj hraw
  have inside : j < (f.row i).width := by simpa only [ReturnedDelivery.receivedRows,receivedWord_length,i,sharedIndex] using hj
  apply (receivedWord_at (H u).history.val.2.2 (g.view a b) (f.row i).width j hj).trans
  have chosen := assignedShared_at g raw p j hraw
  by_cases eq : u = z
  · have ends : (f.row i).second = u.val := second.trans (congrArg Fin.val eq.symm)
    have digit := writer.local_digit u ab bg first ends inside
    obtain ⟨tag,ha,hb,hw,_,_⟩ := shared_info f g u (writer.emitted u) (writer.fitted u) writer.records writer.count ab bg
    let row := (H u).rows i
    have team : (H u).team = row.teamA := Fin.ext ((f.bank u).team.trans (ha.trans first).symm)
    have same : row.teamA = row.teamB := Fin.ext ((ha.trans first).trans (hb.trans ends).symm)
    have mode : row.selected (H u).team = some (some .sharedHere) := by
      change row.kind = 0 at tag
      rw [team]
      simp [Range.selected,Range.bank,decision,Decision.role,tag,same]
    exact digit.trans ((TeamHistory.local_bit_of_choices (H u) _ (streams u) ((f.fullCount u).symm ▸ idx) mode
      (hw.symm ▸ inside)).trans chosen)
  · obtain ⟨p',other,ordinal,digit⟩ := writer.remote_digit u z eq ab bg first second inside
    let pay := f.table.recordPayload (N := R+1) f.row
      (G.assignedRows guess D pp lp (fun k => assignedShared g raw k.val))
    have rowVal := (congrArg (fun k => pay (min u p'.1) (max u p'.1) k) ordinal).trans
      ((congrArg (fun peer => pay (min u peer) (max u peer) (f.table.ordinal f.row i+j)) other).trans
        (f.table.recordPayload_eq f.row _ u z eq ⟨i,idx⟩ first second j inside))
    have assigned := (checks.hop_payload u _ p').trans rowVal
    have shared : ¬i < (D.directory pp lp).length := by
      rw [dataCount]
      dsimp only [i,sharedIndex,SharedRows.Layout.rowIndex]
      omega
    change _ = G.assignedRows guess D pp lp (fun k => assignedShared g raw k.val) ⟨i,idx⟩ j at assigned
    rw [Wiring.assignedRows,dite_eq_right shared] at assigned
    exact digit.trans (assigned.trans chosen)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterDeliveredStart
section
/-! # Carrying the returned transmission words through the actual cube installation

The signed input stage installs the fixed cube tables before scanning its owned
groups. Both directed endpoint views survive those writes when the table arena
starts after the last pair buffer. The conclusion holds for the memory of every
returning native execution, so it can be used when reading a passing history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter DiagonalTallyPacketEmit

open private detOfUnsigned from OAI.Fused.B0323x1

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h b s : ℕ}

/-- The actual return of the table installer leaves the input words below the
fresh pointer unchanged, including every ordered pair buffer and the extended frame. -/
theorem TeamHistory.install_before (hist : TeamHistory w) (frame : Frame)
    (idBase : ℕ) (id : TableEntry a b h K s → ℕ)
    (fit : CubeConstants.Fits frame w (readings hist.pub 0) idBase id)
    (fields : CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2))
    {es out mem} (run : Runs hist.pub hist.macros (CubeConstants.install id)
      hist.history.val.2.1 hist.history.val.2.2 es out mem) (j : ℕ) (below : j < frame.zeroAddr) :
    mem j = hist.history.val.2.2 j := by
  have ht := CubeConstants.install_run hist.pub hist.macros hist.history.val.2.1 hist.history.val.2.2 frame idBase id fit fields
  have hit := (ht.asTest (detOfUnsigned _ (CubeConstants.install_unsigned id).1)).sound run
  have eq := congrFun hit.2 j
  exact Fin.ext (eq.trans (CubeConstants.image_before frame idBase id _ fit j below))

/-- The actual signed input installer returns, for the same registers and RAM as
the completed transmission. Its exact slot bound carries through to all protected reads. -/
theorem TeamHistory.install_for_scan (hist : TeamHistory w) (frame : Frame) (idBase : ℕ)
    (id : TableEntry a b h K s → ℕ)
    (fit : CubeConstants.Fits frame w (readings hist.pub 0) idBase id)
    (fields : CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2)) :
    BoundedRun hist.pub hist.macros (CubeConstants.install id) hist.history.val.2.1 hist.history.val.2.2
      (CubeConstants.install id).slots (fun z => z.mem = CubeConstants.image frame idBase id (readings hist.history.val.2.2) ∧
        ∀ j < frame.zeroAddr, z.mem j = readings hist.history.val.2.2 j) :=
  (CubeConstants.install_run hist.pub hist.macros hist.history.val.2.1 hist.history.val.2.2 frame idBase id fit fields).mono
    le_rfl (fun _ eq => ⟨eq,fun j hj => (congrFun eq j).trans (CubeConstants.image_before frame idBase id _ fit j hj)⟩)

variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
  {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- For any owned strict row, the scanner starts with the real decoded selector and
crossing words at the two correct pointers in the returned memory of the fixed-table installer. -/
theorem SharedWriters.scanner_streams (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) blocks K h decl group)
    (select : Packet a q blocks → Selector a K h) (pass : passesLengths b s select decl)
    (supply : (p : Packet a q blocks) → (e : Cube.Edge (a+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot a q blocks (h*b) → Bool)
    (emits : sharedWords decl ⟨⟨select,pass⟩,fun _ => rowCrossValue supply single⟩ = f.receivedRows g group)
    (p : Symbols q) (high : Bool) (frame : Frame) (idBase : ℕ) (id : TableEntry a b h K s → ℕ)
    (arena : g.banks+g.stride*g.groups^2 ≤ frame.zeroAddr) :
    let team := if high then group p.val.2 else group p.val.1
    let base := if high then g.view p.val.2 p.val.1 else g.view p.val.1 p.val.2
    let hist := H team
    let sel := commonSelectors select decl.1 p
    CubeConstants.Fits frame w (readings hist.pub 0) idBase id →
      CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2) →
      ∀ {es out mem}, Runs hist.pub hist.macros (CubeConstants.install id)
        hist.history.val.2.1 hist.history.val.2.2 es out mem →
        Resident (pairRegion g) mem base sel ∧
        Resident (pairRegion g) mem (base+sel.length) (commonCrossings b decl.1 p select supply single) := by
  intro team base hist sel fit fields es out mem run
  obtain ⟨prefixWords,suffixWords⟩ := writer.physical_streams symbols select pass supply single emits p high
  have preserved (j : ℕ) (hj : j ∈ pairRegion g) : mem j = hist.history.val.2.2 j :=
    TeamHistory.install_before hist frame idBase id fit fields run j (hj.2.trans_le arena)
  exact ⟨prefixWords.congr preserved,suffixWords.congr preserved⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterScheduledDeclaration
section
/-! # Reading the physical shared writer's declaration after the native owner schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase RoutingISA RoutingISA.CubeLengths BorderVNP.Cube BorderVNP.Cube.Physical

variable {n blocks b h K s : ℕ} {g : SharedRows.Layout} {l : GroupWeights.Layout} {teams : TeamNative.Layout}
variable {before mem : ℕ → ℕ} {decl : LengthDeclaration n l.groups}

/-- The native weight/owner schedule preserves every word of the earlier declared
row table. Its stored group-owner words and the physical selector width give the
input frame read by the common shared-interval writer. -/
theorem SymbolFrame.of_nativeDeclaration (result : GroupWeights.ScheduleResult l teams before mem)
    (rows : StoredRows before g.lengths decl.2) (groups : g.groups = l.groups)
    (axes : g.axes = n+1) (axis : g.axis = decl.1.val)
    (selectors : g.selectors = 2*blocks*(l.groups.choose 2)^n *
      VPVNP.MotifWidths.selectorBits K (Fintype.card (Cube.Edge (n+1))) h)
    (aligned : g.owners = teams.owners)
    (room : g.lengths+l.groups*l.groups*(n+1) ≤ min l.weights (min teams.totals teams.owners)) :
    SymbolFrame g mem blocks K h decl (fun x => TeamNative.owner teams.r (l.weight before) x.val) := by
  apply SymbolFrame.of_schedule result _ aligned
  refine ⟨groups,axes,axis,?_,selectors⟩
  intro x y j
  let k := (entryOrder l.groups (n+1) ((x,y),j)).val
  have bound : k < l.groups*l.groups*(n+1) := (entryOrder l.groups (n+1) ((x,y),j)).isLt
  have fresh : g.lengths+k < min l.weights (min teams.totals teams.owners) := (Nat.add_lt_add_left bound _).trans_le room
  have ht : g.lengths+k < min teams.totals teams.owners := fresh.trans_le (min_le_right ..)
  have lw := fresh.trans_le (min_le_left ..)
  have tw := ht.trans_le (min_le_left ..)
  have ow := ht.trans_le (min_le_right ..)
  exact (result.other (g.lengths+k) (fun _ _ => by omega) (fun _ => by omega) (fun _ _ => by omega)).trans (rows x y j)

/-- On a genuine passing declaration the frame for these same physical shared
writers uses the tuple-dependent greedy owners of the manuscript's weighted groups. -/
theorem SymbolFrame.of_nativeGroupImage {A : Type*} [Fintype A]
    (result : GroupWeights.ScheduleResult l teams before mem)
    (select : Packet n l.groups blocks → Selector n K h) (pass : passesLengths b s select decl)
    (label : Fin l.cells → Label (n+1) l.groups) (recv : A → Fin l.cells) (dataWidth : A → ℕ)
    (image : GroupWeights.PhysicalImage l before blocks b K h decl label recv dataWidth)
    (groups : g.groups = l.groups) (axes : g.axes = l.axes) (axis : g.axis = l.axis)
    (selectors : g.selectors = l.selectors) (lengths : g.lengths = l.rows) (aligned : g.owners = teams.owners)
    (room : g.lengths+l.groups*l.groups*(n+1) ≤ min l.weights (min teams.totals teams.owners)) :
    SymbolFrame g mem blocks K h decl (greedyOwner teams.r b s label recv dataWidth select) := by
  have fields := SymbolFrame.of_nativeDeclaration result (lengths ▸ image.rows) groups
    (axes.trans image.axes) (axis.trans image.axis) (selectors.trans image.selectors) aligned room
  exact SymbolFrame.of_greedy result select pass label recv dataWidth image fields.toDeclarationFields aligned

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteWrittenRecords
section
/-! # The common routing table produced by the data and shared-row writers

The prefix consists of the populated delivery demands in directory order. The
suffix consists of the strictly increasing pairs of grouping symbols, in the
same triangular order as the native writer. The four scheduling columns are
independent of a team's local source and destination addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA RoutingISA.Transmission TeamContraction VPVNP.BurstRAM
open Packing.Directory (Row)

variable {q a R : ℕ}

/-- Rank by increasing upper endpoint and then lower endpoint, as in the physical suffix. -/
private def rank (p : Symbols q) : Fin (q.choose 2) :=
  ⟨p.val.2.val.choose 2+p.val.1.val,by
    have next := Nat.choose_le_choose 2 p.val.2.isLt
    rw [SharedRows.choose_succ_two] at next
    have lt : p.val.1.val < p.val.2.val := p.property
    omega⟩

private theorem rank_injective : Function.Injective (rank (q := q)) := by
  intro p r h
  have eqn : p.val.2.val.choose 2+p.val.1.val = r.val.2.val.choose 2+r.val.1.val := congrArg Fin.val h
  have hp : p.val.1.val < p.val.2.val := p.property
  have hr : r.val.1.val < r.val.2.val := r.property
  have right : p.val.2.val = r.val.2.val := by
    rcases lt_trichotomy p.val.2.val r.val.2.val with hl|he|hg
    · have next := Nat.choose_le_choose 2 hl
      rw [SharedRows.choose_succ_two] at next
      omega
    · exact he
    · have next := Nat.choose_le_choose 2 hg
      rw [SharedRows.choose_succ_two] at next
      omega
  rw [right] at eqn
  exact Subtype.ext (Prod.ext (Fin.ext (Nat.add_left_cancel eqn)) (Fin.ext right))

/-- Public ordinals of the two consecutive types of records. -/
noncomputable def ordinal (dataCount q : ℕ) :
    Fin dataCount ⊕ Symbols q ≃ Fin (dataCount+q.choose 2) :=
  let pairs := Equiv.ofBijective (rank (q := q)) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨rank_injective,(Owned.card_symbols q).trans (Fintype.card_fin _).symm⟩)
  ((Equiv.refl _).sumCongr pairs).trans finSumFinEquiv

/-- Genuine data records retain the compact directory order. -/
theorem ordinal_data (count : ℕ) (i : Fin count) : (ordinal count q (.inl i)).val = i.val := rfl

/-- The shared ordinal is exactly the addressable triangular rank after the data prefix. -/
theorem ordinal_shared (count : ℕ) (p : Symbols q) :
    (ordinal count q (.inr p)).val = count+p.val.2.val.choose 2+p.val.1.val := by
  change count+(p.val.2.val.choose 2+p.val.1.val) = _
  omega

/-- The four common scheduling columns of one populated data row. -/
def dataRow (owner : ℕ → Fin (R+1)) (r : Row) : TableRow := ⟨1,r.team,(owner r.cell).val,r.width⟩

/-- A real shared row has the two greedy group owners and the full reserved length. -/
def sharedRow (blocks K h : ℕ) (D : LengthDeclaration a q) (group : Fin q → Fin (R+1)) (p : Symbols q) :
    TableRow := ⟨0,(group p.val.1).val,(group p.val.2).val,SharedRows.reserved blocks K h D p⟩

/-- Common semantic table at every physical team; ordinals beyond the published count are unused. -/
noncomputable def combinedRow (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
    (D : LengthDeclaration a q) (group : Fin q → Fin (R+1)) (i : ℕ) : TableRow :=
  if hi : i < data.length+q.choose 2 then
    ((ordinal data.length q).symm ⟨i,hi⟩).elim (fun k => dataRow owner data[k.val]) (sharedRow blocks K h D group)
  else ⟨0,0,0,0⟩

variable (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
variable (D : LengthDeclaration a q) (group : Fin q → Fin (R+1))

private theorem atOrdinal (e : Fin data.length ⊕ Symbols q) :
    combinedRow data owner blocks K h D group (ordinal data.length q e).val =
      e.elim (fun i => dataRow owner data[i.val]) (sharedRow blocks K h D group) := by
  simp only [combinedRow,dite_eq_left (ordinal data.length q e).isLt,Fin.eta,Equiv.symm_apply_apply]

/-- At a populated prefix position the semantic table reads its actual data row. -/
theorem data_at (i : Fin data.length) :
    combinedRow data owner blocks K h D group i.val = dataRow owner data[i.val] :=
  atOrdinal data owner blocks K h D group (.inl i)

/-- At a native shared suffix position the semantic table reads exactly that symbol pair. -/
theorem shared_at (g : SharedRows.Layout) (count : g.dataCount = data.length) (p : Symbols q) :
    combinedRow data owner blocks K h D group (g.rowIndex p.val.1 p.val.2) = sharedRow blocks K h D group p := by
  rw [SharedRows.Layout.rowIndex,count,← ordinal_shared data.length p]
  exact atOrdinal data owner blocks K h D group (.inr p)

/-- The native scheduler's total width consists exactly of the populated data
widths and one reserved list per strict symbol pair, including co-owned rows. -/
theorem sum_width :
    (∑ i ∈ Finset.range (data.length+q.choose 2), (combinedRow data owner blocks K h D group i).width) =
      (∑ i : Fin data.length, data[i.val].width) + ∑ p : Symbols q, SharedRows.reserved blocks K h D p := by
  let f (e : Fin data.length ⊕ Symbols q) :=
    (e.elim (fun i => dataRow owner data[i.val]) (sharedRow blocks K h D group)).width
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ e, f e := ((ordinal data.length q).sum_comp _).symm.trans
      (Finset.sum_congr rfl fun e _ => congrArg TableRow.width (atOrdinal data owner blocks K h D group e))
    _ = _ := Fintype.sum_sum_type f

/-- The complete post-state of the data writer and appended shared writer has all
four common scheduler columns, including their exact physical widths. -/
theorem recordsMatch_of_writers {w : ℕ} (tab : TableLayout) (g : SharedRows.Layout) (emit : DataWriter.Layout)
    (pub : Arg → Word w) (m : Memory w) (before : ℕ → ℕ)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : SymbolFrame g (readings (DataWriter.publish emit pub m)) blocks K h D group)
    (frameBase : g.frame = (pub 0).val) (output : g.records = emit.output) (sched : tab.records = emit.output)
    (count : g.dataCount = emit.count) (dataCount : data.length = emit.count)
    (total : tab.count = g.dataCount+g.groups.choose 2)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    (raw : ∀ i : Fin data.length, DataWriter.demandAt (readings m) (emit.input+i.val*7) = data[i.val])
    (fitted : ∀ i : Fin data.length, ∀ x ∈ DataWriter.record emit (readings m) data[i.val], x < 2^w)
    (owners : ∀ i : Fin data.length, readings m (emit.owners+data[i.val].cell*2) = (owner data[i.val].cell).val) :
    tab.recordsMatch (combinedRow data owner blocks K h D group) before := by
  have gCount := count.trans dataCount.symm
  have size : tab.count = data.length+q.choose 2 := by rw [total,gCount,frame.groups]
  intro k hk
  let ord : Fin (data.length+q.choose 2) := ⟨k,size ▸ hk⟩
  obtain ⟨key,keyEq⟩ := (ordinal data.length q).surjective ord
  have ind : (ordinal data.length q key).val = k := congrArg Fin.val keyEq
  cases key with
  | inl i =>
    change i.val = k at ind
    subst k
    rw [data_at]
    have field (j : Fin 7) := DataWriter.retained_record emit pub m shared frameBase output count sep
      (dataCount ▸ i.isLt) (raw i) (fitted i) j
    simp only [sched,Nat.mul_comm 7 i.val,Nat.add_comm (i.val*7) emit.output]
    refine ⟨?_,?_,?_,?_⟩
    · simpa [DataWriter.record,dataRow] using field 0
    · exact field 1
    · exact (field 2).trans (owners i)
    · exact field 3
  | inr p =>
    have ki : g.rowIndex p.val.1 p.val.2 = k := by rw [SharedRows.Layout.rowIndex,gCount,← ordinal_shared]; exact ind
    rw [← ki]
    rw [shared_at data owner blocks K h D group g gCount p]
    have field (j : Fin 7) := shared.rows p.val.2.val (frame.groups ▸ p.val.2.isLt) p.val.1.val p.property j
    have addr : 7*g.rowIndex p.val.1 p.val.2+tab.records = g.address (g.rowIndex p.val.1 p.val.2) := by
      rw [SharedRows.Layout.address,sched,output,Nat.add_comm]
    simp only [addr]
    refine ⟨?_,?_,?_,?_⟩
    · simpa [SharedRows.Layout.row,sharedRow] using field 0
    · exact (field 1).trans (frame.owners p.val.1)
    · exact (field 2).trans (frame.owners p.val.2)
    · exact (field 3).trans (frame.toDeclarationFields.width p)

/-- Valid source teams and the bound on the two physical volume sums furnish the
native scheduler's full `RowsFit` property. -/
theorem rowsFit {w : ℕ} (tab : TableLayout) (total : tab.count = data.length+q.choose 2)
    (teams : R+1 = tab.teams) (senders : ∀ i : Fin data.length, data[i.val].team < R+1)
    (room : (∑ i : Fin data.length, data[i.val].width) + (∑ p : Symbols q, SharedRows.reserved blocks K h D p) < 2^w) :
    tab.RowsFit w (combinedRow data owner blocks K h D group) := by
  constructor
  · intro k hk
    obtain ⟨key,keyEq⟩ := (ordinal data.length q).surjective (⟨k,total ▸ hk⟩ : Fin (data.length+q.choose 2))
    have hv : (ordinal data.length q key).val = k := congrArg Fin.val keyEq
    rw [← hv,atOrdinal]
    cases key with
    | inl i => exact ⟨by change 1 < 2; decide,teams ▸ senders i,teams ▸ (owner data[i.val].cell).isLt⟩
    | inr p => exact ⟨by change 0 < 2; decide,teams ▸ (group p.val.1).isLt,teams ▸ (group p.val.2).isLt⟩
  · rwa [total,sum_width]

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteWrittenVolume
section
/-! # Bounds for the physical routing table

Every populated demand originates on one of the actual teams. The budget check
bounds the sum of the physical widths of those demands and of the strict shared
lists because the histogram counts each demand once and each shared list twice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical GroupWeights RoutingISA RoutingISA.Transmission TeamContraction Packing.Directory

/-- A populated private row comes from an occupied block of the reserved processor tails.
A live row comes from the enumerated team in its candidate index. -/
theorem populated_sender (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (processors : 0 < d.processors) (fields : 0 < d.fields)
    (storage : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (r : Row) (populated : r ∈ d.directory pp lp) : r.team < d.teams := by
  obtain ⟨i,hi,rfl,pos⟩ := (d.mem_directory_iff pp lp r).mp populated
  by_cases branch : i < 2*d.entries
  · simp only [Packing.Directory.Layout.row,ite_eq_left branch] at pos ⊢
    let start := (i/2)*d.description
    let proc := start/(d.literal/2)+i%2
    let part := slice start d.description (d.literal/2) (i%2)
    change 0 < part.2 at pos
    have bit := (mem_slice_iff start d.description (d.literal/2) (i%2) part.1).mp
      (show part.1 ≤ part.1 ∧ part.1 < part.1+part.2 by omega)
    have entry : i/2 < d.entries := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by omega)
    have high : start+d.description ≤ d.entries*d.description := by
      rw [show start+d.description = (i/2+1)*d.description by simp [start,Nat.add_mul]]
      exact Nat.mul_le_mul_right _ entry
    have lt : proc*(d.literal/2) < d.teams*d.processors*(d.literal/2) :=
      lt_of_le_of_lt bit.2.2.1 (lt_of_lt_of_le bit.2.1 (high.trans storage))
    exact (Nat.div_lt_iff_lt_mul processors).mpr (Nat.lt_of_mul_lt_mul_right lt)
  · simp only [Packing.Directory.Layout.row,ite_eq_right branch,Packing.Directory.Layout.liveRow] at ⊢
    apply (Nat.div_lt_iff_lt_mul processors).mpr
    apply (Nat.div_lt_iff_lt_mul fields).mpr
    apply (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ (d.literal/d.block+1))).mpr
    change i < 2*d.entries + d.teams*d.processors*d.fields*(d.literal/d.block+2) at hi
    change i-2*d.entries < d.teams*d.processors*d.fields*(d.literal/d.block+2)
    omega

/-- The aggregate group histogram dominates the scheduler's unscaled sum of widths.
This remains true for shared lists whose two symbol owners are the same team. -/
theorem widths_le_weights {A : Type*} [Fintype A] {l : GroupWeights.Layout} {mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {width : A → ℕ} (image : PhysicalImage l mem blocks b K h D label recv width) :
    (∑ i, width i) + (∑ p, SharedRows.reserved blocks K h D p) ≤
      ∑ i ∈ Finset.range l.groups, l.weight mem i := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hist := Finset.sum_le_sum (s := Finset.univ) (f := fun s : Fin l.groups =>
    SharedRows.incident blocks K h D s + SharedRows.dataAt (label ∘ recv) width D.1 s)
    (g := fun s => l.weight mem s.val) (fun s _ => by
      rw [image.weight_eq_groupWords s,SharedRows.groupWords,dite_eq_left s.isLt,TeamNative.scaledWeight]
      simp only [Fin.eta]
      omega)
  rw [Finset.sum_add_distrib,SharedRows.sum_incident,SharedRows.sum_dataAt] at hist
  omega

/-- The native aggregate guard provides word room for the scheduler's exact
width sum at the returned team schedule. -/
theorem widths_fit_of_guard {A : Type*} [Fintype A] {l : GroupWeights.Layout} {t : TeamNative.Layout}
    {orig mem : ℕ → ℕ} {n blocks b K h w X : ℕ} {D : LengthDeclaration n l.groups}
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}
    (image : PhysicalImage l orig blocks b K h D label recv width)
    (schedule : ScheduleResult l t orig mem) (guard : (TeamBudget.Layout.mk (t.r+1) X t.totals).Passes mem)
    (room : (TeamBudget.Layout.mk (t.r+1) X t.totals).totalLimit < 2^w) :
    (∑ i, width i) + (∑ p, SharedRows.reserved blocks K h D p) < 2^w :=
  lt_of_le_of_lt ((widths_le_weights image).trans ((schedule.passes_iff X).mp guard).2) room

/-- The allocated word envelope for the native budget test includes its aggregate cap. -/
theorem budgetLimit_fit {budget : TeamBudget.Layout} {frame w : ℕ} (fit : budget.Fits frame w) :
    budget.totalLimit < 2^w :=
  lt_of_le_of_lt (Nat.div_le_self _ _) fit.allScaled

/-- Match the width sum of the semantic prefix to the physical group inventory,
at the actual published seven-word demand directory. -/
theorem published_width_sum {w : ℕ} (dir : LabelIndex.Layout) (m : VPVNP.BurstRAM.Memory w)
    (data : List Row) (head : ℕ) (count : dir.deliveryCount = data.length)
    (before : head+9 < dir.deliveries)
    (fits : ∀ i : Fin data.length, ∀ a ∈ data[i.val].words, a < 2^w) :
    (∑ i : Fin data.length, data[i.val].width) = ∑ j : Fin dir.deliveryCount,
      (LabelIndex.deliveryAt dir (readings (ISA.publish m head dir.deliveries data)) j.val).2 := by
  rw [Packing.CableTriples.published_deliveryWidth_eq dir m data head count before fits]
  conv_rhs => rw [← List.ofFn_get data,List.map_ofFn,List.sum_ofFn]
  rfl

/-- A genuine populated directory and checked physical group histogram furnish all
label and aggregate bounds consumed by the native router. -/
theorem rowsFit_of_schedule {l : GroupWeights.Layout} {t : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h w X : ℕ} {D : LengthDeclaration n l.groups}
    (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (processors : 0 < d.processors) (fields : 0 < d.fields)
    (storage : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (owners : ℕ → Fin (t.r+1)) (group : Fin l.groups → Fin (t.r+1))
    {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {width : A → ℕ}
    (image : PhysicalImage l orig blocks b K h D label recv width)
    (schedule : ScheduleResult l t orig mem) (guard : (TeamBudget.Layout.mk (t.r+1) X t.totals).Passes mem)
    (room : (TeamBudget.Layout.mk (t.r+1) X t.totals).totalLimit < 2^w)
    (volume : (∑ i : Fin (d.directory pp lp).length, (d.directory pp lp)[i.val].width) = ∑ a, width a)
    (tab : TableLayout) (count : tab.count = (d.directory pp lp).length+l.groups.choose 2)
    (teams : t.r+1 = tab.teams) (sources : d.teams = t.r+1) :
    tab.RowsFit w (combinedRow (d.directory pp lp) owners blocks K h D group) := by
  apply rowsFit _ _ _ _ _ _ _ tab count teams
  · intro i
    rw [← sources]
    exact populated_sender d pp lp processors fields storage _ (List.getElem_mem i.isLt)
  · rw [volume]
    exact widths_fit_of_guard image schedule guard room

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI
end
