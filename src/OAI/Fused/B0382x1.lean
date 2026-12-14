-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0382x0
import OAI.Fused.B0368x2
import OAI.Fused.B0250

-- SOURCE OAI.Computability.BorderVNP.CubeScatterCoownedTape
section
/-! # The local transmission tape determined by the four public descriptor fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open private sharedHere_fields from OAI.Fused.B0382x0

/-- List the assigned bits of each shared row whose two endpoints are the current team,
in native row order and then in increasing offset order. -/
def coownedStream {N : ℕ} (tab : TableLayout) (row : ℕ → TableRow) (u : Fin N)
    (bits : ℕ → ℕ → Bool) : List Bool :=
  (List.range tab.count).flatMap fun i =>
    if (row i).kind=0 ∧ (row i).first=u.val ∧ (row i).second=u.val then
      List.ofFn (fun j : Fin (row i).width => bits i j.val)
    else []

private theorem sharedHere_iff {w : ℕ} (r : Range w) (self : Word w) :
    r.selected self = some (some .sharedHere) ↔ r.kind = 0 ∧ self = r.teamA ∧ r.teamA = r.teamB := by
  refine ⟨sharedHere_fields,?_⟩
  rintro ⟨tag,localTeam,same⟩
  simp [Range.selected,Range.bank,decision,Decision.role,tag,localTeam,same]

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}

/-- In any returned delivery, the complete local word for an assignment agrees with the
layout-defined stream. It depends only on the public record columns and the assigned bits. -/
theorem ReturnedDelivery.tableChoiceBits_eq_coownedStream
    (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins)
    (u : Fin (R+1)) (bits : ℕ → ℕ → Bool) :
    tableChoiceBits (H u).rows (H u).team bits (H u).count = coownedStream f.table f.row u bits := by
  let take (i : ℕ) := if (f.row i).kind=0 ∧ (f.row i).first=u.val ∧ (f.row i).second=u.val then
      List.ofFn (fun j : Fin (f.row i).width => bits i j.val) else []
  have atRow (i : ℕ) (hi : i < f.table.count) : ((H u).rows i).choiceBits (H u).team (bits i) = take i := by
    obtain ⟨tag,first,second,len,_⟩ := tableRange_fields (f.image u) f.allocated (f.records u) hi
    rw [← f.ranges u] at tag first second len
    have here := (f.bank u).team
    have sel : ((H u).rows i).selected (H u).team = some (some .sharedHere) ↔
        (f.row i).kind = 0 ∧ (f.row i).first = u.val ∧ (f.row i).second = u.val := by
      rw [sharedHere_iff]
      simp only [Fin.ext_iff,Fin.val_zero,tag,here,first,second]
      omega
    by_cases localPair : (f.row i).kind=0 ∧ (f.row i).first=u.val ∧ (f.row i).second=u.val
    · simp only [Range.choiceBits,sel.mpr localPair,ite_true,take,localPair]
      exact congrArg (fun z => List.ofFn (fun j : Fin z => bits i j.val)) len
    · simp only [Range.choiceBits,sel.not.mpr localPair,ite_false,take,localPair]
  have earlier (k : ℕ) (hk : k ≤ f.table.count) :
      tableChoiceBits (H u).rows (H u).team bits k = (List.range k).flatMap take := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [tableChoiceBits,List.range_succ,List.flatMap_append,ih (by omega),atRow k hk]
      simp
  rw [f.fullCount]
  exact earlier _ le_rfl

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionFiber
section
/-! # Multiplicity one for the physical transmission of a cube term

The family of local tapes depends only on the original public record columns
and the prescribed cube words. Its complete physical exterior is constructed
from the forced data, the common header and those same cube words. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
variable {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}
variable {a q blocks K h : ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

/-- Exterior assignment of a term carrying the given full binary header and
the original compact data and shared rows of its public schedule. -/
noncomputable def cubeExterior (G : Wiring R r t d link inner n Edge) (L : WireLayout (R+1) r link)
    (tab : TableLayout) (row : ℕ → TableRow) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (guess : Fin (R+1) → ℕ → Bool) (g : SharedRows.Layout) (raw : Symbols q → List Bool)
    (header : List Bool) (length : header.length = L.header) : Exterior R r link → Bool :=
  JointHeader.exterior L header length (tab.recordPayload row (G.assignedRows guess D pp lp
    (fun i => assignedShared g raw i.val)))

/-- Exactly one family of full native route returns carries the term's prescribed
local tapes. This is a statement on genuine returning event histories from each
team's populated input RAM. It permits arbitrary co-ownership and zero-width
rows and imposes no additional exterior check on the given canonical input. -/
theorem unique_assigned_routes (header : List Bool) (len : header.length = L.header)
    (raw : Symbols q → List Bool) (lengths : ∀ p, (raw p).length = SharedRows.reserved blocks K h decl p)
    (input : SharedRoutePrepared G pin (cubeExterior G L tab row D pp lp guess g raw header len) L D pp lp
      owner origin stride tab row pub before dst ib hb sb guess)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)
    (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) (fixed : Block (R+1)) :
    ∃! z : ∀ u, Returns route (pub u) (mac u) (regs u) (before u),
      ∀ u, (z u).val.1.flatMap TeamRAM.Event.choices = coownedStream tab row u (assignedShared g raw) := by
  let pay := tab.recordPayload (N := R+1) row (G.assignedRows guess D pp lp fun i => assignedShared g raw i.val)
  let ext := cubeExterior G L tab row D pp lp guess g raw header len
  have checked := (JointHeader.exterior_unique L fixed header len (fun _ _ _ => false) pay ext).mpr rfl
  obtain ⟨z,H,f,ft,fr,_,_,all⟩ := input.realize mac regs emitted fitted records count dataCount room frame raw lengths checked
  have tape (u : Fin (R+1)) : (z u).val.1.flatMap TeamRAM.Event.choices = coownedStream tab row u (assignedShared g raw) :=
    (all u).2.1.trans ((f.tableChoiceBits_eq_coownedStream u _).trans (by rw [ft,fr]))
  refine ⟨z,tape,?_⟩
  intro alt same
  funext u
  exact (all u).2.2.1 (alt u) ((same u).trans (tape u).symm)

/-- Every family of actual returned header copies and routes yields precisely
its layout-defined local tapes and canonical exterior, so the two sides of the
multiplicity statement name exactly the same assignment. -/
theorem recovered_route_fiber {ext : Exterior R r link → Bool}
    (input : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (header : ReturnedHeaders G pin ext L w) (fixed : Block (R+1))
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)
    (z : ∀ u, Returns route (pub u) (mac u) (regs u) (before u))
    (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) :
    ∃ (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H (fun u => G.pinLayout u (ib u) (hb u) (sb u))),
      f.table = tab ∧ f.row = row ∧ SharedWriters f g src ∧
      ext = cubeExterior G L tab row D pp lp guess g (f.receivedRows g group) (JointHeader.observed L ext fixed)
        (JointHeader.observed_length ..) ∧ ∀ u, (H u).history.val.2 = (z u).val.2 ∧
        JointHeader.FlatAt (header.returned u).val.2.2 (header.dest u) (JointHeader.observed L ext fixed) ∧
        (z u).val.1.flatMap TeamRAM.Event.choices = coownedStream tab row u (assignedShared g (f.receivedRows g group)) := by
  obtain ⟨H,f,ft,fr,writer,he,all⟩ := input.recover header fixed mac regs z emitted fitted records count dataCount room frame
  let raw := f.receivedRows g group
  have target : ext = cubeExterior G L f.table f.row D pp lp guess g raw (JointHeader.observed L ext fixed)
      (JointHeader.observed_length ..) := he
  rw [ft,fr] at target
  refine ⟨H,f,ft,fr,writer,target,?_⟩
  intro u
  exact ⟨(all u).1,(all u).2.1,(all u).2.2.trans ((f.tableChoiceBits_eq_coownedStream u _).trans (by rw [ft,fr]))⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepRouteFiber
section
/-! # The joint route fiber on an actual observed exterior

Read every shared row from the lower symbol's physical destination bank. On
the observed exterior, these row words index all and only the simultaneous
returns of the native route, including slots whose two owners coincide.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
    {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ} {guess : Fin (R+1) → ℕ → Bool}
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {a q blocks K h : ℕ}
    {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)

variable (input : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (header : ReturnedHeaders G pin ext L w) (fixed : Block (R+1))
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)

private abbrev JointRoutes := ∀ u : Fin (R+1), Returns route (pub u) (mac u) (regs u) (before u)
local notation "Routes" => JointRoutes (pub := pub) (before := before) mac regs

/-- Physical decoder of all the shared words from the actual returned states. -/
def readRouteRows (row : ℕ → TableRow) (g : SharedRows.Layout) (group : Fin q → Fin (R+1))
    (mem : Fin (R+1) → Memory w) (p : Symbols q) : List Bool :=
  receivedWord (mem (group p.val.1)) (g.view p.val.1 p.val.2) (row (sharedIndex g p)).width

private theorem readback {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins) (z : Routes)
    (fr : f.row = row) (returned : ∀ u, (H u).history.val.2 = (z u).val.2) :
    f.receivedRows g group = readRouteRows row g group (fun u => (z u).val.2.2) := by
  funext p
  simp only [ReturnedDelivery.receivedRows,readRouteRows,sharedIndex,fr,
    show (H (group p.val.1)).history.val.2.2 = (z (group p.val.1)).val.2.2 from congrArg Prod.snd (returned _)]

variable (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)

include input emitted fitted records count dataCount room frame in
private theorem returned_stream (z : Routes) (sched : Fin (R+1) → Memory w)
    (scheduled : ∀ u, ∃ log t, Runs (pub u) (mac u) scheduleTable (regs u) (before u) log t (sched u)) :
    ∀ u, (z u).val.1.flatMap TeamRAM.Event.choices =
      tableChoiceBits (tableRange tab (sched u)) (directoryFrame (pub u) (sched u) 0)
        (assignedShared g (readRouteRows row g group (fun v => (z v).val.2.2))) tab.count := by
  obtain ⟨H,f,ft,fr,fb,real⟩ := exists_delivery_of_routes tab row pub mac regs before _ z input.allocated input.ordered
    input.rowFit input.teams input.widths input.base input.fields input.records dst ib hb sb input.frame input.fit
    input.capacity input.physical input.inputBefore input.written
  have writer : SharedWriters f g src := ⟨fun u => fb ▸ emitted u,fitted,ft ▸ records,ft ▸ count,room⟩
  have reads := readback (g := g) (group := group) mac regs f z fr (fun u => (real u).1)
  intro u
  obtain ⟨es,bank,run⟩ := (real u).2.2.2.2.2.2.1
  obtain ⟨fs,bank',run'⟩ := scheduled u
  have mem := (run.unique_of_deterministic (by decide) run').2.2
  have tape := (real u).2.1.symm.trans (writer.recovered_local_tape frame dataCount u)
  simpa only [reads,TeamHistory.team,(real u).2.2.2.1,(real u).2.2.2.2.1,mem,
    f.fullCount u,ft] using tape

/-- The free row words must fit their declared lengths and place the exact observed
exterior, with all source deliveries, relay copies and padding bits. -/
def RouteWords (raw : Symbols q → List Bool) : Prop :=
  (∀ p, (raw p).length = SharedRows.reserved blocks K h decl p) ∧
    ext = JointHeader.exterior L (JointHeader.observed L ext fixed) (JointHeader.observed_length ..)
      (tab.recordPayload row (G.assignedRows guess D pp lp (fun i => assignedShared g raw i.val)))

set_option maxRecDepth 10000 in
include input header emitted fitted records count dataCount room frame in
/-- An explicit bijection on the full joint native route domain. Its forward
map reads physical destination banks. Its inverse replays every local slot of
each prescribed raw word on its real word-RAM input. -/
noncomputable def SharedRoutePrepared.routeWordsEquiv :
    Routes ≃ {raw : Symbols q → List Bool //
      RouteWords (G := G) (ext := ext) (L := L) (D := D) (pp := pp) (lp := lp) (guess := guess)
        (tab := tab) (row := row) (g := g) (blocks := blocks) (K := K) (h := h) (decl := decl) fixed raw} := by
  let read (z : Routes) := readRouteRows row g group (fun v => (z v).val.2.2)
  have passed (z : Routes) : RouteWords (G := G) (ext := ext) (L := L) (D := D) (pp := pp) (lp := lp)
      (guess := guess) (tab := tab) (row := row) (g := g) (blocks := blocks) (K := K) (h := h)
      (decl := decl) fixed (read z) := by
    obtain ⟨H,f,ft,fr,writer,physical,real⟩ := input.recover header fixed mac regs z emitted fitted records count dataCount room frame
    have rb := readback (g := g) (group := group) mac regs f z fr (fun u => (real u).1)
    refine ⟨fun p => ?_,?_⟩
    · rw [show read z = f.receivedRows g group from rb.symm]
      exact (writer.declaredRows frame p).2.2.1
    · unfold read
      let canonical (t : TableLayout) (rs : ℕ → TableRow) (raw : Symbols q → List Bool) :=
        JointHeader.exterior L (JointHeader.observed L ext fixed) (JointHeader.observed_length ..)
          (t.recordPayload rs (G.assignedRows guess D pp lp (fun i => assignedShared g raw i.val)))
      change ext = canonical f.table f.row (f.receivedRows g group) at physical
      change ext = canonical tab row _
      exact physical.trans (by rw [ft,fr,rb])
  refine Equiv.ofBijective (fun z => ⟨read z,passed z⟩) ⟨?_,?_⟩
  · intro x y eq
    have rx : read x = read y := congrArg Subtype.val eq
    choose es endBank sched runs _cost _rest _image using fun u =>
      scheduleTable_image (pub u) (mac u) (regs u) (before u) tab row input.allocated input.rowFit
        (input.base u) (input.fields u) (input.records u)
    have supplied (u : Fin (R+1)) : ∃ log t, Runs (pub u) (mac u) scheduleTable (regs u) (before u) log t (sched u) := ⟨es u,endBank u,runs u⟩
    have tx := returned_stream input mac regs emitted fitted records count dataCount room frame x sched supplied
    have ty := returned_stream input mac regs emitted fitted records count dataCount room frame y sched supplied
    funext u
    have same : (x u).val.1.flatMap TeamRAM.Event.choices = (y u).val.1.flatMap TeamRAM.Event.choices := by
      rw [tx,ty]
      exact congrArg (fun bs => tableChoiceBits _ _ (assignedShared g bs) _) rx
    obtain ⟨h1,h2,h3⟩ := DiagonalResidueRAM.unique_returns (c := route) (route.program_tag_native (by decide)) (x u).property (y u).property
      (tail := []) (tail' := []) (by simpa using same)
    exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
  · rintro ⟨raw,hlen,hext⟩
    let high (_ _ : Fin (R+1)) (_ : ℕ) := false
    have checks := (JointHeader.exterior_unique L fixed _ (JointHeader.observed_length ..) high _ ext).mpr hext
    obtain ⟨z,H,f,_ft,fr,_writer,rb,real⟩ := input.realize mac regs emitted fitted records count dataCount room frame raw hlen checks
    exact ⟨z,Subtype.ext ((readback (g := g) (group := group) mac regs f z fr (fun u => (real u).1)).symm.trans rb)⟩

/-- The decoder in the bijection reads exactly the actual returned destination words. -/
theorem SharedRoutePrepared.routeWordsEquiv_apply (z : Routes) :
    (input.routeWordsEquiv header fixed mac regs emitted fitted records count dataCount room frame z).val =
      readRouteRows row g group (fun u => (z u).val.2.2) := rfl

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveExteriorRoutes
section
/-! # Eliminating the entire physical exterior at a fixed positive source header

The common header occupies every unordered block. The incoming deliveries, relay
legs, co-owned route choices and unused zeros are then forced by the actual shared
row words. The equivalence retains these words even when a subsequent stage returns
field or signed value zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge) (L : WireLayout (R+1) r link)
variable (tab : TableLayout) (row : ℕ → TableRow) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
variable (guess : Fin (R+1) → ℕ → Bool) (g : SharedRows.Layout)
variable {axes groups blocks K h : ℕ} (decl : LengthDeclaration axes groups)
variable (fixed : Block (R+1)) (header : List Bool) (len : header.length = L.header)

/-- Exterior assignments on which every block carries the specified exact list. -/
abbrev HeaderExterior (L : WireLayout (R+1) r link) (header : List Bool) :=
  {ext : Exterior R r link → Bool // ∀ b, JointHeader.observed L ext b = header}

/-- The full list observed at every block of the constructed canonical exterior. -/
theorem observed_exterior (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) (b : Block (R+1)) :
    JointHeader.observed L (JointHeader.exterior L header len payload) b = header := by
  unfold JointHeader.observed
  rw [JointHeader.exterior_header]
  apply List.ext_getElem (by simp [len])
  intro j hj _
  simp only [List.getElem_ofFn,JointHeader.headerBits]

private theorem exterior_congr {xs ys : List Bool} {hx : xs.length = L.header} {hy : ys.length = L.header}
    (eq : xs=ys) (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) :
    JointHeader.exterior L xs hx payload = JointHeader.exterior L ys hy payload := by subst ys; rfl

set_option quotPrecheck false in
local notation "Raw" => {z : Symbols groups → List Bool // ∀ p, (z p).length = SharedRows.reserved blocks K h decl p}
set_option quotPrecheck false in
local notation "Admitted" x => {z : Symbols groups → List Bool // RouteWords (G:=G) (ext:=Subtype.val x) (L:=L)
  (D:=D) (pp:=pp) (lp:=lp) (guess:=guess) (tab:=tab) (row:=row) (g:=g) (blocks:=blocks) (K:=K) (h:=h) (decl:=decl) fixed z}

/-- Exactly one exterior can carry a fixed family of routed shared words. Summing
over all complete exteriors with this source header therefore introduces no factor. -/
noncomputable def exteriorRouteWordsEquiv (len : header.length = L.header) :
    (Σ x : HeaderExterior L header, Admitted x) ≃ Raw := by
  let payload := fun (z : Symbols groups → List Bool) => tab.recordPayload (N:=R+1) row
    (G.assignedRows guess D pp lp fun i => assignedShared g z i.val)
  let ext := fun z : Raw => JointHeader.exterior L header len (payload z.val)
  have common (z : Raw) : ∀ b, JointHeader.observed L (ext z) b = header :=
    observed_exterior L header len (payload z.val)
  let choose := fun z : Raw => (⟨ext z,common z⟩ : HeaderExterior L header)
  let embed (z : Raw) : Admitted (choose z) := by
    refine ⟨z.val,z.property,?_⟩
    change JointHeader.exterior L header len (payload z.val) = JointHeader.exterior L
      (JointHeader.observed L (ext z) fixed) _ (payload z.val)
    exact (exterior_congr L (common z fixed) (payload z.val)).symm
  refine { toFun := fun a => ⟨a.2.val,a.2.property.1⟩
           invFun := fun z => ⟨choose z,embed z⟩
           left_inv := ?_
           right_inv := fun _ => rfl }
  rintro ⟨x,z⟩
  have forced := z.property.2
  change x.val = JointHeader.exterior L (JointHeader.observed L x.val fixed) _ (payload z.val) at forced
  have same : choose ⟨z.val,z.property.1⟩ = x := Subtype.ext ((forced.trans (exterior_congr L (x.property fixed) (payload z.val))).symm)
  apply Sigma.ext same
  let raw : Raw := ⟨z.val,z.property.1⟩
  change HEq (embed raw) z
  apply (Subtype.heq_iff_coe_eq (a1:=embed raw) (a2:=z) ?_).mpr
  · rfl
  · intro word
    rw [show choose raw = x from same]

/-- The inverse constructs the entire literal shared assignment from the source
header and all scheduled data, including zero padding and both relay legs. -/
theorem exteriorRouteWordsEquiv_symm (z : Raw) :
    ((exteriorRouteWordsEquiv G L tab row D pp lp guess g decl fixed header len).symm z).1.val =
      cubeExterior G L tab row D pp lp guess g z.val header len := rfl

/-- A length-correct list of shared row words has the finite cardinality of the
specified binary positions, including empty rows. -/
@[instance_reducible] noncomputable def routeRowWordFintype : Fintype Raw := by
  let positions := (p : Symbols groups) → Fin (SharedRows.reserved blocks K h decl p) → Bool
  let e : Raw ≃ positions := {
    toFun := fun z p j => (z.val p)[j.val]'(j.isLt.trans_eq (z.property p).symm)
    invFun := fun z => ⟨fun p => List.ofFn (z p),fun _ => List.length_ofFn⟩
    left_inv := fun z => Subtype.ext (funext fun p => by
      apply List.ext_getElem (List.length_ofFn.trans (z.property p).symm)
      intro i _ _
      simp only [List.getElem_ofFn])
    right_inv := fun z => funext fun p => funext fun i => by simp only [List.getElem_ofFn] }
  exact Fintype.ofEquiv positions e.symm

/-- After the actual native programs are initialized on their own exterior, all
joint route traces at this header are indexed by the raw selector/crossing words.
The inverse is the real simultaneous native replay, including all co-owned choices. -/
noncomputable def exteriorNativeRoutesEquiv (len : header.length = L.header) {pin : Fin d → Bool} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {dst ib hb sb : Fin (R+1) → ℕ} {src : HeaderExterior L header → Fin (R+1) → ℕ → ℕ}
    {group : Fin groups → Fin (R+1)} {anchor : Fin (R+1)}
    (pub : HeaderExterior L header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8)
    (regs : HeaderExterior L header → Fin (R+1) → Bank w) (before : HeaderExterior L header → Fin (R+1) → Memory w)
    (initialized : ∀ x : HeaderExterior L header, SharedRoutePrepared G pin x.val L D pp lp owner origin stride tab row (pub x) (before x) dst ib hb sb guess)
    (copies : ∀ x : HeaderExterior L header, ReturnedHeaders G pin x.val L w) (emitted : ∀ x u, g.Emitted (src x u) (readings (before x u)))
    (fitted : ∀ x u, g.Fits w (src x u)) (records : tab.records = g.records)
    (count : tab.count = g.dataCount+g.groups.choose 2) (dataCount : (D.directory pp lp).length = g.dataCount)
    (room : g.banks+g.stride*g.groups^2 ≤ 2^w) (frame : ∀ x, SymbolFrame g (src x anchor) blocks K h decl group) :
    (Σ x : HeaderExterior L header, ∀ u, Returns route (pub x u) (mac x u) (regs x u) (before x u)) ≃ Raw :=
  (Equiv.sigmaCongrRight fun x => (initialized x).routeWordsEquiv (copies x) fixed (mac x) (regs x)
    (emitted x) (fitted x) records count dataCount room (frame x)).trans
    (exteriorRouteWordsEquiv G L tab row D pp lp guess g decl fixed header len)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedRouteState
section
/-! # The returned route's named records, frames and destination rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube Physical Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
    {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ}
    {guess : Fin (R+1) → ℕ → Bool}
    (input : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)
    (z : ∀ u, Returns route (pub u) (mac u) (regs u) (before u))
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}

include input in
/-- Keep the RAM, opcode library and register files of the very same
returning route when installing its delivered physical words. The row
decoder is evaluated on its actual destination memory. -/
theorem SharedRoutePrepared.ownedDelivery
    (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records=g.records) (count : tab.count=g.dataCount+g.groups.choose 2)
    (room : g.banks+g.stride*g.groups^2≤2^w) :
    ∃ (H : Fin (R+1) → TeamHistory w) (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H
        (fun u => G.pinLayout u (ib u) (hb u) (sb u))),
      f.table=tab ∧ f.row=row ∧ f.before=(fun u => readings (before u)) ∧ SharedWriters f g src ∧
      (∀ u, (H u).pub=pub u ∧ (H u).macros=mac u ∧ (H u).history.val.2=(z u).val.2) ∧
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (guess u) (H u).initial) ∧
      ∀ {a : ℕ} (group : Fin a → Fin (R+1)), f.receivedRows g group =
        readRouteRows row g group (fun u => (z u).val.2.2) := by
  obtain ⟨H,f,ft,fr,fb,real⟩ := exists_delivery_of_routes tab row pub mac regs before _ z
    input.allocated input.ordered input.rowFit input.teams input.widths input.base input.fields input.records
    dst ib hb sb input.frame input.fit input.capacity input.physical input.inputBefore input.written
  have writer : SharedWriters f g src :=
    ⟨fun u => fb ▸ emitted u,fitted,ft ▸ records,ft ▸ count,room⟩
  have pinned (u : Fin (R+1)) :
      Pins.SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (guess u) (H u).initial := by
    intro j hj
    change j < (G.pinLayout u (ib u) (hb u) (sb u)).count at hj
    have bound := input.subBefore u
    have same := (real u).2.2.1.before_records input.ordered (by omega : ib u+j < tab.records)
    exact (Fin.ext same).trans (input.substituted u j hj)
  refine ⟨H,f,ft,fr,fb,writer,fun u => ⟨(real u).2.2.2.2.1,(real u).2.2.2.2.2.1,(real u).1⟩,pinned,?_⟩
  intro a group
  funext i
  simp only [ReturnedDelivery.receivedRows,readRouteRows,sharedIndex,fr,
    show (H (group i.val.1)).history.val.2.2=(z (group i.val.1)).val.2.2 from congrArg Prod.snd (real _).1]

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCommonHeaderExtent
section
/-! # Common header positions across different scheduled relay widths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Diagonal.Layout Routing JointHeader

variable {R r link : ℕ} (L M : WireLayout (R+1) r link) (size : M.header=L.header)

include size

/-- The header is the literal prefix of each exterior block. Two schedules
may assign different lengths to both relay legs and still read the same
header from every physical exterior. -/
theorem observed_eq_of_header_length (ext : Exterior R r link → Bool) (b : Block (R+1)) :
    observed M ext b = observed L ext b := by
  apply List.ext_getElem (by simpa only [observed_length] using size)
  intro i hi hj
  let x : Fin M.header := ⟨i,hi.trans_eq (observed_length ..)⟩
  let y : Fin L.header := ⟨i,hj.trans_eq (observed_length ..)⟩
  have hp : M.position b (.inl x) = L.position b (.inl y) := Fin.ext rfl
  have same := congrArg (fun a : Fin (r*link) => ext (b,finProdFinEquiv.symm a)) hp
  exact (congrFun (observed_bits M ext b) x).trans (same.trans (congrFun (observed_bits L ext b) y).symm)

/-- Change the scheduled widths at a fixed physical header without touching
any of the raw wires, including wire bits outside the header. -/
def HeaderExterior.changeLayout (header : List Bool) : HeaderExterior L header ≃ HeaderExterior M header where
  toFun x := ⟨x.val,fun b => (observed_eq_of_header_length L M size x.val b).trans (x.property b)⟩
  invFun x := ⟨x.val,fun b => (observed_eq_of_header_length L M size x.val b).symm.trans (x.property b)⟩
  left_inv _ := rfl
  right_inv _ := rfl

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockFiniteIncidence
section
/-! # Endpoint widths in the finite field processor's actual routing scan

The native scan consumes even a co-located row. A data row can be charged to
its sender's literal allocation or its receiving group. Each shared row can be
charged to the owning group of an incident symbol.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.RouteRecords Transmission TeamContraction Finset Packing.Directory
open private atOrdinal from OAI.Fused.B0368x1

/-- Number of data or shared bits processed by a team in one scheduled row. -/
def endpointWidth (r : TableRow) (team : ℕ) := if r.first=team ∨ r.second=team then r.width else 0

set_option maxHeartbeats 900000 in
theorem endpointWidths_le {n q R : ℕ} (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
    (D : LengthDeclaration n q) (group : Fin q → Fin (R+1)) (recv : Fin data.length → Fin q)
    (matchOwner : ∀ i : Fin data.length, owner data[i.val].cell=group (recv i)) (u : Fin (R+1)) :
    (∑ i ∈ range (data.length+q.choose 2), endpointWidth (combinedRow data owner blocks K h D group i) u.val) ≤
      (data.map (fun r => if r.team=u.val then r.width else 0)).sum +
      ∑ x : Fin q, if group x=u then SharedRows.incident blocks K h D x+
        (∑ j : Fin data.length, if recv j=x then data[j.val].width else 0) else 0 := by
  let sent (j : Fin data.length) := if data[j.val].team=u.val then data[j.val].width else 0
  let received (j : Fin data.length) (x : Fin q) := if group x=u ∧ recv j=x then data[j.val].width else 0
  let shared (p : Symbols q) (x : Fin q) := if group x=u ∧ (x=p.val.1 ∨ x=p.val.2) then SharedRows.reserved blocks K h D p else 0
  have d (j : Fin data.length) : endpointWidth (dataRow owner data[j.val]) u.val ≤ sent j + ∑ x, received j x := by
    by_cases outgoing : data[j.val].team=u.val
    · simp [endpointWidth,dataRow,sent,outgoing]
    · by_cases incoming : group (recv j)=u
      · have here := single_le_sum (f:=received j) (fun _ _ => Nat.zero_le _) (mem_univ (recv j))
        simpa only [endpointWidth,dataRow,matchOwner,incoming,or_true,ite_true,sent,ite_eq_right outgoing,
          Nat.zero_add,received,true_and] using here
      · simp [endpointWidth,dataRow,matchOwner,Fin.val_inj,outgoing,incoming]
  have sh (p : Symbols q) : endpointWidth (sharedRow blocks K h D group p) u.val ≤ ∑ x, shared p x := by
    by_cases first : group p.val.1=u
    · have here := single_le_sum (f:=shared p) (fun _ _ => Nat.zero_le _) (mem_univ p.val.1)
      simpa [endpointWidth,sharedRow,first,shared] using here
    · by_cases second : group p.val.2=u
      · have here := single_le_sum (f:=shared p) (fun _ _ => Nat.zero_le _) (mem_univ p.val.2)
        simpa [endpointWidth,sharedRow,second,shared] using here
      · simp [endpointWidth,sharedRow,Fin.val_inj,first,second]
  let f (e : Fin data.length ⊕ Symbols q) := endpointWidth (e.elim (fun j => dataRow owner data[j.val]) (sharedRow blocks K h D group)) u.val
  have sends : (∑ j, sent j)=(data.map (fun r => if r.team=u.val then r.width else 0)).sum := by
    conv_rhs => rw [←List.ofFn_get data,List.map_ofFn,List.sum_ofFn]
    rfl
  rw [←Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ e, f e := ((ordinal data.length q).sum_comp _).symm.trans (sum_congr rfl (fun e _ =>
      congrArg (fun r => endpointWidth r u.val) (atOrdinal ..)))
    _ = _ := Fintype.sum_sum_type f
    _ ≤ (∑ j, (sent j+∑ x, received j x))+(∑ p, ∑ x, shared p x) :=
      Nat.add_le_add (sum_le_sum (fun j _ => d j)) (sum_le_sum (fun p _ => sh p))
    _ = _ := by
      rw [sum_add_distrib,sends,sum_comm (f:=received),sum_comm (f:=shared),Nat.add_assoc,←sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro x _
      by_cases own : group x=u <;> simp [shared,received,own,SharedRows.incident,Nat.add_comm]

/-- The genuine public routing table fits this team's outgoing literal quota
plus the shared and incoming volume allowed by the physical group budget. -/
theorem scheduled_endpointWidths {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}
    (schedule : GroupWeights.ScheduleResult l teams orig assigned)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv width)
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (order : Fin (dir.directory pp lp).length ≃ A)
    (sizes : ∀ j : Fin (dir.directory pp lp).length, (dir.directory pp lp)[j.val].width=width (order j))
    (owner : ℕ → Fin (teams.r+1)) (group : Fin l.groups → Fin (teams.r+1))
    (cells : ∀ j : Fin (dir.directory pp lp).length, owner (dir.directory pp lp)[j.val].cell=group (label (recv (order j)) D.1))
    (owners : ∀ x : Fin l.groups, assigned (teams.owners+x.val)=(group x).val)
    (procs : 0<dir.processors) (fields : 0<dir.fields) (block : 0<dir.block) (X : ℕ) (u : Fin (teams.r+1))
    (cap : TeamNative.unscale (assigned (teams.totals+u.val)) ≤ (X:ℚ)/256) :
    let data := dir.directory pp lp
    (∑ i ∈ range (data.length+l.groups.choose 2), endpointWidth (combinedRow data owner blocks K h D group i) u.val) ≤
      (dir.fields+1)*(dir.processors*dir.literal)+X/256 := by
  intro data
  apply (endpointWidths_le data owner blocks K h D group (fun j => label (recv (order j)) D.1) cells u).trans
  apply Nat.add_le_add (dir.populated_outgoing pp lp u.val procs fields block)
  simp_rw [incoming_compact data order label recv width sizes D.1]
  exact charge_le_teamLimit schedule image group owners u X cap

/-- Read back both endpoint numbers and the width of each row from the
concrete scheduler postimage passed to the finite transmission loop. -/
theorem returned_endpointWidths {R r lit k link inner n w : ℕ} {Edge : Type}
    {G : Wiring R r lit k link inner n Edge} {pin : Fin k → Bool} {ext : Exterior R r link → Bool}
    {L : Routing.WireLayout (R+1) r link} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {owner : ℕ → Fin (R+1)} {origin stride : ℕ} {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins) (u : Fin (R+1)) :
    (∑ i ∈ range f.table.count, ((H u).rows i).incident (H u).team)=
      ∑ i ∈ range f.table.count, endpointWidth (f.row i) u.val := by
  apply sum_congr rfl
  intro i hi
  obtain ⟨_,ha,hb,width,_⟩ := tableRange_fields (f.image u) f.allocated (f.records u) (mem_range.mp hi)
  rw [←f.ranges u] at ha hb width
  simp only [Range.incident,endpointWidth,←Fin.val_inj,(f.bank u).team,ha,hb,width,eq_comm]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end
