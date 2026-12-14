-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0126
import OAI.Fused.B0374x0
import OAI.Fused.W0054
import OAI.Fused.W0060
import OAI.Fused.W0062
import OAI.Fused.W0081
import OAI.Fused.W0048
import OAI.Computability.BorderVNP.PackedNativeDemandIntervals
import OAI.Fused.W0007
import OAI.Fused.W0110

-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
section
/-! # The pinned source report rows of each routed cube assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory

variable {D R bundles : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (ar : CubeArena.Layout) (N : Network D P bits) (cell : N.Site → Fin ar.cells)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (slot : LiveBit N cell ↪ Slot ar.n ar.header.d ar.header.blocks (ar.h*ar.b))
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin bundles → Fin ar.cells) (bodies : Fin bundles → ReportBundle)
    (supplied wires : ℕ → ℕ)

/-- Numeric owner of an original cell in the selected coordinate. The
report directory scans only its finite real cell range. -/
def routedOwnerWord (q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners) (c : ℕ) : ℕ :=
  if hc : c < ar.cells then (owners q.1 (label ⟨c,hc⟩ (chosen ar.b ar.s q.1))).val else 0

/-- The actual two-ended zero padding and the mathematical ordered cells
received by each team; all sampled report positions start at zero before
the native report choices are made. -/
noncomputable def routedSourceReports : SourceReports ar owners where
  pins := RoutedPins N cell owners slot
  layout _ := charts
  cells q u := sourceCells (charts u) home bodies u.val (routedOwnerWord ar owners label q)
    (fun c => ar.cellBank+c*ar.cellStride) supplied wires (fun _ _ _ => false)

/-- At every genuine cell the selection uses the declared coordinate of its
own labels and the owner of that coordinate on the actual routed selector. -/
theorem routedOwnerWord_at (q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners) (c : Fin ar.cells) :
    routedOwnerWord ar owners label q c.val=(owners q.1 (label c (chosen ar.b ar.s q.1))).val :=
  dite_eq_left c.isLt

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedOriginalOwnerWords
section
/-! # Original row ownership under a registered change of owner representation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory

/-- The owner word read at every address is determined by its selector,
cell label and owner function. This also covers addresses outside the real
cells when the two routed assignments have differently typed payloads. -/
theorem routedOwnerWord_of_original {a : CubeArena.Layout} {R : ℕ}
    {packetOwner residentOwner :
      (Packet a.n a.header.d a.header.blocks → Selector a.n a.K a.h) → Fin a.header.d → Fin (R+1)}
    {packetLabel residentLabel : Fin a.cells → Label (a.n+1) a.header.d}
    {packet : NativeAssignments.Routed (b:=a.b) (s:=a.s) packetOwner}
    {resident : NativeAssignments.Routed (b:=a.b) (s:=a.s) residentOwner}
    (ownerNames : packetOwner=residentOwner) (labelNames : packetLabel=residentLabel)
    (selector : packet.1=resident.1) :
    routedOwnerWord a packetOwner packetLabel packet=routedOwnerWord a residentOwner residentLabel resident := by
  subst residentOwner
  subst residentLabel
  funext c
  unfold routedOwnerWord
  rw [selector]

/-- Original host observations on the installed owner-word array apply to
the same physical cells when the registered packet uses those owner words. -/
theorem hostedAtOwnerWords {cells sites team : ℕ} {chart : ReportLayout}
    {home : Fin sites → Fin cells} {bundle : Fin sites → ReportBundle}
    {packet resident bank supply width : ℕ → ℕ} {digits : ℕ → Fin chart.gadgets → Fin chart.countWidth → Bool}
    {outcome : Fin sites → Prop}
    (served : ∀ j, (∃ c ∈ sourceCells chart home bundle team resident bank supply width digits,
      c.number=(home j).val) → outcome j) (same : packet=resident) :
    ∀ j, (∃ c ∈ sourceCells chart home bundle team packet bank supply width digits,
      c.number=(home j).val) → outcome j := by
  subst packet
  exact served

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedHostAtPacket
section
/-! # Original deliveries on cell rows selected by equal labels -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory

/-- Every delivered original on the observed owner rows is delivered for the
same routed selector in the issued packet's matching cell rows. -/
theorem hostedAtPacketLabel {a : CubeArena.Layout} {R sites team : ℕ}
    {owner : (Packet a.n a.header.d a.header.blocks → Selector a.n a.K a.h) → Fin a.header.d → Fin (R+1)}
    {resident packet : Fin a.cells → Label (a.n+1) a.header.d}
    {q : NativeAssignments.Routed (b:=a.b) (s:=a.s) owner} {chart : ReportLayout}
    {home : Fin sites → Fin a.cells} {bundle : Fin sites → ReportBundle}
    {bank supplied widths : ℕ → ℕ} {digits : ℕ → Fin chart.gadgets → Fin chart.countWidth → Bool}
    {result : Fin sites → Prop}
    (physical : ∀ j : Fin sites,
      (∃ c ∈ sourceCells chart home bundle team (routedOwnerWord a owner resident q) bank supplied widths digits,
        c.number=(home j).val) → result j)
    (names : packet=resident) :
    ∀ j : Fin sites,
      (∃ c ∈ sourceCells chart home bundle team (routedOwnerWord a owner packet q) bank supplied widths digits,
        c.number=(home j).val) → result j := by
  subst packet
  exact physical

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedReceivingOwner
section
/-! # The signed packet's chosen receiver at the native group RAM

For every true selector tuple, the published cable and delivery table drives
the actual conditional-mean label pass. The selected coordinate and all stored
row lengths are taken from the same broadcast. The numeric team at a cell is
then exactly the owner used by its routed signed report, including empty rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open CubeHeaderInstall CubeArena TeamContraction TeamContraction.JointHeader LocalRow Transmission
open VPVNP.BurstRAM
open private loads_congr from OAI.Fused.B0299x2
open private canonicalRead from OAI.Fused.W0039
open private actualMinimum from OAI.Fused.W0062
open scoped Classical

variable {D w R : ℕ} {P A : Type} [Fintype A] {bits : P → ℕ} (N : Network D P bits)
    (ar : CubeArena.Layout) (cell : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (size : A → ℕ)
    {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pub : Arg → Word w} {base : ℕ}
    {slotted : Memory w} (f : BroadcastFrame) (old : Fin 81 → Word w)
    (fresh gates outputs width off ell controls : ℕ) (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (raw : Broadcast ar.n ar.header.d ar.header.cap)
local notation3 (prettyPrint := false) "mem" => Packing.Directory.ISA.publish slotted (pub 0).val base (D₀.directory pp lp)
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation3 (prettyPrint := false) "dir" => LabelIndex.layout frame (readings mem)
variable (room : PinnedRawInput (ar := ar) (D := D₀) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
    f old fresh gates outputs width off ell controls G claims pad raw R X)
local notation3 (prettyPrint := false) "number" => finCongr room.cells.symm
local notation3 (prettyPrint := false) "labels" =>
  meanPackedLabel N cell recv size ((List.finRange (dir).cells).map (number).symm) ar.n ar.header.d
    ((Nat.succ_pos 1).trans_le room.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R ar.b ar.s labels recv size

set_option maxHeartbeats 900000 in
/-- Every receiving cell's physical least-loaded team agrees with the exact signed
source report for the same true routed assignment. The label directory need only
give a placement of the genuine network rows, so unused slots are permitted. -/
theorem pinned_routed_owner_word
    (edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount) (dataOrd : A ↪ Fin (dir).deliveryCount)
    (traffic : RowPlacement (networkRows N cell recv size) (fromTables dir (readings mem) room.labels.endpoints)
      number (edgeOrd.sumMap dataOrd))
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg mem)
    (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owns)
    (spells : (show ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s by
      rw [room.geometry]; rfl) ▸ raw = broadcast ar.b ar.s q.1) :
    let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) raw.1)
    let input := powerHeaderImage ar f.dst (readings z.val.2.2)
    ∀ c : Fin ar.cells, (ar.receivingOwner frame axis R input c.val).val =
      routedOwnerWord ar owns labels q c.val := by
  intro axis input c
  have pos : 0 < ar.header.d := (by decide : 0 < 2).trans_le room.alphabet
  have cap : ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s := by rw [room.geometry]; rfl
  have valid := (actualMinimum q.1 raw cap spells).1
  obtain ⟨ix,counts⟩ := canonicalRead q.1 raw cap spells
  have axisEq : axis = chosen ar.b ar.s q.1 := by
    apply Fin.ext
    exact (Nat.mod_eq_of_lt valid.1).trans ix
  obtain ⟨_,_,out,first,_,_,_,decoded⟩ := labelBoot_pinned pub f ar old fresh gates outputs width off ell
    mac reg mem G claims pad raw room.boot room.geometry room.frameSpace room.copied pos room.blocks
    room.bank room.arena room.labels
  obtain rfl : out=z.val.2.2 := (first.unique_of_deterministic (by decide) z.property).2.2
  obtain ⟨_,endRegs,endMem,_,_,read⟩ := decoded.complete valid
  have alphabetFit : ar.alphabet < 2^w := by
    have big : ar.alphabet ≤ ar.alphabet^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos pos _)
    have h := room.arena
    obtain ⟨_,_,_,_,_,_,_,_⟩ := ar.writer_order
    omega
  let wl := weightLayout ar frame axis.val
  have image := groupImage_pinned pub mac f ar old fresh G.length gates outputs width off ell reg mem room.boot
    z.property room.labels room.arena alphabetFit room.cells pos axis raw (.ofWords endRegs endMem) read
  let decl : LengthDeclaration ar.n ar.header.d := (axis,fun p j => readCode (ar.header.cap+1) (raw.2 p j))
  have weights (j : Fin ar.header.d) :
      wl.weight input j.val = declarationWeight ar.header.blocks ar.b ar.K ar.h decl labels recv size j.val := by
    rw [image.weight_eq j]
    simp only [declarationWeight,dite_eq_left j.isLt,Fin.eta]
    apply congrArg (fun v => TeamNative.scaledWeight (incidentWidth ar.header.blocks ar.K ar.h decl j) v
      (groupRaw (ar.header.blocks*(ar.h*ar.b)) axis j))
    exact directory_incoming_eq N cell recv size number traffic (l := wl) room.cells.symm pos axis j
  have lab : directoryLabel (l := wl) («dir» := dir) (before := readings mem) room.cells.symm pos
      room.labels.endpoints ar.n c = labels c := by
    exact decoded_tableCodes N cell recv size dir (readings mem) room.labels.endpoints number traffic ar.n ar.header.d pos c
  have symbol : wl.symbol input c.val = (labels c axis).val :=
    (image.symbol_eq c).trans (congrArg (fun a : Label (ar.n+1) ar.header.d => (a axis).val) lab)
  have eqDecl : decl = Scatter.Assignment.Routed.trueDeclaration ar.b ar.s q.1 := Prod.ext axisEq counts
  rw [routedOwnerWord_at]
  change (TeamNative.owner R (wl.weight input) (wl.symbol input c.val)).val = _
  rw [symbol,show (labels c axis).val = (labels c (chosen ar.b ar.s q.1)).val by rw [axisEq]]
  apply congrArg Fin.val
  apply congrArg firstMinimum
  apply loads_congr
  intro j hj
  exact (weights ⟨j,hj.trans (labels c (chosen ar.b ar.s q.1)).isLt⟩).trans
    (congrArg (fun z => declarationWeight ar.header.blocks ar.b ar.K ar.h z labels recv size j) eqDecl)

/-- The caller can choose the label and the routed selector before any processor
returns. Its cell ordering is the fixed canonical enumeration of the original
network's cells. Only the physical row placement depends on the returned RAM. -/
theorem pinned_static_owner_word
    (edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount) (dataOrd : A ↪ Fin (dir).deliveryCount)
    (traffic : RowPlacement (networkRows N cell recv size) (fromTables dir (readings mem) room.labels.endpoints)
      number (edgeOrd.sumMap dataOrd))
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg mem)
    (positive : 0 < ar.header.d) :
    let label := meanPackedLabel N cell recv size (List.finRange ar.cells) ar.n ar.header.d positive
    let owner := greedyOwner (blocks := ar.header.blocks) (K := ar.K) (h := ar.h) R ar.b ar.s label recv size
    ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owner,
      (show ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s by
        rw [room.geometry]; rfl) ▸ raw = broadcast ar.b ar.s q.1 →
      let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) raw.1)
      let input := powerHeaderImage ar f.dst (readings z.val.2.2)
      ∀ c : Fin ar.cells, (ar.receivingOwner frame axis R input c.val).val = routedOwnerWord ar owner label q c.val := by
  have asc {v w : ℕ} (h : v=w) : (List.finRange w).map (finCongr h).symm = List.finRange v := by
    subst w
    simp
  have certified := pinned_routed_owner_word N ar cell recv size f old fresh gates outputs width off ell controls
    mac reg G claims pad X raw room edgeOrd dataOrd traffic z
  have ordering : (List.finRange (dir).cells).map (number).symm = List.finRange ar.cells := asc room.cells.symm
  let result (lab : Fin ar.cells → Label (ar.n+1) ar.header.d) : Prop :=
    ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) (greedyOwner R ar.b ar.s lab recv size),
      (show ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s by rw [room.geometry]; rfl) ▸
        raw = broadcast ar.b ar.s q.1 → ∀ c : Fin ar.cells,
      (ar.receivingOwner frame (Fin.ofNat (ar.n+1) (readCode (ar.n+1) raw.1)) R
        (powerHeaderImage ar f.dst (readings z.val.2.2)) c.val).val =
        routedOwnerWord ar (greedyOwner R ar.b ar.s lab recv size) lab q c.val
  have same : labels = meanPackedLabel N cell recv size (List.finRange ar.cells) ar.n ar.header.d positive :=
    congrArg (fun cs => meanPackedLabel N cell recv size cs ar.n ar.header.d positive) ordering
  exact (congrArg result same).mp certified

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedHostTables
section
/-! # Authentic host tables on the signed receiving memories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP BurstRAM Crossing Packing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open Packing.RoutingOutputs BorderVNP.Cube Cube.Physical Cube.NativeIntervals Cube.HostScatter
open RoutingISA RoutingISA.Evaluator FiniteEvaluator ParseBatchSort PackedHistoryCircuit
open scoped Classical
set_option maxHeartbeats 1000000

variable {D R sz n d k b w geo base gap A : ℕ} {P σ : Type} [Fintype P] [Fintype σ]
    {bits : P → ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)

variable (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sz) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin n)
    (F : Fields sz task.cube.cables n task.cube.cells d k b σ) {old : Fin dir.entries → Fin sz} {ports : Fin A → Fin n}
    (pub : Fin (R+1) → Arg → Word w) (profile mid out : Fin (R+1) → Memory w)
    (pp lp : Fin (R+1) → ℕ → ℕ × ℕ) (x : Fin (R+1) → σ → Bool)
    (B : Fin (R+1) → BroadcastFrame) {pin : Fin (R+1) → Pins.Layout}
    (fields : ∀ u, Pins.ProcessorFields (pin u)) {guess : Fin (R+1) → ℕ → Bool}
    {input written : Fin (R+1) → ℕ → ℕ} {controls : Fin (R+1) → ℕ}

local notation3 (prettyPrint := false) "frame(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "published(" u ")" => Directory.ISA.publish (mid u) (frame(u)) base (dir.directory (pp u) (lp u))
local notation3 (prettyPrint := false) "pr(" u ")" => privateLayout (frame(u)) geo task.cube.cables task.cube.cells dir.entries dir.description gap

variable (label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d)
    (owners : (Packet task.cube.n task.cube.header.d task.cube.header.blocks → Selector task.cube.n task.cube.K task.cube.h) → Fin task.cube.header.d → Fin (R+1))
    (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) owners)
set_option quotPrecheck false in
local notation "axis" => chosen task.cube.b task.cube.s q.1
local notation3 (prettyPrint := false) "Cables" => Fintype.card (N.CrossingEdge cell)

/-- Use the actual geometry, returned private slots, published packet, chosen cable rows
and retained host directory. Each team's chooser may return its own enumeration;
strict sparse address order forces the same history-only enumeration on all teams. -/
theorem HostTables.ofPublications
    (rep : ∀ u, Represents N cell aux siteID edgeID portID F (x u)) (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (img : ∀ u, Image F old ports (x u) geo (readings (profile u)))
    (place : ∀ u, (pr(u)).Image (readings (profile u)) dir.entries (readings (mid u)))
    (hdr : ∀ u, Header (frame(u)) geo task.cube.cables task.cube.cells dir.entries (readings (profile u)))
    (first : ∀ u, frame(u)+112 ≤ base) (reserve : base+7*dir.candidates ≤ geo)
    (endGeo : geo+5*task.cube.cables ≤ task.cube.header.header)
    (keep : ∀ u, CubeAllocation.HostRetention task.cube (frame(u)) (readings (published(u))) (written u) (readings (out u)))
    (entry : ∀ u, NativeEntry task.cube (frame(u)) (controls u) axis R (input u) (readings (published(u))) (written u))
    (source : ∀ u, ProfileRouteInputs (fields u) (B u) (pub u) (guess u) (published(u)))
    (team : ∀ u,(B u).team=u.val)
    (selected : ∀ u (c : Fin task.cube.cells), (task.cube.receivingOwner (frame(u)) axis R (input u) c.val).val =
      SignedPrep.routedOwnerWord task.cube owners label q c.val)
    (pointer : ∀ u, readings (published(u)) ((frame(u))+72)=task.cube.hostDirectory)
    {original : Fin dir.entries → N.Site}
    (capacity : ∀ c, suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride)
    (il : NativeIntervals.Layout) (count : il.count=task.cube.cables) (hz : task.cube.header.d^(task.cube.n+1)=il.alphabet)
    (scan : Fin (R+1) → ℕ → ℕ)
    (chooser : ∀ u, ∃ (before : ℕ → ℕ) (ord : N.CrossingEdge cell ≃ Fin Cables) (row : Fin Cables ↪o Fin il.count),
      (∀ e, (row (ord e)).val = (edgeID e.val).val) ∧
      PhysicalRows N cell il before ord row Fin.valEmbedding label (productCode task.cube.n task.cube.header.d il.alphabet hz) ∧
      il.Image before il.count (scan u) ∧
      ResidentRows (hostLayout pub out u) il before (scan u) (readings (out u)) task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.K task.cube.s) :
    ∃ (before : Fin (R+1) → ℕ → ℕ) (row : Fin Cables ↪o Fin il.count),
      HostTables (blocks:=task.cube.header.blocks) (b:=task.cube.b) (h:=task.cube.h) (K:=task.cube.K) (s:=task.cube.s)
        N cell edgeID portID il (NativeDemands.cableOrder N cell edgeID) row label axis (owners q.1) Fin.valEmbedding
        pub out task.cube.cellBank task.cube.cellStride before scan hz := by
  classical
  choose before ord row aligned physical interval resident using chooser
  have order (u : Fin (R+1)) : ord u = NativeDemands.cableOrder N cell edgeID :=
    NativeDemands.cableOrder_eq_of_aligned N cell edgeID (ord u)
      ((row u).trans (Fin.castOrderIso count).toOrderEmbedding) (fun e => Fin.ext (aligned u e))
  have rows (u : Fin (R+1)) : row u=row 0 := by
    ext i
    obtain ⟨e,rfl⟩ := (ord u).surjective i
    have h : ord u e=ord 0 e := congrFun (congrArg DFunLike.coe ((order u).trans (order 0).symm)) e
    exact (aligned u e).trans (by rw [h]; exact (aligned 0 e).symm)
  have host (u : Fin (R+1)) : readings (out u) ((frame(u))+72)=task.cube.hostDirectory :=
    ((keep u).open_frame 72 (by decide)).trans (pointer u)
  refine ⟨before,row 0,resident,fun u => ?_,interval,fun u => ?_,fun u c => ?_,fun u => ?_,fun e => ?_,fun u c => ?_,fun c => ?_⟩
  · simpa only [order u,rows u] using physical u
  · have h := (source u).broadcast.1
    have same := (keep u).open_frame 0 (by decide)
    change readings (out u) (frame(u))=u.val
    exact (by simpa only [Nat.add_zero] using same : readings (out u) (frame(u))=readings (published(u)) (frame(u))).trans
      ((by simpa only [frameField,readings,Nat.add_zero] using h : readings (published(u)) (frame(u))=(B u).team).trans (team u))
  · change readings (out u) (readings (out u) ((frame(u))+72)+2*c.val) = _
    obtain ⟨_,_,directory⟩ := (entry u).image
    obtain ⟨_,labels,weights,ownersBefore,pair,hostBefore,_,_⟩ := task.cube.writer_order
    have bound := c.isLt
    have saved := (keep u).tables (task.cube.hostDirectory+2*c.val) (by omega) (by omega)
    have owner := (directory.hostRows c.val bound).1
    rw [host u,saved,Nat.mul_comm 2 c.val,owner,selected u c]
    simp only [SignedPrep.routedOwnerWord,dite_eq_left c.isLt,Fin.valEmbedding_apply]
  · exact CableRows.ofPublished N cell aux siteID edgeID portID F (rep u) ids fieldRoom (img u)
      (pp u) (lp u) (place u) (hdr u) (first u) reserve endGeo (keep u)
  · rw [← order 0]
    exact aligned 0 e
  · change readings (out u) (readings (out u) ((frame(u))+72)+2*c.val+1)=_
    obtain ⟨_,_,directory⟩ := (entry u).image
    obtain ⟨_,labels,weights,ownersBefore,pair,hostBefore,_,_⟩ := task.cube.writer_order
    have bound := c.isLt
    have saved := (keep u).tables (task.cube.hostDirectory+2*c.val+1) (by omega) (by omega)
    rw [host u,saved,Nat.mul_comm 2 c.val,(directory.hostRows c.val bound).2]
  · exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (capacity c))

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPublishedOwner
section
/-! # The receiver on the true published signed packet

The ordered network, demand widths, labels, and routed assignment are fixed
before the attained processor RAM. Actual published rows and the real label
pass recover that owner for each original cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM TeamContraction ProcessorSlots PackedHistoryCircuit Packing RoutingOutputs Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical Packing.Directory BorderVNP.Cube
open Cube.Physical Cube.MeanChoice Cube.LabelIndex
open TeamContraction.JointHeader CubeHeaderInstall LocalRow CubeArena Tally Physical.NativeAssignments
open scoped Classical

variable {D s n d k b w : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (a : CubeArena.Layout) (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cables n a.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<a.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (pub : Arg → Word w) (base origin gap : ℕ) (before mid : Memory w)

local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "pr" => privateLayout head origin a.cables a.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tables" => bases origin a.cables a.cells dir.entries
local notation3 (prettyPrint := false) "pp" => ISA.placement (readings mid) (pr).raw
local notation3 (prettyPrint := false) "lp" => ISA.placement (readings mid) (tables).livePairs
local notation3 (prettyPrint := false) "rows" => dir.directory pp lp
local notation3 (prettyPrint := false) "published" => readings (ISA.publish mid head base rows)
local notation3 (prettyPrint := false) "geometry" => LabelIndex.layout head published
local notation3 (prettyPrint := false) "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds

local notation3 (prettyPrint := false) "width₀" => fun i : Fin (list).length => list[i.val].width

include net ids wireFit hk wordFit positive liveWidth in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 1200000 in
/-- Glue the authentic directory publication directly to the post-label owner
word. Neither a receiving permutation nor a physical traffic placement is an
input. Both are read from the actual saved geometry and the native writer. -/
theorem signed_published_owner_word {I : Type} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {pins}
    (write : SlottedWriter a dir pp lp pins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (placed : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin a.cables a.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates ≤ origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : a.cells≤2^w) (stride : a.cellStride≤2^w)
    {R : ℕ} (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (raw : Broadcast a.n a.header.d a.header.cap)
    (room : PinnedRawInput (ar := a) (D := dir) («pp» := pp) («lp» := lp) (pub := pub) (slotted := mid) (base := base)
      f old fresh gates outputs width off ell controls G claims pad raw R X)
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg
      (ISA.publish mid head base rows)) (alphabet : 0<a.header.d) :
    let label := meanPackedLabel N cell recv width₀ (List.finRange a.cells) a.n a.header.d alphabet
    let owner := greedyOwner (blocks := a.header.blocks) (K := a.K) (h := a.h) R a.b a.s label recv width₀
    ∀ q : NativeAssignments.Routed (b := a.b) (s := a.s) owner,
      (show a.header.cap=declarationCap a.n a.header.d a.header.blocks a.b a.h a.s by rw [room.geometry]; rfl) ▸
        raw = broadcast a.b a.s q.1 →
      let axis := Fin.ofNat (a.n+1) (readCode (a.n+1) raw.1)
      let input := powerHeaderImage a f.dst (readings z.val.2.2)
      ∀ c : Fin a.cells, (a.receivingOwner head axis R input c.val).val = routedOwnerWord a owner label q c.val := by
  obtain ⟨_,_,_,cross,delivery,traffic⟩ := signed_published_mean_rows a dir N cell aux siteID edgeID portID F x
    net ids wireFit hk wordFit positive original live liveWidth bounds pub base origin gap before mid
    write img placed fit hdr scratch originFits teams procs fields literal cells stride
  exact pinned_static_owner_word N a cell recv width₀ f old fresh gates outputs width off ell controls mac reg
    G claims pad X raw room cross delivery.toEmbedding traffic z alphabet

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedHostTables
section
/-! # Attained chooser and writer receipts for the recovered signed host tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

open Crossing Packing.RoutingOutputs BorderVNP.Cube.NativeIntervals Cube.HostScatter
open Diagonal.ExternalSew.Fragments
open scoped Classical

/-- Transport the actual selected chooser intervals through the same descriptor writer
and owned return. The axis and owners in the returned receipts come from the
recovered assignment on those very native runs. -/
theorem SharedWriters.published_host_rows (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls broadcast width : ℕ} {rr rt : Bank w} {initial last endMem : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput)
    {D : ℕ} {P : Type} {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin ar.cells) (edgeID : N.Edge ↪ Fin ar.cables)
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (il : NativeIntervals.Layout) (hz : ar.header.d^(ar.n+1)=il.alphabet)
    (atFrame : il.frame=readings (H u).pub 0) (widths : il.widths=ar.widthBase)
    (entry : NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast (readings endMem))
      (readings initial) (readings W.dataInput))
    (pair : readings initial (il.frame+91)=ar.pairDirectory)
    (packetWidth : readings initial (il.frame+93)=Tally.bankWidth ar.n ar.b ar.h ar.K ar.s)
    (selectorWidth : readings initial (il.frame+94)=Tally.selectorWidth ar.n ar.K ar.h)
    (chooser : ∃ mem : Memory w,
      il.Image (readings mem) il.count (readings endMem) ∧ il.Fits w (readings mem) ∧ il.Fields (readings mem) ∧
      CableColumns ar il.frame il (readings mem) ∧ (∀ x < ar.publicBase, readings endMem x=readings initial x) ∧
      ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin il.count,
        (∀ e, (row (NativeDemands.cableOrder N cell edgeID e)).val=(edgeID e.val).val) ∧
        PhysicalRows N cell il (readings mem) (NativeDemands.cableOrder N cell edgeID) row Fin.valEmbedding label
          (productCode ar.n ar.header.d il.alphabet hz)) :
    let frame := readings (F.pub u) 0
    CubeAllocation.HostRetention ar frame (readings initial) (readings W.dataInput) (readings (F.output u)) ∧
    NativeEntry ar frame controls (chosen ar.b ar.s q.1) R (LocalRow.powerHeaderImage ar broadcast (readings endMem))
      (readings initial) (readings W.dataInput) ∧
    ∃ before : ℕ → ℕ, ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin il.count,
      (∀ e, (row (NativeDemands.cableOrder N cell edgeID e)).val=(edgeID e.val).val) ∧
      PhysicalRows N cell il before (NativeDemands.cableOrder N cell edgeID) row Fin.valEmbedding label
        (productCode ar.n ar.header.d il.alphabet hz) ∧ il.Image before il.count (readings endMem) ∧
      ResidentRows (hostLayout F.pub F.output u) il before (readings endMem) (readings (F.output u))
        ar.n ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s := by
  intro frame
  have hf : frame=il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have actualAxis : chosen ar.b ar.s q.1=decl.1 := congrArg Prod.fst receipt.observed.1
  obtain ⟨mem,interval,fit,fields,cables,low,row,aligned,geometry⟩ := chooser
  refine ⟨writer.owned_host_retention symbols handoff receipt u W ready records source _ (atFrame ▸ entry),
    hf ▸ actualAxis ▸ entry,readings mem,row,aligned,geometry,interval,?_⟩
  exact writer.owned_host_columns symbols handoff receipt u W ready records source il (readings mem) (readings endMem)
    interval fit fields atFrame cables widths low entry pair packetWidth selectorWidth

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPinnedHost
section
/-! # The host of an actual signed chooser prefix on its recovered assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing PackedHistoryCircuit
open BorderVNP.Cube Cube.Physical Cube.Scatter Cube.TeamRows Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator Evaluator SignedPrep Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Packing.Directory CellAddressPhysical Cube.MeanChoice Cube.LabelIndex Cube.NativeIntervals Cube.HostScatter
open TeamContraction.JointHeader CubeHeaderInstall LocalRow Physical.NativeAssignments
open Diagonal.ExternalSew.Fragments
open private read_write from OAI.Fused.B0197x1
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

private theorem selected_axis_of_cast {n d cap blocks b h K s : ℕ}
    (raw : Broadcast n d cap) (select : Packet n d blocks → Selector n K h)
    (size : cap = declarationCap n d blocks b h s) (same : size ▸ raw=broadcast b s select) :
    Fin.ofNat (n+1) (readCode (n+1) raw.1)=chosen b s select := by
  subst cap
  have fst : raw.1=(broadcast b s select).1 := congrArg Prod.fst same
  rw [fst]
  apply Fin.ext
  simp only [broadcast,read_write,Fin.ofNat,Fin.val_mk,Nat.mod_eq_of_lt (chosen b s select).isLt]

private theorem broadcast_of_decoded {cap teams : ℕ} (a : CubeArena.Layout)
    (own : (Packet a.n a.header.d a.header.blocks → Selector a.n a.K a.h) → Fin a.header.d → Fin (teams+1))
    (q : NativeAssignments.Routed (b:=a.b) (s:=a.s) own) (raw : Broadcast a.n a.header.d cap)
    (size : cap=declarationCap a.n a.header.d a.header.blocks a.b a.h a.s)
    (checked : declarationInRange raw)
    (same : (Fin.ofNat (a.n+1) (readCode (a.n+1) raw.1),fun row j => readCode (cap+1) (raw.2 row j)) =
      (Routed.encode own q).declaration) : size ▸ raw=broadcast a.b a.s q.1 := by
  subst cap
  let words : CheckedBroadcast a := ⟨raw,checked⟩
  exact congrArg Subtype.val ((declared_iff_routeBroadcast a own words q).mp same.symm)

variable {R r t pins₀ link inner e₀ w : ℕ} {Edge : Type} {G : Wiring R r t pins₀ link inner e₀ Edge}
variable {pin : Fin pins₀ → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {histDir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {ownedOrigin ownedStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L histDir pp lp owner ownedOrigin ownedStride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable (u : Fin (R+1))
variable {D s n d k b : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    {a : CubeArena.Layout} (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cables n a.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<a.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (base origin gap : ℕ) (before mid : Memory w)

local notation3 (prettyPrint := false) "pub" => (H u).pub
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "pr" => privateLayout head origin a.cables a.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tables" => bases origin a.cables a.cells dir.entries
local notation3 (prettyPrint := false) "placedOriginal" => ISA.placement (readings mid) (pr).raw
local notation3 (prettyPrint := false) "placedLive" => ISA.placement (readings mid) (tables).livePairs
local notation3 (prettyPrint := false) "rows" => dir.directory placedOriginal placedLive
local notation3 (prettyPrint := false) "published" => readings (ISA.publish mid head base rows)
local notation3 (prettyPrint := false) "geometry" => LabelIndex.layout head published
local notation3 (prettyPrint := false) "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds

local notation3 (prettyPrint := false) "width₀" => fun i : Fin (list).length => list[i.val].width

variable {decl : LengthDeclaration a.n a.header.d}
variable {group : Fin a.header.d → Fin (R+1)} {owned : TeamRows.Returns (Fin (R+1)) a w}

variable {template : Frame} {id : TableEntry a.n a.b a.h a.K a.s → ℕ} {count : ℕ}

local notation3 (prettyPrint := false) "il" => signedChooserLayout a head origin
variable (alphabet : 0<a.header.d)
local notation3 (prettyPrint := false) "lab" => meanPackedLabel N cell recv width₀ (List.finRange a.cells) a.n a.header.d alphabet
local notation3 (prettyPrint := false) "who" => greedyOwner (blocks:=a.header.blocks) (K:=a.K) (h:=a.h) R a.b a.s lab recv width₀
local notation3 (prettyPrint := false) "entryMem" => Packing.Directory.ISA.publish mid head base rows

include net ids wireFit hk wordFit positive liveWidth in
/-- On the team's actual interval return and writer history the entire host reads its
canonical sparse rows; its physical receiving cell uses that same assignment's greedy owner. -/
theorem SharedWriters.signed_pinned_host
    {I : Type} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {sourcePins}
    (write : SlottedWriter a dir placedOriginal placedLive sourcePins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (place : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin a.cables a.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates≤origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : a.cells≤2^w) (stride : a.cellStride≤2^w) (below : origin+3*a.cables≤a.header.header)
    {bf : BroadcastFrame} {old : Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {inputBits : List Bool} {claims : List (List Bool)} {pad : ℕ} {raw : Broadcast a.n a.header.d a.header.cap}
    (room : PinnedRawInput (ar:=a) (D:=dir) (pp:=placedOriginal) (lp:=placedLive) («pub»:=pub) (slotted:=mid) (base:=base)
      bf old fresh gates outputs width off ell controls inputBits claims pad raw R X)
    (writer : SharedWriters f g src) (symbols : SymbolFrame g (src anchor) a.header.blocks a.K a.h decl group)
    (handoff : OwnedHandoff f g src a decl group template id count owned)
    (q : NativeAssignments.Routed (b:=a.b) (s:=a.s) who)
    (receipt : ObservedOwned a decl group owned who (f.receivedRows g group) q)
    (decoded : (Fin.ofNat (a.n+1) (readCode (a.n+1) raw.1),fun pair j => readCode (a.header.cap+1) (raw.2 pair j))=decl)
    {reg rt : Bank w} {last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory a.n (Cube.Tally.selectorWidth a.n a.K a.h) pub (H u).macros reg entryMem es rt last)
    (ready : DataReady pub W.dataInput) (records : (DataWriter.layout (readings pub) (readings W.dataInput)).output=a.records)
    (source : src u=readings W.sharedInput) :
    ∃ z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub (H u).macros reg entryMem,
    let axis := chosen a.b a.s q.1
    let frame := readings (owned.pub u) 0
    let input := powerHeaderImage a bf.dst (readings z.val.2.2)
    CubeAllocation.HostRetention a frame published (readings W.dataInput) (readings (owned.output u)) ∧
    NativeEntry a frame controls axis R input published (readings W.dataInput) ∧
    (∀ c : Fin a.cells, (a.receivingOwner frame axis R input c.val).val=routedOwnerWord a who lab q c.val) ∧
    published (frame+72)=a.hostDirectory ∧
    ((hostLayout owned.pub owned.output u).packets=a.header.packetBase ∧ (hostLayout owned.pub owned.output u).singles=a.singleBank) ∧
    ∃ earlier : ℕ → ℕ, ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin a.cables,
      (∀ e, (row (NativeDemands.cableOrder N cell edgeID e)).val=(edgeID e.val).val) ∧
      PhysicalRows N cell il earlier (NativeDemands.cableOrder N cell edgeID) row Fin.valEmbedding lab
        (productCode a.n a.header.d a.alphabet rfl) ∧ (il).Image earlier a.cables (readings z.val.2.2) ∧
      ResidentRows (hostLayout owned.pub owned.output u) il earlier (readings z.val.2.2) (readings (owned.output u))
        a.n a.header.d a.header.blocks a.b a.h a.K a.s := by
  obtain ⟨tr,midReg,selected,run,_,_,beforeWriter,_⟩ :=
    write.raw_schedule bf old fresh gates outputs width off ell controls (H u).macros reg inputBits claims pad raw R X
      room.boot room.geometry room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena room.labels
      room.cells room.teamCount room.teamArena room.budget room.million room.scaled room.controlLow room.pointers
      room.processors room.payload room.fields room.rawSpace room.records
  let z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub (H u).macros reg entryMem :=
    ⟨⟨tr,midReg,selected⟩,run⟩
  have rawRead := broadcast_of_decoded a who q raw
    (show a.header.cap=declarationCap a.n a.header.d a.header.blocks a.b a.h a.s by rw [room.geometry]; rfl)
    (beforeWriter.sound W.prefixRun).1.1 (decoded.trans receipt.observed.1.symm)
  have axisRead := selected_axis_of_cast raw q.1 (b:=a.b) (s:=a.s)
    (show a.header.cap=declarationCap a.n a.header.d a.header.blocks a.b a.h a.s by rw [room.geometry]; rfl) rawRead
  have declAxis : chosen a.b a.s q.1=decl.1 := congrArg Prod.fst receipt.observed.1
  have entry : NativeEntry a head controls decl.1 R (powerHeaderImage a bf.dst (readings z.val.2.2))
      published (readings W.dataInput) :=
    (axisRead.trans declAxis) ▸ (beforeWriter.sound W.prefixRun).2.1
  refine ⟨z,?_⟩
  intro axis frame input
  have chooser := signed_published_interval_rows a dir N cell aux siteID edgeID portID F x net ids wireFit hk wordFit positive
    original live liveWidth bounds pub base origin gap before mid write img place fit hdr scratch originFits teams procs fields
    literal cells stride room below z.property
  have addresses := room.signed_host_operands
  have physical := writer.published_host_rows symbols handoff receipt u W ready records source N cell edgeID lab il rfl rfl rfl
    entry addresses.1 addresses.2.1 addresses.2.2 (by
      obtain ⟨mem,run,fit,fields,cables,low,row,ids,physicalRows⟩ := chooser
      exact ⟨mem,run,fit,fields,cables,low,row,fun e => congrArg Fin.val (ids e),physicalRows⟩)
  have whoReads := signed_published_owner_word a dir N cell aux siteID edgeID portID F x net ids wireFit hk wordFit positive
    original live liveWidth bounds pub base origin gap before mid write img place fit hdr scratch originFits teams procs fields
    literal cells stride bf old fresh gates outputs width off ell controls (H u).macros reg inputBits claims pad X raw room z alphabet q rawRead
  have frameRead : frame=head := congrFun (congrArg readings (handoff.pub u)) 0
  have host : published (head+72)=a.hostDirectory := by
    have room' := room.arena
    obtain ⟨_,_,_,_,_,_,_,_⟩ := a.writer_order
    exact room.boot.arenaOperand a old fresh inputBits.length gates outputs width off ell
      (k:=72) (value:=a.hostDirectory) rfl (by omega)
  have srcPointers : CubeAllocation.HostPointers a g.frame (src u) := by
    rw [handoff.frame u,source]
    exact room.signed_host_pointers.after_data W entry ready records room.frameSpace
  have hostWords := writer.owned_host_words symbols handoff receipt u srcPointers
  exact ⟨physical.1,physical.2.1,fun c => by
    change (a.receivingOwner frame (chosen a.b a.s q.1) R input c.val).val=_
    rw [frameRead,←axisRead]
    exact whoReads c,frameRead ▸ host,⟨hostWords.2.1,hostWords.2.2.1⟩,physical.2.2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointPublishedHostTables
section
/-! # Simultaneous signed host tables on the original owners -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP BurstRAM Crossing Packing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open Packing.RoutingOutputs BorderVNP.Cube Cube.Physical Cube.NativeIntervals Cube.HostScatter
open RoutingISA RoutingISA.Evaluator FiniteEvaluator ParseBatchSort PackedHistoryCircuit
open scoped Classical
set_option maxHeartbeats 1000000

variable {D R sz n d k b w geo base gap A : ℕ} {P σ : Type} [Fintype P] [Fintype σ]
    {bits : P → ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)

variable (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sz) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin n)
    (F : Fields sz task.cube.cables n task.cube.cells d k b σ) {old : Fin dir.entries → Fin sz} {ports : Fin A → Fin n}
    (pub : Fin (R+1) → Arg → Word w) (profile mid out : Fin (R+1) → Memory w)
    (pp lp : Fin (R+1) → ℕ → ℕ × ℕ) (x : Fin (R+1) → σ → Bool)
    (B : Fin (R+1) → BroadcastFrame) {pin : Fin (R+1) → Pins.Layout}
    (fields : ∀ u, Pins.ProcessorFields (pin u)) {guess : Fin (R+1) → ℕ → Bool}
    {controls : Fin (R+1) → ℕ}

local notation3 (prettyPrint := false) "frame(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "published(" u ")" => Directory.ISA.publish (mid u) (frame(u)) base (dir.directory (pp u) (lp u))
local notation3 (prettyPrint := false) "pr(" u ")" => privateLayout (frame(u)) geo task.cube.cables task.cube.cells dir.entries dir.description gap

variable (label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d)
    (owners : (Packet task.cube.n task.cube.header.d task.cube.header.blocks → Selector task.cube.n task.cube.K task.cube.h) → Fin task.cube.header.d → Fin (R+1))
    (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) owners)
set_option quotPrecheck false in
local notation "axis" => chosen task.cube.b task.cube.s q.1
local notation3 (prettyPrint := false) "Cables" => Fintype.card (N.CrossingEdge cell)


/-- Assemble the independently reached signed hosts on the common frame of the joint
writer. Each tuple is produced by `SharedWriters.signed_pinned_host` from its original
publication and writer path. The ordered rows and interval memories can differ
between teams before the native sparse ordinals are identified. -/
theorem HostTables.ofSignedHosts {common : ℕ} (frames : ∀ u,frame(u)=common)
    (rep : ∀ u, Represents N cell aux siteID edgeID portID F (x u)) (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (img : ∀ u, Image F old ports (x u) geo (readings (profile u)))
    (place : ∀ u, (pr(u)).Image (readings (profile u)) dir.entries (readings (mid u)))
    (hdr : ∀ u, Header (frame(u)) geo task.cube.cables task.cube.cells dir.entries (readings (profile u)))
    (first : ∀ u, frame(u)+112 ≤ base) (reserve : base+7*dir.candidates ≤ geo)
    (endGeo : geo+5*task.cube.cables ≤ task.cube.header.header)
    (source : ∀ u, ProfileRouteInputs (fields u) (B u) (pub u) (guess u) (published(u)))
    (team : ∀ u,(B u).team=u.val)
    {original : Fin dir.entries → N.Site}
    (capacity : ∀ c, suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride)
    (attained : ∀ u, ∃ written input scan : ℕ → ℕ,
      CubeAllocation.HostRetention task.cube (frame(u)) (readings (published(u))) written (readings (out u)) ∧
      NativeEntry task.cube (frame(u)) (controls u) axis R input (readings (published(u))) written ∧
      (∀ c : Fin task.cube.cells,(task.cube.receivingOwner (frame(u)) axis R input c.val).val=
        SignedPrep.routedOwnerWord task.cube owners label q c.val) ∧
      readings (published(u)) ((frame(u))+72)=task.cube.hostDirectory ∧
      ∃ earlier : ℕ → ℕ, ∃ row : Fin Cables ↪o Fin task.cube.cables,
        (∀ e,(row (NativeDemands.cableOrder N cell edgeID e)).val=(edgeID e.val).val) ∧
        PhysicalRows N cell (SignedPrep.signedChooserLayout task.cube (frame(u)) geo) earlier
          (NativeDemands.cableOrder N cell edgeID) row Fin.valEmbedding label
          (productCode task.cube.n task.cube.header.d task.cube.alphabet rfl) ∧
        (SignedPrep.signedChooserLayout task.cube (frame(u)) geo).Image earlier task.cube.cables scan ∧
        ResidentRows (hostLayout pub out u) (SignedPrep.signedChooserLayout task.cube (frame(u)) geo) earlier scan
          (readings (out u)) task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.K task.cube.s) :
    ∃ scan before : Fin (R+1) → ℕ → ℕ, ∃ row : Fin Cables ↪o Fin task.cube.cables,
      HostTables (blocks:=task.cube.header.blocks) (b:=task.cube.b) (h:=task.cube.h) (K:=task.cube.K) (s:=task.cube.s)
        N cell edgeID portID (SignedPrep.signedChooserLayout task.cube common geo) (NativeDemands.cableOrder N cell edgeID)
        row label axis (owners q.1) Fin.valEmbedding pub out task.cube.cellBank task.cube.cellStride before scan rfl := by
  classical
  choose written input scan keep entry selected pointer earlier row aligned phy interval resident using attained
  refine ⟨scan,HostTables.ofPublications task dir N cell aux siteID edgeID portID F pub profile mid out pp lp x B fields
    label owners q rep ids fieldRoom img place hdr first reserve endGeo keep entry source team selected pointer capacity
    (SignedPrep.signedChooserLayout task.cube common geo) rfl rfl scan ?_⟩
  intro u
  rw [←frames u]
  exact ⟨earlier u,NativeDemands.cableOrder N cell edgeID,row u,aligned u,phy u,interval u,resident u⟩

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalMatchingHostTables
section
/-! # Joint host rows from the actual matching signed writer histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing PackedHistoryCircuit
open BorderVNP.Cube Cube.Physical Cube.Scatter Cube.TeamRows Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator Evaluator SignedPrep Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Packing.Directory CellAddressPhysical Cube.MeanChoice Cube.LabelIndex Cube.NativeIntervals Cube.HostScatter
open TeamContraction.JointHeader CubeHeaderInstall LocalRow Physical.NativeAssignments
open Diagonal.ExternalSew.Fragments
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

variable {R r t pins₀ link inner e₀ w : ℕ} {Edge : Type} {G : Wiring R r t pins₀ link inner e₀ Edge}
variable {pin : Fin pins₀ → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {histDir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {ownedOrigin ownedStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L histDir pp lp owner ownedOrigin ownedStride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

variable (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    {D sz n d k b : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sz) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin n)
    (F : Fields sz task.cube.cables n task.cube.cells d k b σ) (x : Fin (R+1) → σ → Bool)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (bounds : dir.DestinationBounds) (base geo gap : ℕ) (profile mid : Fin (R+1) → Memory w)
    {decl : LengthDeclaration task.cube.n task.cube.header.d} {group : Fin task.cube.header.d → Fin (R+1)}
    {owned : TeamRows.Returns (Fin (R+1)) task.cube w}
    {template : Frame} {id : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ} {count : ℕ}
    (alphabet : 0<task.cube.header.d)

local notation3 (prettyPrint := false) "head(" u ")" => ((H u).pub 0).val
local notation3 (prettyPrint := false) "pr(" u ")" => privateLayout (head(u)) geo task.cube.cables task.cube.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases geo task.cube.cables task.cube.cells dir.entries
local notation3 (prettyPrint := false) "p₀(" u ")" => ISA.placement (readings (mid u)) (pr(u)).raw
local notation3 (prettyPrint := false) "l₀(" u ")" => ISA.placement (readings (mid u)) (tabs).livePairs
local notation3 (prettyPrint := false) "published(" u ")" => ISA.publish (mid u) (head(u)) base (dir.directory (p₀(u)) (l₀(u)))
local notation3 (prettyPrint := false) "dataRows" => NativeDemands.rows N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds
local notation3 (prettyPrint := false) "amount" => fun i : Fin (dataRows).length => dataRows[i.val].width
local notation3 (prettyPrint := false) "labels" => meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d alphabet
local notation3 (prettyPrint := false) "ownerMap" => greedyOwner (blocks:=task.cube.header.blocks) (K:=task.cube.K) (h:=task.cube.h) R task.cube.b task.cube.s labels recv amount

/-- The actual matching assignment replay and its interpreters' raw publication and
writer histories produce the full host tables on all its owned output memories.
The common frame and the assigned teams are read from this joint handoff. -/
theorem SharedWriters.matching_host_tables
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count owned)
    (matchQ : Matching task.cube ownerMap decl (f.receivedRows g group))
    (observed : ObservedOwned task.cube decl group owned ownerMap (f.receivedRows g group) matchQ.val)
    (net : ∀ u, Represents N cell aux siteID edgeID portID F (x u)) (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (wordFit : b≤w) (positive : 0<task.cube.cells) (liveWidth : ∀ j,bits (live j)=dir.block)
    (img : ∀ u, Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) (x u) geo (readings (profile u)))
    (place : ∀ u,(pr(u)).Image (readings (profile u)) dir.entries (readings (mid u)))
    (fit : ∀ u,(pr(u)).Fits w (readings (profile u)))
    (hdr : ∀ u,Header (head(u)) geo task.cube.cables task.cube.cells dir.entries (readings (profile u)))
    (reserve : base+7*dir.candidates≤geo) (endGeo : geo+5*task.cube.cables≤task.cube.header.header)
    (geoFit : geo<2^w) (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w)
    (literal : dir.literal<2^w) (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w)
    (capacity : ∀ c,suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then dir.description else 0)≤task.cube.cellStride)
    {I : Type} [Fintype I] {sc : I → Fin task.cube.cells} {sid : I ↪ ℕ} {sw : I → ℕ}
    {ps : Fin (R+1) → Pins.Layout} (B : Fin (R+1) → BroadcastFrame) (processor : ∀ u,Pins.ProcessorFields (ps u))
    {guess : Fin (R+1) → ℕ → Bool} (source : ∀ u,ProfileRouteInputs (processor u) (B u) (H u).pub (guess u) (published(u)))
    (team : ∀ u,(B u).team=u.val)
    (write : ∀ u,SlottedWriter task.cube dir (p₀(u)) (l₀(u)) (ps u) (H u).pub (mid u) base sc sid sw)
    {old : Fin (R+1) → Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {Gbits : Fin (R+1) → List Bool} {claims : Fin (R+1) → List (List Bool)} {pad : Fin (R+1) → ℕ}
    {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    (room : ∀ u,PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=p₀(u)) (lp:=l₀(u)) (pub:=(H u).pub)
      (slotted:=mid u) (base:=base) (B u) (old u) fresh gates outputs width off ell controls
      (Gbits u) (claims u) (pad u) raw R X)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1),
      fun row j => readCode (task.cube.header.cap+1) (raw.2 row j))=decl)
    (history : ∀ u, ∃ (regs lastReg : Bank w) (events : List (TeamRAM.Event w)) (last : Memory w)
      (W : WriterHistory task.cube.n (Cube.Tally.selectorWidth task.cube.n task.cube.K task.cube.h)
        (H u).pub (H u).macros regs (published(u)) events lastReg last),
      DataReady (H u).pub W.dataInput ∧
      (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=task.cube.records ∧
      src u=readings W.sharedInput) :
    (∀ u,(hostLayout owned.pub owned.output u).packets=task.cube.header.packetBase ∧
      (hostLayout owned.pub owned.output u).singles=task.cube.singleBank) ∧
    ∃ scan before : Fin (R+1) → ℕ → ℕ, ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin task.cube.cables,
      HostTables (blocks:=task.cube.header.blocks) (b:=task.cube.b) (h:=task.cube.h) (K:=task.cube.K) (s:=task.cube.s)
        N cell edgeID portID (SignedPrep.signedChooserLayout task.cube g.frame geo) (NativeDemands.cableOrder N cell edgeID)
        row labels (chosen task.cube.b task.cube.s matchQ.val.1) group Fin.valEmbedding owned.pub owned.output
        task.cube.cellBank task.cube.cellStride before scan rfl := by
  choose regs lastReg events last W ready records shared using history
  have reached (u : Fin (R+1)) :=
    writer.signed_pinned_host u dir N cell aux siteID edgeID portID F (x u) (net u) ids fieldRoom hk wordFit positive
      original live liveWidth bounds base geo gap (profile u) (mid u) alphabet (write u) (img u) (place u) (fit u)
      (hdr u) reserve geoFit teams procs fields literal cells stride (by omega) (room u) symbols handoff matchQ.val
      observed decoded (W u) (ready u) (records u) (shared u)
  refine ⟨fun u => ?_,?_⟩
  · obtain ⟨_,_,_,_,_,pointers,_⟩ := reached u
    exact pointers
  have pubs : owned.pub=(fun u => (H u).pub) := funext handoff.pub
  let target (chosenGroup : Fin task.cube.header.d → Fin (R+1)) (chosenPub : Fin (R+1) → Arg → Word w) : Prop :=
    ∃ scan before : Fin (R+1) → ℕ → ℕ, ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin task.cube.cables,
      HostTables (blocks:=task.cube.header.blocks) (b:=task.cube.b) (h:=task.cube.h) (K:=task.cube.K) (s:=task.cube.s)
        N cell edgeID portID (SignedPrep.signedChooserLayout task.cube g.frame geo) (NativeDemands.cableOrder N cell edgeID)
        row labels (chosen task.cube.b task.cube.s matchQ.val.1) chosenGroup Fin.valEmbedding chosenPub owned.output
        task.cube.cellBank task.cube.cellStride before scan rfl
  change target group owned.pub
  apply (congrArg₂ target observed.allocation pubs.symm).mp
  refine HostTables.ofSignedHosts (controls:=fun _ => controls) task dir N cell aux siteID edgeID portID F (fun u => (H u).pub)
    profile mid owned.output (fun u => p₀(u)) (fun u => l₀(u)) x B processor labels ownerMap matchQ.val
    (fun u => (handoff.frame u).symm) net ids fieldRoom img place hdr (fun u => (write u).rawStart) reserve endGeo
    source team capacity ?_
  intro u
  obtain ⟨z,retention,entry,selected,pointer,_,earlier,row,aligned,physical,interval,resident⟩ := reached u
  refine ⟨readings (W u).dataInput,powerHeaderImage task.cube (B u).dst (readings z.val.2.2),
    readings z.val.2.2,?_⟩
  rw [handoff.pub u] at retention entry selected pointer
  change ResidentRows (HostScatter.Layout.fromFrame (readings (owned.pub u) 0) (readings (owned.output u))) _ _ _ _ _ _ _ _ _ _ _ at resident
  rw [handoff.pub u] at resident
  exact ⟨retention,entry,selected,pointer,earlier,row,aligned,physical,interval,resident⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRegisteredPacketReports
section
/-! # The original reported source at its registered owner type -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory

variable {D R sites : ℕ} {P : Type} {bits : P → ℕ} {a : CubeArena.Layout}
    {N : Network D P bits} {cell : N.Site → Fin a.cells}
    {registered resident : (Packet a.n a.header.d a.header.blocks → Selector a.n a.K a.h) → Fin a.header.d → Fin (R+1)}
    {slot : LiveBit N cell ↪ Slot a.n a.header.d a.header.blocks (a.h*a.b)}
    {label : Fin a.cells → Label (a.n+1) a.header.d}
    {charts : Fin (R+1) → ReportLayout} {home : Fin sites → Fin a.cells} {bundle : Fin sites → ReportBundle}
    {supply width : ℕ → ℕ} {q : NativeAssignments.Routed (b:=a.b) (s:=a.s) resident} {u : Fin (R+1)}
    {localChart : ReportLayout} {cells : List (ReportCell localChart)} {outcome : Fin sites → Prop}

local notation3 (prettyPrint := false) "source(" owner ")" =>
  routedSourceReports a N cell owner slot label charts home bundle supply width

/-- Reindex the same accepted physical route, the submitted and canonical
rows, and the original observations when the registered owner is identified
with the resident owner. The entire selector survives this change. -/
theorem SameReportCells.atRegisteredSource (same : SameReportCells cells ((source(resident)).cells q u))
    (accepted : (source(resident)).pins q)
    (original : ∀ j, (∃ c ∈ (source(resident)).cells q u, c.number=(home j).val) → outcome j)
    (names : registered=resident) :
    let packet := q.atRegisteredOwner names
    (source(registered)).pins packet ∧
      SameReportCells cells ((source(registered)).cells packet u) ∧
      (source(registered)).cells packet u=(source(resident)).cells q u ∧
      (∀ j, (∃ c ∈ (source(registered)).cells packet u, c.number=(home j).val) → outcome j) ∧
      packet.1=q.1 := by
  subst registered
  exact ⟨accepted,same,rfl,original,rfl⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end
