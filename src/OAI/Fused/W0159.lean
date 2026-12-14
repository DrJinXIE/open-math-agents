-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0119
import OAI.Fused.W0146
import OAI.Fused.W0118
import OAI.Fused.W0110
import OAI.Fused.W0144
import OAI.Fused.W0076
import OAI.Fused.W0150
import OAI.Fused.W0080
import OAI.Fused.W0134
import OAI.Fused.W0057
import OAI.Fused.B0369x1
import OAI.Fused.W0149
import OAI.Fused.W0106
import OAI.Fused.W0095
import OAI.Fused.W0147
import OAI.Fused.W0117
import OAI.Fused.W0084

-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedSparseProposalFields
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Sparse rows of an actual routed proposal before the argument computation -/

namespace Diagonal.ExternalSew

open VPVNP BurstRAM Crossing Packing Packing.CellAddresses Packing.CellAddressPhysical
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep FragmentRows TypedTaskBuilder SignedTaskArena
open BorderVNP.Cube Physical Physical.NativeAssignments DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory
open CompactMachine SparseExterior CellMacro.Generator CellSparse
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 7200

variable {D R r literalW link V g edges entries desc pred w J : ℕ}
    (a : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin a.cube.cells) (edgeID : N.Edge ↪ Fin edges)
    (owners : (Cube.Packet a.cube.n a.cube.header.d a.cube.header.blocks → Selector a.cube.n a.cube.K a.cube.h) →
      Fin a.cube.header.d → Fin (R+1))
    (slot : LiveBit N cell ↪ Slot a.cube.n a.cube.header.d a.cube.header.blocks (a.cube.h*a.cube.b))
    (labels : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin J → Fin a.cube.cells) (bundle : Fin J → ReportBundle)
    (supply wire : ℕ → ℕ) (pp lp : ℕ → ℕ × ℕ)

local notation3 (prettyPrint := false) "portEmbedding" =>
  (finProdFinEquiv.toEmbedding : FreeBlock R V ↪ Fin ((R+1)*V))
local notation3 (prettyPrint := false) "received" =>
  routedReceivedRows a.cube owners labels charts home bundle supply wire
local notation3 (prettyPrint := false) "fragmentOf(" p ", " r ")" =>
  FragmentRows.Layout.fromFrame (readings p 0) (readings (r).val.2.2)
local notation3 (prettyPrint := false) "controlScan(" u ", " p ", " o ", " c ", " l ", " n ")" =>
  a.controlRows (u).val (readings p 0) o c l n
local notation3 (prettyPrint := false) "endDataAt(" g ", " room ", " bits ", " v ")" =>
  Fragments.endData N cell edgeID portEmbedding (fillFree g room bits (fun _ => false))
    (routedEnds N cell owners slot v)

/-- The selected signed source fields are determined by the physical report and fragment emission alone.
The paid bound can use the ordering of the actual spans already returned by the raw publication. -/
theorem routedSparseFieldsBeforeArguments (place : LivePlacement N cell edgeID portEmbedding lp)
    (privateAfter : ∀ (out : ℕ → ℕ) (supplied : ℕ),
       (∀ c : Fin a.cube.cells,out (supplied+c.val)=suppliedSize N cell c) →
       ∀ j : Fin entries,out (supplied+(pp j.val).1)≤(pp j.val).2)
    (widthEq : ∀ c : Fin a.cube.cells, supply c.val=suppliedSize N cell c)
    (v : Routed (b:=a.cube.b) (s:=a.cube.s) owners) (u : Fin (R+1))
    (src : ∀ t, ReportAssignments (((received v)).cells t))
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : RoutingISA.Bank w} {initial : Memory w}
    {banks : CellBanks.Layout} {cursor : ReportCursor}
    (report : Evaluator.Returns prepareCellReports pub mac bank initial)
    {ctl offsets liveBase portCount : ℕ}
    (hg : 0<g) (freeRoom : r*(2*literalW+R*link)≤V*g) (input : FreePort R r literalW → Bool)
    (seed : PreparedReportInput (l:=charts u) pub initial (((received v)).cells u) cursor ((freeDirectory R r literalW link
      V g entries desc)).description)
    (allocation : ReportAllocation a.before a.after banks (charts u) ((received v).cells u) cursor)
    (headers : CellPacket.WordsAt (readings initial) (charts u).headers (((received v).cells u).flatMap
      ReportCell.headerWords))
    (choice : (assignedReportReturnEquiv (w:=w) (l:=charts u) (cs:=(((received v)).cells u)) (q:=cursor)
      (description:=((freeDirectory R r literalW link V g entries desc)).description) (pub:=pub) (m:=initial) seed mac
        bank).symm report=src u)
    (fits : (fragmentOf(pub,report)).Fits w (readings report.val.2.2)) (cellsAt :
      a.fragments.cells=(fragmentOf(pub,report)).cells)
    (emission : SparseEmission a (fragmentOf(pub,report)) report.val.2.2 fits cellsAt)
    (ownerAfter : ∀ c : Fin a.cube.cells, (controlScan(u,pub,offsets,ctl,liveBase,portCount)).owner (readings
      emission.output) c.val=(((fun c : Fin a.cube.cells => owners v.1 (labels c (BorderVNP.Cube.Physical.chosen a.cube.b
      a.cube.s v.1)))) c).val)
    (bankStart : banks.bankStart=(a.cube).cellBank) (stride : banks.stride=(a.cube).cellStride)
    (wiring : Fragments.CableRows N cell edgeID portEmbedding (fragmentOf(pub,report)).host (readings report.val.2.2))
    (counts : ∀ c : Fin a.cube.cells, (readings report.val.2.2) ((fragmentOf(pub,report)).supplied+c.val)=suppliedSize N
      cell c)
    (bases : ∀ c : Fin a.cube.cells, (readings report.val.2.2)
      ((fragmentOf(pub,report)).host.cells+2*c.val+1)=(a.cube).cellBank+c.val*(a.cube).cellStride)
    (memories : Fin (R+1) → Memory w) (atTeam : memories u=report.val.2.2)
    (source : Fragments.SourceWords N cell edgeID portEmbedding hg freeRoom lp (a.cube).cellBank (a.cube).cellStride
      input (routedEnds N cell owners slot v) (fun c => readings (memories (((fun c : Fin a.cube.cells => owners v.1 (labels
        c (BorderVNP.Cube.Physical.chosen a.cube.b a.cube.s v.1)))) c))))
    {rawBase : ℕ} {placed : Memory w} {written : ℕ → ℕ} {I : Type*} [Fintype I]
    {host : I → Fin a.cube.cells} {index : I ↪ ℕ} {width : I → ℕ} {pinRegion : RoutingISA.Pins.Layout}
    (slotted : Evaluator.SlottedWriter a.cube (freeDirectory R r literalW link V g entries desc) pp lp pinRegion pub placed
      rawBase host index width)
    (retained : ReportWords a (readings pub 0) (readings (Directory.ISA.publish placed (readings pub 0) rawBase
      (((freeDirectory R r literalW link V g entries desc)).directory pp lp))) written (readings report.val.2.2) true)
    (arenaFit : (a.cube).stop<2^w)
    (packet : Fin ((received v).cells u).length → CellSparse.Directory) (pw : Fin ((received v).cells u).length → ℕ)
    (wordPos : 0<w) (wordFit : w≤pred+1) (scratch : a.p.scratchStride=SignedTaskArena.scratchWindow (pred+1))
    (pay : (∀ i : Fin ((received v).cells u).length, SparseExterior.Ordered ((readings report.val.2.2)
      ((fragmentOf(pub,report)).supplied+((received v).order ⟨u,i⟩).val)) 0
          (Fragments.spans ((fragmentOf(pub,report)).stream (readings report.val.2.2)) (endDataAt(hg,freeRoom,input,v))
            ((received v).order ⟨u,i⟩).val)) →
      (∀ i : Fin ((received v).cells u).length, (readings report.val.2.2) ((fragmentOf(pub,report)).supplied+((received
        v).order ⟨u,i⟩).val)=suppliedSize N cell ((received v).order ⟨u,i⟩)) →
      ∀ i, (CompactFrame.pack w (Packet.input (packet i) (pw i) ((⟨((src u).val.get (Fin.cast (src u).length.symm
        (i))).supplied,Fragments.spans ((fragmentOf(pub,report)).stream (readings report.val.2.2))
        (endDataAt(hg,freeRoom,input,v)) ((received v).order ⟨u,i⟩).val,((src u).val.get (Fin.cast (src u).length.symm
        (i))).bits⟩ : SparseExterior.Field)).bytes)).length≤TeamScales.width (pred+1) (1/2)) :
    let emitted := readings emission.output
    ∃ size : (controlScan(u,pub,offsets,ctl,liveBase,portCount)).before emitted
      (controlScan(u,pub,offsets,ctl,liveBase,portCount)).cells=((received v).cells u).length,
      ∃ rows : (i : Fin ((controlScan(u,pub,offsets,ctl,liveBase,portCount)).before emitted
        (controlScan(u,pub,offsets,ctl,liveBase,portCount)).cells)) → SparseCell a (fragmentOf(pub,report)) report.val.2.2
        (endDataAt(hg,freeRoom,input,v)) i.val,
        (∀ i,(rows i).number.val=globalCell (controlScan(u,pub,offsets,ctl,liveBase,portCount)).toLayout emitted i.val) ∧
        (∀ i,(rows i).number=((received v).order ⟨u,Fin.cast size i⟩) ∧ (rows i).tail=(((src u).val.get (Fin.cast (src
          u).length.symm (Fin.cast size i)))).bits) ∧
        (∀ i,(readings report.val.2.2) ((fragmentOf(pub,report)).supplied+(rows i).number.val)=supply (rows i).number.val) ∧
        ∀ i : Fin ((received v).cells u).length, let c := ((received v).order ⟨u,i⟩)
          ((emission.globalCells (a:=a) (team:=u.val) (frame:=(readings pub 0)) (offsets:=offsets) (ctl:=ctl)
            («live»:=liveBase)
            (ports:=portCount) rows c.val).field).values=List.ofFn ((pathSupply N cell edgeID portEmbedding owners slot
              (fillFree hg freeRoom input (fun _ => false)) v) c)++(((src u).val.get (Fin.cast (src u).length.symm
              (i)))).bits := by
  intro emitted
  obtain ⟨start,apart,len,wordsFit,ptr,counted,kept⟩ := retained.slottedPublication (a:=a) (freeDirectory R r literalW link
    V g entries desc) pp lp slotted rfl arenaFit
  have after := privateAfter (readings report.val.2.2) (fragmentOf(pub,report)).supplied counts
  let observed := fun c : Fin a.cube.cells => memories (((fun c : Fin a.cube.cells => owners v.1 (labels c
    (BorderVNP.Cube.Physical.chosen a.cube.b a.cube.s v.1)))) c)
  have ord := routed_emitted_ordinals a.cube owners labels charts home bundle supply wire v u
    (controlScan(u,pub,offsets,ctl,liveBase,portCount)) emitted ((received v).cells u)
    ⟨rfl,rfl⟩ rfl rfl ownerAfter
  obtain ⟨roster,eqLen,ordinal⟩ := ord
  have owns (i : Fin ((received v).cells u).length) :
      ((received v).order ⟨u,i⟩).val=(((src u).val.get (Fin.cast (src u).length.symm (i)))).number ∧ observed ((received
        v).order ⟨u,i⟩)=report.val.2.2 ∧
      (readings report.val.2.2) ((fragmentOf(pub,report)).host.cells+2*((received v).order ⟨u,i⟩).val+1)=(((src u).val.get
        (Fin.cast (src u).length.symm (i)))).external ∧ (readings report.val.2.2)
        ((fragmentOf(pub,report)).supplied+((received v).order ⟨u,i⟩).val)=(((src u).val.get (Fin.cast (src u).length.symm
        (i)))).supplied := by
    obtain ⟨number',external',supplied'⟩ := routedProposedCoordinates a.cube owners labels charts home bundle
      supply wire v u (src u) i
    have atOwner : (fun c : Fin a.cube.cells => owners v.1 (labels c (BorderVNP.Cube.Physical.chosen a.cube.b a.cube.s
      v.1))) ((received v).order ⟨u,i⟩)=u := receivedSourceRows_owner charts home bundle
      (fun c => owners v.1 (labels c (BorderVNP.Cube.Physical.chosen a.cube.b a.cube.s v.1)))
      (routedOwnerWord a.cube owners labels v) (routedOwnerWord_at a.cube owners labels v)
      (fun c => a.cube.cellBank+c*a.cube.cellStride) supply wire (fun _ _ _ _ => false) u i
    have key : observed ((received v).order ⟨u,i⟩)=report.val.2.2 := (congrArg memories atOwner).trans atTeam
    have naturalWidth := widthEq ((received v).order ⟨u,i⟩)
    exact ⟨number'.symm,key,(bases _).trans external'.symm,(counts _).trans (naturalWidth.symm.trans supplied'.symm)⟩
  obtain ⟨rows,indices,values⟩ := Fragments.paid_returned_sparse_fields (entries:=entries) («desc»:=desc)
    a N cell edgeID (readings pub 0) rawBase placed observed hg freeRoom pp lp place input (routedEnds N cell owners slot v)
      banks allocation seed headers
    report fits cellsAt emission (src u) choice (fun i => ((received v).order ⟨u,i⟩)) bankStart stride wiring counts after
      bases source start apart len
    wordsFit ptr counted kept packet pw (Nat.succ_pos pred) wordPos wordFit scratch roster ordinal owns
    (fun sorted => pay sorted (fun i => counts ((received v).order ⟨u,i⟩)))
  refine ⟨roster,rows,fun i => (congrArg Fin.val (indices i).1).trans (ordinal i),indices,?_,values⟩
  intro i
  exact (counts _).trans (widthEq (rows i).number).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSeedExtrasSparseSeen
section
/-! # The sparse argument with the actual selected report's supplemental rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open Crossing Packing Packing.Inherited Packing.BottomReports Packing.CellAddresses
open RoutingISA RoutingISA.CompactMachine CellMacro.Generator CellSparse DiagonalTallyCellReports DiagonalTallyAllocation

variable {T C D ns ne np : ℕ} {P J Origin : Type} [Fintype P] {bits : P → ℕ} {layouts : Fin T → ReportLayout}
    (R : ReceivedRows layouts C) (N : Network D P bits) (cell : N.Site → Fin C)
    (sites : N.Site ↪ Fin ns) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (owners : Fin ns → ℕ) (state : Site.Programs N) (bundle : J → Bundle) (body : J → List Factor)
    (bank : J → ℕ → Bool) (origins : Fin C → List J)
    (u : Fin T) (i : Fin (R.cells u).length)
local notation3 (prettyPrint := false) "num" => R.order ⟨u,i⟩
local notation3 (prettyPrint := false) "cellKey" => fun v => (cell v).val
local notation3 (prettyPrint := false) "program" => fun v => (state v).program
local notation3 (prettyPrint := false) "base" => FinalCell.countBase N cellKey program (num).val
local notation3 (prettyPrint := false) "counts" => (layouts u).gadgets*(layouts u).countWidth

/-- At the sparse task's true global cell number, append the actual source's
binding rows to the genuine sorted original directory. Every private-use ties
to the appropriate lane after the supplied inputs and count digits. -/
theorem sparse_seen {a : SignedTaskArena.Layout} {banks : CellBanks.Layout} {q : ReportCursor}
    (alloc : ReportAllocation a.before a.after banks (layouts u) (R.cells u) q)
    (template : ((R.cells u).get i).bundles=(origins num).map fun j =>
      physicalBundle (bundle j).header (body j) (bundle j).factors (bank j))
    (stride : ∀ j∈origins num, (bundle j).header.stride=bottomStride (bundle j).header.orig (bundle j).header.cap)
    (extent : ((R.cells u).get i).privateWires+((R.cells u).get i).supplied=base)
    (placed : CellPacket.Placed Origin) (field : SparseExterior.Field)
    (shape : placed.directory=FinalCell.directory owners N cellKey sites edges ports program (num).val
      (countFields base (layouts u).gadgets (layouts u).countWidth) ∧
      placed.privateWires=FinalCell.privateBits N cellKey program (num).val) :
    SparseExterior.logicalCell placed (seedExtras (R.cells u) q (num).val) field =
      FinalCell.withWiring (FinalCell.cellInput N cellKey sites edges ports owners program (num).val
        (layouts u).gadgets (layouts u).countWidth field.values) (supplements (base+counts) ((origins num).map bundle)) := by
  let row := (R.cells u).get i
  let cursor := ((R.cells u).take i.val).foldl (fun z x => x.after z) q
  have extra : seedExtras (R.cells u) q (num).val=supplements (base+counts) ((origins num).map bundle) := by
    have address : seedExtras (R.cells u) q (num).val=seedExtras (R.cells u) q row.number :=
      congrArg (seedExtras (R.cells u) q) (R.number u i).symm
    have actual := alloc.seedExtras_owned i
    change seedExtras (R.cells u) q row.number=bindingRows row.bundles (row.localStart cursor) at actual
    have calculate := bindingRows_physical (origins num) bundle body bank (row.localStart cursor) stride
    have start : (row.localStart cursor).privateUse=base+counts := congrArg (·+counts) extent
    exact (address.trans actual).trans ((congrArg (fun bs => bindingRows bs (row.localStart cursor)) template).trans
      (calculate.trans (congrArg (fun z => supplements z ((origins num).map bundle)) start)))
  change CellInput.mk (appendRows placed.directory _) placed.privateWires _=_
  rw [shape.1,shape.2,extra]
  rfl

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedBundleSortRoom
section
/-! # Dimensions of the actual six-word bundle sort and description prefix scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Epoch TeamScales Packing DeckGrid Inherited Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

private theorem padded_scans {J desc h cells : ℕ} (hh : 64≤h) (volume : J*desc ≤ 3*h^2+1)
    (positive : 1≤desc) (short : desc ≤ h) (small : cells ≤ h) :
    2^Nat.clog 2 J*desc < h^3 ∧ 2^Nat.clog 2 (cells+6*J+cells) ≤ h^3 := by
  have size : J ≤ J*desc := Nat.le_mul_of_pos_right _ positive
  have sq : h ≤ h^2 := (Nat.le_mul_of_pos_left h (by omega)).trans_eq (pow_two _).symm
  have cube : 64*h^2 ≤ h^3 := (Nat.mul_le_mul_right _ hh).trans_eq (by ring)
  have cost := Nat.mul_le_mul_right desc (CellPacketGeometry.LiveWords.pow_clog_le J)
  rw [show 2*(J+1)*desc=2*(J*desc)+2*desc by ring] at cost
  have pad := CellPacketGeometry.LiveWords.pow_clog_le (cells+6*J+cells)
  omega

private theorem birth_le_field {siteMass storage birth other room : ℕ}
    (h : max (15*siteMass) storage + max (max birth other) (max 1 (15*siteMass))+1 < room) :
    birth < room := by omega

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- Header constituent widths, original-description scan, and the padded
sort of six fields plus two markers for every real cell all fit the very
same native word as the signed packet. -/
theorem JointSchedule.eventually_signed_bundle_sort_room (b : JointSchedule s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let T := epochs s.τ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let axes := Fintype.card (Cube D)
      let J := (epochCopies S)^T*GridHosts.tileCount axes d
      let copies := width n s.α
      let cap := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
      let desc := seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)
      ∀ w ≥ 60*logWidth r n, ∀ cells ≤ r*n,
        copies < 2^w ∧ cap < 2^w ∧ desc < 2^w ∧ 2^Nat.clog 2 J*desc < 2^w ∧
          cells < 2^(60*logWidth r n) ∧ 2^Nat.clog 2 (cells+6*J+cells) ≤ 2^w := by
  filter_upwards [b.eventually_signed_original_bank header,b.eventually_signed_description_fit header,
    b.eventually_frozen_operand_room header (fun _ => 0),eventually_ge_atTop 64] with n charges length operands hn
  intro r T d axes J copies cap desc w hw cells hc
  let H := logWidth r n
  let h := 2^H
  have hr := stretch_one b.ρ n
  have rn : r*n ≤ h := by
    have pos : 2*r*n ≤ 2^H := by
      rw [show 2*r*n = 2*n*r by ring]
      dsimp only [H]
      rw [Shortening.PublicCapacity.public_logWidth]
      exact Nat.le_pow_clog (by decide) _
    have le : r*n ≤ 2*r*n := by nlinarith only
    exact le.trans pos
  have nh : n≤h := (Nat.le_mul_of_pos_left _ hr).trans rn
  have digits := operands w hw
  have low : max 2 (max copies cap) < 2^w := birth_le_field digits.1
  have charged := charges (fun _ : Fin J => (0 : Fin 1)) 0 0 0 (Nat.zero_le _) (Nat.zero_le _)
  change 0+0+(∑ _ : Fin J, if (0 : Fin 1)=0 then desc else 0) ≤ 3*(r*n)^2+1 at charged
  have raw : J*desc ≤ 3*(r*n)^2+1 := by
    simpa only [ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.zero_add] using charged
  have bigger : 3*(r*n)^2+1 ≤ 3*h^2+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rn 2)) 1
  have lib : 0 < BottomGridBank.bodyBudget cap := by
    unfold BottomGridBank.bodyBudget
    exact Nat.mul_pos (by omega) (by omega)
  have positive : 0<desc := lib.trans_le ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have fits := padded_scans (hn.trans nh) (raw.trans bigger) positive (length.trans nh) (hc.trans rn)
  have Hpos : 1≤H := (GeometryAdviceRate.indexWidths hr (by omega : 1≤n)).1
  have power : h^3 ≤ 2^(60*H) := (pow_mul 2 H 3).symm.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have farther : 2^(60*H) ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
  have up : h < 2^(60*H) := Nat.pow_lt_pow_right (by decide : 1<2) (by omega)
  exact ⟨by omega,by omega,(length.trans nh).trans_lt (up.trans_le farther),
    fits.1.trans_le (power.trans farther),(hc.trans rn).trans_lt up,fits.2.trans (power.trans farther)⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalScheduledCorePassing
section
/-! # Passing of the actual received cells on an original guarded source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing CellSparse Packing.BottomReports DiagonalTallyCellReports
open RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator
open scoped Classical

variable {D n d blocks b h K s R dim width word order batch M E Z high table rows coeff k B j : ℕ}
    {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {N : Network D P bits}
    (dir : CoreDirectory N n d blocks b h K R) (pin : Ports bits) (owner : Fin dir.siteRows → ℕ)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin dir.cells → List J)
    (v : dir.Route s × dir.Bank) {id : TableEntry n b h K s → ℕ} {gen : Fragment IO}
    (X : UncheckedCandidate id gen order word (R+1) dim width) (received : ReceivedRows X.layout dir.cells)
    (assigned : X.assigned=received.assigned N dir.cell dir.siteID dir.edgeID dir.portID dir.programs dir.owners
      dir.slot pin owner (fun c => (origins c).map bundle) v.1.val v.2)
    (source : ReceivedBounds received N dir.cell dir.siteID owner dir.programs host bundle origins M E Z high table rows
      (coeff*(TeamScales.logWidth batch order+1)^k))
    (scheduled : Diagonal.PrivateCellBudgetAt 3076 table (B+10) (j+1) rows coeff k order batch)

include assigned source scheduled in
/-- This provides the original-input passing proof required by the native
report completion, on the scheduled processor and its actual compact rows. -/
theorem CoreDirectory.receivedPassing (hn : 1≤order) (hr : 1≤batch) (format : 9≤rows)
    (localCap : M≤TeamScales.width order (1/5)) (privateCap : E≤TeamScales.width order (1/4))
    (positive : 0<word) (small : word≤order) (idBits : high.size+1≤B*(TeamScales.logWidth batch order+1)^j)
    (marked : 3*M+Z≤4*(M+E+1)^3) (guard : dir.Guard pin v) :
    ∀ t c, c ∈ X.assigned t → c.Passing word order := by
  have live := (dir.guard_iff_received pin owner source.ownerID v (received.countReports N dir.cell dir.programs)).mp guard
  have pass := scheduled_guarded_reports scheduled hn hr format localCap privateCap positive small idBits marked received
    N dir.cell dir.siteID dir.edgeID dir.portID dir.programs dir.owners dir.slot pin owner host bundle origins source v.1.val v.2 live
  rw [assigned]
  exact pass

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedReportCutPinned
section
/-! # Actual report inputs at the positive pinned preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout)
local notation "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable (width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (S : SourceReports ar owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local notation "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local notation3 (prettyPrint := false) "head" => fun c : RawBroadcast ar => (p(c)).bits
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable (wire : RawBroadcast ar → WireLayout (R+1) r link) (extent : ∀ c, (wire c).header=L.header)
local notation3 (prettyPrint := false) "extentEquiv(" c ")" =>
  HeaderExterior.changeLayout L (wire c) (extent c) (p(c)).bits
local notation3 (prettyPrint := false) "team(" c "," ext "," u ")" => U ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u
local notation3 (prettyPrint := false) "afterPin(" c "," ext "," u ")" => (team(c,ext,u)).pins
  ((Equiv.arrowCongr (finCongr (pinWidth ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u).symm) (Equiv.refl Bool))
    ((G.jointGuess ib hb sb).symm rawPin u))
local notation3 (prettyPrint := false) "pubAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (team(c,ext,u)).pub
local notation3 (prettyPrint := false) "macAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => CompactMachine.install gen n (team(c,ext,u)).routines
local notation3 (prettyPrint := false) "regAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.1
local notation3 (prettyPrint := false) "memAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.2
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)


set_option maxHeartbeats 400000
set_option maxRecDepth 7800

/-- The restored physical source follows the same pin digits, register bank
and memory as the positive preparation. Its report scanner and sparse
argument launcher realize the original report assignment on that prefix. -/
theorem routedPinnedPreparations_reportCut
    (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (wire c.val) ar (decodedBroadcast ar c.val)
      (p(c.val)).bits live (pubAt c.val) (macAt c.val) (regAt c.val) (memAt c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))
    (q : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v}) (reports : S.actual q.val) (u : Fin (R+1)) :
    let E := routedPinnedPreparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners
      S rawPin profile claim wire extent allowed checked honest frames builders source
    let full := E.symm ⟨q,reports⟩
    let ext := (headers).symm ⟨p(full.1),full.2.1⟩
    let starts := U ext
    let prefixes := fun u => (⟨_,full.2.2 u⟩ : (starts u).Prefix id)
    ∃ cur desc, Nonempty (ReportArgumentCut ((starts u).visited (prefixes u)).reports (reports u) cur desc) := by
  intro E full ext starts prefixes
  let retitle (k : RawBroadcast ar) : runs(k) ≃ BroadcastPreparations ar id wire head pubAt macAt regAt memAt k :=
    Equiv.sigmaCongr (extentEquiv(k)) (fun _ => Equiv.refl _)
  let accepted := fun k z => checked k ((retitle k).symm z)
  let relay := allBroadcastPreparedEquiv G ar owners id S wire fixed head live pubAt macAt regAt memAt
    allowed accepted honest frames builders source
  let observe (z : Σ c : RawBroadcast ar, runs(c)) :=
    let x := (headers).symm ⟨p(z.1),z.2.1⟩
    let pr : (U x u).Prefix id := ⟨_,z.2.2 u⟩
    ∃ cur desc, Nonempty (ReportArgumentCut ((U x u).visited pr).reports (reports u) cur desc)
  let read (z : Σ k : RawBroadcast ar, BroadcastPreparations ar id wire head pubAt macAt regAt memAt k) :=
    ∃ cur desc, broadcastReportCutAt ar id wire head pubAt macAt regAt memAt u (reports u) cur desc z
  have move (z : Σ k : RawBroadcast ar, BroadcastPreparations ar id wire head pubAt macAt regAt memAt k) :
      observe ((Equiv.sigmaCongrRight retitle).symm z) = read z := by
    obtain ⟨k,x,r⟩ := z
    rfl
  have restore : full=(Equiv.sigmaCongrRight retitle).symm (relay.symm ⟨q,reports⟩) := by
    dsimp only [full,E,routedPinnedPreparations,relay,accepted,retitle]
    simp only [Equiv.symm_trans_apply]
  change observe full
  apply ((congrArg observe restore).trans (move _)).mpr
  exact allBroadcastPreparedEquiv_exists_reportCut G ar owners id S wire fixed head live pubAt macAt regAt memAt
    allowed accepted honest frames builders source q reports u

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAdmittedReportCut
section
/-! # Reading report inputs on an admitted joint preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout)
local notation "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable (width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (S : SourceReports ar owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local notation "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local notation3 (prettyPrint := false) "head" => fun c : RawBroadcast ar => (p(c)).bits
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable (allowed : RawBroadcast ar → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)

/-- Read the native control and report outputs on a single positive
joint preparation, using its own parsed cube, external wire and pin. -/
def pinnedReportCutAt (full : Σ c : RawBroadcast ar, runs(c)) (u : Fin (R+1))
    {l : ReportLayout} {cs : List (ReportCell l)} (rows : ReportAssignments cs) : Prop :=
  let ext := (headers).symm ⟨p(full.1),full.2.1⟩
  let pr : (U ext u).Prefix id := ⟨_,full.2.2 u⟩
  ∃ cur desc, Nonempty (ReportArgumentCut ((U ext u).visited pr).reports rows cur desc)

variable (candidates : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim allowed template entries)

set_option maxHeartbeats 380000 in
/-- The admitted frame recovers the native scanner and sparse inputs for
every source proposal on its jointly restored preparation. -/
theorem AdmittedPinnedFrames.reportCut
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners, allowed (routeBroadcast ar owners q).val)
    (v : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v}) (reports : S.actual v.val) (u : Fin (R+1)) :
    pinnedReportCutAt G args live L fixed hw size base fit ar width U ib hb sb pinWidth id rawPin profile claim
      ((candidates.preparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners
        S rawPin profile claim allowed template entries checked honest).symm ⟨v,reports⟩) u (reports u) :=
  routedPinnedPreparations_reportCut G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners
    S rawPin profile claim candidates.wire candidates.extent allowed checked honest candidates.frame
    candidates.builder candidates.source v reports u

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAdmittedReportedRouteData
section
/-! # The jointly prepared route and its own physical report inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout)
local notation "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable (width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (S : SourceReports ar owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local notation "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local notation3 (prettyPrint := false) "head" => fun c : RawBroadcast ar => (p(c)).bits
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable (allowed : RawBroadcast ar → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)

variable (candidates : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim allowed template entries)

set_option maxHeartbeats 460000 in
/-- Package the actual source equivalence together with the scanner and
argument input realized by its very same inverse. Retyping the entire
package preserves the association between the returned route and its data. -/
noncomputable def AdmittedPinnedFrames.reportRouteData
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners, allowed (routeBroadcast ar owners q).val) :
    {e : (Σ c : RawBroadcast ar, runs(c)) ≃
        Σ v : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v}, S.actual v.val //
      ∀ v reports u, pinnedReportCutAt G args live L fixed hw size base fit ar width U ib hb sb pinWidth id
        rawPin profile claim (e.symm ⟨v,reports⟩) u (reports u)} := by
  refine ⟨candidates.preparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id
    owners S rawPin profile claim allowed template entries checked honest,?_⟩
  exact candidates.reportCut G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
    rawPin profile claim allowed template entries checked honest
/-- The executable route of this package is exactly the admitted joint
preparation equivalence; projection preserves its inverse on every input. -/
theorem AdmittedPinnedFrames.reportRouteData_val
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners, allowed (routeBroadcast ar owners q).val) :
    (candidates.reportRouteData G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries checked honest).val =
    candidates.preparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries checked honest := rfl


end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAdmittedReindexedReportData
section
/-! # Transporting a physical report and its route through one source equivalence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports


/-- A source report assignment together with the physical layout and the
precise ordered list of cells to which it applies. -/
abbrev ReportInputKey := (l : ReportLayout) × (cells : List (ReportCell l)) × ReportAssignments cells

/-- Record the layout, cell sequence and the sampled values in that order. -/
def ReportInputKey.ofRows {l : ReportLayout} {cells : List (ReportCell l)} (rows : ReportAssignments cells) :
    ReportInputKey := ⟨l,cells,rows⟩

private theorem reindexObservation {A B X Teams Key : Type*}
    (original : X ≃ A) (recode : A ≃ B) (read : X → Teams → Key → Prop)
    (aKey : A → Teams → Key) (bKey : B → Teams → Key)
    (same : ∀ b u, aKey (recode.symm b) u=bKey b u)
    (known : ∀ a u, read (original.symm a) u (aKey a u)) (b : B) (u : Teams) :
    read ((original.trans recode).symm b) u (bKey b u) :=
  (congrArg (read (original.symm (recode.symm b)) u) (same b u)).mp (known (recode.symm b) u)

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout)
local notation "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable (width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (S : SourceReports ar owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local notation "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local notation3 (prettyPrint := false) "head" => fun c : RawBroadcast ar => (p(c)).bits
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable (allowed : RawBroadcast ar → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)

variable (candidates : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim allowed template entries)

set_option maxHeartbeats 800000 in
/-- Reindex the source of the complete route-and-report package. The
directory and the actual report bits move together, so this applies even
when the two source indices use different dependent representations. -/
noncomputable def AdmittedPinnedFrames.reportRouteDataReindex
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners, allowed (routeBroadcast ar owners q).val)
    {Route : Type} {Report : Route → Type}
    (recode : S.Proposals ≃ (Σ v : Route, Report v))
    (key : (Σ v : Route, Report v) → Fin (R+1) → ReportInputKey)
    (same : ∀ z u, ReportInputKey.ofRows ((recode.symm z).2 u)=key z u) :
    {e : (Σ c : RawBroadcast ar, runs(c)) ≃ (Σ v : Route, Report v) //
      ∀ v reports u, pinnedReportCutAt G args live L fixed hw size base fit ar width U ib hb sb pinWidth id
        rawPin profile claim (e.symm ⟨v,reports⟩) u ((key ⟨v,reports⟩ u).2.2)} := by
  let data := candidates.reportRouteData G args live L fixed hw size base fit ar width U ib hb sb pinWidth id
    owners S rawPin profile claim allowed template entries checked honest
  let input (a : S.Proposals)
      (u : Fin (R+1)) := ReportInputKey.ofRows (a.2 u)
  let observed (full : Σ c : RawBroadcast ar, runs(c)) (u : Fin (R+1)) (k : ReportInputKey) :=
    pinnedReportCutAt G args live L fixed hw size base fit ar width U ib hb sb pinWidth id
      rawPin profile claim full u k.2.2
  have recorded : ∀ a u, observed (data.val.symm a) u (input a u) := by
    rintro ⟨q,rs⟩ u
    dsimp only [observed,input,ReportInputKey.ofRows]
    exact data.property q rs u
  exact ⟨data.val.trans recode,fun v r u => reindexObservation data.val recode observed input key same recorded ⟨v,r⟩ u⟩

/-- Projecting the reindexed package changes only the naming of its
source. The underlying physical preparation is the original admitted one. -/
theorem AdmittedPinnedFrames.reportRouteData_reindex_val
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners, allowed (routeBroadcast ar owners q).val)
    {Route : Type} {Report : Route → Type}
    (recode : S.Proposals ≃ (Σ v : Route, Report v))
    (key : (Σ v : Route, Report v) → Fin (R+1) → ReportInputKey)
    (same : ∀ z u, ReportInputKey.ofRows ((recode.symm z).2 u)=key z u) :
    (candidates.reportRouteDataReindex G args live L fixed hw size base fit ar width U ib hb sb pinWidth id
      owners S rawPin profile claim allowed template entries checked honest recode key same).val =
    (candidates.preparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id
      owners S rawPin profile claim allowed template entries checked honest).trans recode := rfl


end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAdmittedEquatedReportCut
section
/-! # Report readback on an identified preparation equivalence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports


variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout)
local notation "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable (width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (S : SourceReports ar owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local notation "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local notation3 (prettyPrint := false) "head" => fun c : RawBroadcast ar => (p(c)).bits
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable (allowed : RawBroadcast ar → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)

variable (candidates : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim allowed template entries)

set_option maxHeartbeats 1000000 in
/-- Observing the tuple selected by the original route equivalence recovers the
report at each team, including when the arithmetic source uses another indexing. -/
theorem AdmittedPinnedFrames.preparedReportCut
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners, allowed (routeBroadcast ar owners q).val)
    {Route : Type} {Report : Route → Type}
    (recode : S.Proposals ≃ (Σ v : Route, Report v))
    (key : (Σ v : Route, Report v) → Fin (R+1) → ReportInputKey)
    (same : ∀ z u, ReportInputKey.ofRows ((recode.symm z).2 u)=key z u)
    (original : (Σ c : RawBroadcast ar, runs(c)) ≃ (Σ v : Route, Report v))
    (identified : original = (candidates.preparations G args live L fixed hw size base fit ar width U ib hb sb
      pinWidth id owners S rawPin profile claim allowed template entries checked honest).trans recode)
    (v : Route) (reports : Report v) (u : Fin (R+1)) :
    pinnedReportCutAt G args live L fixed hw size base fit ar width U ib hb sb pinWidth id rawPin profile claim
      (original.symm ⟨v,reports⟩) u ((key ⟨v,reports⟩ u).2.2) := by
  let package := candidates.reportRouteDataReindex G args live L fixed hw size base fit ar width U ib hb sb
    pinWidth id owners S rawPin profile claim allowed template entries checked honest recode key same
  have align := candidates.reportRouteData_reindex_val G args live L fixed hw size base fit ar width U ib hb sb
    pinWidth id owners S rawPin profile claim allowed template entries checked honest recode key same
  rw [identified,←align]
  exact package.property v reports u

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAdmittedPreparedReportRows
section
/-! # Reading the original physical rows after reindexing the source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports


variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout)
local notation "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable (width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (S : SourceReports ar owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local notation "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local notation3 (prettyPrint := false) "head" => fun c : RawBroadcast ar => (p(c)).bits
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable (allowed : RawBroadcast ar → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)

variable (candidates : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim allowed template entries)

set_option maxHeartbeats 1000000 in
/-- Read the chronological report on its owning cell list, using the actual source
assignment as the result index. This also recovers tentative count and use bits. -/
theorem AdmittedPinnedFrames.preparedReceivedRowsCut
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners, allowed (routeBroadcast ar owners q).val)
    {Route : Type} {C : ℕ} {charts : Fin (R+1) → ReportLayout} (rows : Route → ReceivedRows charts C)
    (recode : S.Proposals ≃ (Σ v : Route, (u : Fin (R+1)) → ReportAssignments ((rows v).cells u)))
    (same : ∀ z u, ReportInputKey.ofRows ((recode.symm z).2 u)=ReportInputKey.ofRows (z.2 u))
    (original : (Σ c : RawBroadcast ar, runs(c)) ≃ (Σ v : Route, (u : Fin (R+1)) → ReportAssignments ((rows v).cells u)))
    (identified : original = (candidates.preparations G args live L fixed hw size base fit ar width U ib hb sb
      pinWidth id owners S rawPin profile claim allowed template entries checked honest).trans recode)
    (v : Route) (reports : (u : Fin (R+1)) → ReportAssignments ((rows v).cells u)) (u : Fin (R+1)) :
    pinnedReportCutAt G args live L fixed hw size base fit ar width U ib hb sb pinWidth id rawPin profile claim
      (original.symm ⟨v,reports⟩) u (reports u) :=
  candidates.preparedReportCut G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
    rawPin profile claim allowed template entries checked honest recode (fun z t => ReportInputKey.ofRows (z.2 t))
    same original identified v reports u

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedReportCutSupport
section
/-! # Restoring the whole indexed prefix on joint pre-call support -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open TeamContraction TeamContraction.ProcessorSlots CellMacro.Generator BorderVNP.Cube

variable {X : Type} {R n w axes box lanes selectors symbols : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {positive support : X → Prop} (U : {x // positive x} → Fin (R+1) → PinStart gen n w)
    (prepared : ∀ x : {x // positive x}, support x.val ↔ jointSupport id (U x))
    (T : {x // positive x ∧ support x} → Fin (R+1) → PositiveTeam id gen n w)
    (same : ∀ x u, (T x u).start=U ⟨x.val,x.property.1⟩ u)


private theorem castPrefix_pair {A B : PinStart gen n w} (h : A=B) (p : A.Prefix id) :
    (⟨B, Equiv.cast (congrArg (fun M : PinStart gen n w => M.Prefix id) h) p⟩ :
      Σ M : PinStart gen n w, M.Prefix id) = ⟨A,p⟩ := by
  subst B
  rfl

/-- The inverse restriction to supported teams recovers the entire indexed
starting machine and prefix, including the native pin return and every visit. -/
theorem positivePrefixes_symm_pair (a : (x : {x // positive x}) × ((u : Fin (R+1)) → (U x u).Prefix id))
    (u : Fin (R+1)) :
    let z := (positivePrefixes U prepared T same).symm a
    (⟨(T z.1 u).start,z.2 u⟩ : Σ M : PinStart gen n w, M.Prefix id) = ⟨U a.1 u,a.2 u⟩ := by
  let x : {x // positive x ∧ support x} := ⟨a.1.val,a.1.property,(prepared a.1).2 (fun v => ⟨a.2 v⟩)⟩
  exact castPrefix_pair (same x u).symm (a.2 u)

end RoutingISA.Evaluator.PinStart

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ i, (args i).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (width : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation "Cube" => Physical.Broadcast axes groups cap
local notation "Claim" => (Fin ((R+1)*dim*tally) → Bool)
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable {box lanes selectors symbols : ℕ} {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)

variable {Hist : Type} {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
    (code : Hist ↪ (Fin reserve → Bool))
    (valid : ∀ (i : Fin d → Bool) (p : PositiveFields reserve axes groups cap (R+1) dim tally),
      ParsedPreCall G args live L fixed hw size base fit width U ib hb sb pinWidth id i p → ∃ q, code q=p.profile)
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args live L fixed hw size base fit width U ib hb sb pinWidth id i ⟨code q,c,claim⟩) ≃
      Σ v : Route q,Report i q v)

local notation3 (prettyPrint := false) "prep" => jointPreparedFields (id := id) (gen := gen) G args live L fixed hw size base fit width U ib hb sb
  pinWidth code valid routed

variable {support : (Exterior R r link → Bool) → Prop}
    (prepared : ∀ x : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext},
      support x.val ↔ PinStart.jointSupport id (U x))
    (T : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext ∧ support ext} →
      Fin (R+1) → PositiveTeam id gen n w)
    (same : ∀ x u, (T x u).start=U ⟨x.val,x.property.1⟩ u)

local notation3 (prettyPrint := false) "decoded" => supportedPreparedFields G args live L fixed hw size base fit width
  U ib hb sb pinWidth code valid routed prepared T same


set_option maxHeartbeats 325000 in
/-- Joining the profile, relay, and proposed header reconstructs the actual
supported team and its entire prefix from the routed decoder, as one
dependent pair. Consequently every intermediate return may be read on it. -/
theorem supportedPreparedFields_symm_pair (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (u : Fin (R+1)) :
    let z := (decoded).symm ⟨i,q,v,c,a⟩
    let seen := (routed i q c).symm ⟨v,a⟩
    let ext := (headers).symm ⟨(⟨code q,seen.1,c⟩ : Fields),seen.2.1⟩
    let original : (U ext u).Prefix id := ⟨_,seen.2.2 u⟩
    (⟨(T z.1 u).start,z.2 u⟩ : Σ M : PinStart gen n w, M.Prefix id) = ⟨U ext u,original⟩ :=
  PinStart.positivePrefixes_symm_pair U prepared T same ((prep).symm ⟨i,q,v,c,a⟩) u

open RoutingISA.Evaluator.SignedPrep DiagonalTallyCellReports

set_option maxHeartbeats 400000 in
/-- Restore the fitted reports and the observed argument launcher on the
actual supported positive team's prefix. The layout, source tape and scalar
description are all retained. -/
theorem supportedPreparedFields_reportCut (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (u : Fin (R+1)) {l : ReportLayout} {cs : List (ReportCell l)}
    (rows : ReportAssignments cs) (cur : ReportCursor) (desc : ℕ) :
    let z := (decoded).symm ⟨i,q,v,c,a⟩
    let seen := (routed i q c).symm ⟨v,a⟩
    let ext := (headers).symm ⟨(⟨code q,seen.1,c⟩ : Fields),seen.2.1⟩
    let original : (U ext u).Prefix id := ⟨_,seen.2.2 u⟩
    Nonempty (ReportArgumentCut ((U ext u).visited original).reports rows cur desc) →
      Nonempty (ReportArgumentCut ((T z.1 u).start.visited (z.2 u)).reports rows cur desc) := by
  let observation (s : Σ M : PinStart gen n w, M.Prefix id) :=
    Nonempty (ReportArgumentCut (s.1.visited s.2).reports rows cur desc)
  exact (congrArg observation (supportedPreparedFields_symm_pair G args live L fixed hw size base fit width U ib hb sb
    pinWidth code valid routed prepared T same i q v c a u)).mpr


end TeamContraction

end BorderVNP
end Computability
end OAI
end
