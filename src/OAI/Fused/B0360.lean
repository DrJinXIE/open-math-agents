-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0330x0
import OAI.Fused.B0290
import OAI.Fused.B0346
import OAI.Fused.B0338
import OAI.Fused.B0347
import OAI.Fused.B0331
import OAI.Fused.B0194x2
import OAI.Fused.B0155x0
import OAI.Computability.BorderVNP.CubePhysicalOperandLedger
import OAI.Fused.B0267
import OAI.Fused.B0324
import OAI.Fused.B0308x1
import OAI.Fused.B0207x0
import OAI.Fused.B0342x0
import OAI.Fused.B0256
import OAI.Fused.B0349x0
import OAI.Fused.B0316
import OAI.Fused.B0193x0
import OAI.Fused.B0022
import OAI.Fused.B0257x0

-- SOURCE OAI.Computability.BorderVNP.PackedRoutingWideFields
section
/-! # Publishing narrow history widths alongside wider geometry controls

The original route and private-program widths remain on the history's own
word wires. The geometry emitter can use a larger word for cell addresses,
task controls and packet offsets by connecting high-order bits to its
already available false input. Cell and site IDs keep their original keys.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit

open Crossing CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Diagonal.ExternalSew.FieldExport
open private extend extend_value extend_map from OAI.Fused.B0290

variable {σ : Type*} {s m n C d k w b : ℕ} (F : Fields s m n C d k w σ)

/-- Zero-extend an unsigned MSB-first word by connecting existing pins. -/
def widthPins (h : w≤b) (zero : σ) (a : Fin w → σ) (j : Fin b) : σ :=
  extend zero a (b-w) (Fin.cast (by omega) j)

/-- The integer on the extended pins equals the original integer. -/
theorem widthPins_value (h : w≤b) (zero : σ) (a : Fin w → σ) (x : σ → Bool) (hz : x zero=false) :
    value (x ∘ widthPins h zero a) = value (x ∘ a) := by
  have atWidth (v : ℕ) (eq : b=w+v) :
      value (x ∘ fun j : Fin b => extend zero a v (Fin.cast eq j)) = value (x ∘ a) := by
    subst b
    change value (x ∘ extend zero a v) = _
    rw [extend_map,hz,extend_value]
  exact atWidth (b-w) (by omega)

/-- Width extension does not add gates to the public source. Site and cell
keys, pointers, and all attachment maps are forwarded directly. -/
def Fields.widenWidths (h : w≤b) (zero : σ) : Fields s m n C d k b σ :=
  { F with edgeWidth := fun e => widthPins h zero (F.edgeWidth e)
           auxWidth := fun v => widthPins h zero (F.auxWidth v)
           portWidth := fun p => widthPins h zero (F.portWidth p) }

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (site : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n)
    [Fintype σ]

omit [Fintype σ] in
/-- The same true network, staging sizes and sparse holes are represented
at the chosen external geometry width, including every unused pointer row. -/
theorem widened_represents (h : w≤b) (zero : σ) (x : σ → Bool) (hz : x zero=false)
    (rep : Represents N cell aux site edge port F x) :
    Represents N cell aux site edge port (F.widenWidths h zero) x := by
  refine ⟨rep.owner,rep.src,rep.dst,rep.attach,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [Fields.widenWidths,widthPins_value h zero _ x hz]
  exacts [rep.edge,rep.stage,rep.port,rep.edgeHole,rep.stageHole,rep.portHole]

/-- The shared sewn source supplies the required false input automatically. -/
theorem sewn_widened_represents {γ : Type*} [Fintype γ] (B : Fields s m n C d k w (σ ⊕ Bool))
    (source : Frame γ σ) (y : γ → Bool) (h : w≤b)
    (rep : Represents N cell aux site edge port B ((withSewnFields source).eval y)) :
    Represents N cell aux site edge port (B.widenWidths h (.inr false)) ((withSewnFields source).eval y) := by
  apply widened_represents B N cell aux site edge port h (.inr false) _ _ rep
  simp only [withSewnFields,Frame.subst_eval,constants_eval,Sum.elim_inr,id_eq]

end Packing.CellAddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalGroupedHosts
section
/-! # Recovering a sewn block host from the actual grouped terminal port

In the flattened network the original bundle and tile still label a grouped
external port. Its attachment supplies the vertex for every real processor
lane in that block and for every exterior interval endpoint.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Crossing Packing TeamContraction FieldExport
open scoped Classical

variable {R r t pins link inner n D groups tiles copies : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (pos : 0<tiles) (count : groups*copies = R+1)
    (L : Network D (Fin groups × Fin tiles) (fun _ => copies*blockWidth (r*n) tiles))

/-- Use the actual grouped argument's attachment. An index outside the initial
rectangle reads the first tile, the same convention as the bottom deck grid. -/
def attachedHosts : BlockHosts (FineView.layout L (groupedLane G tiles pos groups copies count))
    (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) tiles) := by
  refine ⟨fun z => L.attach ((teamBlocks groups copies count z.1).1,if hi : z.2 < tiles then ⟨z.2,hi⟩ else ⟨0,pos⟩),?_⟩
  intro p
  let a := groupedLane G tiles pos groups copies count p
  let g := blockWidth (r*n) tiles
  have coords := groupedLane_coordinates G pos groups copies count p
  have index : (teamOrdinal p).val/g < tiles := coords.2.1 ▸ a.1.2.isLt
  change L.attach a.1 = _
  apply congrArg L.attach
  apply Prod.ext
  · rfl
  · apply Fin.ext
    have raw : (rawBlock g p).2 = (teamOrdinal p).val/g := by rw [teamOrdinal_val]; rfl
    rw [raw,dite_eq_left index]
    exact coords.2.1

/-- The static pointer name used for each original team and block. -/
def attachedName (offset : Fin groups → ℕ) (copies team block : ℕ) : ℕ :=
  if h : team/copies < groups then offset ⟨team/copies,h⟩+block else 0

/-- All exported block pointers name exactly the physical attachment, including
tiles with no live processor lane. -/
theorem attached_name {s : ℕ} (site : L.Site ↪ Fin s) (offset : Fin groups → ℕ)
    (origin : ∀ z : Fin groups × Fin tiles, (site (L.attach z)).val = offset z.1+z.2.val)
    (u : Fin (R+1)) (i : ℕ) (hi : i < tiles) :
    attachedName offset copies u.val i = (site ((attachedHosts G pos count L).host (u,i))).val := by
  let group := (teamBlocks groups copies count u).1
  have fit : u.val/copies < groups := group.isLt
  rw [attachedName,dite_eq_left fit]
  change _ = (site (L.attach (group,if h : i<tiles then ⟨i,h⟩ else ⟨0,pos⟩))).val
  rw [dite_eq_left hi]
  exact (origin (group,⟨i,hi⟩)).symm

/-- The attachment-defined table agrees with the physical grid constructor's
retained vertex map at each original block. -/
theorem attached_eq_retained {q d : ℕ}
    (order : Fin (tileCount q d) ≃ (Fin q → Cover.Deck (d+2)))
    (position : (Fin q → Cover.Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (N : Network D (Fin groups × Fin (tileCount q d)) (fun _ => copies*inputBlockWidth r n q d))
    (keep : Retains (groupedBottom G q d order position groups copies) N) (u : Fin (R+1)) (i : ℕ) :
    (attachedHosts G Fintype.card_pos count N).host (u,i) =
      (blockHosts G q d order position groups copies count N keep).host (u,i) := by
  let grp := (teamBlocks groups copies count u).1
  let v : Fin (tileCount q d) := if h : i < tileCount q d then ⟨i,h⟩ else ⟨0,Fintype.card_pos⟩
  have owner : order v = baseHost order i := by
    dsimp only [v,baseHost,tileCount]
    split <;> rfl
  exact (keep.attach (grp,v)).trans (congrArg (fun z => keep.site ⟨grp,z⟩) owner)

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankBoxPhysical
section
/-! # Actual cable bases of a sewn paid-term site

Each paid-site input row names either an original term edge or a feeder
from a physical terminal. Its public base is the shared internal or supplied
wire address of that cable in the owning cell. The resulting box reads the
same paid-table addresses as the actual sewn output factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidPhysical

open Crossing Crossing.CellBox PaidBox CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals
open private bundleWidth from OAI.Fused.B0131x3
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev G := (output e p bin perm positive first q).layout

variable (s : A) (a : Fin e.count) (v : (e.net a).Site)

/-- The sewn site's name in the actual combining-step output. -/
def site : (G e p bin perm positive first q).Site := .inr ⟨s,.inr (.inr ⟨a,v⟩)⟩

/-- Incidence of a physical internal term cable or feeder at this bank site. -/
def cable (r : PaidBox.Bundle (e.net a) v) :
    {u : (G e p bin perm positive first q).Edge // (G e p bin perm positive first q).src u =
      site e p bin perm positive first q s a v ∨ (G e p bin perm positive first q).dst u =
        site e p bin perm positive first q s a v} := by
  rcases r with ⟨u,hu⟩ | ⟨u,hu⟩
  · refine ⟨.inr (.inr ⟨s,.inr (.inr ⟨a,u⟩)⟩), hu.imp ?_ ?_⟩ <;> exact congrArg (site e p bin perm positive first q s a)
  · exact ⟨.inr (.inr ⟨s,.inr (.inl (a,u))⟩),Or.inr (congrArg (site e p bin perm positive first q s a) hu)⟩

omit [Fintype P] in
private theorem cable_width (r : PaidBox.Bundle (e.net a) v) :
    (G e p bin perm positive first q).width (cable e p bin perm positive first q s a v r).val =
      (q s).val a * bundleWidth (e.net a) v r := by cases r <;> rfl

/-- The actual profile-internal cable words as a restriction of the complete sewn assignment. -/
def profileWires (y : (G e p bin perm positive first q).Assignment) :
    (e.profile (blocks p.layout bin perm m s) (q s).val).Assignment :=
  fun u => y (.inr (.inr ⟨s,u⟩))

omit [Fintype P] in
/-- Exact local factor of the sewn pack, read directly at the old one-copy table addresses. -/
theorem site_read (y : (G e p bin perm positive first q).Assignment) (x : Ports bits) :
    (G e p bin perm positive first q).read (output e p bin perm positive first q).table y x
      (site e p bin perm positive first q s a v) =
    ∏ i : Fin ((q s).val a), e.entry (selectedEntry e a v (q s).val (profileWires e p bin perm positive first q s y) i) :=
  rfl

private def oneLane (r : PaidBox.Bundle (e.net a) v) (k : Fin (bundleWidth (e.net a) v r)) :
    Lane (e.net a) v := Equiv.sumSigmaDistrib (fun r => Fin (bundleWidth (e.net a) v r)) ⟨r,k⟩

omit [NeZero D] in
private theorem orderedLane (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v)))
    (k : Fin (widths (e.net a) v r)) :
    (laneOrder (e.net a) v).symm (finSigmaFinEquiv ⟨r,k⟩) =
      oneLane e a v ((Fintype.equivFin _).symm r) k := by
  let read (z : Σ t, Fin (widths (e.net a) v t)) := oneLane e a v ((Fintype.equivFin _).symm z.1) z.2
  exact congrArg read ((finSigmaFinEquiv (n := widths (e.net a) v)).symm_apply_apply ⟨r,k⟩)

omit [Fintype P] in
private theorem readLane (y : (G e p bin perm positive first q).Assignment) (i : Fin ((q s).val a))
    (r : PaidBox.Bundle (e.net a) v) (k : Fin (bundleWidth (e.net a) v r)) :
    y (cable e p bin perm positive first q s a v r).val
      (Fin.cast (cable_width e p bin perm positive first q s a v r).symm (finProdFinEquiv (i,k))) =
    bankLanes e.net antipodalPosition (fun u => by obtain ⟨i,b⟩ := u; cases b <;> simp [antipodalPosition])
      (q s).val (profileWires e p bin perm positive first q s y) a v i (oneLane e a v r k) := by
  cases r <;> rfl

variable {C : Type} (cell : (G e p bin perm positive first q).Site → C)
  {edges ports sites : ℕ} (edgeID : (G e p bin perm positive first q).Edge ↪ Fin edges)
  (portID : P ↪ Fin ports) (aux : (G e p bin perm positive first q).Site → ℕ)

private abbrev V := site e p bin perm positive first q s a v
private abbrev c := cell (V e p bin perm positive first q s a v)

/-- Canonical cable-base column for the site's frozen public packet. -/
noncomputable def bases (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) : ℕ :=
  CellAddresses.wireBase (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)
    edgeID portID aux ⟨V e p bin perm positive first q s a v,rfl⟩
      (cable e p bin perm positive first q s a v ((Fintype.equivFin _).symm r))

/-- With the actual shared cable bases installed, every copied lane is the
one selected by the paid profile network on the cell's physical wire assignment. -/
theorem physical_data
    (g : Fin (CellAddresses.guessedSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)) → Bool)
    (z : Fin (CellAddresses.siteSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell) aux) → Bool)
    (x : Fin (CellAddresses.suppliedSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)) → Bool)
    (i : Fin ((q s).val a)) (k : Fin (arity e a v)) :
    let G := G e p bin perm positive first q
    let c := cell (V e p bin perm positive first q s a v)
    let b := bases e p bin perm positive first q s a v cell edgeID portID aux
    let bank := lookup (CellAddresses.bank G cell c aux g z x)
    let y := CellAddresses.assignment G cell c edgeID portID g x
    PaidBinding.data (widths (e.net a) v) ((q s).val a) b bank i k =
      PaidBox.data e a v (q s).val (profileWires e p bin perm positive first q s y) i k := by
  dsimp only
  let G := G e p bin perm positive first q
  let u := V e p bin perm positive first q s a v
  let c := cell u
  let w := widths (e.net a) v
  let b := bases e p bin perm positive first q s a v cell edgeID portID aux
  let bank := lookup (CellAddresses.bank G cell c aux g z x)
  let y := CellAddresses.assignment G cell c edgeID portID g x
  obtain ⟨⟨r,k⟩,rfl⟩ := (finSigmaFinEquiv (n := w)).surjective k
  let u' := (Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r
  let edge := cable e p bin perm positive first q s a v u'
  let lane := Fin.cast (cable_width e p bin perm positive first q s a v u').symm (finProdFinEquiv (i,k))
  have hv := CellAddresses.assignment_at G cell c edgeID portID aux g z x ⟨u,rfl⟩ edge lane
  have hpos : lane.val = i.val*w r+k.val := by simp [lane,u',w,widths,Nat.mul_comm,Nat.add_comm]
  change PaidBinding.data w ((q s).val a) b bank i (finSigmaFinEquiv ⟨r,k⟩) = _
  rw [PaidBinding.data,(finSigmaFinEquiv (n := w)).symm_apply_apply ⟨r,k⟩, PaidBox.data,orderedLane]
  exact (by simpa only [hpos,Nat.add_assoc,b,bases,bank,u',edge] using hv :
    bank (b r + i.val*w r+k.val) = y edge.val lane).trans
    (readLane e p bin perm positive first q s a v y i u' k)

local notation3 "G₀" => G e p bin perm positive first q
local notation3 "v₀" => V e p bin perm positive first q s a v
local notation3 "c₀" => cell v₀
local notation3 "copies₀" => Subtype.val (q s) a
local notation3 "bases₀" => bases e p bin perm positive first q s a v cell edgeID portID aux
local notation3 "widths₀" => widths (e.net a) v

variable (g : Fin (CellAddresses.guessedSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)) → Bool)
  (z : Fin (CellAddresses.siteSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell) aux) → Bool)
  (x : Fin (CellAddresses.suppliedSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)) → Bool)

local notation3 "bank₀" => lookup (CellAddresses.bank G₀ cell c₀ aux g z x)
local notation3 "y₀" => CellAddresses.assignment G₀ cell c₀ edgeID portID g x
local notation3 "profile₀" => profileWires e p bin perm positive first q s y₀

private theorem entry_eq (i : Fin copies₀) :
    PaidBinding.entryAt copies₀ e a v bases₀ bank₀ i = selectedEntry e a v (q s).val profile₀ i := by
  let encode (b : Lane (e.net a) v → Bool) : e.Entry :=
    ⟨a,v,(fun u k => b (.inl ⟨u,k⟩)),(fun u k => b (.inr ⟨u,k⟩))⟩
  let incoming := fun l => PaidBinding.data widths₀ copies₀ bases₀ bank₀ i (laneOrder (e.net a) v l)
  let exactBits := bankLanes e.net antipodalPosition (fun u => by obtain ⟨j,b⟩ := u; cases b <;> simp [antipodalPosition])
    (q s).val profile₀ a v i
  change encode incoming = encode exactBits
  apply congrArg encode
  funext l
  have h := physical_data e p bin perm positive first q s a v cell edgeID portID aux g z x i
    (laneOrder (e.net a) v l)
  exact h.trans (congrArg exactBits ((laneOrder (e.net a) v).symm_apply_apply l))

private theorem canonical_eq :
    PaidBinding.canonical widths₀ copies₀ bases₀ bank₀ = siteBank e a v (q s).val profile₀ := by
  have hd := funext fun i => funext fun k =>
    physical_data e p bin perm positive first q s a v cell edgeID portID aux g z x i k
  unfold PaidBinding.canonical siteBank
  rw [hd]

variable (siteID : (G e p bin perm positive first q).Site ↪ Fin sites) (id : ℕ) (boxes : List (List Factor))
local notation3 "off₀" => CellAddresses.siteBase G₀ cell c₀ siteID aux ⟨v₀,rfl⟩
local notation3 "dir₀" => PaidBinding.fragment widths₀ copies₀ off₀ id bases₀ boxes

/-- The emitted merged segment accepts exactly the intended private site word. Its
canonical value depends solely on the shared guessed and supplied cables, so it
can be used directly in the unique-staging sum for the entire cell. -/
theorem staging_iff (hsize : aux v₀ = copies₀*arity e a v + copies₀*arity e a v) :
    (∀ r ∈ (dir₀).records, r.Valid boxes bank₀) ↔ id < boxes.length ∧
      ∀ k : Fin (aux v₀), CellAddresses.siteWords G₀ cell c₀ siteID aux z ⟨v₀,rfl⟩ k =
        siteBank e a v (q s).val profile₀ k.val := by
  change (∀ r ∈ (BankPacket.Paid.rows widths₀).map
    (BankPacket.RecordCode.read (PaidBinding.fields widths₀ copies₀ off₀ id bases₀)), r.Valid boxes bank₀) ↔ _
  rw [PaidBinding.valid_iff, canonical_eq e p bin perm positive first q s a v cell edgeID portID aux g z x]
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨hi,fun k => ?_⟩
    exact (CellAddresses.site_at G₀ cell c₀ aux siteID g z x ⟨v₀,rfl⟩ k).symm.trans
      (h k.val (k.isLt.trans_le hsize.le))
  · rintro ⟨hi,h⟩
    refine ⟨hi,fun t ht => ?_⟩
    let k : Fin (aux v₀) := ⟨t,ht.trans_le hsize.symm.le⟩
    exact (CellAddresses.site_at G₀ cell c₀ aux siteID g z x ⟨v₀,rfl⟩ k).trans (h k)

/-- The actual merged-ID packet reads precisely the entries whose product is the
physical paid-term table of the sewn pack on this cell's wire assignment. -/
theorem observations_and_read (position : e.Entry → ℕ)
    (hbox : boxes.getD id [] = [tableFactor e position a v])
    (hvalid : ∀ r ∈ (dir₀).records, r.Valid boxes bank₀) (ports : Ports bits) :
    let entries := fun i => selectedEntry e a v (q s).val profile₀ i
    (dir₀).observations bank₀ = some (List.ofFn fun i => (false,some (position (entries i)))) ∧
    (G₀).read (output e p bin perm positive first q).table y₀ ports v₀ = ∏ i, e.entry (entries i) := by
  refine ⟨?_,site_read e p bin perm positive first q s a v y₀ ports⟩
  rw [PaidBinding.observations _ _ _ _ _ _ _ _ _ _ hbox hvalid]
  congr 2
  funext i
  rw [entry_eq e p bin perm positive first q s a v cell edgeID portID aux g z x i]

omit [NeZero D] in
/-- The slot supplied by the stable merged-ordinal frame resolves to the paid
factor when the fixed one-copy site directory is installed at that public row. -/
theorem box_lookup {S k w : ℕ} (position : e.Entry → ℕ) (input : BankBoxOrdinal.Input S k w → Bool)
    (owner : Fin S → ℕ) (table : Fin S → List (List Factor)) (site : Fin S)
    (ho : ∀ i, BankBoxOrdinal.ownerWord input i = owner i)
    (hc : ∀ i, BankBoxOrdinal.countWord input i = (table i).length)
    (room : ∀ c, (BankBoxOrdinal.table owner table c).length < 2^w)
    (paid : table site = [[tableFactor e position a v]]) :
    (BankBoxOrdinal.table owner table (owner site)).getD
      (ParseBatchSort.value (fun b => (BankBoxOrdinal.frame S k w).eval input (site,b))) [] =
        [tableFactor e position a v] := by
  let j : Fin (table site).length := ⟨0,by simp [paid]⟩
  have h := BankBoxOrdinal.frame_getD input owner table ho hc room site j []
  have hj : (table site).get j = [tableFactor e position a v] := by
    change (table site)[0]'j.isLt = _
    simp [paid]
  change (BankBoxOrdinal.table owner table (owner site)).getD
    (ParseBatchSort.value (fun b => (BankBoxOrdinal.frame S k w).eval input (site,b)) + 0) [] = _ at h
  rw [Nat.add_zero] at h
  exact h.trans hj

end Packing.PaidPhysical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankBoxTags
section
/-! # Exact paid-entry tags at a physical sewn site

The tagged polynomial-ring round carries an occurrence of the gadget label
of each selected one-copy matrix address. This is the same address that the
merged sparse box reports, irrespective of the value after specialization.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidPhysical

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals
open Diagonal.CellEntries
open scoped Classical

variable {D m : ℕ} [NeZero D] {E : Type*} [Field E] (e : PaidIdentity E D m)
    {P : Type*} {bits : P → ℕ} {Param Gadget : Type*} (src : Pack D P bits (Entry Param Gadget))
    (field : src.layout.Tables E) {A : Type} [Fintype A] (bin : src.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : src.layout.Edge → Bool) (first : Fin D × Bool)
    (q : ProfileCounts e (blocks src.layout bin perm m))

/-- The true factor in the tagged combining step at this paid site is the product of
the gadget events at the actual addresses reported by the sparse-box directory. -/
theorem tagged_read (position : e.Entry → Gadget) (s : A) (a : Fin e.count) (v : (e.net a).Site)
    (y : (roundTags src bin perm e position positive first q).layout.Assignment) (ports : Ports bits) :
    let p : Pack D P bits E := ⟨src.layout,field⟩
    let out := roundTags src bin perm e position positive first q
    out.layout.read out.table y ports (site e p bin perm positive first q s a v) =
      ∏ i : Fin ((q s).val a), gadget (Param := Param) (position (PaidBox.selectedEntry e a v (q s).val
        (profileWires e p bin perm positive first q s y) i)) := rfl

/-- Expanding the paid-site observation list never toggles the assignment sign. -/
theorem observed_sign {n : ℕ} (ids : Fin n → ℕ) :
    ((List.ofFn fun i => (false,some (ids i))).map Prod.fst).foldl Bool.xor false = false := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.ofFn_succ,List.map_cons,List.foldl_cons,Bool.xor_self] using ih (fun i => ids i.succ)

private theorem observed_ids {n : ℕ} (ids : Fin n → ℕ) :
    (List.ofFn fun i => (false,some (ids i))).filterMap Prod.snd = List.ofFn ids := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.ofFn_succ,ih]

open private count_ofFn_sum from OAI.Fused.B0155x0 in
/-- The natural-ID tally of the actual sparse gadget events is the gadget component
of the tagged product at each original position. An injective numbering permits the
paid entries to be merged with other kinds of gadgets in the shared count namespace. -/
theorem observed_count {Param Gadget : Type*} {n : ℕ} (pos : Fin n → Gadget) (number : Gadget ↪ ℕ)
    (g : Gadget) :
    ((List.ofFn fun i => (false,some (number (pos i)))).filterMap Prod.snd).count (number g) =
      (counters (∏ i, gadget (Param := Param) (pos i))).2 g := by
  classical
  rw [observed_ids, count_ofFn_sum, counters_prod (fun i => gadget (Param := Param) (pos i))
    (fun _ => WithZero.coe_ne_zero), counters_passed, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [gadget,counters_passed,Finsupp.single_apply,number.injective.eq_iff]

end Packing.PaidPhysical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPaidInstall
section
/-! # The installed public directory supplies the actual paid-site fragment

The stable site row supplies the staging offset and merged box ID. For each
incident bundle the endpoint pass chooses an end belonging to the site,
including at a loop. Therefore the full serialized record list generated
by the public stage is the list verified by the private physical-site proof.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidPhysical

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open BankJoint CellAddressPhysical CellAddressCircuit CellAddresses ParseBatchSort VPVNP.VerifierNetwork
open private paidReference from OAI.Fused.B0347
open scoped Classical

private theorem ownerBase {D edges ports : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (edgeID : N.Edge ↪ Fin edges) (portID : P ↪ Fin ports)
    (aux : N.Site → ℕ) (v : N.Site) (z : {z : N.Edge // N.src z = v ∨ N.dst z = v})
    (name : N.Edge) (hn : z.val = name) (side : Bool) (h : (if side then N.src name else N.dst name) = v) :
    (if side then wireBase N cell (cell (N.src name)) edgeID portID aux ⟨N.src name,rfl⟩ ⟨name,.inl rfl⟩
      else wireBase N cell (cell (N.dst name)) edgeID portID aux ⟨N.dst name,rfl⟩ ⟨name,.inr rfl⟩) =
        wireBase N cell (cell v) edgeID portID aux ⟨v,rfl⟩ z := by
  subst name
  rcases z with ⟨z,hz⟩
  cases side <;> dsimp only [Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> subst v <;> rfl

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev N := (output e p bin perm positive first q).layout

variable {n s k u C d h w : ℕ} (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k)
    (seed : S ↪ Fin n) (portID : P ↪ Fin u) (cell : (N e p bin perm positive first q).Site → Fin C)
    (aux : (N e p bin perm positive first q).Site → ℕ)
    {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
    (counts : Frame σ (S × Option (Fin e.count) × Fin w))
    (ids : Frame σ (Fin (siteCapacity e s n) × Fin w)) {x : σ → Bool}
    (rep : Represents (N e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
      (outputRows e p bin perm positive first q oldEdge seed) portID F x)
    (fit : ∀ c, let G := N e p bin perm positive first q
      guessedSize G cell c + siteSize G cell c aux + suppliedSize G cell c < 2^w)

include rep fit in
/-- Each actual operand of the canonical paid-site cable-base array is the
corresponding output of the installed geometry/address frame. -/
theorem installed_paidBase (t : S) (a : Fin e.count) (v : (e.net a).Site)
    (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) :
    rawWord e seed s k counts (CellAddressViews.frame F) ids x t
      (.inr ⟨.inr (.inr ⟨a,v⟩),some (some r)⟩) =
      bases e p bin perm positive first q t a v cell (outputRows e p bin perm positive first q oldEdge seed) portID aux r := by
  let V : TemplateSite e := .inr (.inr ⟨a,v⟩)
  let G := N e p bin perm positive first q
  let here : G.Site := .inr ⟨t,V⟩
  let B := PaidBox.Bundle (e.net a) v
  let code (z : B) : TemplateEdge e × Bool := match z with
    | .inl z => (.inr (.inr ⟨a,z.val⟩),decide ((e.net a).src z.val = v))
    | .inr u => (.inr (.inl (a,u.val)),false)
  let z := (Fintype.equivFin B).symm r
  let E := cable e p bin perm positive first q t a v z
  have href : reference e V r = some (code z) := by
    change paidReference e a v z = some (code z)
    cases z <;> rfl
  have hz : E.val = .inr (.inr ⟨t,(code z).1⟩) := by change (cable _ _ _ _ _ _ _ _ _ _ z).val = _; cases z <;> rfl
  have hs := reference_site e p bin perm positive first q t V r (code z).1 (code z).2 href
  have he := installed_endpoint_value e p bin perm positive first q oldSite oldEdge seed portID cell aux F counts ids rep fit t V r
    (code z).1 (code z).2 href
  rw [install_value] at he
  rw [he]
  change (if (code z).2 then wireBase G cell _ _ portID aux _ _ else wireBase G cell _ _ portID aux _ _) = _
  exact ownerBase G cell (outputRows e p bin perm positive first q oldEdge seed) portID aux here E
    (.inr (.inr ⟨t,(code z).1⟩)) hz (code z).2 hs

include rep fit in
/-- The frozen public packet generator produces exactly the private paid fragment at
the site offset, box-ID frame output, public count word, and shared cable bases. -/
theorem emitted_fragment (t : S) (a : Fin e.count) (v : (e.net a).Site)
    (hc : value (fun b => counts.eval x (t,some a,b)) = (q t).val a)
    (boxes : List (List CellSparse.Factor)) :
    let G := N e p bin perm positive first q
    let V : TemplateSite e := .inr (.inr ⟨a,v⟩)
    let here : G.Site := .inr ⟨t,V⟩
    let raw := rawWord e seed s k counts (CellAddressViews.frame F) ids x t
    let off := siteBase G cell (cell here) (siteRows e p oldSite seed) aux ⟨here,rfl⟩
    let id := value (fun b => ids.eval x (siteSlot e s (seed t) V,b))
    let physical := bases e p bin perm positive first q t a v cell (outputRows e p bin perm positive first q oldEdge seed) portID aux
    emitted e first raw V = (PaidBinding.fragment (PaidBox.widths (e.net a) v) ((q t).val a) off id physical boxes).records := by
  intro G V here raw off id physical
  have hs := installed_site_value e p bin perm positive first q oldSite oldEdge seed portID cell aux F counts ids rep fit t V
  rw [install_value] at hs
  have fields : (fun i : Operands e V => word e raw (pin e V i)) =
      PaidBinding.fields (PaidBox.widths (e.net a) v) ((q t).val a) off id physical := by
    funext i
    rcases i with _ | _ | h | r
    · exact hs
    · rfl
    · exact congrArg (fun c => PaidBox.header (PaidBox.widths (e.net a) v) c h) hc
    · exact installed_paidBase e p bin perm positive first q oldSite oldEdge seed portID cell aux F counts ids rep fit t a v r
  change (BankPacket.Paid.rows _).map (BankPacket.RecordCode.read (fun i : Operands e V => word e raw (pin e V i))) = _
  rw [fields]
  rfl

end Packing.PaidPhysical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalMergedCellRead
section
/-! # Constructing a routed cell readout from its actual original site directories

A stable physical site order fixes the prefix used to relocate each local box ordinal.
The selected merged box is the same original table and therefore the same observation
at every copy. The resulting CellRead supplies the exact reported count operand used
by the native tally program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open CellSparse
variable {Site : Type*} {count U : ℕ}

/-- Offset of a site's first box in the stable merged list of all original tables. -/
def boxOffset (order : Fin count ≃ Site) (source : Site → Directory) (v : Site) : ℕ :=
  (((List.ofFn order).take (order.symm v).val).flatMap fun j => (source j).boxes).length

private theorem split_site (order : Fin count ≃ Site) (v : Site) :
    List.ofFn order = (List.ofFn order).take (order.symm v).val ++ v ::
      (List.ofFn order).drop ((order.symm v).val+1) := by
  let i := order.symm v
  have hi : i.val < (List.ofFn order).length := by rw [List.length_ofFn]; exact i.isLt
  calc
    _ = (List.ofFn order).take i.val ++ (List.ofFn order).drop i.val := (List.take_append_drop ..).symm
    _ = _ := by rw [List.drop_eq_getElem_cons hi,List.getElem_ofFn]; simp [i]

/-- Reading a relocated local box ordinal in the physical merged table gives the
source site's original factors, at their original address within the site's box list. -/
theorem boxOffset_lookup (order : Fin count ≃ Site) (source : Site → Directory) (v : Site)
    (k : ℕ) (hk : k < (source v).boxes.length) :
    ((List.ofFn order).flatMap fun j => (source j).boxes).getD (boxOffset order source v+k) [] =
      (source v).boxes.getD k [] := by
  let before := ((List.ofFn order).take (order.symm v).val).flatMap fun j => (source j).boxes
  let after := ((List.ofFn order).drop ((order.symm v).val+1)).flatMap fun j => (source j).boxes
  have eq : (List.ofFn order).flatMap (fun j => (source j).boxes) = before ++ (source v).boxes ++ after := by
    conv_lhs => rw [split_site order v,List.flatMap_append,List.flatMap_cons]
    exact List.append_assoc .. |>.symm
  change ((List.ofFn order).flatMap fun j => (source j).boxes).getD (before.length+k) [] = _
  rw [eq,List.append_assoc,List.getD_append_right _ _ _ _ (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,List.getD_append _ _ _ _ hk]

/-- Merge the per-site source tables and rows with all ordinal relocations calculated
from their actual order. The reported count words occur only once per whole cell. -/
def mergedReadDirectory (order : Fin count ≃ Site) (source : Site → Directory)
    (reports : Fin U → List ℕ) : Directory :=
  Directory.mergeSites (List.ofFn order) (fun j => (source j).boxes)
    (fun j => (source j).records.map (Record.rebaseBox (boxOffset order source j))) (List.ofFn reports)

/-- Original site readbacks construct the complete physical cell readout directly.
There is no assumed merged count or assumed equality of local versus merged box IDs. -/
def CellRead.ofMerged (order : Fin count ≃ Site) (source : Site → Directory)
    (reports : Fin U → List ℕ) (bank : ℕ → Bool) (observed : Site → List (Bool × Option ℕ))
    (localFit : ∀ v, ∀ r ∈ (source v).records, r.BoxRefFits (source v).boxes.length)
    (reads : ∀ v, (source v).observations bank = some (observed v))
    (passing : (mergedReadDirectory order source reports).weight bank ≠ 0)
    (zeroAddr : ℕ) (references : Fin U → ℕ) : CellRead Site U where
  count := count
  order := order
  directory := mergedReadDirectory order source reports
  bank := bank
  reportLength := List.length_ofFn
  observed := observed
  reads := Directory.mergeSites_observations (List.ofFn order) source (boxOffset order source)
    (List.ofFn reports) bank observed (fun v _ => localFit v)
    (fun v _ => boxOffset_lookup order source v) (fun v _ => reads v)
  pass := passing
  zeroAddr := zeroAddr
  references := references

/-- If the original site's factor consists of the paid-site reads, their physical
gadget frequencies coincide with its complete tagged product for every numbered ID. -/
theorem paid_readback {Param : Type*} {m : ℕ} (selected : Fin m → Fin U) (g : Fin U) :
    ((List.ofFn fun i => (false,some (selected i).val)).filterMap Prod.snd).count g.val =
      (Diagonal.CellEntries.counters (∏ i, Diagonal.CellEntries.gadget (Param := Param) (selected i))).2 g :=
  Packing.PaidPhysical.observed_count selected ⟨Fin.val,Fin.val_injective⟩ g

/-- For a successful merged call, the integer sign is the product of the physical
site signs. In particular the positive checks and scalar-position reads of the tagged
grid and paid sites leave the passing assignment weight equal to one. -/
theorem CellRead.weight_one {Site : Type*} {U : ℕ} (c : CellRead Site U)
    (positive : ∀ v, ((c.observed v).map Prod.fst).foldl Bool.xor false = false) :
    c.directory.weight c.bank = 1 := by
  have merged (sites : List Site) : ((sites.flatMap c.observed).map Prod.fst).foldl Bool.xor false = false := by
    induction sites with
    | nil => rfl
    | cons v vs ih => simp [List.flatMap_cons,positive,ih]
  have nonzero := c.pass
  unfold Directory.weight at nonzero ⊢
  rw [c.reads] at nonzero ⊢
  simp only [merged, Bool.false_eq_true, ite_false] at nonzero ⊢
  split <;> simp_all

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeCellProduct
section
/-! # Reindexing the native owned-cell products over all private assignments

On each team the actual address test decides which directory rows are called.
With a faithful ordinal for the cells and the common ownership data, multiplying
these row products visits each cell once. Expanding its checked signed private
sum then enumerates one complete assignment of all the cell-local wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM CompactMachine CellMacro CellSparse
open scoped BigOperators Classical

variable {w : ℕ} {Cell : Type*} [Fintype Cell]

private theorem prod_filter {A R : Type*} [CommMonoid R] (p : A → Bool) (f : A → R) (xs : List A) :
    ((xs.filter p).map f).prod = (xs.map fun i => if p i then f i else 1).prod := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases h : p i <;> simp [h,ih]

/-- The true native owned-row product can be read in any finite naming of the same cells.
The unowned rows are inspected but contribute the multiplicative unit. -/
theorem Frame.ownedRows_product (f : Frame) (m : Memory w) (order : Fin f.count ≃ Cell)
    (value : ℕ → ℤ) (owner : Cell → ℕ) (amount : Cell → ℤ)
    (ownerAt : ∀ i : Fin f.count, (m (f.address i.val)).val = owner (order i))
    (valueAt : ∀ i : Fin f.count, owner (order i) = f.team → value i.val = amount (order i)) :
    ((f.ownedRows m 0 f.count).map value).prod = ∏ c, if owner c = f.team then amount c else 1 := by
  rw [ownedRows,prod_filter]
  have rangeEq : List.range' 0 f.count = List.ofFn (fun i : Fin f.count => i.val) := by
    apply List.ext_getElem <;> simp
  rw [rangeEq,List.map_ofFn,List.prod_ofFn,←order.prod_comp (fun c => if owner c = f.team then amount c else 1)]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_def,decide_eq_true_eq,ownerAt]
  split <;> first | rfl | exact valueAt _ ‹_›

/-- Multiplying the true row products on all teams gives precisely one factor for
each global cell. An unowned row can have arbitrary contents on that team. -/
theorem all_ownedRows_product {T : ℕ} (frames : Fin T → Frame) (mem : Fin T → Memory w)
    (order : ∀ t, Fin (frames t).count ≃ Cell) (owner : Cell → Fin T)
    (rows : Fin T → ℕ → CellInput) (cells : Cell → CellInput)
    (teamAt : ∀ t, (frames t).team = t.val)
    (ownerAt : ∀ t (i : Fin (frames t).count), ((mem t) ((frames t).address i.val)).val = (owner (order t i)).val)
    (cellAt : ∀ t (i : Fin (frames t).count), owner (order t i) = t → rows t i.val = cells (order t i)) :
    (∏ t : Fin T, (((frames t).ownedRows (mem t) 0 (frames t).count).map fun i => (rows t i).weight).prod) =
      ∏ c, (cells c).weight := by
  have row (t : Fin T) := (frames t).ownedRows_product (mem t) (order t) (fun i => (rows t i).weight)
    (fun c => (owner c).val) (fun c => (cells c).weight) (ownerAt t)
    (fun i eq => congrArg CellInput.weight (cellAt t i (Fin.ext (eq.trans (teamAt t)))))
  simp_rw [row,teamAt,←Fin.ext_iff]
  rw [Finset.prod_comm]
  simp

/-- The product of native cell call weights expands into one sum over all independent
private bit assignments. Each directory reads exactly those bits followed by its fixed
external data. -/
theorem all_ownedRows_private_sum {T : ℕ} (frames : Fin T → Frame) (mem : Fin T → Memory w)
    (order : ∀ t, Fin (frames t).count ≃ Cell) (owner : Cell → Fin T)
    (rows : Fin T → ℕ → CellInput) (cells : Cell → CellInput)
    (teamAt : ∀ t, (frames t).team = t.val)
    (ownerAt : ∀ t (i : Fin (frames t).count), ((mem t) ((frames t).address i.val)).val = (owner (order t i)).val)
    (cellAt : ∀ t (i : Fin (frames t).count), owner (order t i) = t → rows t i.val = cells (order t i)) :
    (∏ t : Fin T, (((frames t).ownedRows (mem t) 0 (frames t).count).map fun i => (rows t i).weight).prod) =
      ∑ z : (c : Cell) → Fin (cells c).privateWires → Bool,
        ∏ c, (cells c).directory.weight (lookup (List.ofFn (z c) ++ (cells c).external)) := by
  rw [all_ownedRows_product frames mem order owner rows cells teamAt ownerAt cellAt]
  simp only [CellInput.weight,Finset.prod_univ_sum,Fintype.piFinset_univ]

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointCellProducts
section
/-! # Expansion of the actual per-team preparations and owned sparse cell sums -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator
open scoped BigOperators Classical

variable {teams w n : ℕ} {gen : Fragment IO}
    {Prefix : Fin teams → Type} [∀ u, Fintype (Prefix u)]
    (pub : Fin teams → Arg → Word w) (mem : ∀ u, Prefix u → Memory w)
    (rows : ∀ u a, GeneratedCells gen n (pub u) (mem u a))

/-- Physical cell IDs for one tuple of completed preparations. Each team
sees its actual directory and executes exactly the rows of its own group. -/
structure JoinedCells (a : ∀ u, Prefix u) where
  /-- The cell names of this profile's attained network. -/
  Cell : Type
  [finite : Fintype Cell]
  /-- Native row enumeration at each team. -/
  order : ∀ u, Fin (Frame.ofMemory (pub u) (mem u (a u))).count ≃ Cell
  /-- Chosen owner of each cell, after the true selector-length declaration. -/
  owner : Cell → Fin teams
  /-- Exact sparse private cell input at its owning team. -/
  cells : Cell → CellInput
  /-- The stored team number equals the running team. -/
  teamAt : ∀ u, (Frame.ofMemory (pub u) (mem u (a u))).team = u.val
  /-- The native ownership test sees the actual group owner's number. -/
  ownerAt : ∀ u (i : Fin (Frame.ofMemory (pub u) (mem u (a u))).count),
    (mem u (a u) ((Frame.ofMemory (pub u) (mem u (a u))).address i.val)).val = (owner (order u i)).val
  /-- The physically supplied generated input on each owned row is this cell's input. -/
  cellAt : ∀ u (i : Fin (Frame.ofMemory (pub u) (mem u (a u))).count),
    owner (order u i) = u → (rows u (a u)).cell i.val = cells (order u i)

attribute [instance] JoinedCells.finite

section

variable {pub mem rows}

/-- The actual guessed interior bit vectors in every cell of this prepared
profile, in the order consumed by its generated sparse statement. -/
abbrev JoinedCells.Private {a : ∀ u, Prefix u} (J : JoinedCells pub mem rows a) :=
  (c : J.Cell) → Fin (J.cells c).privateWires → Bool

/-- Signed output of the private cell programs on those precise guessed
bits followed by the true external argument wires. -/
noncomputable def JoinedCells.privateWeight {a : ∀ u, Prefix u} (J : JoinedCells pub mem rows a)
    (z : J.Private) : ℤ :=
  ∏ c, (J.cells c).directory.weight (CellSparse.lookup (List.ofFn (z c) ++ (J.cells c).external))

end

/-- All true preparation rows and their private cell inputs can be summed
globally before evaluating the tally continuation. Each cell contributes
once regardless of the number of teams and of its current public owner. -/
theorem joint_private_sum (state : ∀ u, Prefix u → ℤ) (reader : ∀ u, Prefix u → ℤ)
    (joint : ∀ a : ∀ u, Prefix u, JoinedCells pub mem rows a) :
    (∏ u : Fin teams, ∑ a : Prefix u, state u a * ((rows u a).product * reader u a)) =
    ∑ a : ∀ u, Prefix u, ∑ z : (joint a).Private,
      (∏ u, state u (a u)) * (joint a).privateWeight z * (∏ u, reader u (a u)) := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
  intro a _
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  let J := joint a
  have cell := all_ownedRows_private_sum (fun u => Frame.ofMemory (pub u) (mem u (a u)))
    (fun u => mem u (a u)) J.order J.owner (fun u => (rows u (a u)).cell) J.cells J.teamAt J.ownerAt J.cellAt
  change _ * ((∏ u, (rows u (a u)).product) * _) = _
  change (∏ u, (rows u (a u)).product) = ∑ z : J.Private, J.privateWeight z at cell
  rw [cell,← mul_assoc,Finset.mul_sum,Finset.sum_mul]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalNativeAssignments
section
/-! # Reconstructing one physical cube path from routed payloads and staged private cell bits

A cell's flat private vector consists of internal cable lanes followed by the site's
staging slabs. Once the delivered exterior data and internal cables are known, the
passing staging checks fix each of the latter words. Combining this bijection with the
selector-dependent division of cube payloads leaves exactly one full assignment per path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Cube.Scatter.Assignment
open scoped BigOperators Classical

variable {D m vMax : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} (N : Network D P bits)
    (cell : N.Site → Cell) (edgeID : N.Edge ↪ Fin m) (siteID : N.Site ↪ Fin vMax) (aux : N.Site → ℕ)

/-- The internal-wire part of the actual flat choice vector of a cell. -/
noncomputable def privateWires (c : Cell) (raw : Fin (externalBase N cell c aux) → Bool) :
    Fin (guessedSize N cell c) → Bool := fun i => raw (Fin.castAdd (siteSize N cell c aux) i)

/-- The site-staging part of the same choice vector. -/
noncomputable def privateStaging (c : Cell) (raw : Fin (externalBase N cell c aux) → Bool) :
    Fin (siteSize N cell c aux) → Bool := fun i => raw (Fin.natAdd (guessedSize N cell c) i)

@[simp] private theorem privateWires_append (c : Cell) (g : Fin (guessedSize N cell c) → Bool)
    (st : Fin (siteSize N cell c aux) → Bool) : privateWires N cell aux c (Fin.append g st) = g := by
  funext i
  exact Fin.append_left ..

@[simp] private theorem privateStaging_append (c : Cell) (g : Fin (guessedSize N cell c) → Bool)
    (st : Fin (siteSize N cell c aux) → Bool) : privateStaging N cell aux c (Fin.append g st) = st := by
  funext i
  exact Fin.append_right ..

/-- Site staging words required for this fixed outside data and choice of internal wires. -/
abbrev Expected := (c : Cell) → (Fin (guessedSize N cell c) → Bool) →
  ∀ v : {v : N.Site // cell v = c}, Fin (aux v.val) → Bool

/-- The flat native private wires accepted by the site staging checks, before filtering
by the actual arithmetic and Boolean local table entries. -/
abbrev Staged (expected : Expected N cell aux) :=
  {raw : (c : Cell) → Fin (externalBase N cell c aux) → Bool // ∀ c,
    siteWords N cell c siteID aux (privateStaging N cell aux c (raw c)) =
      expected c (privateWires N cell aux c (raw c))}

/-- The staged physical private vectors and the internal edge assignments are in
bijection for this outside data. Both directions use the actual slab index maps. -/
noncomputable def insideEquiv (expected : Expected N cell aux) :
    Staged N cell siteID aux expected ≃ ((c : Cell) → N.InsideAssignment cell c) where
  toFun z c := guessedWords N cell c edgeID (privateWires N cell aux c (z.val c))
  invFun inside := ⟨fun c => let wire := (guessedWords N cell c edgeID).symm (inside c)
    Fin.append wire ((siteWords N cell c siteID aux).symm (expected c wire)),by
      intro c
      simp⟩
  left_inv z := by
    apply Subtype.ext
    funext c i
    simp only [Equiv.symm_apply_apply]
    have he := (siteWords N cell c siteID aux).symm_apply_eq.mpr (z.property c).symm
    cases i using Fin.addCases with
    | left i => simp [privateWires,Fin.append_left]
    | right i => rw [Fin.append_right,he]; rfl
  right_inv inside := by
    funext c
    simp

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Cell]
variable (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)

/-- The public cube selectors followed by the actual shared and team-private payload
indices. The assignment of symbols to teams can depend on the entire selector tuple. -/
abbrev Routed := (u : Packet n d blocks → Selector n K h) × Choices b s u (chosen b s u) (owners u)

/-- Physical chronological assignment space after fixing the outer epoch and bottom-grid
choices: routed packet data first, then one flat, correctly staged private vector per cell. -/
abbrev ChoicesWithCells (expected : Routed (b := b) (s := s) owners → Expected N cell aux) :=
  (q : Routed (b := b) (s := s) owners) × Staged N cell siteID aux (expected q)

/-- Every reconstructed physical path has exactly one set of routed choices and correctly
staged private cell bits, and conversely. The exterior term and team owners are read from
its own selectors. -/
noncomputable def pathEquiv (expected : Routed (b := b) (s := s) owners → Expected N cell aux) :
    ChoicesWithCells N cell siteID aux owners expected ≃ Path N cell n d blocks b h K s := by
  let e : ChoicesWithCells N cell siteID aux owners expected ≃
      AdaptiveDistributedPath N cell n d blocks b h K s owners :=
    { toFun z := (insideEquiv N cell edgeID siteID aux (expected z.1) z.2,z.1)
      invFun z := ⟨z.2,(insideEquiv N cell edgeID siteID aux (expected z.2)).symm z.1⟩
      left_inv := fun ⟨q,z⟩ => by simp
      right_inv := fun ⟨inside,q⟩ => by simp }
  exact e.trans (adaptivePathEquiv N cell n d blocks b h K s owners).symm

omit [DecidableEq Cell] in
/-- Reindex the signed sum on the actual staged-wire choice space by all physical
paths, carrying arbitrary further path-dependent tally or residue factors along. -/
theorem sum_paths {A : Type*} [AddCommMonoid A] (expected : Routed (b := b) (s := s) owners → Expected N cell aux)
    [Fintype (ChoicesWithCells N cell siteID aux owners expected)]
    [Fintype (Path N cell n d blocks b h K s)] (f : Path N cell n d blocks b h K s → A) :
    (∑ z : ChoicesWithCells N cell siteID aux owners expected,
      f (pathEquiv N cell edgeID siteID aux owners expected z)) = ∑ a, f a :=
  (pathEquiv N cell edgeID siteID aux owners expected).sum_comp f

variable {Hidden : Type*}

/-- The original bottom-grid choices are read from actual flat private vectors before
the remaining staging words are checked against the appropriate completion. -/
abbrev CheckedCells (expected : Hidden → Routed (b := b) (s := s) owners → Expected N cell aux)
    (extract : Routed (b := b) (s := s) owners → ((c : Cell) → Fin (externalBase N cell c aux) → Bool) → Hidden) :=
  (q : Routed (b := b) (s := s) owners) × {raw : (c : Cell) → Fin (externalBase N cell c aux) → Bool //
    ∀ c, siteWords N cell c siteID aux (privateStaging N cell aux c (raw c)) =
      expected (extract q raw) q c (privateWires N cell aux c (raw c))}

/-- Factoring out the independent bottom-grid witnesses is a bijection whenever their
bits can be recovered from the actual completed private slabs. Thus the native ordering
of selector, routed bits and private cell guesses yields one bottom witness and one
physical path, with no duplicate completions. -/
noncomputable def checkedPathEquiv
    (expected : Hidden → Routed (b := b) (s := s) owners → Expected N cell aux)
    (extract : Routed (b := b) (s := s) owners → ((c : Cell) → Fin (externalBase N cell c aux) → Bool) → Hidden)
    (recovered : ∀ q z (raw : Staged N cell siteID aux (expected z q)), extract q raw.val = z) :
    CheckedCells N cell siteID aux owners expected extract ≃ (Hidden × Path N cell n d blocks b h K s) := by
  let recover : CheckedCells N cell siteID aux owners expected extract ≃
      (Σ z, ChoicesWithCells N cell siteID aux owners (expected z)) :=
    { toFun := fun ⟨q,raw⟩ => ⟨extract q raw.val,q,raw.val,raw.property⟩
      invFun := fun ⟨z,q,raw⟩ => ⟨q,raw.val,by
        rw [recovered q z raw]
        exact raw.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨z,q,⟨raw,stage⟩⟩
        have eq : extract q raw = z := recovered q z ⟨raw,stage⟩
        subst z
        rfl }
  exact (recover.trans (Equiv.sigmaCongrRight fun z => pathEquiv N cell edgeID siteID aux owners (expected z))).trans
    (Equiv.sigmaEquivProd Hidden (Path N cell n d blocks b h K s))

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalBottomExtraction
section
/-! # Extracting bottom-grid private choices from true staged physical cell vectors

Each original bottom copy keeps its independent fine-wire bits at the front of its
private slab. The final stage may place many such copies at one host site. Their
addresses use the actual source offset, copy ordinal and one-copy stride.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports
open scoped Classical

variable {D m siteMax n d blocks b h K s : ℕ} {P : Type*} {bits : P → ℕ}
    {Cell : Type} [DecidableEq Cell] (N : Network D P bits) (cell : N.Site → Cell)
    (siteID : N.Site ↪ Fin siteMax) (aux : N.Site → ℕ)

/-- Location of a bottom bundle inside the retained auxiliary bank of an actual final site. -/
structure BottomLocation (slab : Slab) (copies : ℕ) where
  /-- Final host of the inherited original site. -/
  site : N.Site
  /-- First bit of the packed original copies in the site's final staging bank. -/
  offset : ℕ
  /-- All copies fit the declared site-local interval. -/
  fits : offset + copies*slab.stride ≤ aux site

variable {slab : Slab} {copies : ℕ}

/-- Physical site-local address of the selected original copy and one-copy bit. -/
def BottomLocation.lane (p : BottomLocation N aux slab copies) (i : Fin copies) (j : Fin slab.stride) :
    Fin (aux p.site) :=
  ⟨p.offset+(finProdFinEquiv (i,j)).val,(Nat.add_lt_add_left (finProdFinEquiv (i,j)).isLt _).trans_le p.fits⟩

/-- Read a complete original bottom copy from its true site slot in the flat private
vector of its current host cell. -/
noncomputable def BottomLocation.read (p : BottomLocation N aux slab copies)
    (raw : (c : Cell) → Fin (externalBase N cell c aux) → Bool) (i : Fin copies) : Fin slab.stride → Bool :=
  fun j => siteWords N cell (cell p.site) siteID aux
    (privateStaging N cell aux (cell p.site) (raw (cell p.site))) ⟨p.site,rfl⟩ (BottomLocation.lane N aux p i j)

variable {Team : Type*} {J : Type*} (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slabs : J → Slab) (mult : J → ℕ)

/-- The independent original within-cell wire choices in every bottom copy. -/
abbrev BottomChoices := (j : J) → Fin (mult j) → Fin (slabs j).guessed → Bool

variable (locations : ∀ _q : Routed (b := b) (s := s) owners, ∀ j, BottomLocation N aux (slabs j) (mult j))

/-- Decode every original fine-wire choice from the actual physical bank, independently
of any field values of the selected table entries. -/
noncomputable def extractBottom (q : Routed (b := b) (s := s) owners)
    (raw : (c : Cell) → Fin (externalBase N cell c aux) → Bool) : BottomChoices slabs mult :=
  fun j i => (slabs j).extractGuess (BottomLocation.read N cell siteID aux (locations q j) raw i)

variable (expected : BottomChoices slabs mult → Routed (b := b) (s := s) owners → Expected N cell aux)

/-- The inherited stage retains the one-copy original completion at the true location.
Only the non-guess fields can depend on the supplied data, input pins and use flags. -/
def BottomImages : Prop :=
  ∀ z q j i (g : Fin (guessedSize N cell (cell (locations q j).site)) → Bool),
    ∃ supplied incoming use, ∀ k,
      expected z q (cell (locations q j).site) g ⟨(locations q j).site,rfl⟩ (BottomLocation.lane N aux (locations q j) i k) =
        (slabs j).complete (z j i) supplied incoming use k

omit [DecidableEq Cell] in
/-- The actual decoder is a left inverse for the staged choices of every bottom bundle.
The rest of the current site bank may contain additional inherited data. -/
theorem recover_bottom (images : BottomImages N cell aux owners slabs mult locations expected)
    (q : Routed (b := b) (s := s) owners) (z : BottomChoices slabs mult)
    (raw : Staged N cell siteID aux (expected z q)) :
    extractBottom N cell siteID aux owners slabs mult locations q raw.val = z := by
  funext j i
  let p := locations q j
  let g := privateWires N cell aux (cell p.site) (raw.val (cell p.site))
  obtain ⟨u,x,r,body⟩ := images z q j i g
  have atSite := raw.property (cell p.site)
  have read : BottomLocation.read N cell siteID aux p raw.val i = (slabs j).complete (z j i) u x r := by
    funext k
    exact (congrFun (congrFun atSite ⟨p.site,rfl⟩) (BottomLocation.lane N aux p i k)).trans (body k)
  change (slabs j).extractGuess (BottomLocation.read N cell siteID aux p raw.val i) = z j i
  rw [read,Slab.extract_complete]

/-- Reindex native selectors, routed payloads and all complete private vectors by the
actual bottom-grid witnesses and cube path. No abstract decoder or assumed inverse
is required once the final site banks contain the true bottom-copy images. -/
noncomputable def bottomPathEquiv (edgeID : N.Edge ↪ Fin m)
    (images : BottomImages N cell aux owners slabs mult locations expected) :
    CheckedCells N cell siteID aux owners expected (extractBottom N cell siteID aux owners slabs mult locations) ≃
      (BottomChoices slabs mult × Path N cell n d blocks b h K s) :=
  checkedPathEquiv N cell edgeID siteID aux owners expected (extractBottom N cell siteID aux owners slabs mult locations)
    (recover_bottom N cell siteID aux owners slabs mult locations expected images)

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBottomChoices
section
/-! # The true original parse-grid hidden choices in the native private bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellAddresses GridPlacement Cover TeamContraction ParseBatch.Prewire
open BorderVNP.Cube.Physical.NativeAssignments BottomReports
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- A leaf and original routed tile name the physical bottom slab inherited
by a final site. Each copy reads all private fine wires in that tile. -/
abbrev OriginalTile (leaves q depth : ℕ) := Fin leaves × (Fin q → Deck (depth+2))

variable {leaves copies rows : ℕ} (edgeID : (W.routedFine position).Edge ↪ Fin rows)
    (slabs : OriginalTile leaves q depth → Slab)
    (widths : ∀ j, (slabs j).guessed = guessedSize (W.routedFine position) (cell position W.route) j.2)

/-- The physical flat guessed prefix of one original tile is the named
wire assignment used by the routed private factor semantics. -/
noncomputable def tileGuesses (j : OriginalTile leaves q depth) :
    (Fin (slabs j).guessed → Bool) ≃ (W.routedFine position).InsideAssignment (cell position W.route) j.2 :=
  ((finCongr (widths j)).arrowCongr (Equiv.refl Bool)).trans
    (guessedWords (W.routedFine position) (cell position W.route) j.2 edgeID)

/-- Bijection from the original slabs extracted by the physical private
machine to exactly the independently conditioned fine bits in every batch.
The copy and tile indices are transposed but every named cable remains
at its genuine sparse row and within-word position. -/
noncomputable def bottomChoicesEquiv :
    BottomChoices slabs (fun _ => copies) ≃ (Fin leaves → Fin copies → W.Hidden position) where
  toFun z leaf copy tile := W.tileGuesses position edgeID slabs widths (leaf,tile) (z (leaf,tile) copy)
  invFun z j copy := (W.tileGuesses position edgeID slabs widths j).symm (z j.1 copy j.2)
  left_inv z := by funext j copy; exact (W.tileGuesses position edgeID slabs widths j).symm_apply_apply _
  right_inv z := by funext leaf copy tile; exact (W.tileGuesses position edgeID slabs widths _).apply_symm_apply _

/-- Reading back an original cell's private cable directly from the raw bank,
after cast of the declared guessed width. -/
theorem bottomChoicesEquiv_read (z : BottomChoices slabs (fun _ => copies))
    (leaf : Fin leaves) (copy : Fin copies) (tile : Fin q → Deck (depth+2)) :
    W.bottomChoicesEquiv position edgeID slabs widths z leaf copy tile =
      guessedWords (W.routedFine position) (cell position W.route) tile edgeID
        (fun j => z (leaf,tile) copy (Fin.cast (widths (leaf,tile)).symm j)) := rfl

end Packing.DeckGrid.WiredWitness

namespace Diagonal.CellEntries.PacketPlacement

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical

variable {D cn cd cb ch cK cs exp : ℕ} {Team Param Gadget Hidden Native : Type}
    [Fintype Team] [Fintype Param] {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (packet : PacketPlacement Team cn cd cb ch cK N) (tags : Hidden → Tracked Team Param Gadget exp N)
    (bank : Ports bits) (pos : TableEntry cn cb ch cK cs → Gadget)
    (decode : Native ≃ Hidden × Physical.Path N packet.cell cn cd packet.blocks cb ch cK cs)

/-- Filter exactly the real local tagged zero-one and padding guards after
reconstructing the original hidden assignments and final cube payloads.
The resulting fiber is the one inside the public row's Assigned.Path. -/
noncomputable def passingEquiv :
    {u : Native // pathTag N packet.cell packet.slot (tags (decode u).1).tags bank (fun _ => pos) (decode u).2 ≠ 0} ≃
      (Σ z : Hidden, packet.Passing (tags z) bank pos) := by
  let test := fun (x : Hidden × Physical.Path N packet.cell cn cd packet.blocks cb ch cK cs) =>
    pathTag N packet.cell packet.slot (tags x.1).tags bank (fun _ => pos) x.2 ≠ 0
  let fiber : {x // test x} ≃ (Σ z : Hidden, packet.Passing (tags z) bank pos) :=
    { toFun := fun x => ⟨x.val.1,x.val.2,x.property⟩
      invFun := fun v => ⟨(v.1,v.2.val),v.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.subtypeEquivOfSubtype (p := test) decode).trans fiber

end Diagonal.CellEntries.PacketPlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomGridSite
section
/-! # The complete one-copy directory and public birth program of a bottom site

The original fine factors, relocation checks and both padding tests are private.
The site-local public layer consists of one repeat box and one interval tie per
incident public word. The weighted sidecar remains the filtered list of genuine
original factors even after all padding and relocation checks are inserted.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

/-- Private one-copy report padding also fixes the unused lanes before the final
absolute use-link descriptors are added to the cell. -/
def reportZeros (orig used cap : ℕ) : List Factor :=
  (List.range (cap-used)).map (fun k => GridPadding.zeroFactor (orig+used+k))

/-- Before and after assembly with the final report links, the private padding gives
one possible bit at every unused relative report address. -/
theorem reportZeros_pass (orig used cap off copy : ℕ) (bank : ℕ → Bool) :
    ((reportZeros orig used cap).all (fun f => (f.observe bank off copy).isSome)) = true ↔
      ∀ k < cap-used, bank (off+(orig+used+k)) = false := by
  simp only [reportZeros,List.all_eq_true,List.forall_mem_map,List.mem_range,GridPadding.observe_zero]
  constructor
  · intro h k hk
    cases he : bank (off+(orig+used+k)) <;> simp_all
  · intro h k hk
    simp [h k hk]

/-- Every source in an arbitrary private box is listed at most once per factor. -/
theorem count_le_length (fs : List Factor) : count fs ≤ fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [count] <;> omega

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "wireChecks" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- Actual integer bounds, including the two public capacities, for the cell's
physical work slab in each copy. -/
noncomputable def slab (capFine capReport : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine)
    (hs : Fintype.card {u : N.Site // cell u = v} ≤ capReport) : Slab where
  guessed := guessedSize N cell v
  supplied := suppliedSize N cell v
  capFine := capFine
  incoming := incoming G v
  used := count fs
  capReport := capReport
  fineFits := hf
  reportFits := (count_le_length fs).trans (by simpa only [factors,List.length_map,siteList_length] using hs)

/-- One immutable private list for all copies of the box. -/
noncomputable def stored (capFine capReport : ℕ) : List Factor :=
  let orig := capFine+incoming G v
  stage orig fs ++ wireChecks capFine ++ reportZeros orig (count fs) capReport

private theorem stage_shift (off next : ℕ) (rows : List Factor) :
    ∀ f ∈ stage next rows, Factor.shift off f = f := by
  induction rows generalizing next with
  | nil => simp [stage]
  | cons r rows ih => cases r <;> exact List.forall_mem_cons.mpr ⟨rfl,ih _⟩

/-- All stored factors have only relative reads. Relocating the immutable
box to any final cell changes neither its bytes nor any source field. -/
theorem stored_shift (capFine capReport off : ℕ) :
    ∀ f ∈ stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
      rules capFine capReport, Factor.shift off f = f := by
  simp only [stored,List.forall_mem_append]
  refine ⟨⟨stage_shift off _ fs,?_⟩,?_⟩
  · intro f hf
    have none := List.filterMap_eq_nil_iff.mp (wiring_tags N cell position pack width owner lane aligned
      edgeID portID channelID groupID v capFine) f hf
    cases f <;> simp_all [factorTag,Factor.shift]
  · intro f hf
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf
    rfl

/-- The actual persistent bottom birth site, with one local work slab per copy.
The public layer has no information about the privately selected fine routes. -/
noncomputable def born (copies capFine capReport : ℕ) : Site :=
  let orig := capFine+incoming G v
  let stride := bottomStride orig capReport
  ⟨copies*stride, incoming (BottomRepeat.wide G copies) v,
    [stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport],
    [[.box 0 0 copies stride] ++ BottomRepeat.ties G channelID groupID v copies capFine stride]⟩

/-- At birth the complete public description uses only the single box record and
one row for each true cable or grouped port. -/
theorem born_rows (copies capFine capReport : ℕ) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).rows.length = 1+Fintype.card (BottomRepeat.Row G v) := by
  simp only [born,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.singleton_append,List.length_cons,BottomRepeat.ties_length]
  exact Nat.add_comm _ _

/-- The private evaluator visits exactly the immutable stored list at each actual
copy stride, once, with no extra occurrence coming from its public word ties. -/
theorem born_occurrences (copies capFine capReport : ℕ) :
    let s := born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
      v rules copies capFine capReport
    let stride := bottomStride (capFine+incoming G v) capReport
    s.directory.occurrences = (List.range copies).flatMap (fun i =>
      (s.boxes[0]?.getD []).map fun f => (⟨f,i*stride,i⟩ : Occurrence)) := by
  intro s stride
  simp only [Directory.occurrences,Site.directory,s,Site.rows,born,List.reverse_singleton,List.flatten_cons,
    List.flatten_nil,List.append_nil,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some,Nat.zero_add]
  have discard {T : Type} (xs ys : List T) (h : ys = []) : xs ++ ys = xs := by simp [h]
  apply discard
  apply List.flatMap_eq_nil_iff.mpr
  intro r hr
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
  rfl

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomSelectedReports
section
/-! # Forced use choices before the external use links are added

The private one-copy staging compares each original selected wire with its
private report lane. Consequently the staged uses already have one value for
a fixed fine assignment. This local fact is independent of later placement
or the addresses chosen for external tally operands.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellSparse GridBoxes
open scoped Classical

/-- The original relative wire selected by each listed weighted source. -/
def selectedWires : List Factor → List ℕ
  | [] => []
  | .unary wire _ :: fs => wire :: selectedWires fs
  | _ :: fs => selectedWires fs

/-- Every actual source contributes exactly one selected wire address. -/
@[simp] theorem selectedWires_length (fs : List Factor) : (selectedWires fs).length = count fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [selectedWires,count,ih]

/-- All original factors other than the weighted report comparisons succeed. -/
def ordinaryReads (bank : ℕ → Bool) (off copy : ℕ) : List Factor → Prop
  | [] => True
  | .unary _ _ :: fs => ordinaryReads bank off copy fs
  | f :: fs => (f.observe bank off copy).isSome = true ∧ ordinaryReads bank off copy fs

/-- The original-box pass fixes every private staged use to the corresponding
selected fine wire. Each unmarked factor retains its own pass condition. -/
theorem stage_pass (bank : ℕ → Bool) (off copy next : ℕ) (fs : List Factor) :
    (∀ f ∈ stage next fs, (f.observe bank off copy).isSome = true) ↔
      ordinaryReads bank off copy fs ∧ ∀ t : Fin (count fs),
        bank (off+next+t.val) = bank (off+(selectedWires fs)[t.val]'(by simp)) := by
  induction fs generalizing next with
  | nil => simp [stage,ordinaryReads,count]
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget => simp only [stage,List.forall_mem_cons,ordinaryReads,count,selectedWires,ih,and_assoc]
    | unary wire tag =>
      simp only [stage,List.forall_mem_cons,compareUse_observe,ih,ordinaryReads,count,selectedWires]
      constructor
      · rintro ⟨h,ho,ht⟩
        refine ⟨ho,?_⟩
        intro t
        refine Fin.cases ?_ (fun j => ?_) t
        · by_cases he : bank (off+wire) = bank (off+next)
          · simpa using he.symm
          · simp [he] at h
        · simpa only [Fin.val_succ,List.getElem_cons_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ht j
      · rintro ⟨ho,ht⟩
        have h := ht 0
        simp only [Fin.val_zero,List.getElem_cons_zero,Nat.add_zero] at h
        refine ⟨by simp [h],ho,?_⟩
        intro j
        simpa only [Fin.val_succ,List.getElem_cons_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ht j.succ

private theorem selected_mem (fs : List Factor) (w : ℕ) (h : w ∈ selectedWires fs) :
    ∃ p, Factor.unary w p ∈ fs := by
  induction fs with
  | nil => simp [selectedWires] at h
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget =>
      obtain ⟨p,hp⟩ := ih h
      exact ⟨p,List.mem_cons_of_mem _ hp⟩
    | unary wire tag =>
      rcases List.mem_cons.mp h with e | h
      · exact ⟨tag,e ▸ List.mem_cons_self⟩
      · obtain ⟨p,hp⟩ := ih h
        exact ⟨p,List.mem_cons_of_mem _ hp⟩

/-- The actual selected one-copy wire for the sidecar's named source rank. -/
noncomputable def selectedWire {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → C) (v : C) {ns ne np : ℕ} (sites : N.Site ↪ Fin ns) (edges : N.Edge ↪ Fin ne)
    (ports : P ↪ Fin np) (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)
    (i : Fin (count (factors N cell v sites edges ports rules))) : Fin (GridBoxes.stride N cell v) := by
  let fs := factors N cell v sites edges ports rules
  let j : Fin (selectedWires fs).length := ⟨i,by simpa only [selectedWires_length] using i.isLt⟩
  refine ⟨(selectedWires fs)[j.val],?_⟩
  obtain ⟨p,hp⟩ := selected_mem fs _ (List.getElem_mem j.isLt)
  obtain ⟨u,_,hu⟩ := List.mem_map.mp hp
  cases hr : rules u with
  | truth t => simp only [hr,ruleFactor,reduceCtorEq] at hu
  | unary l a =>
    simp only [hr,ruleFactor,Factor.unary.injEq] at hu
    exact hu.1 ▸ (lane N cell v edges ports u l).isLt

private def ordinary (f : Factor) (bank : ℕ → Bool) (off copy : ℕ) : Prop :=
  match f with
  | .unary _ _ => True
  | _ => (f.observe bank off copy).isSome = true

private theorem ordinary_iff (fs : List Factor) (bank : ℕ → Bool) (off copy : ℕ) :
    ordinaryReads bank off copy fs ↔ ∀ f ∈ fs, ordinary f bank off copy := by
  induction fs with
  | nil => simp [ordinaryReads]
  | cons f fs ih => cases f <;> simp [ordinaryReads,ordinary,ih]

/-- For genuine fine-site boxes the ordinary part consists of the source paper's
Boolean gate checks. Weighted vertices impose only the selected-use comparison. -/
theorem ordinary_grid {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → C) (c : C) {ne np ns : ℕ} (sites : N.Site ↪ Fin ns)
    (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np) (rules : ∀ w : {u : N.Site // cell u = c}, Rule N w.val)
    (bank : ℕ → Bool) (off copy : ℕ) :
    ordinaryReads bank off copy (factors N cell c sites edges ports rules) ↔
      ∀ w, (rules w).base (fun l => bank (off+(lane N cell c edges ports w l).val)) = true := by
  rw [ordinary_iff]
  simp only [factors,List.forall_mem_map,mem_siteList,forall_true_left]
  apply forall_congr'
  intro w
  cases h : rules w with
  | truth t =>
    change ((ruleFactor N cell c edges ports w (Fintype.equivFin _) (.truth t)).observe bank off copy).isSome = true ↔ _
    rw [observe_rule,accepts_passes]
    cases ht : t (fun l => bank (off+(lane N cell c edges ports w l).val)) <;> simp [Rule.base,Rule.passes,ht]
  | unary => simp [ruleFactor,ordinary,Rule.base]

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomBoxInterpreter
section
/-! # The complete local observation of a repeated bottom box

The original immutable factor list may consist of Boolean guards, selected
field positions or signed checks. All use the same one-copy wiring and repeat
layout. The cell reader tests every actual copy and each public incidence row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing CellSparse Inherited BottomReports
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

/-- An original site with one arbitrary, already staged immutable private box and
one public tie per grouped incidence word. The native box record always has ID zero. -/
noncomputable def bornWith (copies capFine stride : ℕ) (box : List Factor) : Site :=
  ⟨copies*stride,incoming (wide N copies) v,[box],
    [[.box 0 0 copies stride] ++ ties N edges ports v copies capFine stride]⟩

/-- The ordered factor occurrences in the actual private evaluator. -/
theorem bornWith_occurrences (copies capFine stride : ℕ) (box : List Factor) :
    (bornWith N edges ports v copies capFine stride box).directory.occurrences =
      (List.range copies).flatMap (fun i => box.map (fun f => (⟨f,i*stride,i⟩ : Occurrence))) := by
  simp only [Directory.occurrences,Site.directory,bornWith,Site.rows,List.reverse_singleton,List.flatten_cons,
    List.flatten_nil,List.append_nil,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some,Nat.zero_add]
  have discard {T : Type} (xs ys : List T) (h : ys = []) : xs++ys = xs := by simp [h]
  apply discard
  apply List.flatMap_eq_nil_iff.mpr
  intro r hr
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
  rfl

/-- This site's public pass condition consists precisely of its incidence ties. -/
theorem bornWith_rows_valid (copies capFine stride : ℕ) (box : List Factor) (bank : ℕ → Bool) :
    let s := bornWith N edges ports v copies capFine stride box
    (∀ r ∈ s.rows, r.Valid s.boxes bank) ↔ ∀ r ∈ ties N edges ports v copies capFine stride,
      r.Valid [box] bank := by
  simp only [bornWith,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.singleton_append,List.forall_mem_cons,Record.Valid,List.length_cons,List.length_nil]
  simp

open private mapM_present from OAI.Fused.B0247

/-- The private program succeeds exactly when its physical public records and all
original factors at their actual copy offsets succeed. -/
theorem bornWith_accepts (copies capFine stride : ℕ) (box : List Factor) (bank : ℕ → Bool) :
    ((bornWith N edges ports v copies capFine stride box).observe bank).isSome = true ↔
      (∀ r ∈ ties N edges ports v copies capFine stride, r.Valid [box] bank) ∧
      ∀ i < copies, ∀ f ∈ box, (f.observe bank (i*stride) i).isSome = true := by
  let site := bornWith N edges ports v copies capFine stride box
  have pass := bornWith_rows_valid N edges ports v copies capFine stride box bank
  by_cases h : ∀ r ∈ site.rows, r.Valid site.boxes bank
  · rw [Site.observe,ite_eq_left h,Directory.observations,mapM_present,bornWith_occurrences,
      and_iff_right (pass.mp h)]
    simp only [List.mem_flatMap,List.mem_range,List.mem_map,forall_exists_index,and_imp]
    constructor
    · intro hh i hi f hf
      exact hh _ i hi f hf rfl
    · rintro hh _ i hi f hf rfl
      exact hh i hi f hf
  · rw [Site.observe,ite_eq_right h]
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff,not_and]
    intro ht
    exact (h (pass.mpr ht)).elim

/-- A factor's whole data dependence is on relative lanes below the copy stride. -/
def FactorWithin (n : ℕ) : Factor → Prop
  | .truth ws _ | .sign ws _ | .gadget ws _ => ∀ k ∈ ws, k < n
  | .unary _ _ => False

private theorem word_agrees (x y : ℕ → Bool) (off : ℕ) (ws : List ℕ)
    (h : ∀ k ∈ ws, x (off+k) = y (off+k)) :
    word x (ws.map (off+·)) = word y (ws.map (off+·)) := by
  induction ws with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨hk,hks⟩ := List.forall_mem_cons.mp h
    simp [word,hk,ih hks]

/-- Two banks agreeing on the copy produce exactly the same observation, including
gadget identity and sign. -/
theorem factor_agrees (n : ℕ) (f : Factor) (hf : FactorWithin n f) (x y : ℕ → Bool) (off copy : ℕ)
    (h : ∀ k < n, x (off+k) = y (off+k)) : f.observe x off copy = f.observe y off copy := by
  cases f with
  | truth ws _ | sign ws _ | gadget ws _ =>
    simp only [Factor.observe,word_agrees x y off ws (fun k hk => h k (hf k hk))]
  | unary => exact hf.elim

end Packing.BottomRepeat

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSignFreeGrid
section
/-! # Positive sparse factors in the original physically routed grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse

/-- Every factor physically stored in this site's private boxes has positive sign. -/
def Site.SignFree (s : Site) : Prop := ∀ fs ∈ s.boxes, ∀ f ∈ fs, f.SignFree

/-- Retaining a site for a new cut changes its public wiring and preserves its factors. -/
theorem Site.SignFree.retain {s : Site} (hs : s.SignFree) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).SignFree := hs

end Packing.Inherited

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

/-- Replacing each unary source factor with its physical staged-use equality preserves positive sign. -/
theorem stage_signFree (rows : List Factor) (n : ℕ) (h : ∀ f ∈ rows, f.SignFree) :
    ∀ f ∈ stage n rows, f.SignFree := by
  induction rows generalizing n with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    cases f <;> simp only [stage,List.forall_mem_cons]
    all_goals exact ⟨head,ih _ tail⟩

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

/-- The real one-copy grid metadata has positive observations for source gates,
staged use equalities, both kinds of padded incidence, and unused report bits. -/
theorem stored_signFree (capFine capReport : ℕ) :
    ∀ f ∈ stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport,
      f.SignFree := by
  simp only [stored,wiring,List.forall_mem_append]
  refine ⟨⟨stage_signFree _ _ ?_,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
    cases rule : rules u <;> simp [ruleFactor,Factor.SignFree]
  · intro f hf
    obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hf
    trivial
  all_goals
    intro f hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    trivial

/-- All copies of the actual bottom grid bank use the same sign-free factor table. -/
theorem born_signFree (copies capFine capReport : ℕ) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).SignFree := by
  change ∀ fs ∈ [stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport],
    ∀ f ∈ fs, f.SignFree
  rw [List.forall_mem_singleton]
  exact stored_signFree N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTableBoundGrid
section
/-! # Uniform table bounds for the actual initial routed grid site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse

/-- Bound every stored factor in every actual one-copy site table. -/
def Site.TableBound (s : Site) (M : ℕ) : Prop := ∀ fs ∈ s.boxes, ∀ f ∈ fs, f.TableBound M

/-- Larger table bounds cover the same factor, without changing any of its rows or keys. -/
theorem factor_mono {f : Factor} {M T : ℕ} (h : f.TableBound M) (le : M ≤ T) : f.TableBound T := by
  cases f <;> simp only [Factor.TableBound] at * <;> first | trivial | exact ⟨h.1.trans le,h.2.trans le⟩

/-- Staging a site's old inputs adds only equality records and retains its one-copy tables. -/
theorem Site.TableBound.retain {s : Site} {M : ℕ} (h : s.TableBound M) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).TableBound M := h

end Packing.Inherited

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

private theorem compare_bound (a b : ℕ) : (compareUse a b).TableBound 8 := by simp [compareUse,Factor.TableBound]
private theorem zero_bound (a : ℕ) : (GridPadding.zeroFactor a).TableBound 8 := by simp [GridPadding.zeroFactor,Factor.TableBound]

private theorem stage_bound (rows : List Factor) (n : ℕ) (h : ∀ f ∈ rows, f.TableBound 8) :
    ∀ f ∈ stage n rows, f.TableBound 8 := by
  induction rows generalizing n with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨hf,ht⟩ := List.forall_mem_cons.mp h
    cases f <;> simp only [stage,List.forall_mem_cons]
    all_goals exact ⟨by first | exact hf | apply compare_bound,ih _ ht⟩

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

/-- Every factor in the actual repeated bottom-site box has at most eight rows and
key entries. This includes the source gates, both staged inputs of each weighted
unary, every padded incidence word and every unused report word. -/
theorem born_tableBound (copies capFine capReport : ℕ) (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).TableBound 8 := by
  change ∀ fs ∈ [stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport], ∀ f ∈ fs, Factor.TableBound f 8
  rw [List.forall_mem_singleton]
  simp only [stored,wiring,List.forall_mem_append]
  refine ⟨⟨stage_bound _ _ ?_,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
    cases rule : rules u with
    | truth table =>
      simp only [ruleFactor,Factor.TableBound,boolRows,List.length_ofFn]
      exact ⟨(degree u.val).trans (by decide),Nat.pow_le_pow_right (by decide) (degree u.val)⟩
    | unary => trivial
  · intro f hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    exact compare_bound _ _
  · intro f hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    exact zero_bound _
  · intro f hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    exact zero_bound _
  · intro f hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    exact zero_bound _

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end
