-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0376x0
import OAI.Fused.W0004
import OAI.Computability.BorderVNP.PackedInheritedMergeRows
import OAI.Fused.B0342x0
import OAI.Fused.W0026b
import OAI.Fused.B0363x0
import OAI.Fused.B0374x0
import OAI.Fused.W0024
import OAI.Fused.W0020
import OAI.Computability.BorderVNP.PackedBankRoundSchema
import OAI.Computability.BorderVNP.PackedBankInheritedPlacedMass
import OAI.Fused.W0005a

-- SOURCE OAI.Computability.BorderVNP.PackedBottomRetainedReports
section
/-! # Physical offsets and retained prefixes of bottom report operands

The supplemental equalities have one translated base for the staged reports
and another for the compact cursor. The old site's private bits retain their
addresses through every shortening layer. Final placement appends incoming
words and puts the whole site at its real prefix within the cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse Inherited

private theorem links_shift (off base stride copies cursor : ℕ) (ps : List (Port × ℕ)) :
    (links base stride copies cursor ps).map (fun r => r.shift off) =
      links (off+base) stride copies (off+cursor) ps := by
  induction ps generalizing cursor with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨tag,k⟩
    simp only [links,List.map_cons]
    rw [ih]
    simp only [Record.shift,stagedPort,usePort,Port.shift,Nat.add_assoc]

/-- Relocating a complete supplemental block shifts both bank addresses and
preserves all strided copy/width fields and the final zero-padding command. -/
theorem reportRows_shift (off base orig cap copies cursor : ℕ) (fs : List Factor) :
    (reportRows base orig cap copies cursor fs).map (fun r => r.shift off) =
      reportRows (off+base) orig cap copies (off+cursor) fs := by
  simp only [reportRows,List.map_append,links_shift,List.map_cons,List.map_nil]
  simp only [padding,Record.shift,stagedPort,Port.shift,Nat.add_assoc]

/-- The actual translated supplemental block checks the original private
coordinates against the translated bank, including the unused suffix. -/
theorem reportRows_valid_shift (bank : ℕ → Bool) (boxes : List (List Factor))
    (off base orig cap copies cursor : ℕ) (fs : List Factor) :
    (∀ r ∈ reportRows (off+base) orig cap copies (off+cursor) fs,r.Valid boxes bank) ↔
      ∀ r ∈ reportRows base orig cap copies cursor fs, r.Valid boxes (fun k => bank (off+k)) := by
  rw [← reportRows_shift]
  simp only [List.forall_mem_map,Record.valid_shift]

/-- Source-major name lookup commutes with a translated use cursor. -/
theorem namedAt_shift (bank : ℕ → Bool) (use : Port → Bool) (off copies copy cursor : ℕ) (ps : List (Port × ℕ)) :
    NamedAt bank use copies copy (off+cursor) ps ↔
      NamedAt (fun k => bank (off+k)) use copies copy cursor ps := by
  rw [namedAt_iff,namedAt_iff]
  simp only [Nat.add_assoc]

open private bits_left from OAI.Fused.B0349x0

/-- The original complete work tape is read unchanged from any intrinsic
retained bank; input staging added at later cuts lies after that tape. -/
theorem complete_read {a s : Site} (p : a.Retention s) (x : Fin s.incoming → Bool)
    (g : Fin a.work → Bool) (k : ℕ) (hk : k < a.work) :
    bits (p.complete x g) x k = bits g (p.readInput x) k :=
  (bits_left (p.complete x g) x (Fin.castLE p.work_le ⟨k,hk⟩)).trans
    ((p.complete_prefix x g ⟨k,hk⟩).trans (bits_left g (p.readInput x) ⟨k,hk⟩).symm)

private theorem copyLane_lt {copies stride : ℕ} (i : Fin copies) (k : Fin stride) :
    i.val*stride+k.val < copies*stride := by
  have h := Nat.mul_le_mul_right stride i.isLt
  rw [Nat.succ_mul] at h
  have := k.isLt
  omega

/-- For a passing physical site, simultaneously recover a passing birth tape
and every selected/staged relative lane of every original copy. -/
theorem accepted_copy_reads {a s : Site} (p : a.Retention s) (loc : a.Local)
    (x : Fin s.incoming → Bool) (raw : Fin s.work → Bool) (obs : List (Bool × Option ℕ))
    (ok : s.observe (bits raw x) = some obs) (copies stride : ℕ) (room : copies*stride ≤ a.work) :
    ∃ g : Fin a.work → Bool, a.observe (bits g (p.readInput x)) = some obs ∧ p.complete x g = raw ∧
      ∀ (i : Fin copies) (k : Fin stride), bits raw x (i.val*stride+k.val) =
        bits g (p.readInput x) (i.val*stride+k.val) := by
  obtain ⟨g,hg,eq⟩ := (p.observe_iff loc x obs raw).mp ok
  refine ⟨g,hg,eq,?_⟩
  intro i k
  rw [← eq]
  exact complete_read p x g _ ((copyLane_lt i k).trans_le room)

end Packing.BottomReports

namespace Packing.Inherited.Placement

open Crossing CellSparse CellAddresses BottomReports
open CellMacro
open private sizes off capacity region read_prefix off_fits from OAI.Computability.BorderVNP.PackedInheritedMergeRows
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {ext : P → ℕ} (N : Network D P ext)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (state : N.Site → Site) (hs : ∀ v,(state v).incoming = incoming N v)
    (g : Fin (guessedSize N cell c) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (work : Work N cell c state)

local notation "installed₀" => install N cell c siteID edgeID portID state hs g x work
local notation "bank₀" => bank N cell c (Site.size ∘ state) g installed₀ x

/-- Read any private retained lane from the actual merged cell, with an
arbitrary supplemental bit suffix after the supplied inputs. -/
theorem installed_work_at (v : {v : N.Site // cell v = c}) (k : Fin (state v.val).work) (tail : List Bool) :
    lookup (bank₀++tail) (siteBase N cell c siteID (fun u => (state u).size) v+k.val) = work v k := by
  let j : Fin (state v.val).size := k.castAdd (state v.val).incoming
  have bound := (Nat.add_lt_add_left j.isLt (off N cell c siteID state v)).trans_le
    (off_fits N cell c siteID state v)
  have pre := read_prefix N cell c state g installed₀ x tail _ bound
  apply pre.trans
  apply (site_at N cell c (fun u => (state u).size) siteID g installed₀ x v j).trans
  have read := congrFun (read_install N cell c siteID edgeID portID state hs g x work v) j
  exact read.trans (Fin.append_left ..)

/-- The physical cell address of any original selected or staged bit after
installation reads exactly the same birth work bit, at its old relative address. -/
theorem installed_birth_at (v : {v : N.Site // cell v = c}) {a : Site} (p : a.Retention (state v.val))
    (input : Fin (state v.val).incoming → Bool) (birth : Fin a.work → Bool)
    (completed : work v = p.complete input birth) (k : Fin a.work) (tail : List Bool) :
    lookup (bank₀++tail) (siteBase N cell c siteID (fun u => (state u).size) v+k.val) = birth k := by
  apply (installed_work_at N cell c siteID edgeID portID state hs g x work v (k.castLE p.work_le) tail).trans
  rw [completed]
  exact p.complete_prefix input birth k

open private bits_left from OAI.Fused.B0349x0

/-- A passing staged birth row and the actual supplemental equality force the
final compact use, final staged bit and final selected fine wire to equal the
same original private bit. The compact cursor can lie anywhere in the owning
cell's report area, independently of the retained site's work base. -/
theorem installed_selected_report (v : {v : N.Site // cell v = c}) {a : Site}
    (p : a.Retention (state v.val)) (input : Fin (state v.val).incoming → Bool) (birth : Fin a.work → Bool)
    (completed : work v = p.complete input birth) (original : List Factor) (orig cap copies cursor : ℕ)
    (room : copies*bottomStride orig cap ≤ a.work) (marksFit : count original ≤ cap)
    (i : Fin copies) (r : Fin (count original)) (tail : List Bool) (boxes : List (List Factor))
    (wireFits : (selectedWires original)[r.val]'(by simpa only [selectedWires_length] using r.isLt) < bottomStride orig cap)
    (stagePass : ∀ f ∈ stage orig original, (f.observe (bits birth (p.readInput input))
      (i.val*bottomStride orig cap) i.val).isSome = true)
    (suppPass : ∀ row ∈ reportRows (siteBase N cell c siteID (fun u => (state u).size) v)
      orig cap copies cursor original, row.Valid boxes (lookup (bank₀++tail))) :
    let off := siteBase N cell c siteID (fun u => (state u).size) v
    let bank := lookup (bank₀++tail)
    let stride := bottomStride orig cap
    let wire := (selectedWires original)[r.val]'(by simpa only [selectedWires_length] using r.isLt)
    bank (cursor+r.val*copies+i.val) = bits birth (p.readInput input) (i.val*stride+wire) ∧
      bank (off+i.val*stride+orig+r.val) = bank (off+i.val*stride+wire) := by
  intro off bank stride wire
  have hr : orig+r.val < stride := by
    have h := r.isLt
    dsimp only [stride,bottomStride]
    omega
  have lane (k : Fin stride) : bank (off+i.val*stride+k.val) =
      bits birth (p.readInput input) (i.val*stride+k.val) := by
    let t : Fin a.work := ⟨i.val*stride+k.val,(BottomReports.copyLane_lt i k).trans_le room⟩
    rw [Nat.add_assoc]
    exact (installed_birth_at N cell c siteID edgeID portID state hs g x work v p input birth completed t tail).trans
      (bits_left birth (p.readInput input) t).symm
  have staged := lane ⟨orig+r.val,hr⟩
  have selected := lane ⟨wire,wireFits⟩
  have originalEq := ((stage_pass (bits birth (p.readInput input)) _ i.val orig original).mp stagePass).2 r
  have eq : bank (off+i.val*stride+orig+r.val) = bits birth (p.readInput input) (i.val*stride+wire) := by
    rw [Nat.add_assoc (off+i.val*stride)]
    apply staged.trans
    simpa only [Nat.add_assoc] using originalEq
  have linked := (reportRows_valid bank boxes off orig cap copies cursor original marksFit).mp suppPass
    i.val i.isLt r.val (r.isLt.trans_le marksFit)
  rw [stageValue,ite_eq_left r.isLt] at linked
  exact ⟨linked.symm.trans eq,eq.trans selected.symm⟩

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomInstalledFine
section
/-! # Fine wire reads in an installed, retained original box

Reading the beginning of a physically completed copy recovers the exact
concatenation of its hidden fine wires and its supplied fine ports. The later
site-prefix installation and the compact report suffix preserve this read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

/-- Each true fine address is below the original copy stride. -/
theorem Slab.fine_room (s : Slab) (k : Fin (s.guessed+s.supplied)) : k.val < s.stride :=
  k.isLt.trans_le (s.fineFits.trans (by simp only [Slab.stride,Slab.orig,bottomStride]; omega))

/-- At an original fine-wire address the full copy completion reads the true
guessed or supplied bit, independent of its other padding and reports. -/
theorem Slab.complete_fine (s : Slab) (guess : Fin s.guessed → Bool) (supplied : Fin s.supplied → Bool)
    (input : Fin s.incoming → Bool) (report : Fin s.used → Bool) (k : Fin (s.guessed+s.supplied)) :
    s.complete guess supplied input report ⟨k.val,s.fine_room k⟩ = (finSumFinEquiv.symm k).elim guess supplied := by
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective k
  rw [Equiv.symm_apply_apply]
  cases j with
  | inl j =>
    change s.complete guess supplied input report ⟨j.val,_⟩ = guess j
    simp only [Slab.complete,dite_eq_left j.isLt]
  | inr j =>
    change s.complete guess supplied input report ⟨s.guessed+j.val,_⟩ = supplied j
    have h : ¬ s.guessed+j.val < s.guessed := by omega
    simp only [Slab.complete,dite_eq_right h,dite_eq_left (Nat.add_lt_add_left j.isLt s.guessed),
      Nat.add_sub_cancel_left]

end Packing.BottomReports

namespace Packing.Inherited.Placement

open Crossing CellSparse CellAddresses BottomReports GridBoxes CellMacro
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {ext : P → ℕ} (N : Network D P ext)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (state : N.Site → Site) (hs : ∀ v,(state v).incoming = incoming N v)
    (g : Fin (guessedSize N cell c) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (work : Work N cell c state)

local notation "aux₀" => Site.size ∘ state
local notation "installed₀" => install N cell c siteID edgeID portID state hs g x work
local notation "bank₀" => bank N cell c aux₀ g installed₀ x

/-- Reading a fine wire in a real installed cell equals the hidden/supplied
value from the canonical original copy, at the row-major absolute address. -/
theorem installed_fine_at (v : {v : N.Site // cell v = c}) {a : Site} (p : a.Retention (state v.val))
    (s : Slab) (copies : ℕ) (size : a.work = copies*s.stride) (birth : Fin a.work → Bool)
    (termInput : Fin (state v.val).incoming → Bool) (complete : work v = p.complete termInput birth)
    (guess : Fin copies → Fin s.guessed → Bool) (supplied : Fin copies → Fin s.supplied → Bool)
    (inputs : Fin copies → Fin s.incoming → Bool) (reports : Fin copies → Fin s.used → Bool)
    (image : ∀ i k, birth ((finProdFinEquiv (i,k)).cast size.symm) =
      s.complete (guess i) (supplied i) (inputs i) (reports i) k)
    (i : Fin copies) (k : Fin (s.guessed+s.supplied)) (tail : List Bool) :
    lookup (bank₀++tail) (siteBase N cell c siteID aux₀ v+i.val*s.stride+k.val) =
      (finSumFinEquiv.symm k).elim (guess i) (supplied i) := by
  let lane : Fin s.stride := ⟨k.val,s.fine_room k⟩
  let j : Fin a.work := (finProdFinEquiv (i,lane)).cast size.symm
  have hj : j.val = i.val*s.stride+k.val := by change k.val+s.stride*i.val = _; ac_rfl
  rw [Nat.add_assoc,← hj]
  apply (installed_birth_at N cell c siteID edgeID portID state hs g x work v p termInput birth complete j tail).trans
  exact (image i lane).trans (s.complete_fine (guess i) (supplied i) (inputs i) (reports i) k)

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRetainedNativeOperand
section
/-! # The selected power bit of a true native report occurrence

A physical report ordinal retains the original source site and copy through
the stable cell/bundle enumeration. Its value comes from the actual selected
wire of the surviving prewired term.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BundleDirectory
open scoped Classical

private theorem uses_congr {a b : ReportBundle} (eq : a = b) (r : Fin a.positions.length) (i : Fin a.header.copies) :
    a.uses (finProdFinEquiv (r,i)) = b.uses (finProdFinEquiv
      (Fin.cast (congrArg (fun z : ReportBundle => z.positions.length) eq) r,
        Fin.cast (congrArg (fun z : ReportBundle => z.header.copies) eq) i)) := by subst b; rfl

/-- Stable grouping carries the actual stored use bit through the same
source and clone equivalence that decodes its immutable parameter fields. -/
theorem ownedUse_bit {l : ReportLayout} {N C copies : ℕ} {Team Slots : Type*} (cs : List (ReportCell l))
    (owner : Fin N → Fin C) (team : Fin C → Team) (t : Team) (cells : Fin cs.length ≃ {c : Fin C // team c = t})
    (bundle : Fin N → ReportBundle) (grouped : ∀ i : Fin cs.length, cs[i].bundles =
      (sourceRows owner (cells i).val.val).map bundle) (slotRow : Slots → Fin N)
    (clone : ∀ j,(bundle j).header.copies = copies)
    (mark : ∀ j, Fin (bundle j).positions.length ≃ {v : Slots // slotRow v = j})
    (value : Fin copies → Slots → Bool)
    (source : ∀ j r (i : Fin (bundle j).header.copies), (bundle j).uses (finProdFinEquiv (r,i)) =
      value (i.cast (clone j)) (mark j r).val) (u : UseOccurrence cs) :
    let a := ownedUseEquiv cs owner team t cells bundle grouped slotRow clone mark u
    cs[u.1].bundles[u.2.1].uses u.2.2 = value a.1 a.2.val := by
  let b := cs[u.1].bundles[u.2.1]
  let j := (ownedBundleEquiv cs owner team t cells bundle grouped ⟨u.1,u.2.1⟩).val
  have hb : b = bundle j := ownedBundleEquiv_read cs owner team t cells bundle grouped ⟨u.1,u.2.1⟩
  let rc : Fin b.positions.length × Fin b.header.copies := finProdFinEquiv.symm u.2.2
  let rank := rc.1.cast (congrArg (fun z : ReportBundle => z.positions.length) hb)
  let copy := rc.2.cast (congrArg (fun z : ReportBundle => z.header.copies) hb)
  have read : b.uses u.2.2 = b.uses (finProdFinEquiv (rc.1,rc.2)) :=
    congrArg b.uses (finProdFinEquiv.apply_symm_apply u.2.2).symm
  apply read.trans ((uses_congr hb rc.1 rc.2).trans (source j rank copy))

end DiagonalTallyCellReports

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)

/-- Equality on the physical deck cells used to read the original hidden assignment. -/
noncomputable local instance selectedDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "rules₀" => W.routedRules position (sidecarReport code)

/-- For a surviving prewired term, its actual source-bit report reads exactly
the corresponding formal power slot at this fine vertex's routed owner. -/
theorem trueReport_selected {Gadget : Type} (z : W.Hidden position) (j : WeightSites n g r d)
    (c : Fin q → Deck (depth+2)) (here : cell position W.route (W.routedPowerSite position j) = c)
    (a x) (alive : W.seedTags (Gadget := Gadget) position z c a x ≠ 0) :
    trueReports rules₀ (cell position W.route) position z pack₀ c a x (sidecarReport code j) =
      (W.seedWords (Gadget := Gadget) position z).selected c a x ((),j) := by
  subst c
  apply W.seed_report position (sidecarReport code) z j _ a x alive
  have h := (W.seed_alive_trueReports (Gadget := Gadget) position (sidecarReport code) (sidecarReport_injective code)
    z _ a x).mp alive
  exact h.2 ⟨W.routedPowerSite position j,rfl⟩

variable (c : Fin q → Deck (depth+2)) (slot base copies : ℕ)
local notation "h₀" => W.seedUseHeader position c slot base copies
local notation "b₀" => W.seedUseBundle position code sites edges ports channels groups c slot base copies
local notation "orig₀" => 3*seedSiteCapacity n r q depth+Inherited.incoming (W.seedGrouped position) c

set_option maxHeartbeats 1000000 in
/-- A real sidecar row and physical clone give the actual selected bit of
the named original power slot, on every surviving grid term. -/
theorem seedUseBundle_selected {Gadget : Type} (z : W.Hidden position) (a x) (bank : ℕ → Bool)
    (i : Fin copies) (r : Fin (W.seedPositions position code sites edges ports c).length)
    (aligned : ∀ k,bank (base+i.val*(h₀).stride+k.val) = physicalBits (cell position W.route) position z
      pack₀ edges ports c a x k)
    (alive : W.seedTags (Gadget := Gadget) position z c a x ≠ 0) :
    let j := W.sidecarEquiv position code sites edges ports c orig₀ r
    (b₀ bank).uses (finProdFinEquiv (r,i)) = (W.seedWords (Gadget := Gadget) position z).selected c a x ((),j.val) := by
  intro j
  apply (W.seedUseBundle_at position code sites edges ports channels groups c slot base copies z a x bank i r aligned).trans
  exact W.trueReport_selected position code z j.val c j.property a x alive

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRetainedReportUse
section
/-! # Physical use values in the chronological owned report ledger

Invert the real cell/bundle order, recover the selected original source and
copy, and read the corresponding power bit from the prewired witness.
The layout of every source bundle is the actual padded seed layout.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports Inherited
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    {copies : ℕ} (slot base : Fin N → ℕ) (bank : Fin N → ℕ → Bool)

/-- Equality used by the original routed deck's incidence and hidden wire read. -/
noncomputable local instance reportDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

local notation "cap₀" => seedSiteCapacity n r q depth
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)

/-- The report source at its original bundle ordinal, with its true opaque
body, host base, multiplicity and selected fine assignment. -/
noncomputable abbrev retainedBundle (j : Fin N) : ReportBundle :=
  W.seedUseBundle position code sites edges ports channels groups (origin j).2 (slot j) (base j) copies (bank j)

/-- Relative report suffix at a named original bundle ordinal. -/
noncomputable abbrev retainedReportStart (j : Fin N) := 3*cap₀+incoming (W.seedGrouped position) (origin j).2

local notation "bs₀" => W.retainedBundle (copies := copies) position origin code sites edges ports channels groups slot base bank
local notation "start₀" => W.retainedReportStart position origin
local notation "marks₀" => W.reportMark position origin code sites edges ports start₀ bs₀ (fun _ => rfl)
variable {Gadget : Type} (hidden : Fin leaves → Fin copies → W.Hidden position)
    (cables : Fin leaves → Fin copies → (W.seedGrid position).Assignment)
    (exterior : Fin leaves → Fin copies → Ports (fun _ : Fin r × Fin (publicWidth G) => 1))

/-- The exact formal power bit at the original site's own cell and copy,
on a complete hidden, cable and exterior assignment of that leaf. -/
noncomputable def retainedPower (i : Fin copies) (v : Fin leaves × WeightSites n g r d) : Bool :=
  let words := W.seedWords (Gadget := Gadget) position (hidden v.1 i)
  words.selected (words.site ((),v.2)) (fun e => cables v.1 i e.val) (fun p => exterior v.1 i p.val) ((),v.2)

local notation "power₀" => W.retainedPower (Gadget := Gadget) position hidden cables exterior
variable (readFine : ∀ (j : Fin N) (i : Fin copies) k, bank j (base j+i.val*(W.seedUseHeader position (origin j).2 (slot j) (base j) copies).stride+k.val) =
    physicalBits (cell position W.route) position (hidden (origin j).1 i) (routedPacking position W.route (fun _ => le_rfl)) edges ports (origin j).2
      (fun e => cables (origin j).1 i e.val) (fun p => exterior (origin j).1 i p.val) k)
variable (alive : ∀ (j : Fin N) (i : Fin copies),W.seedTags (Gadget := Gadget) position (hidden (origin j).1 i)
    (origin j).2 (fun e => cables (origin j).1 i e.val) (fun p => exterior (origin j).1 i p.val) ≠ 0)
include readFine alive

set_option maxHeartbeats 1600000 in
/-- The actual retained site's bank bit equals the formal bit at the recovered
power slot, with the source's true physical owner and copy. -/
theorem retained_source_bit (j : Fin N) (k : Fin (bs₀ j).positions.length) (i : Fin copies) :
    (bs₀ j).uses (finProdFinEquiv (k,i)) = power₀ i (marks₀ j k).val := by
  let u := W.sidecarEquiv position code sites edges ports (origin j).2 (start₀ j) k
  let z := hidden (origin j).1 i
  let words := W.seedWords (Gadget := Gadget) position z
  let get (v : (W.seedGrid position).Site) := words.selected v (fun e => cables (origin j).1 i e.val)
    (fun p => exterior (origin j).1 i p.val) ((),u.val)
  have source := W.seedUseBundle_selected position code sites edges ports channels groups (origin j).2
    (slot j) (base j) copies z (fun e => cables (origin j).1 i e.val) (fun p => exterior (origin j).1 i p.val)
    (bank j) i k (readFine j i) (alive j i)
  apply source.trans
  exact congrArg get u.property.symm

variable {C : ℕ} (owner : Fin N → Fin C) (team : Fin C → ℕ) (current : ℕ)
    {l : ReportLayout} (cs : List (ReportCell l)) (cells : Fin cs.length ≃ {c : Fin C // team c = current})
    (grouped : ∀ i : Fin cs.length, cs[i].bundles = (BundleDirectory.sourceRows owner (cells i).val.val).map
      (W.retainedBundle (copies := copies) position origin code sites edges ports channels groups slot base bank))
local notation "source₀" => W.reportUseEquiv position origin code sites edges ports start₀ bs₀ (fun _ => rfl)
  owner team current cs cells grouped (fun _ => rfl)

/-- The chronological native occurrence reads the exact selected formal
prewired power bit after recovering the true original leaf and copy. -/
theorem reportUse_selected (u : UseOccurrence cs) :
    let a := source₀ u
    cs[u.1].bundles[u.2.1].uses u.2.2 = power₀ a.1 a.2.val :=
  ownedUse_bit cs owner team current cells bs₀ grouped (W.weightRow position origin) (fun _ => rfl) marks₀
    power₀ (fun j k i => W.retained_source_bit position origin code sites edges ports channels groups slot base bank
      hidden cables exterior readFine alive j k i) u

/-- The actual chronological operand is ready for the native ledger's
permutation theorem: its coordinate and binary increment are both recovered
from the same retained source/copy and true prewired selected bit. -/
theorem reportUse_pair (u : UseOccurrence cs) :
    let a := source₀ u
    occurrencePair cs u = (code a.2.val.2.1,if power₀ a.1 a.2.val then 2^a.2.val.2.2.val else 0) := by
  intro a
  have fields := W.reportUse_fields position origin code sites edges ports start₀ bs₀ (fun _ => rfl)
    owner team current cs cells grouped (fun _ => rfl) u
  have selected := W.reportUse_selected position origin code sites edges ports channels groups slot base bank
    hidden cables exterior readFine alive owner team current cs cells grouped u
  unfold occurrencePair ReportBundle.usePair
  rw [fields.1,fields.2,selected]

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRetainedSiteReportUse
section
/-! # Retained report uses with site-dependent assignments

Each original deck site can supply its own cable and exterior assignment for
each copy of a leaf. Decoding a retained occurrence recovers the site at which
to evaluate those assignments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s)
    (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p)
    (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    {copies : ℕ} (slot base : Fin N → ℕ) (bank : Fin N → ℕ → Bool)

attribute [local instance] reportDeckEq

local notation "bs₀" => W.retainedBundle (copies := copies) position origin code sites edges ports channels groups slot base bank
local notation "start₀" => W.retainedReportStart position origin
local notation "marks₀" => W.reportMark position origin code sites edges ports start₀ bs₀ (fun _ => rfl)

variable {Gadget : Type} (hidden : Fin leaves → Fin copies → W.Hidden position)
    (cables : Fin leaves → (Fin q → Deck (depth+2)) → Fin copies → (W.seedGrid position).Assignment)
    (exterior : Fin leaves → (Fin q → Deck (depth+2)) → Fin copies → Ports (fun _ : Fin r × Fin (publicWidth G) => 1))

/-- Evaluate the power slot using the assignment at the slot's original site
and the recovered leaf and copy. -/
noncomputable def retainedPowerAt (i : Fin copies) (v : Fin leaves × WeightSites n g r d) : Bool :=
  let words := W.seedWords (Gadget := Gadget) position (hidden v.1 i)
  let c := words.site ((),v.2)
  words.selected c (fun e => cables v.1 c i e.val) (fun p => exterior v.1 c i p.val) ((),v.2)

local notation "power₀" => W.retainedPowerAt (Gadget := Gadget) position hidden cables exterior

variable (readFine : ∀ (j : Fin N) (i : Fin copies) k,
    bank j (base j+i.val*(W.seedUseHeader position (origin j).2 (slot j) (base j) copies).stride+k.val) =
      physicalBits (cell position W.route) position (hidden (origin j).1 i)
        (routedPacking position W.route (fun _ => le_rfl)) edges ports (origin j).2
        (fun e => cables (origin j).1 (origin j).2 i e.val) (fun p => exterior (origin j).1 (origin j).2 i p.val) k)
    (alive : ∀ (j : Fin N) (i : Fin copies),
      W.seedTags (Gadget := Gadget) position (hidden (origin j).1 i) (origin j).2
        (fun e => cables (origin j).1 (origin j).2 i e.val) (fun p => exterior (origin j).1 (origin j).2 i p.val) ≠ 0)
include readFine alive

set_option maxHeartbeats 1600000 in
/-- Each source bundle reads the power bit using the assignment at the site
identified by its sidecar. -/
theorem retained_source_bit_at (j : Fin N) (k : Fin (bs₀ j).positions.length) (i : Fin copies) :
    (bs₀ j).uses (finProdFinEquiv (k,i)) = power₀ i (marks₀ j k).val := by
  let u := W.sidecarEquiv position code sites edges ports (origin j).2 (start₀ j) k
  let z := hidden (origin j).1 i
  let words := W.seedWords (Gadget := Gadget) position z
  let get (v : (W.seedGrid position).Site) := words.selected v
    (fun e => cables (origin j).1 v i e.val) (fun p => exterior (origin j).1 v i p.val) ((),u.val)
  have source := W.seedUseBundle_selected position code sites edges ports channels groups (origin j).2
    (slot j) (base j) copies z (fun e => cables (origin j).1 (origin j).2 i e.val)
    (fun p => exterior (origin j).1 (origin j).2 i p.val) (bank j) i k (readFine j i) (alive j i)
  exact source.trans (congrArg get u.property.symm)

variable {C : ℕ} (owner : Fin N → Fin C) (team : Fin C → ℕ) (current : ℕ)
    {l : ReportLayout} (cs : List (ReportCell l)) (cells : Fin cs.length ≃ {c : Fin C // team c = current})
    (grouped : ∀ i : Fin cs.length, cs[i].bundles = (BundleDirectory.sourceRows owner (cells i).val.val).map
      (W.retainedBundle (copies := copies) position origin code sites edges ports channels groups slot base bank))

local notation "source₀" => W.reportUseEquiv position origin code sites edges ports start₀ bs₀ (fun _ => rfl)
  owner team current cs cells grouped (fun _ => rfl)

/-- The chronological use reads the power bit at its recovered original site. -/
theorem reportUse_selected_at (u : UseOccurrence cs) :
    let a := source₀ u
    cs[u.1].bundles[u.2.1].uses u.2.2 = power₀ a.1 a.2.val :=
  ownedUse_bit cs owner team current cells bs₀ grouped (W.weightRow position origin) (fun _ => rfl) marks₀
    power₀ (fun j k i => W.retained_source_bit_at position origin code sites edges ports channels groups slot base bank
      hidden cables exterior readFine alive j k i) u

/-- The chronological ledger operand uses the recovered parameter, bit place
and assignment at the original source site. -/
theorem reportUse_pair_at (u : UseOccurrence cs) :
    let a := source₀ u
    occurrencePair cs u = (code a.2.val.2.1,if power₀ a.1 a.2.val then 2^a.2.val.2.2.val else 0) := by
  intro a
  have fields := W.reportUse_fields position origin code sites edges ports start₀ bs₀ (fun _ => rfl)
    owner team current cs cells grouped (fun _ => rfl) u
  have selected := W.reportUse_selected_at position origin code sites edges ports channels groups slot base bank
    hidden cables exterior readFine alive owner team current cs cells grouped u
  unfold occurrencePair ReportBundle.usePair
  rw [fields.1,fields.2,selected]

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedSeedRoster
section
/-! # Original power positions on an unverified local report tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

/-- Changing the bits of an occurrence preserves both its bundle ordinal
and its position inside that bundle when its occurrence widths agree. -/
def usePositionsOfCounts (xs ys : List ReportBundle) (equal : xs.map ReportBundle.useCount = ys.map ReportBundle.useCount) :
    UsePositions xs ≃ UsePositions ys := by
  let len : xs.length=ys.length := by simpa using congrArg List.length equal
  refine Equiv.sigmaCongr (finCongr len) (fun i => finCongr ?_)
  have atIndex := congrArg (fun us : List ℕ => us[i.val]?) equal
  have left : i.val<(xs.map ReportBundle.useCount).length := by simp
  have right : i.val<(ys.map ReportBundle.useCount).length := by simp [←len]
  rw [List.getElem?_eq_getElem left,List.getElem?_eq_getElem right] at atIndex
  simpa only [List.getElem_map,finCongr_apply_coe] using Option.some.inj atIndex

end DiagonalTallyCellReports

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports Inherited
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    {copies C T H : ℕ} (slot base : Fin N → ℕ) (bank : Fin N → ℕ → Bool)
    (home : Fin N → Fin C) (owner : Fin C → ℕ) (team : ℕ)
    (teams : Fin leaves × Fin copies ↪ Fin T) (params : GrammarLabel (Fin n × Bool) (Fin g) n ↪ Fin H)
    {l : ReportLayout} (rs : Fin C → ReportCell l)
local notation3 (prettyPrint := false) "source" => W.retainedBundle (copies := copies) position origin code sites edges ports
  channels groups slot base bank
local notation3 (prettyPrint := false) "staticRows" c => (BundleDirectory.sourceRows home (Fin.val c)).map source
local notation3 (prettyPrint := false) "Owned" => {c : Fin C // owner c=team}

/-- Each unary digit charged by this team corresponds to its own hidden
copy, true grammar parameter and binary place. Only the immutable source
roster and owner directory enter the proof. In particular, this works for
all assignments of the report bits, before the global subtotal check. -/
noncomputable def retainedOwnedPowerSlots
    (shape : ∀ c : {c : Fin C // owner c=team},
      (rs c.val).bundles.map ReportBundle.useCount = (staticRows c.val).map ReportBundle.useCount) :
    ((c : {c : Fin C // owner c=team}) × UsePositions (rs c.val).bundles) ↪
      PowerSlot (Fin T) (Fin H) (Nat.clog 2 (r*(2*d.val+1)+1)) := by
  classical
  let pick := (Fintype.equivFin Owned).symm
  let static (c : Fin C) := {rs c with bundles := staticRows c}
  let data := List.ofFn fun i => static (pick i).val
  let loc : Fin data.length ≃ Owned := (finCongr List.length_ofFn).trans pick
  have retained (i : Fin data.length) : data[i].bundles=staticRows (loc i).val := by
    simp [data,static,loc]
    rfl
  let slots := W.ownedPowerEmbedding position origin code sites edges ports (W.retainedReportStart position origin)
    source (fun _ => rfl) home owner team data loc retained (fun _ => rfl) teams params
    (fun c => staticRows c) retained
  exact (Equiv.sigmaCongrRight fun c : Owned => usePositionsOfCounts _ _ (shape c)).toEmbedding.trans slots

/-- Use the single team's stable source directory and its own live report
tape. Each stream offset can be taken directly from its compact scan. -/
noncomputable def localSourcePowerSlots (buffer supply privateWidth : ℕ → ℕ)
    (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) (tape : ℕ → ℕ → Bool) (cursor : ℕ → ℕ) :
    let atCell := ReportDirectory.sourceCell l home source buffer supply privateWidth digits
    ((c : {c : Fin C // owner c=team}) × UsePositions ((atCell c.val.val).withTape
      (tape c.val.val) (cursor c.val.val)).bundles) ↪
      PowerSlot (Fin T) (Fin H) (Nat.clog 2 (r*(2*d.val+1)+1)) := by
  intro atCell
  apply W.retainedOwnedPowerSlots position origin code sites edges ports channels groups slot base bank
    home owner team teams params (fun c => (atCell c.val).withTape (tape c.val) (cursor c.val))
  intro c
  rw [ReportCell.withTape,tapeBundles_useCount]
  rfl

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedUseBankPrefix
section
/-! # An original unary operand only addresses the retained private prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
set_option maxHeartbeats 1100000
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))
/-- Equality on the real deck cells used in the hidden grid assignment. -/
noncomputable local instance appendSourceDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "S₀" => seedSiteCapacity n r q depth
local notation "orig₀" => 3*S₀+incoming (W.seedGrouped position) c
local notation "rows₀" => W.nativeFactors position code siteID edgeID portID c
local notation "body₀" => W.seedStored position code siteID edgeID portID channelID groupID c
local notation "rules₀" => W.routedRules position (sidecarReport code)
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)


/-- The selected wire of every original unary descriptor belongs to the
actual one-copy private grid slice. -/
theorem seedSelectedWire_lt (next : ℕ) (r₀ : Fin (sidecar next rows₀).length) :
    (selectedWires rows₀)[r₀.val]'(by simpa using r₀.isLt) <
      GridBoxes.stride (W.routedFine position) (cell position W.route) c := by
  let fs := rows₀
  let a := (selectedWires fs)[r₀.val]'(by simpa [fs] using r₀.isLt)
  obtain ⟨u,_,hu⟩ := List.mem_map.mp (selected_entry next fs r₀)
  change ruleFactor (W.routedFine position) (cell position W.route) c edgeID portID u (Fintype.equivFin _)
    (rules₀ u.val) = .unary a _ at hu
  cases hr : rules₀ u.val with
  | truth f => simp only [hr,ruleFactor,reduceCtorEq] at hu
  | unary lane tag =>
    simp only [hr,ruleFactor,Factor.unary.injEq] at hu
    change a < _
    rw [←hu.1]
    exact Fin.isLt _

/-- Appending all count and use bits of this same cell preserves the values
of every marked source. In particular the report read from a pre-call bank
is equal as a full report bundle to the report read from the passing bank. -/
theorem seedUseBundle_append (slot base copies : ℕ) (pre tail : List Bool)
    (extent : base+copies*(W.seedSlab position code siteID edgeID portID c).stride ≤ pre.length) :
    W.seedUseBundle position code siteID edgeID portID channelID groupID c slot base copies (lookup (pre++tail)) =
      W.seedUseBundle position code siteID edgeID portID channelID groupID c slot base copies (lookup pre) := by
  let H := W.seedUseHeader position c slot base copies
  let f := W.seedUseBundle position code siteID edgeID portID channelID groupID c slot base copies
  have same : (f (lookup (pre++tail))).uses=(f (lookup pre)).uses := by
    funext j
    obtain ⟨⟨r₀,i⟩,rfl⟩ := finProdFinEquiv.surjective j
    change (physicalBundle H body₀ rows₀ (lookup (pre++tail))).uses (finProdFinEquiv (r₀,i)) =
      (physicalBundle H body₀ rows₀ (lookup pre)).uses _
    refine (physicalBundle_use H body₀ rows₀ (lookup (pre++tail)) r₀ i).trans (Eq.trans ?_
      (physicalBundle_use H body₀ rows₀ (lookup pre) r₀ i).symm)
    have hr : r₀.val < (positions H.orig rows₀).length := r₀.isLt
    rw [positions_length] at hr
    let k := (selectedWires rows₀)[r₀.val]'(by simpa only [selectedWires_length] using hr)
    have fit := W.seedSelectedWire_lt position code siteID edgeID portID c H.orig ⟨r₀.val,by simpa using hr⟩
    have room := (W.seedSlab position code siteID edgeID portID c).fine_room ⟨k,fit⟩
    have first : H.boxBase+i.val*H.stride+k<pre.length := by
      change k < H.stride at room
      calc
        H.boxBase+i.val*H.stride+k = H.boxBase+(i.val*H.stride+k) := Nat.add_assoc ..
        _ < H.boxBase+(i.val*H.stride+H.stride) := Nat.add_lt_add_left (Nat.add_lt_add_left room _) _
        _ = H.boxBase+(i.val+1)*H.stride := by rw [Nat.succ_mul]
        _ ≤ H.boxBase+H.copies*H.stride := Nat.add_le_add_left (Nat.mul_le_mul_right H.stride i.isLt) _
        _ ≤ pre.length := extent
    change lookup (pre++tail) (H.boxBase+i.val*H.stride+k) = lookup pre (H.boxBase+i.val*H.stride+k)
    simp only [lookup,List.head?_drop,List.getElem?_append_left first]
  exact congrArg (ReportBundle.mk H body₀ (positions H.orig rows₀)) same

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRetainedFields
section
/-! # Original box data at its retained site in the selected sorted history

The two record fields on an old vertex are inherited exactly. This follows
the same successive site embeddings that identify an original processor box
at the terminal public tile. Newly created histogram vertices do not alter
the descriptor or payload of any of these retained boxes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing CellEntries
open PackedHistoryCircuit.Normalized
open scoped Classical
attribute [local instance] portFintype

section Abstract

variable {D m k b : ℕ} [NeZero D] {K I P : Type} [Field K] [Fintype I] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m}

/-- The old descriptor and private payload at a particular site. -/
def boxFields {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (data : RecordData N) (v : N.Site) : ℕ × ℕ := (data.prior v,data.payload v)

omit [NeZero D] [Fintype P] [Field K] in
private theorem afterSave {d rows : ℕ} (result dst : PlacedPack D P bits K I d)
    (number : result.pack.layout.Edge ↪ Fin rows) (eq : dst = result.dense number)
    (data : RecordData (result.dense number).pack.layout) (v : result.pack.layout.Site) :
    let saved : Storage result.pack.layout dst.pack.layout := by rw [eq]; exact Storage.dense _ number
    boxFields (transferData eq.symm data) (saved.site v) = boxFields data v := by
  subst dst
  rfl

variable {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
variable {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
variable (F : PackedHistoryCircuit.Normalized.Program (B := B) e view) (names : F.SaveNames)

omit [Fintype P] in
set_option maxHeartbeats 1200000 in
/-- A retained site of any child carries both of its original fields after
the incoming sort, histogram replacement, and outgoing sort. -/
theorem saveFields (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (fields : ∀ j, RecordData (view i.val (c j)).pack.layout) (j : Fin k) (v : (view i.val (c j)).pack.layout.Site) :
    boxFields (F.saveData names i c q fields)
      ((namesStorage F names i c q).site ((normalizedStage e (F.stage i c) q).site ⟨j,v⟩)) = boxFields (fields j) v := by
  let s := F.stage i c
  let y := s.result e q
  let r : RecordData (y.dense (names.number i c q)).pack.layout :=
    ⟨s.resultPrior e q (fun j => (fields j).prior),s.resultPayload e q (fun j => (fields j).payload)⟩
  exact afterSave y (view (i.val+1) (F.advance i c q)) _ (names.stored i c q) r
    ((normalizedStage e s q).site ⟨j,v⟩)

omit [Fintype P] in
set_option maxHeartbeats 1500000 in
/-- The retained field pair at every nested original vertex, traced through
the same concrete sorted choices as the terminal tensor. -/
theorem nestedFields (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (fields : ∀ i, RecordData (view 0 (flat i)).pack.layout) (q : F.FlatHist n hn flat)
    (v : (parallelLeaves (fun x => (view 0 x).pack) n (leavesEquiv k (A 0) n flat)).layout.Site) :
    let z := originalNames (fun x => (view 0 x).pack) n flat v
    boxFields (F.replayRecords names n hn flat fields q)
      ((normalizedAncestry F (namesStorage F names) n hn (leavesEquiv k (A 0) n flat) q).site v) =
      boxFields (fields z.1) z.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases v with ⟨j,v⟩
    let i : Fin b := ⟨n,by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let data (j : Fin k) := fun x => fields (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let r (j : Fin k) := F.replayRecords names n (by omega) (sub j) (data j) (q.1 j)
    let h := normalizedAncestry F (namesStorage F names) n (by omega) (leavesEquiv k _ n (sub j)) (q.1 j)
    exact (saveFields F names i c q.2 r j (h.site v)).trans (ih (by omega) (sub j) (data j) (q.1 j) v)

omit [Fintype P] in
set_option maxHeartbeats 1500000 in
/-- On the native terminal histogram the fields at the original row-major
leaf host agree exactly with the incoming original fields. -/
theorem flatFields (flat : Fin (k^b) → A 0) (fields : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (q : F.Hist flat) (i : Fin (k^b)) (v : (view 0 (flat i)).pack.layout.Site) :
    boxFields (F.replayRecords names b le_rfl flat fields q)
      ((normalizedHosts F (namesStorage F names) flat q).site ⟨i,v⟩) = boxFields (fields i) v := by
  let order := originalNames (fun x => (view 0 x).pack) b flat
  let z : (parallelPacks fun i => (view 0 (flat i)).pack).layout.Site := ⟨i,v⟩
  have he := nestedFields F names b le_rfl flat fields q (order.symm z)
  change _ = boxFields (fields (order (order.symm z)).1) (order (order.symm z)).2 at he
  rw [order.apply_symm_apply] at he
  exact he

omit [NeZero D] [Fintype P] [Field K] in
private theorem atPackEq {p y : Pack D P bits K} (eq : p = y) (data : RecordData p.layout)
    (v : p.layout.Site) :
    boxFields (cast (congrArg (fun z => RecordData z.layout) eq) data)
      ((Retains.ofEq (congrArg Pack.layout eq)).site v) = boxFields data v := by cases eq; rfl

omit [NeZero D] [Fintype P] [Field K] in
private theorem atPlacedEq {d : ℕ} {p y : PlacedPack D P bits K I d} (eq : p = y)
    (data : RecordData p.pack.layout) (v : p.pack.layout.Site) :
    boxFields (cast (congrArg (fun z => RecordData z.pack.layout) eq) data)
      ((Retains.ofEq (congrArg (fun z => z.pack.layout) eq)).site v) = boxFields data v := by cases eq; rfl

end Abstract

variable {D m d : ℕ} [NeZero D] {K P : Type} [Field K] {bits : P → ℕ} {e : PaidIdentity K D m}
variable {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {A : ℕ → Type*}
variable {view : S.GeometricView d P bits A} (F : S.EnrichedProgram d view) (names : F.SaveNames)
variable {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
variable (flat : Fin (S.fanIn^S.rounds) → A 0) (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
variable (original : ∀ i, (initial i).pack = input i) (fields : ∀ i, RecordData (input i).layout)

/-- The original pair of fields at a retained vertex is preserved by the
particular geodesic subdivision installed at this public leaf. -/
theorem installedFields (i : Fin (S.fanIn^S.rounds)) (v : (input i).layout.Site) :
    let data := cast (congrArg (fun z : Pack D P bits K => RecordData z.layout) (original i).symm) (fields i)
    boxFields ((initial i).installedData data) ((enrichedInstalledHosts flat initial original i).site v) =
      boxFields (fields i) v := by
  let f := cast (congrArg (fun z : Pack D P bits K => RecordData z.layout) (original i).symm) (fields i)
  let orig := Retains.ofEq (congrArg Pack.layout (original i).symm)
  let r := (initial i).routes
  let stored : RecordData (r.initialPlacedPack S.radius_pos).pack.layout :=
    ⟨Sum.elim f.prior (fun _ => 0),Sum.elim f.payload (fun _ => 0)⟩
  exact (atPlacedEq (initial i).realizes.symm stored (Sum.inl (orig.site v))).trans
    (atPackEq (original i).symm (fields i) v)

set_option maxHeartbeats 1000000 in
/-- Every original bottom-site descriptor and payload reaches its real
retained host in the normalized histogram, even when the state carries
additional private-box metadata and public circuit words. -/
theorem originalFields (q : F.Hist flat) (i : Fin (S.fanIn^S.rounds)) (v : (input i).layout.Site) :
    let data (i) := cast (congrArg (fun z : Pack D P bits K => RecordData z.layout) (original i).symm) (fields i)
    boxFields (F.siteRecords names flat initial data q) ((enrichedHistoryHosts F flat initial original names q).site ⟨i,v⟩) =
      boxFields (fields i) v := by
  let data (i) := cast (congrArg (fun z : Pack D P bits K => RecordData z.layout) (original i).symm) (fields i)
  let root := (enrichedInstalledHosts flat initial original i).site v
  exact (flatFields F names flat (fun j => (initial j).installedData (data j)) q i root).trans
    (installedFields flat initial original fields i v)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankMergedLoad
section
/-! # Final merged directory sizes from actual cumulative site loads

The final cell holds each site's persistent private tables and shifted records
once. Equalities bind current incident words to canonical cell cables and
external ports. These guards cost one fixed template per actual incident row.
The stored table and expanded traversal counts use the true merged ordinals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening CellSparse CellAddresses InheritedBank Finset
open scoped Classical
open private equalityCosts from OAI.Computability.BorderVNP.PackedBankBirthCharges

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (state : N.Site → Site)

/-- Cumulative static syntax and expanded work each fit their owning site's
appropriate singleton physical record count. -/
private theorem site_load_le (v : N.Site) :
    (state v).staticNodes ≤ localRecords N false (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
        (fun u => u = v) ∧
      (state v).expandedLoad ≤ localRecords N true (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
        (fun u => u = v) := by
  simp [localRecords,testedWidth,boxCost,recordCost]
  omega

private theorem ordered_sum_le (ex : Bool) (test : N.Site → Prop) (sites : List N.Site)
    (nodup : sites.Nodup) (owned : ∀ v ∈ sites, test v) (f : N.Site → ℕ) (C : ℕ)
    (each : ∀ v ∈ sites, f v ≤ C*localRecords N ex (fun v => (state v).staticNodes)
      (fun v => (state v).expandedLoad) (fun u => u = v)) :
    (sites.map f).sum ≤ C*localRecords N ex (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) test := by
  let near := univ.filter test
  have eq : test = fun u => id u ∈ near := by funext u; apply propext; simp [near]
  rw [eq,localRecords_near N ex _ _ id near,mul_sum,← List.sum_toFinset _ nodup]
  apply (sum_le_sum (s := sites.toFinset) (fun v hv => each v (List.mem_toFinset.mp hv))).trans
  exact sum_le_sum_of_subset (fun v hv => by simpa [near] using owned v (List.mem_toFinset.mp hv))

/-- With the real site sizes as auxiliary widths, the complete guessed and
supplied cell bank fits in three times the physical expanded load. -/
theorem merged_bank_capacity {C : Type} (cell : N.Site → C) (c : C)
    (hin : ∀ v, (state v).incoming = incoming N v) :
    let aux := fun v => (state v).size
    guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c ≤
      3*localRecords N true (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) (fun v => cell v = c) := by
  apply stagedCapacity_le N cell c _ _ _ 2
  intro v
  have he := (site_load_le N state v).2
  have hi := wireCapacity_le N id v (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
  change incoming N v ≤ _ at hi
  change (state v).work+(state v).incoming ≤ _
  rw [hin]
  have hw : (state v).work ≤ (state v).expandedLoad := Nat.le_add_right _ _
  have hs := Nat.add_le_add (hw.trans he) hi
  simpa only [two_mul,id_eq] using hs

variable (sites : List N.Site) (offset base : N.Site → ℕ) (bindRows : N.Site → List Record)

/-- Final assembled directory on the cell's actual stable site order. -/
def mergedSiteDirectory (reports : List (List ℕ)) : Directory :=
  Directory.mergeSites sites (fun v => (state v).boxes)
    (fun v => (state v).placedRows (offset v) (base v) ++ bindRows v) reports

/-- Exact resource inequalities for the installed cell directory. Each
final tie is charged to an actual distinct incident cable or external port;
zero-width rows still consume their public descriptor. -/
theorem merged_directory_load (reports : List (List ℕ)) (test : N.Site → Prop)
    (nodup : sites.Nodup) (owned : ∀ v ∈ sites, test v) (schema : ∀ v ∈ sites, (state v).Schema)
    (slot : ∀ v ∈ sites, ∀ i < (state v).boxes.length,
      (sites.flatMap fun u => (state u).boxes).getD (base v+i) [] = (state v).boxes.getD i [])
    (shape : ∀ v ∈ sites, ∀ r ∈ bindRows v, ∃ n w a b, r = .equal n w a b)
    (count : ∀ v ∈ sites, (bindRows v).length ≤ tieRows N (fun _ => True) v) :
    let dir := mergedSiteDirectory N state sites offset base bindRows reports
    let cost := fun ex => localRecords N ex (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) test
    dir.recordMass ≤ 1026*cost false + 1 ∧ dir.boxMass ≤ cost false + 1 ∧
      Packet.storedMass dir ≤ cost false ∧ dir.visitCount ≤ cost true := by
  intro dir cost
  let pub := fun v => (state v).staticNodes
  let pay := fun v => (state v).expandedLoad
  let one (ex : Bool) (v : N.Site) := localRecords N ex pub pay (fun u => u = v)
  let tables := fun v => (state v).boxes
  let merged := sites.flatMap tables
  let rs := fun v => (state v).placedRows (offset v) (base v) ++ bindRows v
  let bs := fun v => Directory.resolvedRows merged (rs v)
  have single (v : N.Site) (hm : v ∈ sites) :
      Directory.recordNodes (rs v) ≤ 1026*one false v ∧ Directory.blockNodes (bs v) ≤ one false v ∧
      Directory.tableNodes (tables v) ≤ one false v ∧
      ((bs v).map fun b => b.copies*b.factors.length).sum ≤ one true v := by
    let s := state v
    have h := s.placed_metrics (offset v) (base v) merged (fun r hr => (schema v hm r hr).1) (slot v hm)
    dsimp only at h
    have noBox : Directory.resolvedRows merged (bindRows v) = [] := by
      apply Directory.resolvedRows_wires
      intro r hr id b c st
      obtain ⟨n,w,a,d,rfl⟩ := shape v hm r hr
      simp
    have bseq : bs v = Directory.resolvedRows merged (s.placedRows (offset v) (base v)) := by
      dsimp only [bs,rs]
      rw [Directory.resolvedRows_append,noBox,List.append_nil]
    have rowEq : Directory.recordNodes (rs v) = Directory.recordNodes s.rows + 1025*(bindRows v).length := by
      dsimp only [rs]
      rw [Directory.recordNodes_append,h.2.1,(equalityCosts _ (shape v hm)).2]
    have load : s.staticNodes ≤ one false v ∧ s.expandedLoad ≤ one true v := site_load_le N state v
    have hties : (bindRows v).length ≤ one false v := (count v hm).trans (tieRows_le N false pub pay _ v)
    have ht := Nat.mul_le_mul_left 1025 hties
    have subs : Directory.recordNodes s.rows ≤ s.staticNodes ∧ Directory.blockNodes s.directory.blocks ≤ s.staticNodes ∧
        Directory.tableNodes s.boxes ≤ s.staticNodes := by unfold Site.staticNodes; omega
    rw [bseq,rowEq,h.2.2.1,h.2.2.2]
    refine ⟨?_,subs.2.1.trans load.1,subs.2.2.trans load.1,(Nat.le_add_left _ _).trans load.2⟩
    have hr := subs.1.trans load.1
    omega
  have hpub (f : N.Site → ℕ) (h : ∀ v ∈ sites, f v ≤ one false v) : (sites.map f).sum ≤ cost false := by
    simpa using ordered_sum_le N state false test sites nodup owned f 1 (fun v hv => by simpa using h v hv)
  have hrows := ordered_sum_le N state false test sites nodup owned (fun v => Directory.recordNodes (rs v)) 1026
    (fun v hv => (single v hv).1)
  have hblocks := hpub _ (fun v hv => (single v hv).2.1)
  have htables := hpub _ (fun v hv => (single v hv).2.2.1)
  have hvis : (sites.map (fun v => ((bs v).map fun b => b.copies*b.factors.length).sum)).sum ≤ cost true := by
    simpa using ordered_sum_le N state true test sites nodup owned _ 1 (fun v hv => by
      simpa only [one_mul] using (single v hv).2.2.2)
  exact ⟨(Directory.mergeSites_recordMass sites tables rs reports).le.trans (Nat.add_le_add_right hrows _),
    (Directory.mergeSites_boxMass sites tables rs reports).le.trans (Nat.add_le_add_right hblocks _),
    (Directory.mergeSites_storedMass sites tables rs reports).le.trans htables,
    (Directory.mergeSites_visitCount sites tables rs reports).le.trans hvis⟩

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankSortedCell
section
/-! # The sorted physical cell directory with all final incidence ties

Empty public site slots contribute no records or boxes. The sorted owner
table fixes every site's merged private box prefix, while the canonical cell
slab pass fixes the absolute bit offsets. Their actual binding rows give the
static and expanded estimates for the installed directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing Shortening CellSparse InheritedBank CellAddresses BankBoxOrdinal
open scoped Classical

variable {V : Type} {s : ℕ} (row : V ↪ Fin s) (owner : Fin s → ℕ)

/-- Live site rows in increasing public ID order within the chosen cell. -/
noncomputable def sites (c : ℕ) : List V :=
  ((List.finRange s).filter fun i => owner i = c).filterMap (Function.partialInv row)

/-- Padded physical slot view: a live row contains its site's fragment, and an
unused row contributes no entries. -/
noncomputable def slots {α : Type*} (data : V → List α) (i : Fin s) := (Function.partialInv row i).elim [] data

private theorem slot_live {α : Type*} (data : V → List α) (v : V) : slots row data (row v) = data v := by
  rw [slots,Function.partialInv_left row.injective]
  rfl

/-- Sorting the padded physical slots gives precisely the fragments of the
occupied sites selected at this cell. -/
theorem sorted_fragments {α : Type*} (data : V → List α) (c : ℕ) :
    table owner (slots row data) c = (sites row owner c).flatMap data := by
  rw [table_eq_filtered,sites]
  generalize (List.finRange s).filter (fun i => decide (owner i = c)) = is
  induction is with
  | nil => rfl
  | cons i is ih => cases he : Function.partialInv row i <;> simp [slots,he] at ih ⊢ <;> exact ih

/-- Filtering the public ID order visits each occupied site at most once. -/
theorem sites_nodup (c : ℕ) : (sites row owner c).Nodup := by
  apply List.Nodup.filterMap _ ((List.nodup_finRange _).filter _)
  intro i j v hi hj
  have h1 : row v = i := (row.injective.isPartialInv v i).mp hi
  have h2 : row v = j := (row.injective.isPartialInv v j).mp hj
  exact h1.symm.trans h2

/-- The public site owner of every live selected row is the chosen cell. -/
theorem site_owner {c : ℕ} {v : V} (h : v ∈ sites row owner c) : owner (row v) = c := by
  obtain ⟨i,hi,hv⟩ := List.mem_filterMap.mp h
  have hv' := (row.injective.isPartialInv v i).mp hv
  rw [hv']
  exact of_decide_eq_true (List.mem_filter.mp hi).2

/-- Stable public merged ordinal of the site's first private box. -/
noncomputable def firstBox (state : V → Site) (v : V) :=
  base owner (fun i => (slots row (fun u => (state u).boxes) i).length) (row v)

/-- The actual segmented public owner/count scan emits this occupied site's first
box ordinal for every input that carries the physical sorted-table columns. -/
theorem firstBox_frame {k w : ℕ} (state : V → Site) (x : Input s k w → Bool)
    (ho : ∀ i, ownerWord x i = owner i)
    (hc : ∀ i, countWord x i = (slots row (fun u => (state u).boxes) i).length)
    (room : ∀ c, (table owner (slots row fun u => (state u).boxes) c).length < 2^w) (v : V) :
    ParseBatchSort.value (fun j => (frame s k w).eval x (row v,j)) = firstBox row owner state v := by
  have fits (c : ℕ) : (∑ i, if ownerWord x i = c then countWord x i else 0) < 2^w := by
    simpa only [ho,hc,table_length] using room c
  rw [frame_value x fits,funext ho,funext hc]
  rfl

/-- The actual sorted directory resolves the stable prefix to the original
one-copy box, independent of the site's physical location or row count. -/
theorem box_get (state : V → Site) {c : ℕ} {v : V} (hv : v ∈ sites row owner c)
    (i : ℕ) (hi : i < (state v).boxes.length) :
    ((sites row owner c).flatMap fun u => (state u).boxes).getD (firstBox row owner state v+i) [] =
      (state v).boxes.getD i [] := by
  let bs := slots row (fun u => (state u).boxes)
  have live : bs (row v) = (state v).boxes := slot_live row _ v
  let j : Fin (bs (row v)).length := ⟨i,live ▸ hi⟩
  have h := table_get owner bs (row v) j
  rw [site_owner row owner hv,sorted_fragments] at h
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem _ _ hi]
  change ((sites row owner c).flatMap fun u => (state u).boxes)[firstBox row owner state v+i]?.getD [] = _
  have he : ((sites row owner c).flatMap fun u => (state u).boxes)[firstBox row owner state v+i]? =
      some ((bs (row v)).get j) := h
  rw [he]
  change (bs (row v))[i]'j.isLt = _
  simp only [live]

variable {D n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n)
  (portID : P ↪ Fin p) (state : N.Site → Site)

private noncomputable abbrev off (v : N.Site) :=
  siteBase N cell (cell v) siteID (fun u => (state u).size) ⟨v,rfl⟩

/-- Final owner-local binding rows for a live site, in the real cable and port ID order. -/
noncomputable def binding (v : N.Site) :=
  Placement.ties N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩

/-- Fully merged sparse directory built from the actual physical site's
stable prefixes, translated records and canonical incident-word bindings. -/
noncomputable def directory (c : ℕ) (reports : List (List ℕ)) : Directory :=
  mergedSiteDirectory N state (sites siteID owner c) (off N cell siteID state)
    (firstBox siteID owner state) (binding N cell siteID edgeID portID state) reports

/-- The exact private table of the final packet is the stable owner table
computed from the padded site rows. -/
theorem directory_boxes (c : ℕ) (reports : List (List ℕ)) :
    (directory owner N cell siteID edgeID portID state c reports).boxes =
      table owner (slots siteID fun u => (state u).boxes) c :=
  (sorted_fragments siteID owner _ c).symm

/-- The final packet's records have the actual padded public row order. -/
theorem directory_rows (c : ℕ) (reports : List (List ℕ)) :
    (directory owner N cell siteID edgeID portID state c reports).records =
      table owner (slots siteID fun v => (state v).placedRows (off N cell siteID state v) (firstBox siteID owner state v) ++
        binding N cell siteID edgeID portID state v) c :=
  (sorted_fragments siteID owner _ c).symm

/-- Actual load of the final packet. The prefix lookup and the binding count
premises are discharged by the verified sorted and physical cable layouts. -/
theorem directory_load (c : ℕ) (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v) = cell v)
    (schema : ∀ v, (state v).Schema) :
    let dir := directory owner N cell siteID edgeID portID state c reports
    let load := fun ex => localRecords N ex (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
      (fun v => cell v = c)
    dir.recordMass ≤ 1026*load false+1 ∧ dir.boxMass ≤ load false+1 ∧
      Packet.storedMass dir ≤ load false ∧ dir.visitCount ≤ load true := by
  apply merged_directory_load N state (sites siteID owner c) _ _ _ reports (fun v => cell v = c)
    (sites_nodup siteID owner c) (fun v hv => (ho v).symm.trans (site_owner siteID owner hv)) (fun v _ => schema v)
    (fun v hv i hi => box_get siteID owner state hv i hi)
  · intro v _ r hr
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨_,_,_,_,rfl⟩
  · intro v _
    rw [binding,Placement.length_ties,tieRows]
    let inc : Incident N v ≃ {z : N.Edge // True ∧ (N.src z = v ∨ N.dst z = v)} :=
      Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩
    apply Nat.add_le_add_right
    convert! (Fintype.card_congr inc).le using 1
    congr! 2

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end
