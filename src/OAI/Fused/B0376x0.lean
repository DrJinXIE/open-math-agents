-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0360
import OAI.Fused.B0345
import OAI.Fused.B0293x2
import OAI.Fused.B0364
import OAI.Fused.B0342x0
import OAI.Fused.B0363x0
import OAI.Fused.B0365
import OAI.Fused.B0355x0
import OAI.Fused.B0315x1
import OAI.Fused.B0346

-- SOURCE OAI.Computability.BorderVNP.PackedBottomReportBundle
section
/-! # The scanner's actual immutable payload and weighted-copy choices

The report-side source list is extracted before private wiring and padding
are added. The opaque payload still contains the complete staged and padded
one-copy box. The scanner's bit at each row-major occurrence is the actual
original selected wire in its physical copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse DiagonalTallyCellReports

/-- The true typed report bundle for a one-copy payload and its original marked
sources. Its use function reads only the selected fine lane of each actual copy. -/
def physicalBundle (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool) : ReportBundle where
  header := h
  factors := body
  positions := positions h.orig original
  uses i :=
    let rc := finProdFinEquiv.symm i
    bank (h.boxBase+rc.2.val*h.stride+(selectedWires original)[rc.1.val]'(by
      have bound := rc.1.isLt
      simpa only [selectedWires_length,positions_length] using bound))

/-- Resolving the physical copy index returns the selected original wire and the
two immutable source labels written in the decoded private metadata. -/
theorem physicalBundle_use (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (r : Fin (positions h.orig original).length) (i : Fin h.copies) :
    (physicalBundle h body original bank).uses (finProdFinEquiv (r,i)) =
      bank (h.boxBase+i.val*h.stride+(selectedWires original)[r.val]'(by
        simpa only [positions_length,selectedWires_length] using r.isLt)) := by
  let get (p : Fin (positions h.orig original).length × Fin h.copies) :=
    bank (h.boxBase+p.2.val*h.stride+(selectedWires original)[p.1.val]'(by
      simpa only [selectedWires_length,positions_length] using p.1.isLt))
  exact congrArg get (finProdFinEquiv.symm_apply_apply (r,i))

/-- Every listed position/copy pair denotes precisely its own native operand row. -/
theorem physicalBundle_source (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (r : Fin (positions h.orig original).length) (i : Fin h.copies) :
    (physicalBundle h body original bank).source (finProdFinEquiv (r,i)) = (positions h.orig original)[r.val] := by
  have hp : 0 < h.copies := i.pos
  have hv : (finProdFinEquiv (r,i)).val / h.copies = r.val := by
    change (i.val+h.copies*r.val)/h.copies = r.val
    rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt i.isLt,Nat.zero_add]
  let j : Fin (positions h.orig original).length := ⟨(finProdFinEquiv (r,i)).val/h.copies,hv ▸ r.isLt⟩
  change (positions h.orig original)[j.val] = (positions h.orig original)[r.val]
  exact congrArg (fun a : Fin (positions h.orig original).length => (positions h.orig original)[a.val])
    (show j = r from Fin.ext hv)

/-- With a passing one-copy table and the actual supplemental records, the outer
guessed bit at the compact cursor is precisely the corresponding original wire
choice used by the native report operand. -/
theorem physicalBundle_use_forced (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (boxes : List (List Factor)) (cursor : ℕ) (r : Fin (positions h.orig original).length) (i : Fin h.copies)
    (hs : h.stride = bottomStride h.orig h.cap) (hc : count original ≤ h.cap)
    (reportPass : ∀ row ∈ reportRows h.boxBase h.orig h.cap h.copies cursor original, row.Valid boxes bank)
    (boxPass : ∀ f ∈ stage h.orig original, (f.observe bank (h.boxBase+i.val*h.stride) i.val).isSome = true) :
    (physicalBundle h body original bank).uses (finProdFinEquiv (r,i)) =
      bank (cursor+r.val*h.copies+i.val) := by
  have bound : r.val < count original := by simpa only [positions_length] using r.isLt
  have selected := ((stage_pass bank _ i.val h.orig original).mp boxPass).2 ⟨r.val,bound⟩
  have bound' := (reportRows_valid bank boxes h.boxBase h.orig h.cap h.copies cursor original hc).mp reportPass
    i.val i.isLt r.val (lt_of_lt_of_le bound hc)
  rw [physicalBundle_use]
  exact selected.symm.trans (by simpa only [hs,stageValue,ite_eq_left bound] using bound')

end Packing.BottomReports

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited DiagonalTallyCellReports
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (sites : N.Site ↪ Fin ns) (edges : N.Edge ↪ Fin ne)
variable (ports : P ↪ Fin np) (channels : Q ↪ Fin qe) (groups : A ↪ Fin qa) (v : C)
variable (rules : ∀ w : {u : N.Site // cell u = v}, Rule N w.val)

local notation "G" => grouped (H := H) (src := src) (dst := dst) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v sites edges ports rules

/-- The actual report bundle handed to the cell scanner. Its opaque body includes
private fine ties, both padding checks and all staged original factors; the sidecar
lists only the original weighted sources. -/
noncomputable def reportBundle (slot base copies capFine capReport : ℕ) (bank : ℕ → Bool) : ReportBundle :=
  let orig := capFine+incoming G v
  let hdr : BundleHeader := ⟨slot,copies,base,bottomStride orig capReport,capReport,orig⟩
  physicalBundle hdr (stored N cell position pack width owner lane aligned sites edges ports channels groups v
    rules capFine capReport) fs bank

/-- The physical private box is read with its full original one-copy body and the
weighted-only metadata is decoded at its fixed public displacement. -/
theorem delivered_bundle {description w : ℕ} (mem : VPVNP.BurstRAM.Memory w)
    (Hbit bodyCap slot base copies capFine capReport : ℕ) (bank : ℕ → Bool) :
    let b := reportBundle N cell position pack width owner lane aligned sites edges ports channels groups v rules
      slot base copies capFine capReport bank
    (Packet.Source.boxBody b.factors).length ≤ bodyCap →
    Hbit+bodyCap+(TallySidecar.bits Hbit b.positions).length ≤ description →
    (∀ j : Fin description, (mem (slot+j.val)).val =
      (Packet.Source.siteWithTally Hbit bodyCap b.factors (TallySidecar.bits Hbit b.positions) j).toNat) →
    DiagonalTallyBits.WordsAt mem (slot+Hbit+bodyCap) (TallySidecar.words Hbit b.positions) := by
  intro b hbody hfit arrived
  exact TallySidecar.delivered_words mem slot Hbit bodyCap b.factors b.positions hbody hfit arrived

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomCoreChoices
section
/-! # Canonical weighted use choices in a fixed physical cell prefix

A successful retained box makes its staged report equal the original unary
wire at every real copy. Its stored zero factors force the unused stage lanes.
Neither assertion uses a supplemental use guess.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse BottomGridBank DiagonalTallyCellReports
open private mapM_present from OAI.Fused.B0247

/-- The original unary wire selected in this source-major, copy-minor
occurrence. It is read from the fixed cell prefix before the count and use tail. -/
def Bundle.useChoice (b : Bundle) (pre : List Bool) (k : Fin b.useBits) : Bool :=
  let rc : Fin (count b.factors) × Fin b.header.copies := finProdFinEquiv.symm k
  lookup pre (b.header.boxBase+rc.2.val*b.header.stride+(selectedWires b.factors)[rc.1.val]'(by
    simpa only [selectedWires_length] using rc.1.isLt))

/-- Recover the address of the actual selected wire at its original copy. -/
theorem Bundle.useChoice_pair (b : Bundle) (pre : List Bool) (r : Fin (count b.factors)) (i : Fin b.header.copies) :
    b.useChoice pre (finProdFinEquiv (r,i)) = lookup pre
      (b.header.boxBase+i.val*b.header.stride+(selectedWires b.factors)[r.val]'(by simp)) := by
  simp only [useChoice,Equiv.symm_apply_apply]

/-- The unique use list computed from the old core, ordered by physical
bundle, original marked source and actual copy. -/
def useTape (pre : List Bool) (bs : List Bundle) := bs.flatMap fun b => List.ofFn (b.useChoice pre)

/-- The number of compact use bits is the exact sum of source-copy counts. -/
@[simp] theorem useTape_length (pre : List Bool) (bs : List Bundle) :
    (useTape pre bs).length = (bs.map Bundle.useBits).sum := by
  simp [useTape,List.length_flatMap]

/-- On the true native bundle, its physical choice list is exactly the canonical
list even when its source count or its multiplicity is zero. -/
theorem Bundle.useChoice_native (b : Bundle) (pre : List Bool) (body : List Factor) :
    List.ofFn (b.useChoice pre) =
      List.ofFn (physicalBundle b.header body b.factors (lookup pre)).uses := by
  have size : (positions b.header.orig b.factors).length = count b.factors := positions_length ..
  let castRow : Fin (count b.factors) → Fin (positions b.header.orig b.factors).length := Fin.cast size.symm
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_ofFn]
    exact congrArg (fun k => k*b.header.copies) size.symm
  · intro k hk₁ hk₂
    let z : Fin b.useBits := ⟨k,by simpa using hk₁⟩
    let rc : Fin (count b.factors) × Fin b.header.copies := finProdFinEquiv.symm z
    let w := finProdFinEquiv (castRow rc.1,rc.2)
    have hw : w.val = k := by
      change rc.2.val+b.header.copies*rc.1.val = k
      exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply z)
    rw [List.getElem_ofFn,List.getElem_ofFn]
    change b.useChoice pre z = _
    rw [← finProdFinEquiv.apply_symm_apply z,b.useChoice_pair]
    exact (physicalBundle_use b.header body b.factors (lookup pre) (castRow rc.1) rc.2).symm.trans
      (congrArg (physicalBundle b.header body b.factors (lookup pre)).uses (Fin.ext hw))

/-- The declared box geometry and the observations of its original stages
and zero suffix in the fixed physical bank. -/
structure Bundle.CorePass (b : Bundle) (pre : List Bool) : Prop where
  /-- Actual distance between two copies of the physical box. -/
  stride : b.header.stride = bottomStride b.header.orig b.header.cap
  /-- The number of real marked sources fits the reserved use area. -/
  capacity : count b.factors ≤ b.header.cap
  /-- All copies lie inside the pre-report bank. -/
  extent : b.header.boxBase+b.header.copies*b.header.stride ≤ pre.length
  /-- Every staged original factor passes at its physical copy. -/
  staged : ∀ i : Fin b.header.copies, ∀ f ∈ stage b.header.orig b.factors,
    (f.observe (lookup pre) (b.header.boxBase+i.val*b.header.stride) i.val).isSome = true
  /-- The actual private zero factors force the whole unused report suffix. -/
  zero : ∀ i : Fin b.header.copies, ∀ k < b.header.cap-count b.factors,
    lookup pre (b.header.boxBase+i.val*b.header.stride+(b.header.orig+count b.factors+k)) = false

/-- Every actual factor in a referenced box is observed in each genuine copy
when the pre-supplement directory passes. -/
theorem guarded_box_factors {D : Directory} (pre : List Bool) {os : List (Bool × Option ℕ)}
    (pass : D.guardedObservations (lookup pre) = some os) {id base copies stride : ℕ}
    (row : Record.box id base copies stride ∈ D.records) (i : Fin copies) :
    ∀ f ∈ D.boxes.getD id [], (f.observe (lookup pre) (base+i.val*stride) i.val).isSome = true := by
  have hp := (Directory.guarded_some.mp pass).2
  have present : (D.observations (lookup pre)).isSome = true := by rw [hp]; rfl
  have all := (mapM_present D.occurrences (fun o => o.factor.observe (lookup pre) o.offset o.copy)).mp present
  intro f hf
  apply all (⟨f,base+i.val*stride,i.val⟩ : Occurrence)
  apply List.mem_flatMap.mpr ⟨_,row,?_⟩
  exact List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,List.mem_map.mpr ⟨f,hf,rfl⟩⟩

/-- The observed stored factors, including its physical zero rows, discharge
the original-stage and padding premises using the actual referenced box. -/
theorem Bundle.corePass_of_guarded (b : Bundle) (pre : List Bool) {D : Directory} {os : List (Bool × Option ℕ)}
    (pass : D.guardedObservations (lookup pre) = some os) (id : ℕ)
    (row : Record.box id b.header.boxBase b.header.copies b.header.stride ∈ D.records)
    (staged : ∀ f ∈ stage b.header.orig b.factors, f ∈ D.boxes.getD id [])
    (zeros : ∀ f ∈ reportZeros b.header.orig (count b.factors) b.header.cap, f ∈ D.boxes.getD id [])
    (hs : b.header.stride = bottomStride b.header.orig b.header.cap) (hc : count b.factors ≤ b.header.cap)
    (he : b.header.boxBase+b.header.copies*b.header.stride ≤ pre.length) : b.CorePass pre := by
  have hp := guarded_box_factors pre pass row
  refine ⟨hs,hc,he,fun i f hf => hp i f (staged f hf),?_⟩
  intro i
  apply (reportZeros_pass ..).mp
  rw [List.all_eq_true]
  exact fun f hf => hp i f (zeros f hf)

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomNativeNames
section
/-! # Resolving bottom source names against the actual ordered use stream

A compact use row has source-major, copy-minor order. The resolver reads the
typed physical bundle, returning false for an absent tag. At every live row
it returns the original selected wire in the indicated copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse DiagonalTallyCellReports
open scoped Classical

/-- The recursive name condition is the row-major address equation for each
actual sidecar ordinal. -/
theorem namedAt_iff (bank : ℕ → Bool) (use : Port → Bool) (copies copy cursor : ℕ) (ps : List (Port × ℕ)) :
    NamedAt bank use copies copy cursor ps ↔ ∀ i : Fin ps.length,
      bank (cursor+i.val*copies+copy) = use (ps.get i).1 := by
  induction ps generalizing cursor with
  | nil => simp [NamedAt]
  | cons p ps ih =>
    rcases p with ⟨tag,rel⟩
    rw [NamedAt,ih]
    constructor
    · rintro ⟨head,tail⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using head
      · simpa only [Fin.val_succ,List.get_eq_getElem,List.getElem_cons_succ,Nat.succ_mul,
          Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail j
    · intro h
      exact ⟨by simpa using h 0,fun i => by
        simpa only [Fin.val_succ,List.get_eq_getElem,List.getElem_cons_succ,Nat.succ_mul,
          Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h i.succ⟩

/-- Read a live tag's original rank in the immutable order; absent tags use
the Boolean zero. -/
noncomputable def resolve (tags : List Port) (read : Fin tags.length → Bool) (p : Port) : Bool :=
  if h : p ∈ tags then read ⟨tags.idxOf p,List.idxOf_lt_length_iff.mpr h⟩ else false

/-- In a directory with distinct source names the lookup recovers the exact
rank, including for a false selected wire. -/
theorem resolve_get (tags : List Port) (read : Fin tags.length → Bool) (unique : tags.Nodup)
    (i : Fin tags.length) : resolve tags read (tags.get i) = read i := by
  rw [resolve,dite_eq_left (List.get_mem tags i)]
  exact congrArg read (Fin.ext (unique.idxOf_getElem i.val i.isLt))

/-- A lookup of a named source uses the real typed bundle's selected-wire bit. -/
noncomputable def bundleUse (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (i : Fin h.copies) : Port → Bool :=
  let tags := (sidecar h.orig original).map Prod.fst
  resolve tags (fun r => (physicalBundle h body original bank).uses
    (finProdFinEquiv (⟨r.val,by simpa [tags,physicalBundle] using r.isLt⟩,i)))

/-- Reading the resolved tag at row r is exactly the physical selected-wire
choice at that row and copy. -/
theorem bundleUse_row (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (i : Fin h.copies) (unique : ((sidecar h.orig original).map Prod.fst).Nodup)
    (r : Fin (sidecar h.orig original).length) :
    bundleUse h body original bank i ((sidecar h.orig original).get r).1 =
      (physicalBundle h body original bank).uses (finProdFinEquiv (⟨r.val,by simpa [physicalBundle] using r.isLt⟩,i)) := by
  let tags := (sidecar h.orig original).map Prod.fst
  let u : Fin tags.length := ⟨r.val,by simpa [tags,physicalBundle] using r.isLt⟩
  have he : tags.get u = ((sidecar h.orig original).get r).1 := by simp [tags,u,List.get_eq_getElem]
  unfold bundleUse
  rw [← he,resolve_get _ _ unique u]

/-- Passing the actual physical box and supplemental links binds all its names
to the bits read by the native scanner. -/
theorem namedAt_physicalBundle (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (boxes : List (List Factor)) (cursor : ℕ) (i : Fin h.copies)
    (unique : ((sidecar h.orig original).map Prod.fst).Nodup)
    (hs : h.stride = bottomStride h.orig h.cap) (hc : count original ≤ h.cap)
    (reportPass : ∀ row ∈ reportRows h.boxBase h.orig h.cap h.copies cursor original, row.Valid boxes bank)
    (boxPass : ∀ f ∈ stage h.orig original, (f.observe bank (h.boxBase+i.val*h.stride) i.val).isSome = true) :
    NamedAt bank (bundleUse h body original bank i) h.copies i.val cursor (sidecar h.orig original) := by
  rw [namedAt_iff]
  intro r
  rw [bundleUse_row h body original bank i unique r]
  exact (physicalBundle_use_forced h body original bank boxes cursor ⟨r.val,by simpa using r.isLt⟩ i hs hc reportPass boxPass).symm

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomTapeNames
section
/-! # Native cursor binding inside the cell's actual compact report tape

The gadget count words come first. Earlier retained bundles occupy precisely
their actual marked-copy counts. The next row is read at its source-major,
copy-minor position even when an earlier bundle has no marked entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse DiagonalTallyCellReports

private theorem uses_length (bs : List ReportBundle) :
    (bs.flatMap (fun b => List.ofFn b.uses)).length = (bs.map ReportBundle.useCount).sum := by
  simp only [List.length_flatMap,List.length_ofFn]
  rfl

private theorem counts_length {l : ReportLayout} (c : ReportCell l) :
    ((List.ofFn fun g => List.ofFn (c.counts g)).flatten).length = l.gadgets*l.countWidth := by
  simp [List.length_flatten,List.map_ofFn,List.ofFn_const,Function.comp_def]

private theorem at_append {α : Type} (xs ys : List α) (i : ℕ) :
    (xs++ys)[xs.length+i]? = ys[i]? := by
  rw [List.getElem?_append_right (by omega : xs.length ≤ xs.length+i)]
  simp

/-- Direct indexed read of one typed operand bit from the exact cell tape. -/
theorem bundle_tape_get {l : ReportLayout} (c : ReportCell l) (before after : List ReportBundle)
    (b : ReportBundle) (order : c.bundles = before++b::after) (i : Fin b.useCount) :
    c.bits[l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum+i.val]? = some (b.uses i) := by
  rw [ReportCell.bits,order,List.flatMap_append,List.flatMap_cons,← counts_length c,← uses_length before,
    Nat.add_assoc,at_append,at_append,List.getElem?_append_left (by simpa only [List.length_ofFn,ReportBundle.useCount] using i.isLt),
    List.getElem?_eq_getElem (by simpa only [List.length_ofFn,ReportBundle.useCount] using i.isLt),List.getElem_ofFn]
  rfl

/-- Reading a compact suffix placed in the private cell bank binds every
source name at the actual cursor obtained from all preceding bundles. -/
theorem namedAt_report_tape {l : ReportLayout} (c : ReportCell l) (before after : List ReportBundle)
    (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (order : c.bundles = before++(physicalBundle h body original bank)::after)
    (unique : ((sidecar h.orig original).map Prod.fst).Nodup) (i : Fin h.copies)
    (tailAt : ∀ k < c.bits.length, bank (c.privateWires+c.supplied+k) = (c.bits[k]?).getD false) :
    NamedAt bank (bundleUse h body original bank i) h.copies i.val
      (c.privateWires+c.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum)
      (sidecar h.orig original) := by
  rw [namedAt_iff]
  intro r
  let rank : Fin (positions h.orig original).length := ⟨r.val,by simpa using r.isLt⟩
  let k := finProdFinEquiv (rank,i)
  have hk : k.val = r.val*h.copies+i.val := by change i.val+h.copies*r.val = _; ac_rfl
  have read := bundle_tape_get c before after _ order k
  rw [hk] at read
  have bound := List.getElem?_eq_some_iff.mp read
  have hb := tailAt _ bound.choose
  rw [read] at hb
  rw [bundleUse_row h body original bank i unique r]
  calc
    _ = (physicalBundle h body original bank).uses k := by
      simpa only [Nat.add_assoc,Option.getD_some] using hb
    _ = _ := congrArg (physicalBundle h body original bank).uses (Fin.ext rfl)

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridSelectedNames
section
/-! # Selected wires and named choices on the physical grid

Each unary descriptor contributes its source name and its actual fine-wire
address at the same ordinal. Reading the stored fine assignment at this
address recovers the source's value in the chosen hidden grid assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellSparse

private def selectedEntries (fs : List Factor) : List (ℕ × Port) :=
  fs.filterMap fun f => match f with | .unary k tag => some (k,tag) | _ => none

private theorem selectedEntries_wires (fs : List Factor) : (selectedEntries fs).map Prod.fst = selectedWires fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [selectedEntries,selectedWires] at * <;> assumption

private theorem selectedEntries_tags (next : ℕ) (fs : List Factor) :
    (selectedEntries fs).map Prod.snd = (sidecar next fs).map Prod.fst := by
  induction fs generalizing next with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [selectedEntries,sidecar] at * <;> apply ih

/-- The selected wire at a native ordinal belongs to the very same original
unary factor as the source tag at that ordinal. -/
theorem selected_entry (next : ℕ) (fs : List Factor) (r : Fin (sidecar next fs).length) :
    Factor.unary ((selectedWires fs)[r.val]'(by simpa using r.isLt)) ((sidecar next fs).get r).1 ∈ fs := by
  have ht := selectedEntries_tags next fs
  have hw := selectedEntries_wires fs
  have len := congrArg List.length ht
  simp only [List.length_map] at len
  let i : Fin (selectedEntries fs).length := ⟨r.val,by rw [len]; exact r.isLt⟩
  have hval (k : ℕ) {T : Type} (a b : List T) (he : a = b) (h : k < a.length) :
      a[k] = b[k]'(he ▸ h) := by subst b; rfl
  have hk := hval r.val _ _ hw (by simpa only [List.length_map] using i.isLt)
  have hn := hval r.val _ _ ht (by simpa only [List.length_map] using i.isLt)
  simp only [List.getElem_map] at hk hn
  obtain ⟨f,hf,hfe⟩ := List.mem_filterMap.mp (List.get_mem (selectedEntries fs) i)
  cases f with
  | truth | sign | gadget => cases hfe
  | unary w tag =>
    have he : (w,tag) = (selectedEntries fs).get i := Option.some.inj hfe
    have hew := (congrArg Prod.fst he).trans hk
    have het := (congrArg Prod.snd he).trans hn
    simpa only [← hew,List.get_eq_getElem,← het] using hf

end Packing.BottomReports

namespace Packing.GridBoxes

open Crossing CellSparse BottomReports Diagonal.CellEntries
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable (rules : ∀ v, Rule N v)
variable {C Q : Type} [Fintype C] [DecidableEq C] (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (hidden : ∀ c, N.InsideAssignment cell c) {src dst : Q → C} {H : ℕ}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable {s m n : ℕ} (siteID : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)

private theorem read_selected (c : C) (u : {v : N.Site // cell v = c}) (l : CellBox.Lane N u.val) (tag : Port)
    (isUnary : rules u.val = .unary l tag) (a x) (bank : ℕ → Bool) (off copy : ℕ)
    (aligned : ∀ k, bank (off+k.val) = physicalBits cell position hidden pack edges ports c a x k) :
    bank (off+(lane N cell c edges ports u l).val) =
      cellRead cell position hidden pack (sourceBit rules) c u a x := by
  let probe (w : N.Site) : Rule N w :=
    if h : u.val = w then h ▸ (Rule.truth (N := N) (v := u.val) (fun read => read l)) else .truth (fun _ => false)
  have hu : probe u.val = .truth (fun read => read l) := by simp [probe]
  calc
    _ = accepts N cell c edges ports u bank off copy (probe u.val) := by rw [hu]; rfl
    _ = cellRead cell position hidden pack (guard probe (fun p => bank (p.atBit copy 0))) c u a x :=
      accepts_cellRead cell position hidden pack edges ports probe c u a x bank off copy aligned
    _ = _ := by
      unfold cellRead fineFactor guard sourceBit
      rw [hu,isUnary]
      rfl

variable (c : C)
local notation "original" => factors N cell c siteID edges ports (fun v => rules (Subtype.val v))
variable (unique : ∀ u v p, ruleTag (rules u) = some p → ruleTag (rules v) = some p → u = v)
include unique

/-- At each stored row, a typed bundle's exact use bit is the named source bit
of the chosen hidden and supplied grid assignment. -/
theorem physicalBundle_trueReport (h : BundleHeader) (body : List Factor) (bank : ℕ → Bool)
    (i : Fin h.copies) (r : Fin (sidecar h.orig original).length) (a x)
    (aligned : ∀ k, bank (h.boxBase+i.val*h.stride+k.val) = physicalBits cell position hidden pack edges ports c a x k) :
    (physicalBundle h body original bank).uses
      (finProdFinEquiv (⟨r.val,by simpa [physicalBundle] using r.isLt⟩,i)) =
      trueReports rules cell position hidden pack c a x ((sidecar h.orig original).get r).1 := by
  let tag := ((sidecar h.orig original).get r).1
  let w := (selectedWires original)[r.val]'(by simpa using r.isLt)
  obtain ⟨u,_,hu⟩ := List.mem_map.mp (selected_entry h.orig original r)
  change ruleFactor N cell c edges ports u (Fintype.equivFin _) (rules u.val) = .unary w tag at hu
  cases hr : rules u.val with
  | truth f => simp only [hr,ruleFactor,reduceCtorEq] at hu
  | unary l t =>
    simp only [hr,ruleFactor,Factor.unary.injEq] at hu
    have htag : ruleTag (rules u.val) = some tag := by rw [hr]; exact congrArg some hu.2
    let pos : Fin (positions h.orig original).length := ⟨r.val,by simpa using r.isLt⟩
    apply (physicalBundle_use h body original bank pos i).trans
    rw [trueReports_at rules cell position hidden pack unique c u a x tag htag]
    change bank (h.boxBase+i.val*h.stride+w) = _
    rw [← hu.1]
    exact read_selected rules cell position hidden pack edges ports c u l t hr a x bank _ i.val aligned

/-- The native name resolver and the grid report function agree on all tags.
An absent name gives false in both representations. -/
theorem bundleUse_trueReports (h : BundleHeader) (body : List Factor) (bank : ℕ → Bool) (i : Fin h.copies)
    (distinct : ((sidecar h.orig original).map Prod.fst).Nodup) (a x)
    (aligned : ∀ k, bank (h.boxBase+i.val*h.stride+k.val) = physicalBits cell position hidden pack edges ports c a x k) :
    bundleUse h body original bank i = trueReports rules cell position hidden pack c a x := by
  funext tag
  by_cases hm : tag ∈ (sidecar h.orig original).map Prod.fst
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    obtain ⟨r,rfl⟩ := List.mem_iff_get.mp hp
    exact (bundleUse_row h body original bank i distinct r).trans
      (physicalBundle_trueReport rules cell position hidden pack siteID edges ports c unique h body bank i r a x aligned)
  · have absent : ¬ ∃ u : {v : N.Site // cell v = c},ruleTag (rules u.val) = some tag := by
      rintro ⟨u,hu⟩
      apply hm
      rw [sidecar_tags]
      exact List.mem_filterMap.mpr ⟨ruleFactor N cell c edges ports u (Fintype.equivFin _) (rules u.val),
        List.mem_map.mpr ⟨u,mem_siteList ..,rfl⟩,(factorTag_rule ..).trans hu⟩
    rw [bundleUse,resolve,dite_eq_right hm,trueReports,dite_eq_right absent]

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomFixedUseTape
section
/-! # The unique passing compact-use suffix of a single fixed physical cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse DiagonalTallyCellReports
open private slice_append from OAI.Fused.B0363x0

private theorem copy_slot_lt (b : Bundle) {pre : List Bool} (hp : b.CorePass pre)
    (i : Fin b.header.copies) {r : ℕ} (hr : r < b.header.cap) :
    b.header.boxBase+i.val*b.header.stride+b.header.orig+r < pre.length := by
  have hi := Nat.mul_le_mul_right b.header.stride (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hi
  have hs := hp.stride
  have hb := hp.extent
  unfold bottomStride at hs
  omega

private theorem pair_index (start : ℕ) {r c : ℕ} (j : Fin r) (i : Fin c) :
    start+(finProdFinEquiv (j,i)).val = start+j.val*c+i.val := by
  change start+(i.val+c*j.val) = _
  rw [Nat.mul_comm c j.val]
  omega

/-- A checked original box and its true zero padding make the supplemental
row list equivalent to the one compact block of original unary choices. -/
theorem Bundle.reportRows_iff_useChoice (b : Bundle) (pre : List Bool) (hp : b.CorePass pre)
    (bank : ℕ → Bool) (front : ∀ k < pre.length, bank k = lookup pre k)
    (boxes : List (List Factor)) (cursor : ℕ) :
    (∀ row ∈ reportRows b.header.boxBase b.header.orig b.header.cap b.header.copies cursor b.factors,
        row.Valid boxes bank) ↔
      reportSlice bank cursor b.useBits = List.ofFn (b.useChoice pre) := by
  have rows := reportRows_valid bank boxes b.header.boxBase b.header.orig b.header.cap b.header.copies cursor b.factors hp.capacity
  have selected (j : Fin (count b.factors)) (i : Fin b.header.copies) :
      bank (b.header.boxBase+i.val*b.header.stride+b.header.orig+j.val) = b.useChoice pre (finProdFinEquiv (j,i)) := by
    rw [front _ (copy_slot_lt b hp i (j.isLt.trans_le hp.capacity)),b.useChoice_pair]
    exact ((stage_pass (lookup pre) _ i.val b.header.orig b.factors).mp (hp.staged i)).2 j
  constructor
  · intro pass
    apply congrArg List.ofFn
    funext k
    obtain ⟨⟨j,i⟩,rfl⟩ := (finProdFinEquiv (m := count b.factors) (n := b.header.copies)).surjective k
    have h := rows.mp pass i.val i.isLt j.val (j.isLt.trans_le hp.capacity)
    rw [stageValue,ite_eq_left j.isLt,← hp.stride] at h
    exact (congrArg bank (pair_index cursor j i)).trans (h.symm.trans (selected j i))
  · intro same
    have reads := List.ofFn_injective same
    apply rows.mpr
    intro i hi t ht
    rw [← hp.stride]
    by_cases used : t < count b.factors
    · rw [stageValue,ite_eq_left used]
      let r : Fin (count b.factors) := ⟨t,used⟩
      let j : Fin b.header.copies := ⟨i,hi⟩
      have hr := congrFun reads (finProdFinEquiv (r,j))
      change bank (cursor+(finProdFinEquiv (r,j)).val) = _ at hr
      rw [pair_index] at hr
      exact (selected r j).trans hr.symm
    · rw [stageValue,ite_eq_right used,front _ (copy_slot_lt b hp ⟨i,hi⟩ ht)]
      have hz := hp.zero ⟨i,hi⟩ (t-count b.factors) (by omega)
      convert hz using 2
      omega

/-- The true stable list of owned bundles has one passing compact use slice.
The preceding count payload may be arbitrary when applying this equivalence. -/
theorem supplements_iff_useSlice (pre : List Bool) (bs : List Bundle)
    (core : ∀ b ∈ bs, b.CorePass pre) (bank : ℕ → Bool) (front : ∀ k < pre.length, bank k = lookup pre k)
    (boxes : List (List Factor)) (cursor : ℕ) :
    (∀ row ∈ supplements cursor bs, row.Valid boxes bank) ↔
      reportSlice bank cursor (bs.map Bundle.useBits).sum = useTape pre bs := by
  induction bs generalizing cursor with
  | nil => simp [supplements,useTape,reportSlice]
  | cons b bs ih =>
    rw [supplements,List.forall_mem_append,b.reportRows_iff_useChoice pre (core b List.mem_cons_self) bank front boxes cursor,
      ih (fun x hx => core x (.tail _ hx)) (cursor+b.useBits)]
    simp only [List.map_cons,List.sum_cons,← slice_append,useTape,List.flatMap_cons]
    exact ⟨fun h => congrArg₂ List.append h.1 h.2,fun h => List.append_inj h (by simp [reportSlice])⟩

private theorem slice_suffix (front suffix : List Bool) :
    reportSlice (lookup (front++suffix)) front.length suffix.length = suffix := by
  apply List.ext_getElem
  · simp [reportSlice]
  · intro i _ hi
    simp only [reportSlice,List.getElem_ofFn,lookup,List.head?_drop,
      List.getElem?_append_right (Nat.le_add_right front.length i),Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hi,Option.getD_some]

/-- For a fixed original physical assignment and a tail of the declared width,
supplemental validation is equivalent to equality with its canonical use list.
Count digits occupy the preceding block. -/
theorem supplements_iff_useTape (pre counts uses : List Bool) (bs : List Bundle) (boxes : List (List Factor))
    (core : ∀ b ∈ bs, b.CorePass pre) (width : uses.length = (bs.map Bundle.useBits).sum) :
    (∀ row ∈ supplements (pre.length+counts.length) bs, row.Valid boxes (lookup (pre++counts++uses))) ↔
      uses = useTape pre bs := by
  let bank := lookup (pre++counts++uses)
  have agree (k : ℕ) (hk : k < pre.length) : bank k = lookup pre k := by
    simp only [bank,List.append_assoc,lookup,List.head?_drop,List.getElem?_append_left hk]
  have h := supplements_iff_useSlice pre bs core bank agree boxes (pre.length+counts.length)
  rw [←width,←List.length_append] at h
  rw [show reportSlice bank (pre++counts).length uses.length = uses from slice_suffix _ _] at h
  simpa only [List.length_append,bank] using h

/-- Exactly one fixed-length local use guess passes every physical supplemental
equality and zero check. Its bits are read from the original selected wires. -/
theorem existsUnique_useTape (pre counts : List Bool) (bs : List Bundle) (boxes : List (List Factor))
    (core : ∀ b ∈ bs, b.CorePass pre) :
    ∃! uses : List Bool, uses.length=(bs.map Bundle.useBits).sum ∧
      ∀ row ∈ supplements (pre.length+counts.length) bs, row.Valid boxes (lookup (pre++counts++uses)) := by
  refine ⟨useTape pre bs,⟨useTape_length ..,(supplements_iff_useTape _ _ _ _ _ core (useTape_length ..)).mpr rfl⟩,?_⟩
  intro uses h
  exact (supplements_iff_useTape pre counts uses bs boxes core h.1).mp h.2

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomFixedReportCell
section
/-! # The native report cell's count block and canonical physical use suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse DiagonalTallyCellReports

/-- Reading the actual native bundles in stable site order gives the use tape
of their original selected wires, with the full private bodies in place. -/
theorem nativeBundles_useTape {J : Type*} (pre : List Bool) (sites : List J)
    (source : J → Bundle) (body : J → List Factor) :
    ((sites.map fun j => physicalBundle (source j).header (body j) (source j).factors (lookup pre)).flatMap
      (fun b => List.ofFn b.uses)) = useTape pre (sites.map source) := by
  induction sites with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,List.flatMap_cons,useTape] at ih ⊢
    exact congrArg₂ List.append ((source j).useChoice_native pre (body j)).symm ih

private theorem count_length {l : ReportLayout} (c : ReportCell l) :
    (List.ofFn fun g => List.ofFn (c.counts g)).flatten.length=l.gadgets*l.countWidth := by
  simp [List.length_flatten,List.map_ofFn,List.ofFn_const,Function.comp_def]

private theorem use_length (bs : List ReportBundle) :
    (bs.flatMap fun b => List.ofFn b.uses).length = (bs.map ReportBundle.useCount).sum := by
  simp only [List.length_flatMap,List.length_ofFn]
  rfl

/-- A candidate native report cell passes the physical supplemental rows
precisely when its guessed use suffix is the canonical list of the fixed
original assignment. Its checked count digits come before that suffix. -/
theorem reportCell_supplements_iff {l : ReportLayout} (c : ReportCell l)
    (pre : List Bool) (bs : List Bundle) (boxes : List (List Factor))
    (core : ∀ b ∈ bs, b.CorePass pre) (shape : (c.bundles.map ReportBundle.useCount).sum=(bs.map Bundle.useBits).sum) :
    (∀ row ∈ supplements (pre.length+l.gadgets*l.countWidth) bs, row.Valid boxes (lookup (pre++c.bits))) ↔
      c.bundles.flatMap (fun b => List.ofFn b.uses) = useTape pre bs := by
  have h := supplements_iff_useTape pre (List.ofFn fun g => List.ofFn (c.counts g)).flatten
    (c.bundles.flatMap fun b => List.ofFn b.uses) bs boxes core ((use_length _).trans shape)
  simpa only [count_length,ReportCell.bits,List.append_assoc] using h

/-- The checked native cell reads every little-endian count digit and every
physically forced use at its own absolute RAM address. The formal checker
indexes the same bits relative to the cell's original physical prefix. -/
theorem reportCell_read_fixed {l : ReportLayout} (c : ReportCell l) (pre : List Bool) (bs : List Bundle)
    (boxes : List (List Factor)) (core : ∀ b ∈ bs, b.CorePass pre)
    (shape : (c.bundles.map ReportBundle.useCount).sum=(bs.map Bundle.useBits).sum)
    (m : ℕ → ℕ) (words : literalBitsAt m (c.external+c.supplied) c.bits)
    (pass : ∀ row ∈ supplements (pre.length+l.gadgets*l.countWidth) bs, row.Valid boxes (lookup (pre++c.bits))) :
    (∀ g j, m (c.external+c.supplied+g.val*l.countWidth+j.val)=(c.counts g j).toNat) ∧
      literalBitsAt m (c.external+c.supplied+l.gadgets*l.countWidth) (useTape pre bs) := by
  refine ⟨(c.readBits m words).1,?_⟩
  rw [← (reportCell_supplements_iff c pre bs boxes core shape).mp pass]
  rw [literalBitsAt,ReportCell.bits,List.map_append] at words
  simpa only [literalBitsAt,List.length_map,count_length] using words.right

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalGridReportSlots
section
/-! # Charging every emitted unary report to its true original signed-grid power slot -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse BottomReports GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction TallySidecar
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar DiagonalTallyCellReports
open scoped Classical
set_option maxHeartbeats 1600000

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))

/-- Actual original bundle row containing a one-copy source mark of a specified leaf. -/
noncomputable def weightRow (u : Fin leaves × WeightSites n g r d) : Fin N :=
  origin.symm (u.1,cell position W.route (W.routedPowerSite position u.2))

private theorem weightRow_iff (u : Fin leaves × WeightSites n g r d) (src : Fin N) :
    W.weightRow position origin u = src ↔ u.1 = (origin src).1 ∧
      cell position W.route (W.routedPowerSite position u.2) = (origin src).2 := by
  exact origin.symm_apply_eq.trans Prod.ext_iff

/-- The actual owner-cell subset of the original grid's source marks is precisely the
fiber of the original bundle table at this source ordinal. -/
noncomputable def weightFiber (src : Fin N) :
    W.OwnedSlot position (origin src).2 ≃ {u : Fin leaves × WeightSites n g r d // W.weightRow position origin u = src} where
  toFun j := ⟨((origin src).1,j.val),(W.weightRow_iff position origin _ _).mpr ⟨rfl,j.property⟩⟩
  invFun u := ⟨u.val.2,((W.weightRow_iff position origin _ _).mp u.property).2⟩
  left_inv _ := rfl
  right_inv u := Subtype.ext (Prod.ext (((W.weightRow_iff position origin _ _).mp u.property).1.symm) rfl)

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (next : Fin N → ℕ)
    (bundle : Fin N → ReportBundle)
    (sourceRead : ∀ j, (bundle j).positions = W.sidecarPositions position code siteID edgeID portID (origin j).2 (next j))

/-- Read one actual emitted source position and invert its physical one-copy sidecar. -/
noncomputable def reportMark (j : Fin N) :
    Fin (bundle j).positions.length ≃ {u : Fin leaves × WeightSites n g r d // W.weightRow position origin u = j} :=
  ((finCongr (congrArg List.length (sourceRead j))).trans (W.sidecarEquiv position code siteID edgeID portID (origin j).2 (next j))).trans
    (W.weightFiber position origin j)

/-- The one-copy report read from the source ordinal has the actual parameter, place
and relative staging address of the formal grid slot recovered at that ordinal. -/
theorem reportMark_fields (j : Fin N) (i : Fin (bundle j).positions.length) :
    let u := W.reportMark position origin code siteID edgeID portID next bundle sourceRead j i
    let p := (bundle j).positions[i]
    p.parameter = code u.val.2.1 ∧ p.place = u.val.2.2.val ∧ p.stagedReportRel = next j+i.val := by
  let ps := W.sidecarPositions position code siteID edgeID portID (origin j).2 (next j)
  let k := Fin.cast (congrArg List.length (sourceRead j)) i
  have h := W.sidecarEquiv_fields position code siteID edgeID portID (origin j).2 (next j) k
  have atIndex : (bundle j).positions[i] = ps[k] := by
    have eq := congrArg (fun z : List Position => z[i.val]?) (sourceRead j)
    change (bundle j).positions[i.val]? = ps[k.val]? at eq
    rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem k.isLt] at eq
    exact Option.some.inj eq
  change _ = _ ∧ _ = _ ∧ _ = _
  rw [atIndex]
  exact h

variable {C copies T H : ℕ} (owner : Fin N → Fin C) (team : Fin C → ℕ) (current : ℕ)
    {l : ReportLayout} (cs : List (ReportCell l)) (cells : Fin cs.length ≃ {c : Fin C // team c = current})
    (grouped : ∀ i : Fin cs.length, cs[i].bundles = (BundleDirectory.sourceRows owner (cells i).val.val).map bundle)
    (clone : ∀ j, (bundle j).header.copies = copies)

/-- Exact chronological reports of one routed processor correspond to an original copy,
leaf, grammar parameter and exponent bit on its own actual chosen owner row. -/
noncomputable def reportUseEquiv :
    UseOccurrence cs ≃ Fin copies × {v : Fin leaves × WeightSites n g r d // team (owner (W.weightRow position origin v)) = current} :=
  ownedUseEquiv cs owner team current cells bundle grouped (W.weightRow position origin) clone
    (W.reportMark position origin code siteID edgeID portID next bundle sourceRead)

set_option maxHeartbeats 1600000 in
/-- The compact scanner uses the recovered original parameter and exponent place on
this precise clone. The site-local prefix remains part of the physical address. -/
theorem reportUse_fields (u : UseOccurrence cs) :
    let a := W.reportUseEquiv position origin code siteID edgeID portID next bundle sourceRead
      owner team current cs cells grouped clone u
    let p := cs[u.1].bundles[u.2.1].source u.2.2
    p.parameter = code a.2.val.2.1 ∧ p.place = a.2.val.2.2.val := by
  let b := cs[u.1].bundles[u.2.1]
  let j := (ownedBundleEquiv cs owner team current cells bundle grouped ⟨u.1,u.2.1⟩).val
  have hb : b = bundle j := ownedBundleEquiv_read cs owner team current cells bundle grouped ⟨u.1,u.2.1⟩
  let ix : Fin b.positions.length := (finProdFinEquiv.symm u.2.2).1
  let k := Fin.cast (congrArg (fun z : ReportBundle => z.positions.length) hb) ix
  have h := W.reportMark_fields position origin code siteID edgeID portID next bundle sourceRead j k
  have atIndex : b.positions[ix] = (bundle j).positions[k] := by
    have eq := congrArg (fun z : ReportBundle => z.positions[ix.val]?) hb
    change b.positions[ix.val]? = (bundle j).positions[k.val]? at eq
    rw [List.getElem?_eq_getElem ix.isLt,List.getElem?_eq_getElem k.isLt] at eq
    exact Option.some.inj eq
  change b.positions[ix].parameter = _ ∧ b.positions[ix].place = _
  rw [atIndex]
  exact ⟨h.1,h.2.1⟩

variable (teams : Fin leaves × Fin copies ↪ Fin T) (params : GrammarLabel (Fin n × Bool) (Fin g) n ↪ Fin H)

/-- Genuine global power slot for every chronological reported copy. Its team coordinate
is the original leaf/copy, independently of the current processing team. -/
noncomputable def reportPowerEmbedding :
    UseOccurrence cs ↪ PowerSlot (Fin T) (Fin H) (Nat.clog 2 (r*(2*d.val+1)+1)) :=
  (W.reportUseEquiv position origin code siteID edgeID portID next bundle sourceRead owner team current cs
    cells grouped clone).toEmbedding.trans
    { toFun := fun u => (teams (u.2.val.1,u.1),params u.2.val.2.1,u.2.val.2.2)
      inj' := by
        intro a b h
        have he := teams.injective (congrArg Prod.fst h)
        have hl := params.injective (congrArg (fun z => z.2.1) h)
        have leafEq := congrArg (fun z : Fin leaves × Fin copies => z.1) he
        exact Prod.ext (congrArg Prod.snd he) (Subtype.ext
          (Prod.ext leafEq (Prod.ext hl (congrArg (fun z => z.2.2) h)))) }

/-- The exact injection used by the native clock on an owning-cell dependent tuple.
The only change of coordinates here is the processor's actual cell enumeration. -/
noncomputable def ownedPowerEmbedding (reports : Fin C → List ReportBundle)
    (ordered : ∀ i : Fin cs.length, cs[i].bundles = reports (cells i).val) :
    ((c : {c : Fin C // team c = current}) × UsePositions (reports c.val)) ↪
      PowerSlot (Fin T) (Fin H) (Nat.clog 2 (r*(2*d.val+1)+1)) := by
  let byCell : UseOccurrence cs ≃ ((c : {c : Fin C // team c = current}) × UsePositions (reports c.val)) :=
    (Equiv.sigmaCongrRight fun i => Equiv.cast (congrArg UsePositions (ordered i))).trans (Equiv.sigmaCongrLeft (β := fun c : {c : Fin C // team c = current} => UsePositions (reports c.val)) cells)
  exact byCell.symm.toEmbedding.trans (W.reportPowerEmbedding position origin code siteID edgeID portID next bundle
    sourceRead owner team current cs cells grouped clone teams params)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleSortSource
section
/-! # Constructing the scalar header fields from public placement and geometry words

One sparse lookup reads the receive pointer for each original site's actual final cell.
The address of its private description adds that pointer to its relative placement slot.
The work pointer remains the local base of the retained original box.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork Crossing RoutingISA
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private formula eval_formula formula_size from OAI.Fused.B0290

/-- Per-site owner, private relative slot and staging address, per-cell receive pointer, and validity. -/
abbrev Operands (N C k w : ℕ) :=
  (Fin N × (Fin k ⊕ Bool × Fin w)) ⊕ ((Fin C × Fin w) ⊕ Unit)

/-- Public copy and bank sizes used by the private bundle scanner. -/
structure Shape where
  /-- Number of packed copies at this original site. -/
  copies : ℕ
  /-- One-copy internal bank and incoming port dimensions. -/
  fine : ℕ
  /-- Width of the incoming port bank. -/
  incoming : ℕ
  /-- Reserved report lanes per copy. -/
  cap : ℕ

/-- Construct the six fields after resolving the two independent pointer origins. -/
def Shape.header (h : Shape) (slot base : ℕ) : BundleHeader :=
  ⟨slot,h.copies,base,bottomStride (h.fine+h.incoming) h.cap,h.cap,h.fine+h.incoming⟩

variable {σ : Type*} [Fintype σ] {N C k w : ℕ}

private def recv (c : Fin C) (j : Fin w) : Expr (Operands N C k w) := .input (.inr (.inl (c,j)))
private def request (i : Fin N) (j : Fin k) : Expr (Operands N C k w) := .input (.inl (i,.inl j))

private noncomputable def pointers (codes : Fin C ↪ Fin (2^k)) :
    Frame (Operands N C k w) (Fin N × Fin w) :=
  PackedLookup.lookup (layout (Fin C) (Fin N)) codes recv request

private abbrev Prepared (N C k w : ℕ) := Operands N C k w ⊕ (Fin N × Fin w)

private def addPin (i : Fin N) : Fin w ⊕ Fin w → Expr (Prepared N C k w)
  | .inl j => .input (.inr (i,j))
  | .inr j => .input (.inl (.inl (i,.inr (false,j))))

private noncomputable def fixedField (w n : ℕ) : Fin w → Expr (Prepared N C k w) := fixed (Fin.ofNat (2^w) n)

private noncomputable def emit (shape : Fin N → Shape) : Pins N k w → Expr (Prepared N C k w)
  | .inl (i,.inl j) => .input (.inl (.inl (i,.inl j)))
  | .inl (i,.inr (f,j)) =>
    let h := shape i
    match f.val with
    | 0 => plugExpr (addPin i) (formula w Word.Op.add j)
    | 1 => fixedField w h.copies j
    | 2 => .input (.inl (.inl (i,.inr (true,j))))
    | 3 => fixedField w (bottomStride (h.fine+h.incoming) h.cap) j
    | 4 => fixedField w h.cap j
    | _ => fixedField w (h.fine+h.incoming) j
  | .inr _ => .input (.inl (.inr (.inr ())))

/-- Shared sparse pointer lookup followed by the six-word arithmetic and pin map. -/
noncomputable def headerFrame (codes : Fin C ↪ Fin (2^k)) (shape : Fin N → Shape)
    (up : Frame σ (Operands N C k w)) : Frame σ (Pins N k w) :=
  (((pointers codes).withInput.step (emit shape)).subst up)

/-- The final owner pin remains the original live geometry key. -/
theorem headerFrame_key (codes : Fin C ↪ Fin (2^k)) (shape : Fin N → Shape) (up : Frame σ (Operands N C k w))
    (x : σ → Bool) (i : Fin N) (j : Fin k) :
    (headerFrame codes shape up).eval x (.inl (i,.inl j)) = up.eval x (.inl (i,.inl j)) := by
  simp [headerFrame,emit,StatementCircuit.Expr.eval]

/-- Preserve the validity bit of the original geometry frame. -/
theorem headerFrame_valid (codes : Fin C ↪ Fin (2^k)) (shape : Fin N → Shape) (up : Frame σ (Operands N C k w))
    (x : σ → Bool) :
    (headerFrame codes shape up).eval x (.inr ()) = up.eval x (.inr (.inr ())) := by
  simp [headerFrame,emit,StatementCircuit.Expr.eval]

private theorem fixedField_value (v : Prepared N C k w → Bool) (n : ℕ) (fit : n < 2^w) :
    value (fun j => (fixedField w n j).eval v) = n :=
  (fixed_value v (Fin.ofNat (2^w) n)).trans (Nat.mod_eq_of_lt fit)

/-- A genuine addressed RAM input determines every header field. No completed header
table or sorted sections enter the source frame. -/
theorem headerFrame_value (codes : Fin C ↪ Fin (2^k)) (shape : Fin N → Shape) (up : Frame σ (Operands N C k w))
    (x : σ → Bool) (i : Fin N) (owner : Fin C)
    (key : value (fun j => up.eval x (.inl (i,.inl j))) = (codes owner).val)
    (slot base ptr : ℕ)
    (offset : value (fun j => up.eval x (.inl (i,.inr (false,j)))) = slot)
    (staging : value (fun j => up.eval x (.inl (i,.inr (true,j)))) = base)
    (receive : value (fun j => up.eval x (.inr (.inl (owner,j)))) = ptr)
    (room : ptr+slot < 2^w) (copies : (shape i).copies < 2^w)
    (bank : bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^w)
    (f : Fin 6) :
    value (fun j => (headerFrame codes shape up).eval x (.inl (i,.inr (f,j)))) =
      scalar ((shape i).header (ptr+slot) base) f := by
  let y := up.eval x
  let z := (pointers codes).withInput.eval y
  have address : wordValue y (request i) = (codes owner).val := key
  have read : value (fun j => (pointers codes).eval y (i,j)) = ptr :=
    (PackedLookup.lookup_value (layout (Fin C) (Fin N)) codes recv request y i owner address).trans receive
  have a : value (fun j => (addPin i (.inl j)).eval z) = ptr := by
    simpa only [addPin,z,StatementCircuit.Expr.eval,Frame.withInput_eval_inr] using read
  have b : value (fun j => (addPin i (.inr j)).eval z) = slot := by
    simpa only [addPin,z,y,StatementCircuit.Expr.eval,Frame.withInput_eval_inl] using offset
  have add : value (fun j => (plugExpr (addPin i) (formula w Word.Op.add j)).eval z) = ptr+slot := by
    simp only [plugExpr_eval]
    let v := fun s => (addPin i s).eval z
    change value (fun j => (formula w Word.Op.add j).eval v) = _
    have av : value (v ∘ Sum.inl) = ptr := a
    have bv : value (v ∘ Sum.inr) = slot := b
    rw [eval_formula _ _ v (by simpa only [Word.Op.apply,av,bv] using room),Word.Op.apply,av,bv]
  have cap : (shape i).cap < 2^w := by unfold bottomStride at bank; omega
  have orig : (shape i).fine+(shape i).incoming < 2^w := by unfold bottomStride at bank; omega
  simp only [headerFrame,Frame.subst_eval,Frame.step_eval]
  change value (fun j => (emit shape (.inl (i,.inr (f,j)))).eval z) = _
  fin_cases f
  · exact add
  · exact fixedField_value z _ copies
  · change value (fun j => z (.inl (.inl (i,.inr (true,j))))) = base
    simpa only [z,y,Frame.withInput_eval_inl] using staging
  · exact fixedField_value z _ bank
  · exact fixedField_value z _ cap
  · exact fixedField_value z _ orig

/-- The word encoder is linear in the number of scalar bits up to the sparse sort and
the fixed-width addition circuit. -/
theorem headerFrame_size (codes : Fin C ↪ Fin (2^k)) (shape : Fin N → Shape) (up : Frame σ (Operands N C k w)) :
    (headerFrame codes shape up).size ≤ up.size +
      CellPacketGeometry.LiveWords.histogramBudget C N k w + (N*(k+6*w)+1)*(100*(w+1)) := by
  have hs := queries_size (layout (Fin C) (Fin N)) (fun c => fixed (codes c)) (recv (N := N) (w := w)) request
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have hp : (pointers (N:=N) (w:=w) codes).size ≤ CellPacketGeometry.LiveWords.histogramBudget C N k w := by
    simpa only [pointers,PackedLookup.lookup,CellPacketGeometry.LiveWords.histogramBudget,Fintype.card_fin,mul_one]
      using hs
  have bound (q : Pins N k w) : (emit (C:=C) shape q).size ≤ 100*(w+1) := by
    rcases q with ⟨i,j|⟨f,j⟩⟩ | u
    · change 1 ≤ _; omega
    · fin_cases f
      · have he := plugExpr_size (addPin (C:=C) (k:=k) i) (formula w Word.Op.add j) (D:=1) le_rfl
          (fun a => by cases a <;> rfl)
        exact he.trans (by simpa only [mul_one] using formula_size w Word.Op.add j)
      all_goals change 1 ≤ _; omega
    · change 1 ≤ _; omega
  have h := Frame.step_size_le (pointers (N:=N) (w:=w) codes).withInput (emit shape) (100*(w+1)) bound
  simp only [Pins,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,Frame.withInput_size] at h
  rw [headerFrame,Frame.subst_size]
  exact (Nat.add_le_add_left (h.trans (Nat.add_le_add_right hp _)) _).trans_eq (by omega)

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundlePlacementPrefix
section
/-! # Computing the private placement prefix from original site owners

The segmented scan uses the same original order and constant metadata width as the
native placement pass. Unused power-of-two padding has zero width at every key.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork RoutingISA
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private prefix_univ from OAI.Fused.B0315x1

variable {N k w : ℕ}

private abbrev Exponent (N : ℕ) := Nat.clog 2 N
private def lane (i : Fin N) : Fin (2^Exponent N) := Fin.castLE (Nat.le_pow_clog (by decide) N) i
private noncomputable def sourceBit (desc : ℕ) (r : Stable.Input (Exponent N) k w) : Expr (Fin N × Fin k) :=
  if h : r.1.val < N then r.2.elim (fun j => .input (⟨r.1.val,h⟩,j))
    (fun j => (fixed (Fin.ofNat (2^w) desc)) j) else .const false

private noncomputable def beforeScan (N k w desc : ℕ) :
    Frame (Fin N × Fin k) (Stable.Input (Exponent N) k w) :=
  (Frame.initial id).step (sourceBit desc)

/-- One shared exclusive same-owner sum per real metadata row. -/
noncomputable def descriptionPrefix (N k w desc : ℕ) : Frame (Fin N × Fin k) (Fin N × Fin w) :=
  ((Stable.frame (Exponent N) k w).subst (beforeScan N k w desc)).select fun ij => (lane ij.1,ij.2)

private theorem bit_eval (desc : ℕ) (x : Fin N × Fin k → Bool) (r : Stable.Input (Exponent N) k w) :
    (beforeScan N k w desc).eval x r = (sourceBit desc r).eval x := by
  simp only [beforeScan,Frame.step_eval,show (Frame.initial (id : Fin N × Fin k → _)).eval x = x
    from funext (Frame.initial_eval id x)]

private theorem live_key (desc : ℕ) (x : Fin N × Fin k → Bool) (i : Fin N) :
    Stable.key ((beforeScan N k w desc).eval x) (lane i) = value (fun j => x (i,j)) := by
  simp [Stable.key,bit_eval,sourceBit,lane,i.isLt,StatementCircuit.Expr.eval]

private theorem weight (desc : ℕ) (hd : desc < 2^w) (x : Fin N × Fin k → Bool) (r : Fin (2^Exponent N)) :
    Stable.weight ((beforeScan N k w desc).eval x) r = if r.val < N then desc else 0 := by
  by_cases hr : r.val < N
  · simpa only [Stable.weight,bit_eval,sourceBit,dite_eq_left hr,ite_eq_left hr,Sum.elim_inr,wordValue]
      using (fixed_value x (Fin.ofNat (2^w) desc)).trans (Nat.mod_eq_of_lt hd)
  · have zero (n : ℕ) : value (fun _ : Fin n => false) = 0 := by induction n <;> simp_all [value]
    simp [Stable.weight,bit_eval,sourceBit,hr,StatementCircuit.Expr.eval,zero]

/-- The restored scalar at row i is exactly the native prefixCounts on the same owners. -/
theorem descriptionPrefix_value (desc : ℕ) (hd : desc < 2^w) (room : 2^Exponent N*desc < 2^w)
    (x : Fin N × Fin k → Bool) (owner : ℕ → ℕ) (correct : ∀ i : Fin N, value (fun j => x (i,j)) = owner i.val)
    (i : Fin N) :
    value (fun j => (descriptionPrefix N k w desc).eval x (i,j)) =
      PrivatePlacement.prefixCounts owner desc i.val (owner i.val) := by
  let y := (beforeScan N k w desc).eval x
  have key (j : Fin N) : Stable.key y (lane j) = owner j.val := (live_key desc x j).trans (correct j)
  have weights (j) : Stable.weight y j = if j.val < N then desc else 0 := weight desc hd x j
  have fits (a : ℕ) : bucket (Stable.key y) (Stable.weight y) a < 2^w := by
    apply lt_of_le_of_lt _ room
    calc
      _ ≤ ∑ _j : Fin (2^Exponent N), desc := by
        unfold bucket
        exact Finset.sum_le_sum fun j _ => by rw [weights]; split_ifs <;> omega
      _ = _ := by simp
  simp only [descriptionPrefix,Frame.select_eval,Frame.subst_eval]
  rw [Stable.frame_value y fits (lane i),key i,PrivatePlacement.prefixCounts,
    prefix_univ (show i.val < 2^Exponent N from (lane i).isLt) (fun j => if owner j = owner i.val then desc else 0)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val < i.val
  · have hi := h.trans i.isLt
    have kj : Stable.key y j = owner j.val := key ⟨j.val,hi⟩
    simp [lane,Fin.lt_def,h,kj,weights,hi]
  · simp [lane,Fin.lt_def,h]

/-- Gates charged for padding, both Batcher sorts, and one segmented exclusive scan. -/
theorem descriptionPrefix_size (N k w desc : ℕ) : let b := Exponent N
    (descriptionPrefix N k w desc).size ≤ 2^b*(k+w) + 1 + 2^b *
      (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) + b^2*(24*(w+b)+1)) := by
  intro b
  have bound (r : Stable.Input b k w) : (sourceBit (N:=N) desc r).size ≤ 1 := by
    rcases r with ⟨r,j|j⟩ <;> unfold sourceBit <;> split <;> rfl
  have h := Frame.step_size_le (Frame.initial (id : Fin N × Fin k → _)) (sourceBit desc) 1 bound
  simp only [Frame.initial_size,zero_add,Stable.Input,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,mul_one] at h
  rw [descriptionPrefix,Frame.select_size,Frame.subst_size]
  change (beforeScan N k w desc).size ≤ 2^b*(k+w) at h
  exact (Nat.add_le_add h (Stable.frame_size b k w)).trans_eq (Nat.add_assoc _ _ _).symm

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleGeometryOperands
section
/-! # Public header operands computed before the private placement pass

The receive directory contributes one public base per cell, including its reserved gap.
The cell address circuit supplies the true size of each incoming bank and the retained
site's staging address. A single exclusive scan supplies the displacement of each private
description within its owner. These additions compute the same absolute address later
obtained from the native placement table, even when the history changes the owner.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open CellAddressCircuit CellAddressPhysical Crossing ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private formula formula_size eval_formula from OAI.Fused.B0290

/-- Receive-bank base plus the reserved public report gap for every cell, and validity. -/
abbrev Config (C w : ℕ) := (Fin C × Fin w) ⊕ Unit

variable {J s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

private abbrev Work (σ : Type*) (J s m n C w : ℕ) :=
  σ ⊕ (((Fin J × Fin w) ⊕ Config C w) ⊕
    ((CellAddressViews.View s m n C × Fin w) ⊕ (SuppliedOffsets.Result m n C × Fin w)))

private noncomputable def work (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w)) :
    Frame σ (Work σ J s m n C w) :=
  let scan := (descriptionPrefix J k w desc).subst (Frame.initial (fun q => F.owner (old q.1) q.2))
  (parallelFrame (parallelFrame scan cfg) (parallelFrame (CellAddressViews.frame F) (SuppliedOffsets.frame F))).withInput

private def supplyArg (c : Fin C) : Fin w ⊕ Fin w → Expr (Work σ J s m n C w)
  | .inl j => .input (.inr (.inl (.inr (.inl (c,j)))))
  | .inr j => .input (.inr (.inr (.inr (.inr c,j))))

private def emitGeometry (old : Fin J → Fin s) : Operands J C k w → Expr (Work σ J s m n C w)
  | .inl (i,.inl j) => .input (.inl (F.owner (old i) j))
  | .inl (i,.inr (false,j)) => .input (.inr (.inl (.inl (i,j))))
  | .inl (i,.inr (true,j)) => .input (.inr (.inr (.inl (.inr (.inl (old i)),j))))
  | .inr (.inl (c,j)) => plugExpr (supplyArg c) (formula w Word.Op.add j)
  | .inr (.inr _) => .input (.inr (.inl (.inr (.inr ()))))

/-- Sparse public geometry program for all dynamic operands of the bundle sort. -/
noncomputable def geometryOperands (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w)) :
    Frame σ (Operands J C k w) := (work F old desc cfg).step (emitGeometry F old)

private theorem retained (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w))
    (x : σ → Bool) (i : Fin J) (j : Fin w) :
    (geometryOperands F old desc cfg).eval x (.inl (i,.inr (true,j))) =
      (CellAddressViews.frame F).eval x (.inr (.inl (old i)),j) := by
  simp [geometryOperands,emitGeometry,work,StatementCircuit.Expr.eval]

/-- Each row carries its own final owner, without reading the native placement output. -/
theorem geometryOperands_owner (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w))
    (x : σ → Bool) (i : Fin J) (j : Fin k) :
    (geometryOperands F old desc cfg).eval x (.inl (i,.inl j)) = x (F.owner (old i) j) := by
  simp [geometryOperands,emitGeometry,work,StatementCircuit.Expr.eval]

/-- Validity is inherited from the public geometry configuration. -/
theorem geometryOperands_valid (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w)) (x : σ → Bool) :
    (geometryOperands F old desc cfg).eval x (.inr (.inr ())) = cfg.eval x (.inr ()) := by
  simp [geometryOperands,emitGeometry,work,StatementCircuit.Expr.eval]

/-- Private metadata displacement is computed by the exact original-row prefix. -/
theorem geometryOperands_prefix (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w))
    (x : σ → Bool) (owners : ℕ → ℕ) (correct : ∀ i : Fin J, value (x ∘ F.owner (old i)) = owners i.val)
    (hd : desc < 2^w) (room : 2^(Nat.clog 2 J)*desc < 2^w) (i : Fin J) :
    value (fun j => (geometryOperands F old desc cfg).eval x (.inl (i,.inr (false,j)))) =
      RoutingISA.PrivatePlacement.prefixCounts owners desc i.val (owners i.val) := by
  simp only [geometryOperands,Frame.step_eval,emitGeometry,StatementCircuit.Expr.eval,work,Frame.withInput_eval_inr,
    parallelFrame_eval_inl,Frame.subst_eval]
  apply descriptionPrefix_value desc hd room _ owners _ i
  intro u
  simpa only [Frame.initial_eval,Function.comp_def] using correct u

/-- Combine the receive-bank base and reserved gap with the exact computed supplied width. -/
theorem geometryOperands_receive (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w))
    (x : σ → Bool) (c : Fin C) (base size : ℕ)
    (fixedBase : value (fun j => cfg.eval x (.inl (c,j))) = base)
    (total : value (fun j => (SuppliedOffsets.frame F).eval x (.inr c,j)) = size) (fits : base+size < 2^w) :
    value (fun j => (geometryOperands F old desc cfg).eval x (.inr (.inl (c,j)))) = base+size := by
  let z := (work F old desc cfg).eval x
  let v := fun q => (supplyArg c q).eval z
  have a : value (v ∘ Sum.inl) = base := by
    simpa only [v,z,supplyArg,Function.comp_def,StatementCircuit.Expr.eval,work,Frame.withInput_eval_inr,
      parallelFrame_eval_inl,parallelFrame_eval_inr] using fixedBase
  have b : value (v ∘ Sum.inr) = size := by
    simpa only [v,z,supplyArg,Function.comp_def,StatementCircuit.Expr.eval,work,Frame.withInput_eval_inr,
      parallelFrame_eval_inr] using total
  simp only [geometryOperands,Frame.step_eval,emitGeometry,plugExpr_eval]
  change value (fun j => (formula w Word.Op.add j).eval v) = _
  rw [eval_formula _ _ v (by simpa only [Word.Op.apply,a,b] using fits),Word.Op.apply,a,b]

/-- The implementation charges the current cell address and width frames once each,
one segmented prefix scan, and fixed-width arithmetic at every output lane. -/
theorem geometryOperands_size (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w)) :
    (geometryOperands F old desc cfg).size ≤
      ((descriptionPrefix J k w desc).size+cfg.size + ((CellAddressViews.frame F).size+(SuppliedOffsets.frame F).size)) +
      (J*(k+2*w)+(C*w+1))*(100*(w+1)) := by
  have h (q : Operands J C k w) : (emitGeometry F old q).size ≤ 100*(w+1) := by
    rcases q with ⟨i,j|⟨u,j⟩⟩ | ⟨c,j⟩ | u
    · change 1 ≤ _; omega
    · cases u <;> change 1 ≤ _ <;> omega
    · have he := plugExpr_size (supplyArg (σ:=σ) (J:=J) (s:=s) (m:=m) (n:=n) c)
          (formula w Word.Op.add j) (D:=1) le_rfl (fun a => by cases a <;> rfl)
      exact he.trans (by simpa only [mul_one] using formula_size w Word.Op.add j)
    · change 1 ≤ _; omega
  simpa only [geometryOperands,work,Frame.withInput_size,parallelFrame_size,Frame.subst_size,Frame.initial_size,zero_add,
    Operands,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_unit] using
    Frame.step_size_le (work F old desc cfg) (emitGeometry F old) (100*(w+1)) h

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI
end
