-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0039
import OAI.Fused.B0363x0
import OAI.Fused.W0035
import OAI.Fused.W0016
import OAI.Fused.W0041
import OAI.Fused.W0038
import OAI.Fused.B0360
import OAI.Fused.W0018a
import OAI.Fused.B0376x0
import OAI.Fused.W0028
import OAI.Fused.W0026b
import OAI.Fused.B0345
import OAI.Fused.B0364
import OAI.Fused.B0376x1

-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedEntryPlacement
section
/-! # Transporting a returned placement to the observed public frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term FiniteEvaluator

private theorem atRecordedFrame {H : OpenSuffix.Inputs} {a : RoutingISA.CubeArena.Layout}
    {before : DiagonalTallyAllocation.BeforeTasks} {base actual : ℕ} {memory : ℕ → ℕ}
    (frame : actual=base) (placement : OpenSuffix.Placement H a before base memory) :
    OpenSuffix.Placement H a before actual memory := by
  cases frame
  exact placement

/-- Transport the actual placement of an issued entry to the observed public
frame, keeping its original arena, control stage, report tables, and memory. -/
elab "originalPaidPlacement%" source:term:max : term => do
  let entry ← elabTerm source none
  let frame ← mkProjection entry `frame
  let stored ← mkProjection entry `placement
  let some eq ← whnfUntil (← inferType frame) ``Eq | throwError "expected the opened frame equality"
  let some p ← whnfUntil (← inferType stored) ``OpenSuffix.Placement | throwError "expected a stored placement"
  let #[section_,arena,tables,base,memory] := p.getAppArgs | throwError "unexpected placement operands"
  return mkAppN (Lean.mkConst ``atRecordedFrame) #[section_,arena,tables,base,eq.getAppArgs[1]!,memory,frame,stored]
end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedHostDelivery
section
/-! # Reading a returned bundle at its observed host frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term FiniteEvaluator DiagonalTallyCellReports

private theorem atReturnedHost (P : ℕ → Prop) {base actual : ℕ}
    (frame : actual = base) (stored : P base) : P actual := by
  cases frame
  exact stored

/-- Keep the reports, bundle table, bit widths and room proof, changing only the
frame used by the cable copy to read the delivered bundle. -/
private def hostAtReturnedEntry (entry stored : Expr) : MetaM Expr := do
  let frame ← mkProjection entry `frame
  let some frameEq ← whnfUntil (← inferType frame) ``Eq
    | throwError "expected the returned control entry's frame equation"
  let #[_, actual, base] := frameEq.getAppArgs | throwError "unexpected frame equation"
  forallBoundedTelescope (← inferType stored) (some 2) fun js result => do
    unless js.size = 2 do throwError "expected the bundle and its presence"
    let some parts ← whnfUntil result ``And | throwError "expected delivery and site room"
    let #[words, room] := parts.getAppArgs | throwError "unexpected delivery and room"
    let some delivered ← whnfUntil words ``ReportBundle.delivered
      | throwError "expected the delivered bundle"
    let #[bundle, layout, description, image] := delivered.getAppArgs
      | throwError "unexpected bundle receipt"
    let some host ← whnfUntil image ``OpenSuffix.hostImage
      | throwError "expected the recorded host memory"
    let #[_, memory] := host.getAppArgs | throwError "unexpected host memory"
    let motive ← withLocalDeclD `cursor (mkConst ``Nat) fun cursor => do
      let imageAt := mkApp2 host.getAppFn cursor memory
      let received := mkAppN delivered.getAppFn #[bundle,layout,description,imageAt]
      let visits ← mkForallFVars js (mkApp2 parts.getAppFn received room)
      mkLambdaFVars #[cursor] visits
    return mkAppN (Lean.mkConst ``atReturnedHost) #[motive,base,actual,frame,stored]

/-- Read the registered bundle at the actual frame of its returned control entry. -/
elab "originalHostedAtEntry%" entry:term:max stored:term:max : term => do
  hostAtReturnedEntry (← elabTerm entry none) (← elabTerm stored none)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedPostWindows
section
/-! # The three capacities of a returning signed subtotal in the common clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open TeamScales CellPacketGeometry
open private nat_le_ceiling nat_le_multiple_ceiling from OAI.Fused.W0035

/-- The published source bits fit the public window, and the original powers
and actual square group scan fit the local window of this same length. -/
theorem post_window_capacities {n r R a D p d gates inputs outputs field w powers packetBits : ℕ} {α ξ : ℝ}
    (hn : 1≤n) (hr : 1≤r) (hR : 1≤R) (hξ : ξ≤1) (hw : 1≤w) (hb : 1≤field)
    (emitted : Total p d ≤ outputs)
    (geometry : GeometryAdviceRate.ticks gates inputs outputs field w+packetBits ≤ r*width n (95/100:ℝ))
    (slots : powers ≤ r) :
    let P := ⌈publicWork a α r n R⌉₊
    let L := ⌈localWork a D α ξ r n R⌉₊
    2^p+2^d ≤ P ∧ powers ≤ L ∧ (Routing.labelCount a α n)^2+exterior ξ r n+1 ≤ 2*L := by
  intro P L
  have sorted := (geometrySubarrays_le (k:=gates) (u:=inputs) hw hb emitted).1
  have words := (Nat.le_mul_of_pos_left (2^p+2^d) (Nat.succ_pos w)).trans sorted
  have positive : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have rx : r≤exterior ξ r n := Nat.le_mul_of_pos_right _
    (Nat.le_floor (by simpa using Real.one_le_rpow positive (sub_nonneg.mpr hξ)))
  have fit : (exterior ξ r n : ℝ) ≤ localWork a D α ξ r n R := by
    have factor : (1 : ℝ) ≤ (logWidth r n : ℝ)^D := one_le_pow₀ (by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1)
    unfold localWork
    exact (le_add_of_nonneg_right (by positivity)).trans (le_mul_of_one_le_right (by positivity) factor)
  have paid := ((Nat.le_add_right _ packetBits).trans geometry)
  have pubBase : (r:ℝ)*(n:ℝ)^(19/20:ℝ) ≤ publicWork a α r n R := by
    unfold publicWork
    exact le_add_of_nonneg_right (by positivity)
  have column : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(19/20:ℝ) := by
    rw [show (95/100:ℝ)=19/20 by norm_num]
    exact Nat.floor_le (by positivity)
  have ticks : (GeometryAdviceRate.ticks gates inputs outputs field w:ℝ) ≤ publicWork a α r n R :=
    (Nat.cast_le.mpr paid).trans (by
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left column (Nat.cast_nonneg _)).trans pubBase)
  refine ⟨nat_le_ceiling ((Nat.cast_le.mpr words).trans ticks),slots.trans (rx.trans (nat_le_ceiling fit)),?_⟩
  apply nat_le_multiple_ceiling
  push_cast
  exact cubeUnits_le_localWork (a:=a) (D:=D) (α:=α) (ξ:=ξ) hn hr hR

end RoutingISA.Evaluator.ScheduleClock

namespace RoutingISA.SignedTaskArena

/-- Uniform bounds for the actual local accumulator, native power slots, two
projected output sorts and square scan in this frozen evaluator. -/
structure Layout.FinishWindows (task : Layout) (r w p d expBits exterior P L reader : ℕ) : Prop where
  slots : task.cube.teams*(task.p.parameters*expBits) ≤ r
  rectangle : 512*(task.cube.teams+1)*(task.dim+1)*(w+1)+(7+reader) ≤ r
  sorts : 2^p+2^d ≤ P
  powers : task.cube.teams*(task.p.parameters*expBits) ≤ L
  units : (task.cube.header.d^(task.cube.n+1))^2+exterior+1 ≤ 2*L

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedMergedOrdinal
section
/-! # The checked merged packet is the actual sparse owner-sorted cell directory

The public scan works on padded site slots. Empty slots contain no boxes or
rows. Filtering the owner slots and decoding occupied IDs gives the same
order as sorting the true owned sites. The scanned box prefix is the length
of the original site's preceding one-copy fragments in this order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellSparse
open scoped Classical

variable {D ns : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → ℕ) (c : ℕ)
    (siteID : N.Site ↪ Fin ns) (owner : Fin ns → ℕ) (aligned : ∀ v, owner (siteID v) = cell v)

private abbrev Owned := {v : N.Site // cell v = c}

private def name : Owned N cell c ↪ Fin ns := (Function.Embedding.subtype _).trans siteID

private theorem ordered_lt :
    (orderedSites N cell c siteID).Pairwise (fun u v => siteID u.val < siteID v.val) := by
  let _ := LinearOrder.lift' (name N cell c siteID) (name N cell c siteID).injective
  let fin : Fintype (Owned N cell c) := @Subtype.fintype _ (fun v => cell v = c) (fun _ => Classical.propDecidable _) N.finiteSite
  exact (Finset.sortedLT_sort (@Finset.univ _ fin)).pairwise

private theorem padded_lt : (FinalCell.sites siteID owner c).Pairwise (fun u v => siteID u < siteID v) := by
  apply List.Pairwise.filterMap (Function.partialInv siteID) _
    ((List.pairwise_lt_finRange ns).filter (fun i => decide (owner i = c)))
  intro i j hij u hu v hv
  have hi := (siteID.injective.isPartialInv u i).mp hu
  have hj := (siteID.injective.isPartialInv v j).mp hv
  simpa only [hi,hj] using hij

include aligned in
private theorem mem_padded (v : N.Site) : v ∈ FinalCell.sites siteID owner c ↔ cell v = c := by
  constructor
  · exact fun hv => (aligned v).symm.trans (FinalCell.site_owner siteID owner hv)
  · intro hv
    refine List.mem_filterMap.mpr ⟨siteID v,List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩,
      Function.partialInv_left siteID.injective v⟩
    simp [aligned v,hv]

include aligned in
/-- The ID-ordered real-site list agrees with the actual padded slot filter and decoder. -/
theorem orderedSites_public : (orderedSites N cell c siteID).map Subtype.val = FinalCell.sites siteID owner c := by
  let left := (orderedSites N cell c siteID).map Subtype.val
  have hl : left.Nodup := (Finset.sort_nodup _ _).map Subtype.val_injective
  have perm : left.Perm (FinalCell.sites siteID owner c) := (List.perm_ext_iff_of_nodup hl (FinalCell.sites_nodup siteID owner c)).2 (by
    intro v
    rw [mem_padded N cell c siteID owner aligned v]
    constructor
    · rintro hv
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
      exact u.property
    · intro hv
      exact List.mem_map.mpr ⟨⟨v,hv⟩,by simp [orderedSites],rfl⟩)
  let _ := LinearOrder.lift' siteID siteID.injective
  have hs₁ : left.Pairwise (· ≤ ·) := List.pairwise_map.mpr ((ordered_lt N cell c siteID).imp (fun h => le_of_lt h))
  have hs₂ : (FinalCell.sites siteID owner c).Pairwise (· ≤ ·) := (padded_lt N c siteID owner).imp (fun h => le_of_lt h)
  exact perm.eq_of_pairwise' hs₁ hs₂

private theorem prefix_sum {A : Type*} [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A] (row : A → Fin ns) (xs : List A)
    (nodup : xs.Nodup) (whole : xs.toFinset = Finset.univ) (sorted : xs.Pairwise (fun x y => row x < row y))
    (f : A → ℕ) (v : A) (hv : v ∈ xs) :
    ((xs.take (xs.idxOf v)).map f).sum = ∑ u : A, if row u < row v then f u else 0 := by
  let j := xs.idxOf v
  let pre := xs.take j
  let post := xs.drop (j+1)
  have hj : j < xs.length := List.idxOf_lt_length_iff.mpr hv
  have split : pre ++ v :: post = xs := by
    have h := List.take_append_drop j xs
    rw [List.drop_eq_getElem_cons hj,show xs[j] = v from List.getElem_idxOf hj] at h
    exact h
  have hs := List.pairwise_append.mp (split.symm ▸ sorted)
  have hp (x : A) (hx : x ∈ pre) : row x < row v := hs.2.2 x hx v List.mem_cons_self
  have hq (x : A) (hx : x ∈ post) : ¬row x < row v := lt_asymm ((List.pairwise_cons.mp hs.2.1).1 x hx)
  let val := fun x => if row x < row v then f x else 0
  have prior : pre.map val = pre.map f := List.map_congr_left (fun x hx => ite_eq_left (hp x hx))
  have later : post.map val = post.map (fun _ => 0) := List.map_congr_left (fun x hx => ite_eq_right (hq x hx))
  have total := List.sum_toFinset val nodup
  rw [whole] at total
  change (pre.map f).sum = ∑ u : A, val u
  rw [total,← split,List.map_append,List.sum_append,prior,List.map_cons,List.sum_cons,later]
  simp [val]

variable (state : N.Site → Site)

include aligned in
/-- The public segmented first-box scan computes the precise prefix used by the checked packet. -/
theorem boxBase_public (v : Owned N cell c) :
    boxBase N cell c siteID state v.val = FinalCell.firstBox siteID owner state v.val := by
  let xs := orderedSites N cell c siteID
  let data := fun u : Owned N cell c => (state u.val).boxes.length
  have h₁ : boxBase N cell c siteID state v.val =
      ∑ u : Owned N cell c, if siteID u.val < siteID v.val then data u else 0 := by
    rw [boxBase,dite_eq_left v.property,List.length_flatMap]
    have whole : xs.toFinset = Finset.univ := by ext u; simp [xs,orderedSites]
    exact prefix_sum (name N cell c siteID) xs (Finset.sort_nodup _ _) whole
      (ordered_lt N cell c siteID) data v (by simp [xs,orderedSites])
  refine h₁.trans ?_
  let slot := name N cell c siteID
  unfold FinalCell.firstBox BankBoxOrdinal.base
  apply Fintype.sum_of_injective slot slot.injective
  · intro t ht
    by_cases ho : owner t = owner (siteID v.val)
    · have hnone : Function.partialInv siteID t = none := by
        cases he : Function.partialInv siteID t with
        | none => rfl
        | some u =>
          have hu := (siteID.injective.isPartialInv u t).mp he
          have owned : cell u = c := (aligned u).symm.trans ((congrArg owner hu).trans (ho.trans ((aligned _).trans v.property)))
          exact False.elim (ht ⟨⟨u,owned⟩,hu⟩)
      simp [FinalCell.slots,hnone]
    · simp [ho]
  · intro u
    have ho : owner (slot u) = owner (siteID v.val) := (aligned _).trans (u.property.trans (v.property.symm.trans (aligned _).symm))
    have hv : FinalCell.slots siteID (fun t => (state t).boxes) (slot u) = (state u.val).boxes := by
      change (Function.partialInv siteID (siteID u.val)).elim [] _ = _
      rw [Function.partialInv_left siteID.injective]
      rfl
    simp only [ho,true_and,hv]
    rfl

include aligned in
/-- The real sorted owner packet checked on arbitrary assignments is the final public directory. -/
theorem packet_public [Fintype P] {M np : ℕ} (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np)
    (reports : List (List ℕ)) :
    packet N cell c siteID edgeID portID state reports =
      FinalCell.directory owner N cell siteID edgeID portID state c reports := by
  let xs := orderedSites N cell c siteID
  have hs := orderedSites_public N cell c siteID owner aligned
  unfold packet FinalCell.directory mergedSiteDirectory Directory.mergeSites
  rw [←hs,List.flatMap_map,List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro v _
  have hb := boxBase_public N cell c siteID owner aligned state v
  rcases v with ⟨v,hv⟩
  subst c
  unfold siteRows FinalCell.binding
  rw [hb]

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSignFreeSites
section
/-! # Positive private factors after paid rounds and sorted cell-directory assembly -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
  InheritedProfile CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

omit [NeZero D] in
/-- A paid entry is stored by its genuine table position, so reading it contributes
the positive factor observation even if its eventual field value is zero. -/
theorem paid_signFree (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) :
    (PaidBox.tableFactor e position a v).SignFree := trivial

variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- Each physical paid site emits exactly its own one-copy position lookup. -/
theorem PaidSite.physical_signFree (symbol : S) (a : Fin e.count) (v : (e.net a).Site) :
    (PaidSite.physical e p bin perm positive first q symbol a v edgeID portID position).SignFree := by
  change ∀ fs ∈ [[PaidBox.tableFactor e position a v]], ∀ f ∈ fs, f.SignFree
  simpa only [List.forall_mem_singleton] using paid_signFree e position a v

/-- One actual shortening round keeps old site factors, inserts only the real paid
position table, and adds empty private directories for origins and terminals. -/
theorem roundSites_signFree (prior : ∀ v, (old v).SignFree) (v : (L e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).SignFree := by
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · exact (prior v).retain _ _
  · change ∀ fs ∈ ([] : List (List Factor)), ∀ f ∈ fs, f.SignFree
    simp
  · change ∀ fs ∈ ([] : List (List Factor)), ∀ f ∈ fs, f.SignFree
    simp
  · exact PaidSite.physical_signFree e p bin perm positive first q position edgeID portID a i v

/-- Every private table read by the final cell remains sign-free in the actual
stable public order, including cells whose filtered list of resident sites is empty. -/
theorem sortedDirectory_signFree {D ns ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
    (portID : P ↪ Fin np) (owner : Fin ns → ℕ) (state : N.Site → Site) (c : ℕ) (reports : List (List ℕ))
    (allSites : ∀ v, (state v).SignFree) :
    (FinalCell.directory owner N cell siteID edgeID portID state c reports).SignFree := by
  intro fs member f selected
  change fs ∈ (FinalCell.sites siteID owner c).flatMap (fun v => (state v).boxes) at member
  obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp member
  exact allSites v fs hv f selected

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomRetainedCorePass
section
/-! # Recovering the original bottom checks in the true final merged cell

The original site's box stays in its table through every retention. At final
placement its real box row moves to the stable merged ordinal and true physical
work prefix. A passing merged observation therefore checks both the original
unary stages and the private zero suffix for every represented copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellSparse Inherited CellAddresses BottomGridBank
open scoped Classical

/-- The actual birth site of a report bundle, including the full private box
and the public row that visits all its copies. -/
structure Bundle.Birth (b : Bundle) (s : Site) : Prop where
  /-- Private input, incidence and padding rows are all stored once. -/
  boxes : ∃ wiring : List Factor, s.boxes = [stage b.header.orig b.factors ++ wiring ++
    reportZeros b.header.orig (count b.factors) b.header.cap]
  /-- The compact birth row points at its sole local box. -/
  row : Record.box 0 0 b.header.copies b.header.stride ∈ s.rows
  /-- All old copies occupy the birth site's actual work prefix. -/
  work : b.header.copies*b.header.stride = s.work
  /-- Each reserved original work region ends with its report stage. -/
  stride : b.header.stride = bottomStride b.header.orig b.header.cap
  /-- The private one-copy original source list fits the reserved report region. -/
  capacity : count b.factors ≤ b.header.cap

private theorem oldRows {birth s : Site} (ret : birth.Retention s) : ∀ r ∈ birth.rows, r ∈ s.rows := by
  induction ret with
  | refl => exact fun _ h => h
  | layer prev cuts read cover ih =>
    intro r hr
    rw [Site.retain_rows]
    exact List.mem_append_left _ (ih r hr)
  | forced prev read ih =>
    intro r hr
    rw [SewnField.stage_rows]
    exact List.mem_append_left _ (ih r hr)

variable {D n m p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin n) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin p)
    (owner : Fin n → ℕ) (state : N.Site → Site) (v : N.Site) (reports : List (List ℕ))
local notation3 "aux" => fun z => (state z).size
local notation3 "offset" => siteBase N cell (cell v) siteID aux ⟨v,rfl⟩
local notation3 "id₀" => FinalCell.firstBox siteID owner state v
local notation3 "dir₀" => FinalCell.directory owner N cell siteID edgeID portID state (cell v) reports

/-- The passed original core of a genuinely retained bottom site is certified
by its actual box in the final directory. No supplemental-use equality has
been used to obtain the original-stage or padding observations. -/
theorem Bundle.corePass_of_retained (b : Bundle) (birth : Site) (matchBirth : b.Birth birth)
    (ret : birth.Retention (state v)) (owned : v ∈ FinalCell.sites siteID owner (cell v))
    (whereAt : b.header.boxBase = offset) (pre : List Bool)
    (room : guessedSize N cell (cell v)+siteSize N cell (cell v) aux ≤ pre.length)
    {os : List (Bool × Option ℕ)} (pass : (dir₀).guardedObservations (lookup pre) = some os) : b.CorePass pre := by
  obtain ⟨wiring,table⟩ := matchBirth.boxes
  have priorTable := (retention_boxes ret).trans table
  have zeroIdx : 0 < (state v).boxes.length := by simp [priorTable]
  have lookupBox := FinalCell.box_get siteID owner state owned 0 zeroIdx
  rw [Nat.add_zero,priorTable] at lookupBox
  have tableAt : (dir₀).boxes.getD id₀ [] =
      stage b.header.orig b.factors ++ wiring ++ reportZeros b.header.orig (count b.factors) b.header.cap :=
    lookupBox
  have row : Record.box id₀ b.header.boxBase b.header.copies b.header.stride ∈ (dir₀).records := by
    refine List.mem_flatMap.mpr ⟨v,owned,List.mem_append_left _ ?_⟩
    refine List.mem_map.mpr ⟨Record.box 0 0 b.header.copies b.header.stride,
      oldRows ret _ matchBirth.row,?_⟩
    simp only [Record.shift,Record.rebaseBox,Nat.add_zero]
    rw [whereAt]
  have span : b.header.boxBase+b.header.copies*b.header.stride ≤ pre.length := by
    rw [whereAt,matchBirth.work]
    exact (Nat.add_le_add_left (ret.work_le.trans (Nat.le_add_right _ _)) _).trans
      ((siteBase_fits N cell (cell v) siteID aux ⟨v,rfl⟩).trans room)
  apply b.corePass_of_guarded pre pass id₀ row _ _ matchBirth.stride matchBirth.capacity span
  · intro f hf
    rw [tableAt]
    exact List.mem_append_left _ (List.mem_append_left _ hf)
  · intro f hf
    rw [tableAt]
    exact List.mem_append_right _ hf

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedCoreChoices
section
/-! # The original physical weighted-choice bundle at each actual prewired seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- Equality on physical deck coordinates for the routed source and box headers. -/
noncomputable local instance seedCoreDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation3 "cap₀" => seedSiteCapacity n r q depth
local notation3 "width₀" => fun _ : Fin (GridHosts.tileCount q depth) => GridHosts.inputBlockWidth r n q depth
local notation3 "lane₀" => GridHosts.wiredLane G (GridHosts.tileCount q depth) Fintype.card_pos
local notation3 "pack₀" => routedPacking position W.route (fun _ => le_rfl)

/-- The actual native six-field header and original unstaged fine factors.
Its use choices are later read in the chronological native tape order. -/
noncomputable abbrev seedCoreBundle (slot base copies : ℕ) : BottomReports.Bundle :=
  ⟨W.seedUseHeader position c slot base copies,W.nativeFactors position code siteID edgeID portID c⟩

set_option maxHeartbeats 2000000 in
/-- The public birth record, complete private box including zero suffix, and
work/capacity metadata of the true prewired seed discharge the birth witness. -/
theorem seedCoreBundle_birth (slot base copies : ℕ) :
    (W.seedCoreBundle position code siteID edgeID portID c slot base copies).Birth
      (W.seedBorn position code siteID edgeID portID channelID groupID c copies) := by
  refine ⟨⟨wiring (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) edgeID portID channelID groupID c (3*cap₀),rfl⟩,?_,rfl,rfl,?_⟩
  · simp [seedBorn,BottomGridBank.born,Site.rows,seedUseHeader]
    exact Or.inl rfl
  · have hc := W.seedPositions_length position code siteID edgeID portID c
    rw [seedPositions,sidecarPositions,positions_length] at hc
    exact hc

/-- The canonical use block of this fixed prewire is exactly the list seen
by the native scanner of its full true stored box. -/
theorem seedCoreBundle_native (slot base copies : ℕ) (pre : List Bool) :
    List.ofFn ((W.seedCoreBundle position code siteID edgeID portID c slot base copies).useChoice pre) =
    List.ofFn (W.seedUseBundle position code siteID edgeID portID channelID groupID c slot base copies (lookup pre)).uses :=
  (W.seedCoreBundle position code siteID edgeID portID c slot base copies).useChoice_native pre
    (W.seedStored position code siteID edgeID portID channelID groupID c)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportSourcePrefix
section
/-! # The use cursor of every bundle in its actual sorted reporting cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open Packing.BottomReports Packing.BundleDirectory

private theorem tape_append (tape : ℕ → Bool) (p : ℕ) (left right : List ReportBundle) :
    tapeBundles tape p (left++right) =
      tapeBundles tape p left ++ tapeBundles tape (p+(left.map ReportBundle.useCount).sum) right := by
  induction left generalizing p with
  | nil => simp [tapeBundles]
  | cons h t ih => simp only [List.cons_append,tapeBundles,ih,List.map_cons,List.sum_cons,Nat.add_assoc]

/-- The actual use bits of an original bundle in its physical cell start
after the expanded use counts of exactly the earlier source ordinals in
that cell. This split works for all assignments to the report tape. -/
theorem source_use_prefix {J C : ℕ} (home : Fin J → Fin C) (bundle : Fin J → Bundle)
    (body : Fin J → List CellSparse.Factor) (native : Fin J → ℕ → Bool)
    (j : Fin J) (c : ℕ) (placed : (home j).val=c) (rs : List ReportBundle)
    (stored : rs=(sourceRows home c).map (fun i =>
      physicalBundle (bundle i).header (body i) (bundle i).factors (native i)))
    (tape : ℕ → Bool) (p : ℕ) :
    let source := fun i => physicalBundle (bundle i).header (body i) (bundle i).factors (native i)
    ∃ pre post : List (Fin J), sourceRows home c = pre++j::post ∧
      let offset := p+(pre.map (fun i => (bundle i).useBits)).sum
      tapeBundles tape p rs =
        tapeBundles tape p (pre.map source) ++ (source j).withTape tape offset ::
          tapeBundles tape (offset+(bundle j).useBits) (post.map source) := by
  intro source
  obtain ⟨pre,post,split⟩ := List.append_of_mem (mem_sourceRows.mpr placed)
  refine ⟨pre,post,split,?_⟩
  rw [stored,split,List.map_append,tape_append]
  simp only [List.map_cons,tapeBundles,List.map_map,Function.comp_def,source,physicalBundle,
    ReportBundle.useCount,positions_length,Bundle.useBits]

end DiagonalTallyCellReports.ReportDirectory

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- The reported positions in a received one-copy seed are the original
weighted factors, with one use bit for each of its exact copies. The values
guessed in the native bank affect only the bit values. -/
@[simp] theorem seedUseBundle_useBits (slot base copies : ℕ) (bank : ℕ → Bool) :
    (W.seedUseBundle position code siteID edgeID portID channelID groupID c slot base copies bank).useCount =
      (W.seedCoreBundle position code siteID edgeID portID c slot base copies).useBits := by
  simp only [seedUseBundle,physicalBundle,ReportBundle.useCount,Bundle.useBits,positions_length]

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenBundleShape
section
/-! # Six scalar sort fields for an original verifier slab -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing Cover Packing BottomReports Inherited CellSparse Diagonal.ExternalSew
open ParseBatch ParseBatchVerifier Prewire TeamContraction VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Static copy count, padded fine width, incoming width and reserved report
lanes used by the source site's concrete six-word header emitter. -/
noncomputable def seedBundleShape (c : Fin q → Deck (depth+2)) (copies : ℕ) : BundleSort.Shape :=
  ⟨copies,3*seedSiteCapacity n r q depth,incoming (W.seedGrouped position) c,seedSiteCapacity n r q depth⟩

/-- The source shape produces the same six words as the actual typed report. -/
theorem seedBundleShape_header (c : Fin q → Deck (depth+2)) (slots base copies : ℕ) :
    (W.seedBundleShape position c copies).header slots base = W.seedUseHeader position c slots base copies := rfl

/-- The physical sort's dimensions come from exactly the same one-copy
private slab whose individual fine and reported bits the runtime interprets. -/
theorem seedBundleShape_slab (c : Fin q → Deck (depth+2)) (copies : ℕ)
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {s m p : ℕ}
    (sid : (W.routedFine position).Site ↪ Fin s) (eid : (W.routedFine position).Edge ↪ Fin m)
    (pid : Fin r × Fin (publicWidth G) ↪ Fin p) :
    let layout := W.seedBundleShape position c copies
    let slab := W.seedSlab position code sid eid pid c
    layout.copies=copies ∧ layout.fine=slab.capFine ∧ layout.incoming=slab.incoming ∧
      layout.cap=slab.capReport ∧ bottomStride (layout.fine+layout.incoming) layout.cap=slab.stride := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Actual total header stride for a single copy fits the padded source-site
capacity including the private box and copied cable spans. -/
theorem seedBundleShape_stride (c : Fin q → Deck (depth+2)) (copies : ℕ) :
    let sh := W.seedBundleShape position c copies
    bottomStride (sh.fine+sh.incoming) sh.cap ≤ seedBoxCapacity n r q depth (Fintype.card (Direction q)) :=
  (Nat.le_add_left _ _).trans (W.seedBorn_room position c)

/-- Row-major source of one bundle per original tile in every public leaf. -/
noncomputable def frozenBundleShapes (leaves copies : ℕ)
    (j : Fin (leaves*GridHosts.tileCount q depth)) : BundleSort.Shape :=
  W.seedBundleShape position (order (finProdFinEquiv.symm j).2) copies

/-- The scanner's original report header, including its offset and absolute
description pointer, is produced at the original row-major address. -/
theorem frozenBundleShapes_header (leaves copies : ℕ) (j : Fin (leaves*GridHosts.tileCount q depth)) (slot base : ℕ) :
    (W.frozenBundleShapes position leaves copies j).header slot base =
      W.seedUseHeader position (order (finProdFinEquiv.symm j).2) slot base copies := rfl

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomRetainedBudget
section
/-! # Actual retained bottom bundles meet the supplemented private-call bounds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing Shortening CellSparse CellAddresses Inherited
open scoped Classical

variable {D : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → ℕ) (state : N.Site → Site)
variable {s : ℕ} (siteID : N.Site ↪ Fin s) (host : J ↪ N.Site) (bundle : J → Bundle)

/-- The delivered metadata identifies an actual retained birth at its true final
cell offset. Its one-copy table, copied box record and sparse source count all
come from the same original. -/
def RetainedBirths : Prop :=
  ∀ j, (bundle j).header.boxBase = siteBase N cell (cell (host j)) siteID (fun v => (state v).size) ⟨host j,rfl⟩ ∧
    ∃ birth : Site, (bundle j).Birth birth ∧ Nonempty (birth.Retention (state (host j)))

/-- The actual prewired private payload and true original hosts supply the
three numerical premises of the supplemented cell evaluator. Its clock counts
the stable list of sparse rows, and its bit budget counts their true copies. -/
theorem retained_call_bounds (inventory : RetainedBirths N cell state siteID host bundle)
    (c M E gadgets digits : ℕ) (origins : List J) (nd : origins.Nodup)
    (owner : ∀ j ∈ origins, cell (host j) = c)
    (positive : ∀ j ∈ origins, 0 < (bundle j).header.copies ∧ 0 < (bundle j).header.stride)
    (incoming : ∀ v, (state v).incoming = Inherited.incoming N v)
    (publicLoad : localRecords N false (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
      (fun v => cell v = c) ≤ M)
    (expandedLoad : localRecords N true (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
      (fun v => cell v = c) ≤ M) (room : 3*M+gadgets*digits ≤ E) :
    let bs := origins.map bundle
    (bs.map (fun x => count x.factors)).sum + bs.length ≤ 2*(M+1) ∧
      suppliedSize N cell c + gadgets*digits + (bs.map Bundle.useBits).sum ≤ E ∧
      ∀ x ∈ bs, count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧
        x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3 := by
  intro bs
  have operands : RetainedOperands N cell state siteID host bundle := by
    intro j
    obtain ⟨atHost,birth,matchBirth,ret⟩ := inventory j
    exact ⟨atHost,birth,matchBirth.work,ret⟩
  have cap (j : J) : count (bundle j).factors ≤ (bundle j).header.cap := by
    obtain ⟨_,_,matchBirth,_⟩ := inventory j
    exact matchBirth.capacity
  have stride (j : J) : (bundle j).header.stride = bottomStride (bundle j).header.orig (bundle j).header.cap := by
    obtain ⟨_,_,matchBirth,_⟩ := inventory j
    exact matchBirth.stride
  have rows := supplemental_rows_le N cell state host bundle c origins nd owner (by
    intro j hj
    obtain ⟨_,birth,matchBirth,ret⟩ := inventory j
    obtain ⟨wire,table⟩ := matchBirth.boxes
    exact ⟨birth,_,ret,table,by simp⟩)
  have uses := supplemental_uses_le N cell state host bundle c siteID operands cap stride origins nd owner
  have bank := (merged_bank_capacity N state cell c incoming).trans (Nat.mul_le_mul_left 3 expandedLoad)
  have scale : M+E+1 ≤ (M+E+1)^3 := Nat.le_self_pow (by decide) _
  constructor
  · exact (rows.trans publicLoad).trans (by omega)
  constructor
  · dsimp only [bs]
    omega
  · rintro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hc,hs⟩ := positive j hj
    have endAt := retained_box_end N cell state siteID host bundle operands j
    have scalar := retained_report_scalar N cell state siteID host bundle operands j (bundle j).header.cap
      le_rfl (stride j) hc
    rw [owner j hj] at endAt scalar
    have mult := Nat.mul_le_mul_left (bundle j).header.copies hs
    rw [Nat.mul_one] at mult
    exact ⟨cap j,by omega,by omega⟩

end Packing.BottomReports

namespace Packing.DeckGrid

open GridPlacement Cover

/-- Nonempty batch parameters give a nonempty public original work stride,
including at tiles with no live private sources. -/
theorem seedSiteCapacity_pos {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (q depth : ℕ) :
    0 < seedSiteCapacity n r q depth := by
  let V := Fintype.card (Fin q → Deck (depth+2))
  have hv : 0 < V := Fintype.card_pos
  have slots : r*n ≤ V*blockWidth (r*n) V := (ceilDiv_le_iff_le_mul hv).mp le_rfl
  have block : 0 < blockWidth (r*n) V := by
    by_contra! h
    have hz : blockWidth (r*n) V = 0 := by omega
    rw [hz,Nat.mul_zero] at slots
    exact (Nat.mul_pos hr hn).not_ge slots
  change 0 < blockWidth (r*n) V + _ + _
  omega

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end
