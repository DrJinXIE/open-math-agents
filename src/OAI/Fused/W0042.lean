-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0016
import OAI.Fused.W0031
import OAI.Fused.W0041
import OAI.Fused.W0017
import OAI.Fused.W0032
import OAI.Fused.B0378x0
import OAI.Fused.B0360
import OAI.Fused.W0010
import OAI.Fused.W0039

-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedLookupPointers
section
/-! # Lookup pointers decoded from the signed task extension

The ordinary boot installs the allocated lookup arrays and the fixed cube deck
operands at their addressed frame positions. The end of the allocation bounds
the addresses and both dimensions of the fixed recipe.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open DiagonalTallyPacketEmit

/-- A pass preserving the five lookup words preserves the allocated lookup pointers. -/
theorem LookupPointers.transfer {f : Frame} {dst base : ℕ} {m m' : ℕ → ℕ}
    (ptr : LookupPointers f dst base m)
    (keep : ∀ j ∈ [45, 71, 80, 83, 84], m' (base + j) = m (base + j)) :
    LookupPointers f dst base m' :=
  ⟨(keep 45 (by decide)).trans ptr.descriptors, (keep 71 (by decide)).trans ptr.destination,
    (keep 80 (by decide)).trans ptr.references, (keep 83 (by decide)).trans ptr.width,
    (keep 84 (by decide)).trans ptr.vertices⟩

end TeamContraction

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit
open DiagonalTallyAllocation TeamContraction
open private lookup_order from OAI.Fused.W0016

variable {w : ℕ} (l : Layout)

local notation "digits" => argumentWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s
local notation "idBase" => CubeConstants.idBase l.cube.stop l.cube.n l.cube.b l.cube.h l.cube.K
  l.cube.s

private theorem deck_room (room : l.after.packed ≤ 2 ^ w) :
    idBase + 2 ^ digits < 2 ^ w := by
  obtain ⟨_, _, _, _, _, before, after⟩ := lookup_order l
  have h : l.after.lookupRows < l.after.packed := by
    dsimp only [AfterTasks.packed, AfterTasks.ids, AfterTasks.lookupRefs]
    omega
  have deck := (before.trans after).trans_lt (h.trans_le room)
  simpa only [CubeConstants.arenaEnd, CubeConstants.ids, List.length_ofFn] using deck

private theorem read_field (frame raw team subtotal : ℕ) (mem : Memory w)
    (old : Fin 81 → Word w) (i : Fin 81) {value : ℕ}
    (encoded : (l.extension raw team subtotal old i).val = value % (2 ^ w))
    (fit : value < 2 ^ w) :
    readings (ExtendedFrame.installed mem frame (l.extension raw team subtotal old))
      (frame + (31 + i.val)) = value := by
  rw [← Nat.add_assoc, readings, ExtendedFrame.installed_at, encoded, Nat.mod_eq_of_lt fit]

/-- The ordinary extension supplies the actual descriptor, destination and reference
bases and the two finite lookup dimensions, for every choice of untouched frame words. -/
theorem Layout.lookupPointers_at_boot (count frame raw team subtotal : ℕ) (mem : Memory w)
    (old : Fin 81 → Word w) (room : l.after.packed ≤ 2 ^ w) :
    LookupPointers (l.lookupFrame count) l.after.ids frame
      (readings (ExtendedFrame.installed mem frame (l.extension raw team subtotal old))) := by
  have ids : l.after.ids < 2 ^ w := by
    dsimp only [AfterTasks.packed] at room
    omega
  have refs : l.after.lookupRefs < 2 ^ w := (Nat.le_add_right ..).trans_lt ids
  have rows : l.after.lookupRows < 2 ^ w := (Nat.le_add_right ..).trans_lt refs
  have bound : 2 ^ digits < 2 ^ w := (Nat.le_add_left ..).trans_lt (deck_room l room)
  have width : digits < 2 ^ w := Nat.lt_two_pow_self.trans bound
  have vertex : Fintype.card (Vertex (l.cube.n + 1)) < 2 ^ w :=
    (Nat.le_pow_clog (by decide) _).trans_lt ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show Nat.clog 2 (Fintype.card (Vertex (l.cube.n + 1))) ≤ digits by
        unfold argumentWidth
        omega)).trans_lt bound)
  exact ⟨read_field l frame raw team subtotal mem old 14 rfl rows,
    read_field l frame raw team subtotal mem old 40 rfl ids,
    read_field l frame raw team subtotal mem old 49 rfl refs,
    read_field l frame raw team subtotal mem old 52 (Nat.mod_mod ..) width,
    read_field l frame raw team subtotal mem old 53 (Nat.mod_mod ..) vertex⟩

/-- The same extension supplies the four input pointers used by the native
constant installer for the fixed field deck. -/
theorem Layout.constantFields_at_boot (template : Frame) (frame raw team subtotal : ℕ)
    (mem : Memory w) (old : Fin 81 → Word w) (room : l.after.packed ≤ 2 ^ w) :
    CubeConstants.Fields
      (CubeConstants.inArena template l.cube.stop l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s)
      frame idBase
      (readings (ExtendedFrame.installed mem frame (l.extension raw team subtotal old))) := by
  have deck := deck_room l room
  have base : idBase < 2 ^ w := (Nat.le_add_right ..).trans_lt deck
  have lo : l.cube.stop + 2 ≤ idBase := Nat.le_add_right ..
  dsimp only [CubeConstants.Fields, CubeConstants.inArena]
  exact ⟨read_field l frame raw team subtotal mem old 50 (Nat.mod_mod ..) (by omega),
    read_field l frame raw team subtotal mem old 51 (Nat.mod_mod ..) (by omega),
    read_field l frame raw team subtotal mem old 48 (Nat.mod_mod ..) (by omega),
    read_field l frame raw team subtotal mem old 16 (Nat.mod_mod ..) base⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorMergedValue
section
/-! # Complete staged field packets and their original owned-cell sums -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.CellAddresses Packing.Inherited CellSparse
open FiniteDiagonal FiniteDiagonal.FieldSiteDirectory
open Cube.Physical Cube.Physical.NativeAssignments Cube.Scatter.Assignment
open scoped BigOperators Classical
open private privateWires_append privateStaging_append from OAI.Fused.B0360

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {D M np ns : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
  (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)
  (hs : ∀ v, (state v).incoming = incoming N v) (loc : ∀ v, (state v).Local)
  (schema : ∀ v, (state v).Schema) (relative : ∀ v, (state v).RelativeBoxes)
  {F : Type*} [Field F] (values : ℕ → F)

private theorem bits_lookup {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) :
    Inherited.bits u v = lookup (List.ofFn u ++ List.ofFn v) := by
  rw [← List.ofFn_fin_append]
  funext i
  by_cases hi : i < a+b
  · simp only [Inherited.bits,dite_eq_left hi]
    exact (by simpa only [List.append_nil] using lookup_prefix (Fin.append u v) [] ⟨i,hi⟩ :
      lookup (List.ofFn (Fin.append u v)) i = Fin.append u v ⟨i,hi⟩).symm
  · simp [Inherited.bits,hi,CellSparse.lookup]

private theorem observation_guarded (s : Site) (w : ℕ → Bool) :
    (s.observe w).elim 0 (fieldWeight values) = MergeField.guarded values s.directory w := by
  change (if ∀ r ∈ s.rows, r.Valid s.boxes w then s.directory.observations w else none).elim 0 (fieldWeight values) =
    (if ∀ r ∈ s.rows, r.Valid s.boxes w then (s.directory.observations w).elim 0 (fieldWeight values) else 0)
  by_cases pass : ∀ r ∈ s.rows, r.Valid s.boxes w
  · rw [ite_eq_left pass,ite_eq_left pass]
  · rw [ite_eq_right pass,ite_eq_right pass]
    rfl

include hs loc schema relative in
private theorem guarded_product (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) :
    let s := site N cell c siteID edgeID portID state
    (s.observe (Inherited.bits (Fin.append g a) x)).elim 0 (fieldWeight values) =
    ∏ v : {v : N.Site // cell v = c}, Placement.siteFactor N cell c siteID edgeID portID state
      (fun _ => fieldWeight values) (Placement.cellBoxes N cell c siteID state) (Placement.boxBase N cell c siteID state) g x v a := by
  intro s
  rw [observation_guarded,show s.directory = _ from directory_eq N cell c siteID edgeID portID state,bits_lookup,List.ofFn_fin_append,List.append_assoc]
  let sites := Placement.orderedSites N cell c siteID
  let merged := Placement.cellBoxes N cell c siteID state
  let base := Placement.boxBase N cell c siteID state
  let fac := fun v => Placement.siteFactor N cell c siteID edgeID portID state (fun _ => fieldWeight values) merged base g x v a
  unfold Placement.packet
  rw [MergeField.guarded_merge]
  have eq : (sites.map (fun v => MergeField.guarded values ⟨merged,
      Placement.siteRows N cell c siteID edgeID portID state base v,[]⟩
      (lookup (bank N cell c (fun u => (state u).size) g a x)))).prod = (sites.map fac).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro v _
    simpa only [List.append_nil] using Placement.guarded_siteRows N cell c siteID edgeID portID state hs g a x values merged base loc
      (fun u r hr => (schema u r hr).1) (Placement.boxBase_fits N cell c siteID state) (Placement.boxBase_read N cell c siteID state)
      (fun u => (relative u.val).reachable _) v []
  have nodup : sites.Nodup := by apply Finset.sort_nodup
  have whole : sites.toFinset = Finset.univ := by apply Finset.sort_toFinset
  exact eq.trans ((List.prod_toFinset fac nodup).symm.trans (congrArg (Finset.prod · fac) whole))

include hs loc schema relative in
/-- The physical private vector includes all incoming copies and bindings.
Eliminating those forced staging lanes gives the product of the original
site tables, at the real incoming words and the guessed inside cables. -/
theorem value_factors (T : N.Tables F)
    (models : ∀ v, (state v).Models N edgeID portID v (hs v) (fieldWeight values) T)
    (x : Fin (suppliedSize N cell c) → Bool) :
    (site N cell c siteID edgeID portID state).value (fieldWeight values) x =
    ∑ g, CellAddresses.factor N cell c edgeID portID T g x := by
  let s := site N cell c siteID edgeID portID state
  let score := fun (b : Fin s.work → Bool) => (s.observe (Inherited.bits b x)).elim 0 (fieldWeight values)
  change (∑ b : Fin s.work → Bool, score b) = _
  refine ((Fin.appendEquiv (α := Bool) (guessedSize N cell c) (siteSize N cell c (fun v => (state v).size))).sum_comp score).symm.trans ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  refine (Finset.sum_congr rfl (fun a _ => guarded_product N cell c siteID edgeID portID state hs loc schema relative values g a x)).trans ?_
  exact Placement.sum_siteFactor N cell c siteID edgeID portID state (fun _ => fieldWeight values)
    (Placement.cellBoxes N cell c siteID state) (Placement.boxBase N cell c siteID state) g x hs loc
    (fun v r hr => (schema v r hr).1) (Placement.boxBase_fits N cell c siteID state) (Placement.boxBase_read N cell c siteID state)
    (fun v => (relative v.val).reachable _) T models

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorMergedRaw
section
/-! # Field reports restore the original host tensor at its two routed endpoints -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.CellAddresses Packing.Inherited CellSparse
open FiniteDiagonal FiniteDiagonal.FieldSiteDirectory BorderVNP.Cube Cube.Physical Cube.Physical.NativeAssignments Cube.Scatter.Assignment
open private privateWires_append privateStaging_append from OAI.Fused.B0360
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {D ns teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T) (L : FieldPacketPlan N F)
  (siteID : N.Site ↪ Fin ns)
  (owners : (Packet L.dimension L.alphabet L.blocks → Selector L.dimension L.alternatives L.copies) →
    Fin L.alphabet → Fin teams)
  (bank : Ports bits) (q : Routed (b := L.bitWidth) (s := L.supply) owners) (c : L.Cell)

private noncomputable abbrev incomingBits := Placement.endSupply N L.cell c S.edgeID S.portID bank (routedEnds L owners q)

/-- Original work assignments at each site vary independently after fixing
the genuine internal wires. They realize exactly the cell's true field table. -/
theorem raw_factors :
    (∑ g : Fin (externalBase N L.cell c S.workWidth) → Bool,
      S.rawCell L siteID owners bank q c g) =
    ∑ g, CellAddresses.factor N L.cell c S.edgeID S.portID T g (incomingBits S L owners bank q c) := by
  let score := S.rawCell L siteID owners bank q c
  let incoming := incomingBits S L owners bank q c
  refine ((Fin.appendEquiv (α := Bool) (guessedSize N L.cell c) (siteSize N L.cell c S.workWidth)).sum_comp score).symm.trans ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  let value := fun (v : {v : N.Site // L.cell v = c}) (z : Fin (S.site v.val).work → Bool) =>
    ((S.site v.val).observe (Inherited.bits z
      (Placement.canonical N L.cell c S.edgeID S.portID v g incoming ∘ Fin.cast (S.incoming v.val)))).elim 0
        (fieldWeight S.values)
  let total := fun (z : ∀ v : {v : N.Site // L.cell v = c}, Fin (S.site v.val).work → Bool) =>
    ∏ v, value v (z v)
  calc
    _ = ∑ a, total (siteWords N L.cell c siteID S.workWidth a) := by
      apply Finset.sum_congr rfl
      intro a _
      change S.rawCell L siteID owners bank q c (Fin.append g a) = _
      simp only [rawCell,privateWires_append,privateStaging_append]
      rfl
    _ = ∑ z, total z := (siteWords N L.cell c siteID S.workWidth).sum_comp total
    _ = ∏ v, ∑ z, value v z := (Fintype.prod_sum value).symm
    _ = _ := by
      unfold CellAddresses.factor
      apply Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
      intro v _
      exact S.models v.val (fun e j => (wire N L.cell c S.edgeID S.portID v e j).elim g incoming)
        (fun p j => incoming (port N L.cell c S.edgeID S.portID v p j))

/-- Eliminating the forced incidence slots of the true merged packet yields
precisely the original private-work sum at the actual independent cable ends. -/
theorem value_raw (loc : ∀ v, (S.site v).Local) (schema : ∀ v, (S.site v).Schema)
    (relative : ∀ v, (S.site v).RelativeBoxes) :
    (site N L.cell c siteID S.edgeID S.portID S.site).value (fieldWeight S.values) (incomingBits S L owners bank q c) =
      ∑ g : Fin (externalBase N L.cell c S.workWidth) → Bool, S.rawCell L siteID owners bank q c g :=
  (value_factors N L.cell c siteID S.edgeID S.portID S.site S.incoming loc schema relative S.values T S.models _).trans
    (raw_factors S L siteID owners bank q c).symm

section
variable [Fintype F] (digits : ℕ)

/-- Summing exactly the native signed compact-validator output times its
actual bit-major field return over reports recovers the owned-cell
summand on this history, including true zero scalar entries. -/
theorem validator_raw (loc : ∀ v, (S.site v).Local) (schema : ∀ v, (S.site v).Schema)
    (relative : ∀ v, (S.site v).RelativeBoxes)
    (codes : S.values = FieldPowers.entry (Fintype.equivFin F).symm)
    (locality : (site N L.cell c siteID S.edgeID S.portID S.site).Local)
    (range : let s := site N L.cell c siteID S.edgeID S.portID S.site
      ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g (incomingBits S L owners bank q c))=some obs →
        ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : let s := site N L.cell c siteID S.edgeID S.portID S.site
      ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g (incomingBits S L owners bank q c))=some obs →
        (obs.filterMap Prod.snd).length < 2^digits) :
    let s := site N L.cell c siteID S.edgeID S.portID S.site
    (∑ report : Fin (Fintype.card F) → Fin digits → Bool,
      ((validator s digits (incomingBits S L owners bank q c) report).weight : F) * reportScalar digits report) =
    ∑ g : Fin (externalBase N L.cell c S.workWidth) → Bool, S.rawCell L siteID owners bank q c g := by
  intro s
  rw [sum_validator s digits locality _ range fit,←codes]
  exact value_raw S L siteID owners bank q c loc schema relative

end
end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorMergedOwned
section
/-! # Independent scalar-report matrices for the real owned host rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.Inherited Packing.CellAddresses FiniteDiagonal
open BorderVNP.Cube Cube.Physical Cube.Scatter.Assignment FieldSiteDirectory
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R)
  (u : Fin (R+1)) (digits : ℕ) (rows : List Reports.Row)
  (order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c = u})

/-- The exact fully staged sparse site and its delivered field word at an
owned row ordinal. -/
noncomputable abbrev rowSite (i : Fin rows.length) :=
  site N L.cell (order i).val V.siteID S.edgeID S.portID S.site

/-- Ordered delivered data at the physical source and destination ends,
followed by the genuine external arguments of this host cell. -/
noncomputable abbrev rowInput (i : Fin rows.length) :=
  Placement.endSupply N L.cell (order i).val S.edgeID S.portID bank
    (routedEnds L (V.owners R) (V.readPublic R z))

/-- The true integer signed-validator weight times the true field scalar
return from this particular native row. -/
noncomputable def rowScore (i : Fin rows.length) (claim : Fin (Fintype.card F) → Fin digits → Bool) : F :=
  ((validator (rowSite V R z u rows order i) digits (rowInput V R bank z u rows order i) claim).weight : F) *
    reportScalar digits claim

/-- Summing the genuine bit-major reports independently for all owned
rows produces the exact host factor of the checked global public term. -/
theorem owned_validators (loc : ∀ v, (S.site v).Local) (schema : ∀ v, (S.site v).Schema)
    (relative : ∀ v, (S.site v).RelativeBoxes)
    (codes : S.values = FieldPowers.entry (Fintype.equivFin F).symm)
    (locality : ∀ i, (rowSite V R z u rows order i).Local)
    (range : ∀ i, let s := rowSite V R z u rows order i
      ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g (rowInput V R bank z u rows order i))=some obs →
        ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : ∀ i, let s := rowSite V R z u rows order i
      ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g (rowInput V R bank z u rows order i))=some obs →
        (obs.filterMap Prod.snd).length < 2^digits) :
    (∑ claims : TaskReadback.Matrices F digits rows, ∏ i,
      rowScore V R bank z u digits rows order i (claims i)) =
    ∏ c : {c : L.Cell // V.cellOwner R z c = u},
      ∑ g, S.rawCell L V.siteID (V.owners R) bank (V.readPublic R z) c.val g := by
  rw [← Fintype.prod_sum]
  refine (Finset.prod_congr rfl (fun i _ => validator_raw S L V.siteID (V.owners R) bank (V.readPublic R z) (order i).val
    digits loc schema relative codes (locality i) (range i) (fit i))).trans ?_
  exact order.prod_comp (fun c => ∑ g, S.rawCell L V.siteID (V.owners R) bank (V.readPublic R z) c.val g)

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorMergedHostRows
section
/-! # Field host factors from the actual owned-row RAM

The signed dispatch scans global call rows. The field scanner traverses compact
local rows. Both products use the same physical cell, by the rank computed from
the stored owner column. The local matrix comes from the bit-major report bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket.Supplement TeamRAM
open scoped Classical BigOperators

variable {F : Type*} [Field F] [Fintype F] {Orig : Type} {w : ℕ}

/-- The product of native signed validators on the physical global owner scan,
expressed in the compact local rank of each true seven-word task row. -/
theorem owned_product (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (m : Memory w)
    (value : ℕ → ℤ) (owners : ∀ c < l.cells, (m (l.call c)).val=l.owner raw c) :
    let f := (⟨l.team,l.calls,l.cells⟩ : CellDispatch.Frame)
    ((f.ownedRows m 0 f.count).map (fun c => value (l.before raw c))).prod =
      ∏ i : Fin (l.before raw l.cells), value i.val := by
  intro f
  have addr (i : Fin f.count) : f.address i.val=l.call i.val := by
    simp [f,CellDispatch.Frame.address,TypedTaskBuilder.Layout.call,Nat.add_comm,Nat.mul_comm]
  have eq := f.ownedRows_product m (Equiv.refl (Fin l.cells)) (fun c => value (l.before raw c))
    (fun c => l.owner raw c.val) (fun c => value (l.before raw c.val))
    (fun i => (addr i) ▸ owners i.val i.isLt) (fun _ _ => rfl)
  refine eq.trans ?_
  change (∏ c : Fin l.cells, if l.owner raw c.val=l.team then value (l.before raw c.val) else 1)=_
  rw [← Finset.prod_filter,Finset.prod_subtype (p:=fun c : Fin l.cells => l.owner raw c.val=l.team) _ (by simp)]
  exact (TypedTaskBuilder.ownedOrder l raw).prod_comp (fun i => value i.val)

/-- The signed validator and scalar products on the true RAM have one joint
factor for each local ownership ordinal. -/
theorem hostFactor_rows (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Batch.Owned Orig)
    (supplied : ℕ → List Bool) (digits : ℕ → ℕ) (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool)
    (pub : Arg → Word w) (m : Memory w) (frame : CellDispatch.Frame.ofMemory pub m=⟨l.team,l.calls,l.cells⟩)
    (owners : ∀ c < l.cells, (m (l.call c)).val=l.owner raw c) :
    (inputs l raw owned supplied digits claims).hostFactor pub m =
      ∏ i : Fin (l.before raw l.cells), ((TypedBatch.cellInput (owned i.val).placed).weight : F) *
        Merged.reportScalar (digits i.val) (claims i.val) := by
  rw [Cells.Inputs.hostFactor,frame]
  let count := l.before raw l.cells
  let validator := fun i => (TypedBatch.cellInput (owned i).placed).weight
  change (((((⟨l.team,l.calls,l.cells⟩ : CellDispatch.Frame).ownedRows m 0 l.cells).map
      (fun c => validator (l.before raw c))).prod : ℤ) : F) *
      ((List.range count).map (fun i => Merged.reportScalar (digits i) (claims i))).prod=_
  rw [owned_product l raw m validator owners,Int.cast_prod]
  have rng : List.range count=List.ofFn (fun i : Fin count => i.val) := by
    apply List.ext_getElem <;> simp
  rw [rng,List.map_ofFn,List.prod_ofFn,← Finset.prod_mul_distrib]
  rfl

/-- Exact host factors at the true memory returned by the supplemental splice.
The global owner words used here were written by the task producer and
survive the actual splice. -/
theorem hostFactor_after_splice (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Batch.Owned Orig)
    (supplied : ℕ → List Bool) (digits : ℕ → ℕ) (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool)
    (pub : Arg → Word w) (m : Memory w) (published : readings m=l.published raw)
    (apart : MetaOutside l (l.before raw l.cells) owned) {n : ℕ}
    (ready : Cells.Prepared (inputs l raw owned supplied digits claims) pub
      (Batch.written m (fun j => (owned j).cell) (l.before raw l.cells)) n) :
    let after := Batch.written m (fun j => (owned j).cell) (l.before raw l.cells)
    (inputs l raw owned supplied digits claims).hostFactor pub after =
      ∏ i : Fin (l.before raw l.cells), ((TypedBatch.cellInput (owned i.val).placed).weight : F) *
        Merged.reportScalar (digits i.val) (claims i.val) := by
  intro after
  apply hostFactor_rows
  · unfold CellDispatch.Frame.ofMemory
    rw [show (pub 0).val=l.frame from ready.pointer]
    congr 1
    · exact ready.fields.outer.1
    · exact ready.fields.outer.2.2.1
    · exact ready.fields.outer.2.2.2.1
  · intro c hc
    have kept := Batch.preserve m (fun j => (owned j).cell) (i:=0) (Nat.zero_le (l.before raw l.cells))
      (l.call c) (fun j _ hj => ((apart j hj).2.2 c hc).2)
    change readings after (l.call c)=_
    rw [show readings after (l.call c)=readings m (l.call c) from congrArg Fin.val kept,published]
    exact l.published_owner raw ready.room hc

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorOwnedContinuation
section
/-! # The true padding branch of the finite-field continuation

After the owned groups have returned, the four physical tests and writers
continue to the report choices and private calls exactly when the padded
ends have their required values. A failed test contributes the empty sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open VPVNP.BurstRAM RoutingISA TeamContraction BorderVNP.Cube
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] {w dim b h K s : ℕ}
variable (pub : Arg → Word w) (N : ℕ) (bank : Bank w) (mem : Memory w)

/-- The actual instructions following the cube's owned-group table in the assembled branch. -/
def codeFor (tasks : Code) : Code := .seq OpenSuffix.code (.seq tasks privateReturns)

section
variable (codec : Cells.Codec) (tasks : Code)
local notation "clib" => Cells.library F codec
local notation "cret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) clib fuel

/-- Reassociate the actual assembled code at its two native boundaries,
preserving the charged physical histories and all fetched scalar factors. -/
theorem at_owned_stage (table : TableEntry dim b h K s → F) (ticks burst clock : ℕ) :
    boundedWeight pub clib cret fuel (.seq (openCells table) (.seq tasks privateReturns)) bank mem ticks burst clock =
    boundedWeight pub clib cret fuel (.seq (CubeDeck.install table) (.seq (TeamRows.ownedGroups dim b h K s) (codeFor tasks))) bank mem ticks burst clock :=
  (reassociate_boundedWeight pub clib cret fuel [CubeDeck.install table,TeamRows.ownedGroups dim b h K s]
    OpenSuffix.code (.seq tasks privateReturns) bank mem ticks burst clock).symm

variable (H : OpenSuffix.Inputs) (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
variable (ticks burst clock : ℕ)
local notation "valid" => Padding.Layout.Valid (Padding.Layout.fromFrame (Fin.val (pub 0)) (readings mem)) (readings mem)
local notation "testCost" => OpenSuffix.Inputs.cost H (Fin.val (pub 0)) (readings mem)
local notation "Prefix" => Evaluator.BoundedReturns OpenSuffix.code pub mac bank mem ticks burst clock

include ready in
/-- A rejected padding assignment has exactly zero field contribution at every
native resource allowance. -/
theorem rejected_stage (fail : ¬valid) :
    boundedWeight pub clib cret fuel (codeFor tasks) bank mem ticks burst clock=0 := by
  have no (x : Prefix) : False := fail (((OpenSuffix.run H ready).sound x.val.property).1)
  exact (boundedWeight_seq pub clib OpenSuffix.code (.seq tasks privateReturns) bank mem ticks burst clock cret fuel).trans
    (Finset.sum_eq_zero fun x _ => (no x).elim)

include ready in
/-- On valid padded ends the native public suffix has exactly one returning
history, and the report program starts from its true bank and final RAM with
the exact residual clock. -/
theorem passing_stage (pass : valid) (fits : testCost ≤ ticks) :
    ∃ z : Evaluator.Returns OpenSuffix.code pub mac bank mem,
      readings z.val.2.2=H.image (pub 0).val (readings mem) ∧ traceCost z.val.1 ≤ testCost ∧
      boundedWeight pub clib cret fuel (codeFor tasks) bank mem ticks burst clock =
        boundedWeight pub clib cret fuel (.seq tasks privateReturns) z.val.2.1 z.val.2.2
          (ticks-traceCost z.val.1) burst clock := by
  have test : TestRun pub mac OpenSuffix.code bank mem testCost valid (fun z => z.mem=H.image (pub 0).val (readings mem)) := OpenSuffix.run H ready
  obtain ⟨es,t,mt,run,cost,result⟩ := test.complete pass
  let z : Evaluator.Returns OpenSuffix.code pub mac bank mem := ⟨⟨es,t,mt⟩,run⟩
  have unsigned : OpenSuffix.code.unsigned=true := by decide
  have det : OpenSuffix.code.deterministic=true := by decide
  have cap : Within ticks burst clock es := ⟨cost.trans fits,fun e he => (run.deterministic_extra det e he).le.trans (Nat.zero_le _),
    fun e he => by rw [(run.unsigned_events unsigned e he).1]; exact Nat.zero_le _⟩
  let p : Prefix := ⟨z,cap⟩
  have only (x : Prefix) : x=p := by
    obtain ⟨as,regs,ram⟩ := x.val.property.unique_of_deterministic det run
    exact Subtype.ext (Subtype.ext (Prod.ext as (Prod.ext regs ram)))
  refine ⟨z,result,cost,?_⟩
  let := Fintype.ofFinite Prefix
  rw [codeFor,boundedWeight_seq,Finset.sum_eq_single p]
  · change weight pub clib cret fuel OpenSuffix.code bank es * _ = _
    rw [weight_native pub clib cret fuel run (OpenSuffix.code.nativeOnly_of_unsigned unsigned),one_mul]
  · intro x _ ne
    exact (ne (only x)).elim
  · intro out; exact (out (Finset.mem_univ _)).elim

end

/-- The actual instructions following the cube's owned-group table in the assembled branch. -/
def code : Code := .seq OpenSuffix.code (.seq prepareTasks privateReturns)

section
variable (codec : Cells.Codec)
local notation "clib" => Cells.library F codec
local notation "cret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) clib fuel

/-- Reassociate the actual assembled code at its two native boundaries,
preserving the charged physical histories and all fetched scalar factors. -/
theorem at_owned_for (table : TableEntry dim b h K s → F) (ticks burst clock : ℕ) :
    boundedWeight pub clib cret fuel (.seq (openCells table) (.seq prepareTasks privateReturns)) bank mem ticks burst clock =
    boundedWeight pub clib cret fuel (.seq (CubeDeck.install table) (.seq (TeamRows.ownedGroups dim b h K s) code)) bank mem ticks burst clock :=
  at_owned_stage pub N bank mem codec prepareTasks table ticks burst clock

variable (H : OpenSuffix.Inputs) (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
variable (ticks burst clock : ℕ)
local notation "valid" => Padding.Layout.Valid (Padding.Layout.fromFrame (Fin.val (pub 0)) (readings mem)) (readings mem)
local notation "testCost" => OpenSuffix.Inputs.cost H (Fin.val (pub 0)) (readings mem)
local notation "Prefix" => Evaluator.BoundedReturns OpenSuffix.code pub mac bank mem ticks burst clock

include ready in
/-- A rejected padding assignment has exactly zero field contribution at every
native resource allowance. -/
theorem rejected_for (fail : ¬valid) :
    boundedWeight pub clib cret fuel code bank mem ticks burst clock=0 :=
  rejected_stage (F:=F) pub N bank mem codec prepareTasks H ready ticks burst clock fail

include ready in
/-- On valid padded ends the native public suffix has exactly one returning
history, and the report program starts from its true bank and final RAM with
the exact residual clock. -/
theorem passing_for (pass : valid) (fits : testCost ≤ ticks) :
    ∃ z : Evaluator.Returns OpenSuffix.code pub mac bank mem,
      readings z.val.2.2=H.image (pub 0).val (readings mem) ∧ traceCost z.val.1 ≤ testCost ∧
      boundedWeight pub clib cret fuel code bank mem ticks burst clock =
        boundedWeight pub clib cret fuel (.seq prepareTasks privateReturns) z.val.2.1 z.val.2.2
          (ticks-traceCost z.val.1) burst clock :=
  passing_stage (F:=F) pub N bank mem codec prepareTasks H ready ticks burst clock pass fits
end

local notation "clib" => Cells.library F
local notation "cret" => Cells.terminals F
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) clib fuel

/-- Reassociate the actual assembled code at its two native boundaries,
preserving the charged physical histories and all fetched scalar factors. -/
theorem at_owned (table : TableEntry dim b h K s → F) (ticks burst clock : ℕ) :
    boundedWeight pub clib cret fuel (.seq (openCells table) (.seq prepareTasks privateReturns)) bank mem ticks burst clock =
    boundedWeight pub clib cret fuel (.seq (CubeDeck.install table) (.seq (TeamRows.ownedGroups dim b h K s) code)) bank mem ticks burst clock :=
  at_owned_for pub N bank mem .dense table ticks burst clock

variable (H : OpenSuffix.Inputs) (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
variable (ticks burst clock : ℕ)
local notation "valid" => Padding.Layout.Valid (Padding.Layout.fromFrame (Fin.val (pub 0)) (readings mem)) (readings mem)
local notation "testCost" => OpenSuffix.Inputs.cost H (Fin.val (pub 0)) (readings mem)
local notation "Prefix" => Evaluator.BoundedReturns OpenSuffix.code pub mac bank mem ticks burst clock

include ready in
/-- A rejected padding assignment has exactly zero field contribution at every
native resource allowance. -/
theorem rejected (fail : ¬valid) :
    boundedWeight pub clib cret fuel code bank mem ticks burst clock=0 :=
  rejected_for (F:=F) pub N bank mem .dense H ready ticks burst clock fail

include ready in
/-- On valid padded ends the native public suffix has exactly one returning
history, and the report program starts from its true bank and final RAM with
the exact residual clock. -/
theorem passing (pass : valid) (fits : testCost ≤ ticks) :
    ∃ z : Evaluator.Returns OpenSuffix.code pub mac bank mem,
      readings z.val.2.2=H.image (pub 0).val (readings mem) ∧ traceCost z.val.1 ≤ testCost ∧
      boundedWeight pub clib cret fuel code bank mem ticks burst clock =
        boundedWeight pub clib cret fuel (.seq prepareTasks privateReturns) z.val.2.1 z.val.2.2
          (ticks-traceCost z.val.1) burst clock :=
  passing_for (F:=F) pub N bank mem .dense H ready ticks burst clock pass fits

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorOwnedFactors
section
/-! # The local evaluation of a genuinely returned owned-group assignment

At a passing physical padding assignment, the four public opening stages
have one exact RAM endpoint. The remaining native paths are indexed by the
field-label reports of its owned cells. At that endpoint the source cube
entries are those of the original assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube CellPacket.Supplement
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] {w n b h K s : ℕ}
variable (pub : Arg → Word w) (N : ℕ) (bank : Bank w) (mem : Memory w)
variable (H : OpenSuffix.Inputs) (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
variable (a : CubeArena.Layout) (reserved : DiagonalTallyAllocation.BeforeTasks) (deckEnd : ℕ)
variable (Y : CubePacket.Inputs n b h K s F) (original : CubePacket.Prepared Y pub mem)
variable (report : Reports.Layout) (rows : List Reports.Row) (tasks : TypedTaskBuilder.Layout)
variable (supp : ℕ → Batch.Cell) (count controls : ℕ)
variable (openPlace : OpenSuffix.Placement H a reserved (pub 0).val (readings mem))
variable (writePlace : TaskReadback.Placement pub Y report rows tasks supp count a.header.packetBase a.cellBank a.stop deckEnd)
variable (gap : deckEnd ≤ reserved.start)
variable (source : ∀ out : Memory w, readings out=H.image (pub 0).val (readings mem) →
  TaskReadback.Setup pub out report rows tasks supp count controls)
variable (fieldCount : report.scalars=Fintype.card F)

section
variable (codec : Cells.Codec)
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "Values" => TaskReadback.Matrices F (Reports.Layout.digits report) rows

include ready original openPlace writePlace gap source fieldCount in
/-- Full finite-field multiplier after the owned row program, on its real
passing memory, with the two true charges subtracted from the overall clock. -/
theorem passing_factors_for (ticks burst clock : ℕ)
    (padding : (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem))
    (time : H.cost (pub 0).val (readings mem) ≤ ticks)
    (wide : 2*Fintype.card F<w) (privateRoom : 2*Fintype.card F<fuel)
    (oneWord : 1 ≤ TeamScales.width N (1/2)) (wordCap : TeamScales.width N (1/2) ≤ burst)
    (choiceCap : N^25 ≤ clock) :
    ∃ z : Evaluator.Returns OpenSuffix.code pub mac bank mem,
      ∃ E : Values ≃ Evaluator.Returns prepareTasks pub mac z.val.2.1 z.val.2.2,
      readings z.val.2.2=H.image (pub 0).val (readings mem) ∧
      (∀ c : Values, ∀ i : Fin rows.length,
        ((Reports.rebit rows ((E c).val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=
          FiniteScalarRounds.stream F (c i)) ∧
      ∀ X : Values → Cells.Inputs F, (∀ c : Values, let out := E c
        Cells.Prepared (X c) pub out.val.2.2 N codec ∧ CubePacket.Sources Y (X c).layout ∧
        traceCost z.val.1+traceCost out.val.1+(X c).validatorCost pub out.val.2.2+(X c).scalarCost+Y.cost ≤ ticks) →
      boundedWeight pub lib ret fuel code bank mem ticks burst clock =
        (∑ c : Values, (X c).hostFactor pub (E c).val.2.2) * ∏ i, Y.scalar i := by
  obtain ⟨z,image,_,suffix⟩ := passing_for (F:=F) pub N bank mem codec H ready ticks burst clock padding time
  have held := original.transfer Y (OpenSuffix.placed_words H a reserved deckEnd Y ready openPlace z.property
    writePlace.ordered.1 writePlace.ordered.2.2.2 gap writePlace.operands)
  obtain ⟨E,bits,factors⟩ := TaskReadback.report_factors_for pub z.val.2.1 z.val.2.2 N Y report rows tasks supp count controls
    (source _ image) writePlace held fieldCount codec (ticks-traceCost z.val.1) burst clock wide privateRoom oneWord wordCap choiceCap
  refine ⟨z,E,image,bits,fun X checked => suffix.trans (factors X ?_)⟩
  intro c
  obtain ⟨cell,locations,clockRoom⟩ := checked c
  exact ⟨cell,locations,by omega⟩

end

local notation "lib" => Cells.library F
local notation "ret" => Cells.terminals F
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "Values" => TaskReadback.Matrices F (Reports.Layout.digits report) rows

include ready original openPlace writePlace gap source fieldCount in
/-- Full finite-field multiplier after the owned row program, on its real
passing memory, with the two true charges subtracted from the overall clock. -/
theorem passing_factors (ticks burst clock : ℕ)
    (padding : (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem))
    (time : H.cost (pub 0).val (readings mem) ≤ ticks)
    (wide : 2*Fintype.card F<w) (privateRoom : 2*Fintype.card F<fuel)
    (oneWord : 1 ≤ TeamScales.width N (1/2)) (wordCap : TeamScales.width N (1/2) ≤ burst)
    (choiceCap : N^25 ≤ clock) :
    ∃ z : Evaluator.Returns OpenSuffix.code pub mac bank mem,
      ∃ E : Values ≃ Evaluator.Returns prepareTasks pub mac z.val.2.1 z.val.2.2,
      readings z.val.2.2=H.image (pub 0).val (readings mem) ∧
      (∀ c : Values, ∀ i : Fin rows.length,
        ((Reports.rebit rows ((E c).val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=
          FiniteScalarRounds.stream F (c i)) ∧
      ∀ X : Values → Cells.Inputs F, (∀ c : Values, let out := E c
        Cells.Prepared (X c) pub out.val.2.2 N ∧ CubePacket.Sources Y (X c).layout ∧
        traceCost z.val.1+traceCost out.val.1+(X c).validatorCost pub out.val.2.2+(X c).scalarCost+Y.cost ≤ ticks) →
      boundedWeight pub lib ret fuel code bank mem ticks burst clock =
        (∑ c : Values, (X c).hostFactor pub (E c).val.2.2) * ∏ i, Y.scalar i :=
  passing_factors_for pub N bank mem H ready a reserved deckEnd Y original report rows tasks supp count controls
    openPlace writePlace gap source fieldCount .dense ticks burst clock padding time wide privateRoom oneWord wordCap choiceCap

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorOwnedProduct
section
/-! # All-team field value at the received routing words

The complete native installer and owned-group histories have weight one.
Reindexing their bounded chronological tuples by the distributed assignment
dictionary leaves the product of the actual continuations. Each continuation
starts at its own reached memory and spends its own remaining ticks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open VPVNP.BurstRAM RoutingISA TeamContraction BorderVNP.Cube
open scoped BigOperators Classical
open private owned_native from OAI.Fused.W0008

variable {n b h K s w : ℕ} {F : Type*} [Field F] [Fintype F]
variable (table : TableEntry n b h K s → F) (N : ℕ)

local notation "lib" => Cells.library F
local notation "ret" => Cells.terminals F
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "head" => CubeTriple.installGroups table
local notation "whole" => Code.seq (openCells table) (Code.seq prepareTasks privateReturns)

omit [Field F] in
/-- The constant deck installation and the actual owned-group scan contain
only ordinary native instructions, including the true local assignment guesses. -/
theorem installGroups_nativeOnly : (head).nativeOnly=true := by
  have fixed := (CubeDeck.install table).nativeOnly_of_unsigned (CubeConstants.install_unsigned (CubeDeck.entry table)).1
  exact Bool.and_eq_true_iff.mpr ⟨fixed,owned_native n b h K s⟩

section Codec

variable (codec : Cells.Codec)
local notation "clib" => Cells.library F codec
local notation "cret" => Cells.terminals F codec
local notation "cmac" => TeamSiteEvents.macros (w:=w) clib fuel

section Preparation

variable (prep : Code)
local notation "assembled" => Code.seq (openCells table) (Code.seq prep privateReturns)
local notation "continuation" => codeFor prep

/-- The local bounded word-program sum over genuine installer and group returns
with the residual native budget. -/
theorem group_sum_stage (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (ticks burst clock : ℕ) :
    letI := Fintype.ofFinite (Evaluator.BoundedReturns head pub cmac bank mem ticks burst clock)
    boundedWeight pub clib cret fuel assembled bank mem ticks burst clock =
      ∑ p : Evaluator.BoundedReturns head pub cmac bank mem ticks burst clock,
        boundedWeight pub clib cret fuel continuation p.val.val.2.1 p.val.val.2.2 (ticks-traceCost p.val.val.1) burst clock := by
  apply (at_owned_stage pub N bank mem codec prep table ticks burst clock).trans
  apply (reassociate_boundedWeight pub clib cret fuel [CubeDeck.install table] (TeamRows.ownedGroups n b h K s)
    continuation bank mem ticks burst clock).trans
  apply (boundedWeight_seq pub clib head continuation bank mem ticks burst clock cret fuel).trans
  apply Finset.sum_congr rfl
  intro x _
  rw [weight_native pub clib cret fuel x.val.property (installGroups_nativeOnly table),one_mul]

variable {Team I : Type*} [Fintype Team] [Fintype I]
variable (pub : Team → Arg → Word w) (bank : Team → Bank w) (mem : Team → Memory w)
variable (ticks : Team → ℕ) (burst clock : ℕ)

local notation "CodecHist" => (fun t => Evaluator.Returns head (pub t) cmac (bank t) (mem t))
local notation "CodecBounded" => (fun t => Evaluator.BoundedReturns head (pub t) cmac (bank t) (mem t) (ticks t) burst clock)

/-- The distributed private assignment dictionary exhausts the product of
native team histories at the actual received routing words. The cutoffs are
checked on every distributed assignment and retained on every continuation. -/
theorem routed_product_stage (dictionary : I ≃ ((t : Team) → CodecHist t))
    (time : ∀ i t, traceCost (dictionary i t).val.1 ≤ ticks t) (choose : 1 ≤ clock) :
    (∏ t, boundedWeight (pub t) clib cret fuel assembled (bank t) (mem t) (ticks t) burst clock) =
      ∑ i : I, ∏ t, let p := dictionary i t
        boundedWeight (pub t) clib cret fuel continuation p.val.2.1 p.val.2.2 (ticks t-traceCost p.val.1) burst clock := by
  let (t : Team) := Fintype.ofFinite (CodecBounded t)
  let checked (i : I) (t : Team) : CodecBounded t := ⟨dictionary i t,
    ((dictionary i t).property.nativeOnly_limits (installGroups_nativeOnly table)).mono (time i t) (Nat.zero_le _) choose⟩
  let E : I ≃ ((t : Team) → CodecBounded t) := Equiv.ofBijective checked (by
    constructor
    · intro i j h
      exact dictionary.injective (funext fun t => congrArg Subtype.val (congrFun h t))
    · intro x
      obtain ⟨i,hi⟩ := dictionary.surjective (fun t => (x t).val)
      exact ⟨i,funext fun t => Subtype.ext (congrFun hi t)⟩)
  let value (t : Team) (p : CodecBounded t) := boundedWeight (pub t) clib cret fuel continuation p.val.val.2.1 p.val.val.2.2
    (ticks t-traceCost p.val.val.1) burst clock
  calc
    _ = ∏ t, ∑ p : CodecBounded t, value t p := Finset.prod_congr rfl (fun t _ => group_sum_stage table N codec prep (pub t) (bank t) (mem t) (ticks t) burst clock)
    _ = ∑ z : (t : Team) → CodecBounded t, ∏ t, value t (z t) := Fintype.prod_sum value
    _ = _ := (E.sum_comp (fun z => ∏ t, value t (z t))).symm

end Preparation

/-- The local bounded word-program sum over genuine installer and group returns
with the residual native budget. -/
theorem group_sum_for (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (ticks burst clock : ℕ) :
    letI := Fintype.ofFinite (Evaluator.BoundedReturns head pub cmac bank mem ticks burst clock)
    boundedWeight pub clib cret fuel whole bank mem ticks burst clock =
      ∑ p : Evaluator.BoundedReturns head pub cmac bank mem ticks burst clock,
        boundedWeight pub clib cret fuel code p.val.val.2.1 p.val.val.2.2 (ticks-traceCost p.val.val.1) burst clock :=
  group_sum_stage table N codec prepareTasks pub bank mem ticks burst clock

variable {Team I : Type*} [Fintype Team] [Fintype I]
variable (pub : Team → Arg → Word w) (bank : Team → Bank w) (mem : Team → Memory w)
variable (ticks : Team → ℕ) (burst clock : ℕ)

local notation "CodecHist" => (fun t => Evaluator.Returns head (pub t) cmac (bank t) (mem t))
local notation "CodecBounded" => (fun t => Evaluator.BoundedReturns head (pub t) cmac (bank t) (mem t) (ticks t) burst clock)

/-- The distributed private assignment dictionary exhausts the product of
native team histories at the actual received routing words. The cutoffs are
checked on every distributed assignment and retained on every continuation. -/
theorem routed_product_for (dictionary : I ≃ ((t : Team) → CodecHist t))
    (time : ∀ i t, traceCost (dictionary i t).val.1 ≤ ticks t) (choose : 1 ≤ clock) :
    (∏ t, boundedWeight (pub t) clib cret fuel whole (bank t) (mem t) (ticks t) burst clock) =
      ∑ i : I, ∏ t, let p := dictionary i t
        boundedWeight (pub t) clib cret fuel code p.val.2.1 p.val.2.2 (ticks t-traceCost p.val.1) burst clock :=
  routed_product_stage table N codec prepareTasks pub bank mem ticks burst clock dictionary time choose

end Codec

/-- The local bounded word-program sum over genuine installer and group returns
with the residual native budget. -/
theorem group_sum (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (ticks burst clock : ℕ) :
    letI := Fintype.ofFinite (Evaluator.BoundedReturns head pub mac bank mem ticks burst clock)
    boundedWeight pub lib ret fuel whole bank mem ticks burst clock =
      ∑ p : Evaluator.BoundedReturns head pub mac bank mem ticks burst clock,
        boundedWeight pub lib ret fuel code p.val.val.2.1 p.val.val.2.2 (ticks-traceCost p.val.val.1) burst clock :=
  group_sum_for table N .dense pub bank mem ticks burst clock

variable {Team I : Type*} [Fintype Team] [Fintype I]
variable (pub : Team → Arg → Word w) (bank : Team → Bank w) (mem : Team → Memory w)
variable (ticks : Team → ℕ) (burst clock : ℕ)

local notation "Hist" => (fun t => Evaluator.Returns head (pub t) mac (bank t) (mem t))
local notation "Bounded" => (fun t => Evaluator.BoundedReturns head (pub t) mac (bank t) (mem t) (ticks t) burst clock)

/-- The distributed private assignment dictionary exhausts the product of
native team histories at the actual received routing words. The cutoffs are
checked on every distributed assignment and retained on every continuation. -/
theorem routed_product (dictionary : I ≃ ((t : Team) → Hist t))
    (time : ∀ i t, traceCost (dictionary i t).val.1 ≤ ticks t) (choose : 1 ≤ clock) :
    (∏ t, boundedWeight (pub t) lib ret fuel whole (bank t) (mem t) (ticks t) burst clock) =
      ∑ i : I, ∏ t, let p := dictionary i t
        boundedWeight (pub t) lib ret fuel code p.val.2.1 p.val.2.2 (ticks t-traceCost p.val.1) burst clock :=
  routed_product_for table N .dense pub bank mem ticks burst clock dictionary time choose

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPublicFiber
section
/-! # Accepted transmissions over a fixed common broadcast

Fixing the declaration and the complete selector-bearing shared rows leaves
exactly the native private packet choices. The words in this fiber record
each team's private bits in physical chronological order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube Cube.Physical Cube.Scatter Cube.Scatter.Assignment
open Physical.NativeAssignments FiniteEvaluator
open scoped Classical BigOperators

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)

local notation "owners" => V.owners R
local notation "obs" => Assignment.Routed.encode owners (Prod.fst raw)
local notation "sel" => Sigma.fst (Prod.fst raw)
local notation "axis" => chosen L.bitWidth L.supply sel
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply sel axis (owners sel)

/-- Checked public words whose declaration and shared lists are precisely
the observed transmission. Their private lists are unconstrained except
for the real decoder's length checks. -/
abbrev PublicFiber := {z : V.Public R // z.val.declaration=(obs).declaration ∧ z.val.shared=(obs).shared}

private theorem shared_eq (f : CubeTriple.Fiber raw.1.2) :
    (Assignment.Routed.encode owners (V.withPrivate R raw f).1).shared=(obs).shared := by
  funext p
  change commonSelectors sel axis p ++ ((enc f.val).1 p).val =
    commonSelectors sel axis p ++ ((enc raw.1.2).1 p).val
  rw [f.property]

/-- The observed packet fiber emits a checked triple of declaration, shared
lists and team-private lists. -/
noncomputable def publicOnFiber (f : CubeTriple.Fiber raw.1.2) : V.PublicFiber R raw :=
  ⟨(Assignment.Routed.wordsEquiv owners L.bitWidth L.supply) (V.withPrivate R raw f).1,
    rfl,V.shared_eq R raw f⟩

/-- Every checked choice of chronological team words over the observed
declaration and common lists decodes to exactly one actual private assignment. -/
noncomputable def publicFiberEquiv : CubeTriple.Fiber raw.1.2 ≃ V.PublicFiber R raw := by
  apply Equiv.ofBijective (V.publicOnFiber R raw)
  constructor
  · intro f g h
    have eq : (V.withPrivate R raw f).1 = (V.withPrivate R raw g).1 :=
      (Assignment.Routed.wordsEquiv owners L.bitWidth L.supply).injective (congrArg Subtype.val h)
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj eq).2)
  · rintro ⟨⟨⟨decl,common,tapes⟩,accepted⟩,hd,hc⟩
    change decl=(obs).declaration at hd
    change common=(obs).shared at hc
    subst decl
    subst common
    let a := Assignment.Routed.physicalShared owners raw.1
    let privateWords : TeamPrivateWords L.bitWidth L.supply sel axis (owners sel) :=
      fun t => ⟨tapes t,accepted.sizes a (Assignment.Routed.encode_shared owners raw.1).symm t⟩
    let f := (enc).symm ((enc raw.1.2).1,privateWords)
    have hf : enc f=((enc raw.1.2).1,privateWords) := (enc).apply_symm_apply _
    let choice : CubeTriple.Fiber raw.1.2 := ⟨f,by simpa only using (congrArg Prod.fst hf)⟩
    refine ⟨choice,Subtype.ext (Subtype.ext (Assignment.Routed.Words.ext rfl (V.shared_eq R raw choice) ?_))⟩
    funext t
    change ((enc f).2 t).val=tapes t
    rw [hf]

/-- Decoding each accepted word fiber returns the same selectors and
the actual underlying distributed choices of its inverse. -/
theorem readPublic_fiber (f : CubeTriple.Fiber raw.1.2) :
    V.readPublic R (V.publicFiberEquiv R raw f).val=(V.withPrivate R raw f).1 :=
  (Assignment.Routed.wordsEquiv owners L.bitWidth L.supply).symm_apply_apply _

/-- An exact finite reindexing for the private work of one fixed routed
broadcast, including when a private list has length zero. -/
theorem sum_publicFiber [Fintype (CubeTriple.Fiber raw.1.2)] [Fintype (V.PublicFiber R raw)]
    (work : CubeTriple.Fiber raw.1.2 → F) :
    ∑ f, work f=∑ z, work ((V.publicFiberEquiv R raw).symm z) :=
  Fintype.sum_equiv (V.publicFiberEquiv R raw) _ _ fun _ => by rw [Equiv.symm_apply_apply]

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedPublicEntries
section
/-! # The scalar deck read by each team of a checked public word

On the true fragment-inclusive arena the local cube lookup returns one field
entry for each vertex that the reconstructed selectors assign to this team.
These are the same factors as the checked public word uses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube Cube.Physical Cube.Scatter Cube.Scatter.Assignment
open FiniteEvaluator CubeVisits RoutingISA VPVNP.BurstRAM
open scoped Classical BigOperators

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (u : Fin (R+1))
  (header profile cells cables maxRows stride : ℕ)
  (entry : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F) (params : SignedTaskArena.Parameters)
local notation "ar" => planArena L R header profile cells cables maxRows stride
local notation "sa" => signedPlanArena L R header profile cells cables maxRows stride entry params
local notation "base" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header ar)
local notation "Y" => V.signedInputs R raw u header profile cells cables maxRows stride entry params

/-- The published scalar-return slots agree term by term with the cube table
of the recovered packet word, including for zero entries. -/
theorem signed_public_entries (fixed : ∀ p, L.table p=entry) :
    (∏ i, (Y).scalar i) = ∏ j : Fin (V.teamPairs R raw u).length,
      selected entry (FieldSiteDirectory.cubeInputs L (V.owners R) raw.1) ((V.teamPairs R raw u).get j) := by
  let frame := (sa).lookupFrame (V.teamPairs R raw u).length
  refine (V.cubeInputs_product R raw u base frame rfl entry (ar).stop (sa).after.ids fixed).trans ?_
  apply Finset.prod_congr rfl
  intro j _
  unfold teamEntry
  rw [fixed]
  rfl

/-- On a passing branch, the physically indexed cube scalar factor and
the owned host-cell factors are precisely the checked public team value. -/
theorem ownedPublicValue_signed (fixed : ∀ p, L.table p=entry) (bank : Ports bits)
    (z : V.Public R) (decoded : V.readPublic R z=raw.1) :
    V.ownedPublicValue R entry bank z u =
      (∏ c : {c : L.Cell // V.cellOwner R z c=u},
        ∑ g, S.rawCell L V.siteID (V.owners R) bank raw.1 c.val g) * ∏ i, (Y).scalar i := by
  let host (q : Physical.NativeAssignments.Routed (b:=L.bitWidth) (s:=L.supply) (V.owners R)) :=
    ∏ c : {c : L.Cell // V.cellOwner R z c=u}, ∑ g, S.rawCell L V.siteID (V.owners R) bank q c.val g
  let vertex (q : Physical.NativeAssignments.Routed (b:=L.bitWidth) (s:=L.supply) (V.owners R)) :=
    let visits := teamList (chosen L.bitWidth L.supply q.1) L.blocks (V.owners R q.1) u
    ∏ j : Fin visits.length, selected entry (FieldSiteDirectory.cubeInputs L (V.owners R) q) (visits.get j)
  refine (congrArg (fun q => host q*vertex q) decoded).trans ?_
  exact congrArg (host raw.1 * ·) (V.signed_public_entries R raw u header profile cells cables maxRows stride entry params fixed).symm

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalReceivedTerms
section
/-! # Group the finite-field routed terms by their actual received shared lists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube Cube.Physical Cube.Scatter.Assignment
open scoped BigOperators Classical
set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ)

/-- The two real transmission outputs visible to every successful joint
run before the independent private team choices are made. -/
def receivedWords (z : V.Public R) :
    LengthDeclaration L.dimension L.alphabet × (Symbols L.alphabet → List Bool) :=
  (z.val.declaration,z.val.shared)

/-- Exactly the declarations and full shared word arrays produced by
the genuine routed assignments of this selected terminal network. -/
abbrev Received := Set.range (V.receivedWords R)

/-- The received public class of one full checked native word. -/
def receive (z : V.Public R) : V.Received R := ⟨V.receivedWords R z,z,rfl⟩

private theorem receive_surjective : Function.Surjective (V.receive R) := fun z =>
  ⟨z.property.choose,Subtype.ext z.property.choose_spec⟩

/-- Choose one routed assignment merely to name this fiber. Its original
private work bank and private team words do not affect the fiber. -/
noncomputable def receivedRaw (a : V.Received R) : V.Raw R :=
  (V.readPublic R a.property.choose,fun _ _ => false)

/-- Full accepted words yielding a specified received class are precisely
the private fiber used by the actual owned-group traversal. -/
noncomputable def receivedFiberEquiv (a : V.Received R) :
    {z : V.Public R // V.receive R z = a} ≃ V.PublicFiber R (V.receivedRaw R a) := by
  let z := a.property.choose
  have encoded : Routed.encode (V.owners R) (V.readPublic R z) = z.val :=
    congrArg Subtype.val ((Routed.wordsEquiv (V.owners R) L.bitWidth L.supply).apply_symm_apply z)
  have seen : V.receivedWords R z=a.val := a.property.choose_spec
  refine Equiv.subtypeEquivRight fun b => ?_
  change V.receive R b=a ↔ b.val.declaration=(Routed.encode (V.owners R) (V.readPublic R z)).declaration ∧
    b.val.shared=(Routed.encode (V.owners R) (V.readPublic R z)).shared
  rw [encoded,Subtype.ext_iff,←seen,Prod.ext_iff]
  rfl

/-- Genuine private words over a shared transmission are counted once
each. This fiber may contain many positive, negative, or zero contributions. -/
theorem value_by_received (bank : Ports bits) :
    letI : Fintype (V.Public R) := Fintype.ofEquiv _ (Routed.wordsEquiv (V.owners R) L.bitWidth L.supply)
    letI : Finite (V.Received R) := Finite.of_surjective _ (V.receive_surjective R)
    letI : Fintype (V.Received R) := Fintype.ofFinite _
    (∑ z : V.Public R, V.publicValue R bank z) =
      ∑ a : V.Received R, ∑ z : V.PublicFiber R (V.receivedRaw R a), V.publicValue R bank z.val := by
  let : Fintype (V.Public R) := Fintype.ofEquiv _ (Routed.wordsEquiv (V.owners R) L.bitWidth L.supply)
  let : Finite (V.Received R) := Finite.of_surjective _ (V.receive_surjective R)
  let : Fintype (V.Received R) := Fintype.ofFinite _
  refine (Fintype.sum_fiberwise (V.receive R) (V.publicValue R bank)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro a _
  exact Fintype.sum_equiv (V.receivedFiberEquiv R a) _ _ (fun _ => rfl)

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end
