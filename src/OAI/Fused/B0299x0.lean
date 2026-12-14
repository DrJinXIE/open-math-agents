-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0212
import OAI.Fused.B0282x1b
import OAI.Fused.B0255x0
import OAI.Fused.B0192x0

-- SOURCE OAI.Computability.BorderVNP.CubePhysicalRoutedTallies
section
/-! # Parameter rows by current physical owner and cube lookup rows by actual table ID

The binary use slots of the substituted polynomial are indexed by their original
batch. The same slots are processed in RAM by the present owner of their current
host cell. Summing the physical natural-number rows reindexes every slot once.
The scalar rows are already indexed by physical ownership in the mathematical tally.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries
open scoped BigOperators Classical

set_option synthInstance.maxSize 768

variable {n d blocks b h K s D B T H U : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
variable (tags : N.Tables (Entry (Fin H) (Fin U))) (x : Ports bits)
variable (pos : Packet n d blocks → TableEntry n b h K s → Fin U)
variable (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
variable (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
variable (a : Path N cell n d blocks b h K s)

/-- Current processor team that reads the use bit of one weighted unary occurrence. -/
def routedPowerOwner (i : PowerSlot (Fin T) (Fin H) B) : Fin T :=
  pathOwner label team a (.inl (words.site i))

/-- Increment of a natural parameter subtotal from this actual original power slot. -/
noncomputable def routedPower (i : PowerSlot (Fin T) (Fin H) B) (p : Fin H) : ℕ :=
  slotPower i (words.localUse (pathEdges slot a) (fun _ j => x j.val) i.1 i.2.1 i.2.2) p

/-- The owner's parameter subtotal is a natural sum over the occurrences in its
current host cells, including repeated powers with the same parameter and place. -/
noncomputable def routedParameterRow (t : Fin T) (p : Fin H) : ℕ :=
  ∑ i : {i : PowerSlot (Fin T) (Fin H) B // routedPowerOwner tags words label team a i = t},
    routedPower slot tags x words a i.val p

omit [Fintype Cell] in
/-- All parameter rows together recover the exponent of the original batch-indexed
tally. Several batches' powers at a given place can have the same physical owner. -/
theorem sum_routedParameterRow (p : Fin H) :
    (∑ t, routedParameterRow slot tags x words label team a t p) =
      (pathTally slot tags x pos words label team a).exponents p := by
  unfold routedParameterRow
  rw [Fintype.sum_fiberwise (routedPowerOwner tags words label team a) (fun i => routedPower slot tags x words a i p)]
  simp only [PowerSlot,Fintype.sum_prod_type,routedPower,slotPower,Finsupp.single_apply,
    pathTally,PowerWords.localTally,Diagonal.Tally.exponents,Diagonal.batchExponent,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : q = p
  · subst q; simp
  · simp [hq]

/-- ID of the selected scalar entry computed by the physical packet lookup, using
the actual selector, vertex, demand-end words and supply-edge assignment. -/
def pathPacketID (pv : Packet n d blocks × Vertex (n+1)) : Fin U :=
  pos pv.1 (Cube.Tally.packetEntry D b s (a.2.2.2.1 pv.1) pv.2 (a.2.2.1 pv.1) (a.2.2.2.2 pv.1))

omit [Fintype Cell] [DecidableEq Cell] in
/-- The packet contribution in a mathematical physical path uses exactly the ID
read by the native packet lookup, even when its field value is zero. -/
theorem pathExtra_eq_lookup (pv : Packet n d blocks × Vertex (n+1)) :
    pathExtra (Param := Fin H) pos a pv = gadget (pathPacketID pos a pv) := rfl

/-- Rewriting a sum over a routed owner fiber as a masked sum on the full
finite population preserves each occurrence, including ties in the owner map. -/
theorem sum_owner_fiber {A I : Type*} [Fintype A] [DecidableEq I]
    (owner : A → I) (t : I) (f : A → ℕ) :
    (∑ i : {i : A // owner i = t}, f i.val) = ∑ i, if owner i = t then f i else 0 := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => owner i = t)) (by simp) f,
    Finset.sum_filter]

/-- The owner of all original site factors placed in this actual host cell. -/
def pathCellOwner (c : Cell) : Fin T :=
  team (label c (chosen b s a.2.2.2.1))

/-- The original site-tag multiplicities in a single host cell, without the additional
cube factors. This is the count the cell macro verifies before the outer tally reads it. -/
noncomputable def pathCellCounts (c : Cell) (g : Fin U) : ℕ :=
  ∑ v : {v : N.Site // cell v = c},
    (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g

/-- The mathematical gadget row is the sum of the routed host-cell counts and one
actual lookup ID from each routed cube vertex. This formula includes field-zero entries. -/
theorem pathTally_counts_eq_cells_packets (t : Fin T) (g : Fin U) :
    (pathTally slot tags x pos words label team a).counts t g =
      (∑ c : {c : Cell // pathCellOwner label team a c = t}, pathCellCounts slot tags x a c.val g) +
      ∑ pv : {pv : Packet n d blocks × Vertex (n+1) // pathOwner label team a (.inr pv) = t},
        if pathPacketID pos a pv.val = g then 1 else 0 := by
  let siteCount (v : N.Site) := (counters (tags v (pathEdges slot a v) (fun p => x p.val))).2 g
  have sites : (∑ c : {c : Cell // pathCellOwner label team a c = t}, pathCellCounts slot tags x a c.val g) =
      ∑ v : N.Site, if pathCellOwner label team a (cell v) = t then siteCount v else 0 := by
    rw [sum_owner_fiber (pathCellOwner label team a) t (fun c => pathCellCounts slot tags x a c g),
      ←Fintype.sum_fiberwise cell (fun v => if pathCellOwner label team a (cell v) = t then siteCount v else 0)]
    apply Finset.sum_congr rfl
    intro c _
    have same (v : {v : N.Site // cell v = c}) : cell v.val = c := v.property
    by_cases hc : pathCellOwner label team a c = t
    · simp only [hc,ite_true,pathCellCounts,same,siteCount]
    · simp [hc,same]
  rw [sites,sum_owner_fiber (fun pv => pathOwner label team a (.inr pv)) t
    (fun pv => if pathPacketID pos a pv = g then 1 else 0)]
  simp only [pathTally,PowerWords.localTally]
  let W (v : N.Site ⊕ (Packet n d blocks × Vertex (n+1))) :=
    (counters (v.elim (fun z => tags z (pathEdges slot a z) (fun p => x p.val)) (pathExtra pos a))).2 g
  have forget (enum : Fintype {v // pathOwner label team a v = t}) :
      (∑ v ∈ @Finset.univ _ enum, W v.val) = ∑ v, if pathOwner label team a v = t then W v else 0 := by
    have eq := sum_owner_fiber (pathOwner label team a) t W
    exact (Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim enum _)) (fun _ _ => rfl)).trans eq
  refine (forget _).trans ?_
  rw [Fintype.sum_sum_type]
  apply congrArg₂ (·+·) rfl
  apply Finset.sum_congr rfl
  intro pv _
  simp [W,pathExtra_eq_lookup,gadget,Finsupp.single_apply]

/-- Natural rows used by the RAM subtotal broadcast: the original unary choices
grouped by their current owners, followed by all host and cube gadget counts. -/
noncomputable def physicalRow (t : Fin T) : Fin (H+U) → ℕ :=
  Fin.append (routedParameterRow slot tags x words label team a t)
    ((pathTally slot tags x pos words label team a).counts t)

omit [Fintype Cell] in
/-- The summed natural subtotal words from all physical teams are the parameter
exponents and scalar counts used by the residue entry computation. -/
theorem sum_physicalRow (j : Fin (H+U)) :
    (∑ t, physicalRow slot tags x pos words label team a t j) =
      ∑ t, DiagonalTallyRAM.tallyRow (pathTally slot tags x pos words label team a) t j := by
  refine Fin.addCases ?_ ?_ j
  · intro p
    simp only [physicalRow,Fin.append_left]
    exact (sum_routedParameterRow slot tags x pos words label team a p).trans
      (DiagonalTallyRAM.tallyRow_parameter _ _).symm
  · intro g
    simp only [physicalRow,Fin.append_right,DiagonalTallyRAM.tallyRow]

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeNumbering
section
/-! # Transport of the actual selected unary slots and scalar lookup positions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing
open scoped BigOperators Classical

variable {Team Param Gadget Team' Param' Gadget' : Type*}

/-- Number a passing pair of counter vectors. Failed local assignments keep
their rejection tag, even if the passing pair of counters would be zero. -/
noncomputable def numberEntry (param : Param ≃ Param') (scalar : Gadget ≃ Gadget') :
    Entry Param Gadget → Entry Param' Gadget' :=
  WithZero.recZeroCoe 0 fun z => passed (z.toAdd.1.mapDomain param) (z.toAdd.2.mapDomain scalar)

theorem counters_numberEntry (param : Param ≃ Param') (scalar : Gadget ≃ Gadget') (z : Entry Param Gadget) :
    counters (numberEntry param scalar z) =
      ((counters z).1.mapDomain param,(counters z).2.mapDomain scalar) := by
  induction z using WithZero.recZeroCoe with
  | zero => simp [numberEntry,counters]; rfl
  | coe z => rfl

theorem numberEntry_gadget (param : Param ≃ Param') (scalar : Gadget ≃ Gadget') (g : Gadget) :
    numberEntry param scalar (gadget g) = gadget (scalar g) := by
  change passed (Finsupp.mapDomain param 0) (Finsupp.mapDomain scalar (Finsupp.single g 1)) = _
  rw [Finsupp.mapDomain_zero,Finsupp.mapDomain_single]
  rfl

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}

/-- Original batch, grammar-label and binary-place numbering for the true
power occurrence. Its binary place is the one used by the native reader. -/
def numberSlot (team : Team ≃ Team') (param : Param ≃ Param') :
    PowerSlot Team Param b ≃ PowerSlot Team' Param' b :=
  team.prodCongr (param.prodCongr (Equiv.refl (Fin b)))

/-- Apply the grammar and scalar numberings independently to each stored site entry. -/
noncomputable def numberTables (param : Param ≃ Param') (scalar : Gadget ≃ Gadget')
    (tags : N.Tables (Entry Param Gadget)) : N.Tables (Entry Param' Gadget') :=
  fun v e x => numberEntry param scalar (tags v e x)

namespace PowerWords

variable [Fintype Team] [Fintype Team'] [Fintype Param] [Fintype Param']
    {tags : N.Tables (Entry Param Gadget)}
    (words : PowerWords Team Param Gadget b N tags)
    (team : Team ≃ Team') (param : Param ≃ Param') (scalar : Gadget ≃ Gadget')

/-- Read exactly the same original bits and hosting sites after replacing
their external names by the finite integers used by the team RAM. -/
noncomputable def number : PowerWords Team' Param' Gadget' b N (numberTables param scalar tags) where
  site j := words.site ((numberSlot team param).symm j)
  selected v e x j := words.selected v e x ((numberSlot team param).symm j)
  located v e x j := words.located v e x _
  exact v e x := by
    change (counters (numberEntry param scalar (tags v e x))).1 = _
    rw [counters_numberEntry,words.exact,Finsupp.mapDomain_finsetSum]
    apply Fintype.sum_equiv (numberSlot team param)
    intro j
    rw [Equiv.symm_apply_apply]
    simp [slotPower,numberSlot]

theorem number_localUse (e : PowerSites.LocalEdges N) (x : PowerSites.LocalPorts N)
    (t : Team') (p : Param') (j : Fin b) :
    (words.number team param scalar).localUse e x t p j =
      words.localUse e x (team.symm t) (param.symm p) j := rfl

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalNumberedRows
section
/-! # Physical subtotal arrays in the native batch, grammar and scalar coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Tally

variable {Team Param Gadget Gadget' : Type*} {B : ℕ}

/-- Scalar positions occupy the dense table directory in their fixed order. -/
def numberScalars (t : Tally Team Param Gadget B) (scalar : Gadget ≃ Gadget') : Tally Team Param Gadget' B :=
  ⟨t.powers,fun j g => t.counts j (scalar.symm g)⟩

private theorem ext_arrays (a b : Tally Team Param Gadget B) (p : a.powers=b.powers) (c : a.counts=b.counts) : a=b := by
  cases a; cases b; simp_all

end Diagonal.Tally

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1600

variable {n d blocks b h K s D B T H U : ℕ} {P : Type*} {bits : P → ℕ}
    {Cell : Type} {Team Param Gadget : Type*} [Fintype Cell] [DecidableEq Cell]
    [Fintype Team] [Fintype Param]
    {N : Network D P bits} {cell : N.Site → Cell}
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (words : PowerWords Team Param Gadget B N tags)
    (label : Cell → Label (n+1) d) (owner : Fin d → Team)
    (a : Path N cell n d blocks b h K s) (team : Team ≃ Fin T) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)

omit [Fintype Cell] in
/-- The numbered path tally reads identical local power bits and identical
scalar entries. Each lookup is recorded at its actual routed owner. -/
theorem pathTally_number :
    pathTally slot (numberTables param scalar tags) x (fun p => scalar ∘ pos p) (words.number team param scalar)
      label (team ∘ owner) a =
    ((pathTally slot tags x pos words label owner a).renumber team param).numberScalars scalar := by
  apply Tally.ext_arrays
  · rfl
  · funext t g
    let e := Equiv.subtypeEquivRight (fun v : N.Site ⊕ (Packet n d blocks × Vertex (n+1)) =>
      show pathOwner label (team ∘ owner) a v = t ↔ pathOwner label owner a v = team.symm t from by
        cases v <;> exact team.eq_symm_apply.symm)
    simp only [pathTally,PowerWords.localTally,Tally.renumber,Tally.numberScalars]
    refine @Fintype.sum_equiv _ _ ℕ ?_ ?_ _ e _ _ ?_
    intro v
    have vals (w : N.Site ⊕ (Packet n d blocks × Vertex (n+1))) :
        w.elim (fun z => numberTables param scalar tags z (pathEdges slot a z) (fun p => x p.val))
          (pathExtra (fun p => scalar ∘ pos p) a) =
        numberEntry param scalar (w.elim (fun z => tags z (pathEdges slot a z) (fun p => x p.val)) (pathExtra pos a)) := by
      cases w with
      | inl v => rfl
      | inr pv => exact (numberEntry_gadget param scalar _).symm
    change (counters _).2 g = (counters ((e v).val.elim _ _)).2 (scalar.symm g)
    rw [vals,counters_numberEntry,Finsupp.mapDomain_equiv_apply]
    rfl

omit [Fintype Cell] in
/-- The original slot numbering and the present team assignment can differ
inside a row. Summation over all current processors recovers each numbered
exponent and each scalar multiplicity of this very same passing path. -/
theorem sum_numbered_physicalRow (j : Fin (H+U)) :
    (∑ t, physicalRow slot (numberTables param scalar tags) x (fun p => scalar ∘ pos p)
      (words.number team param scalar) label (team ∘ owner) a t j) =
    ∑ t, DiagonalTallyRAM.tallyRow
      (((pathTally slot tags x pos words label owner a).renumber team param).numberScalars scalar) t j := by
  rw [sum_physicalRow,pathTally_number]

end Cube.Physical

end BorderVNP
end Computability
end OAI
end
