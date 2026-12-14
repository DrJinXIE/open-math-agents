-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0299x0
import OAI.Fused.B0256
import OAI.Fused.B0171x8
import OAI.Computability.BorderVNP.CubeHostScatterProgram
import OAI.Fused.B0280x3

-- SOURCE OAI.Computability.BorderVNP.CubePhysicalNumberedPlacement
section
/-! # Numbered native rows at the public placement selected by an assigned path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PacketPlacement

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical BigOperators

variable {D n d b h K s B T H U : ℕ} {P Team Param Gadget : Type} {bits : P → ℕ} {N : Network D P bits}
    [Fintype Team] [Fintype Param]
    (packet : PacketPlacement Team n d b h K N) (t : Tracked Team Param Gadget B N) (x : Ports bits)
    (pos : TableEntry n b h K s → Gadget) (v : packet.Passing t x pos)
    (team : Team ≃ Fin T) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)

/-- A row indexed by the current owner, on the native columns for the
actual finite scalar and parameter arrays of this placement. -/
noncomputable def nativeRow :=
  physicalRow packet.slot (numberTables param scalar t.tags) x (fun _ => scalar ∘ pos) (t.words.number team param scalar)
    packet.label (team ∘ packet.team v.val.2.2.2.1) v.val

/-- Finite table indexing changes only the names of the original slots and
the scalar coordinates. -/
theorem numbered_pathTally :
    pathTally packet.slot (numberTables param scalar t.tags) x (fun _ => scalar ∘ pos) (t.words.number team param scalar)
      packet.label (team ∘ packet.team v.val.2.2.2.1) v.val =
    ((packet.tally t x pos v).renumber team param).numberScalars scalar :=
  pathTally_number packet.slot t.tags x (fun _ => pos) t.words packet.label (packet.team v.val.2.2.2.1)
    v.val team param scalar

/-- Sum all actual native owner rows into the batch-indexed formal tally. -/
theorem nativeRow_sum (j : Fin (H+U)) :
    (∑ i, packet.nativeRow t x pos v team param scalar i j) =
    ∑ i, DiagonalTallyRAM.tallyRow (((packet.tally t x pos v).renumber team param).numberScalars scalar) i j :=
  sum_numbered_physicalRow packet.slot t.tags x (fun _ => pos) t.words packet.label (packet.team v.val.2.2.2.1)
    v.val team param scalar j

end Diagonal.CellEntries.PacketPlacement

namespace Diagonal.CellEntries.Assigned

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical ParseTable
open scoped Classical BigOperators

variable {D n d b h K s B T k size U : ℕ}
    {Team Gadget History Hidden Pin : Type} [Fintype Team]
    {Port : History → Type} {width : (q : History) → Port q → ℕ}
    (N : (q : History) → Network D (Port q) (width q))
    (packet : ∀ q, PacketPlacement Team n d b h K (N q))
    (tags : ∀ q, Hidden → Tracked Team (PairedParameters k size) Gadget B (N q))
    (pin : Pin → ∀ q, Ports (width q)) (pos : TableEntry n b h K s → Gadget)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (teams : Team ≃ Fin T) (scalar : Gadget ≃ Fin U)
    (i : Pin) (v : Path N packet tags pin pos i)

/-- Current-owner subtotals on the realized public history and hidden assignment. -/
noncomputable def nativeRow :=
  (packet v.1).nativeRow (tags v.1 v.2.1) (pin i v.1) pos v.2.2 teams (numberedLabelEquiv ord k size) scalar

/-- The path tally using the complete original slot numbering and numbered scalar directory. -/
noncomputable def nativePathTally :=
  let t := tags v.1 v.2.1
  let pl := packet v.1
  let params := numberedLabelEquiv ord k size
  pathTally pl.slot (numberTables params scalar t.tags) (pin i v.1) (fun _ => scalar ∘ pos)
    (t.words.number teams params scalar) pl.label (teams ∘ pl.team v.2.2.val.2.2.2.1) v.2.2.val

theorem nativeTally_eq :
    nativePathTally N packet tags pin pos ord teams scalar i v =
    (numbered N packet tags pin pos ord teams i v).numberScalars scalar :=
  (packet v.1).numbered_pathTally (tags v.1 v.2.1) (pin i v.1) pos v.2.2 teams (numberedLabelEquiv ord k size) scalar

theorem nativeRow_sum (j : Fin (Branch.pairedTableParameters (k+1) size+U)) :
    (∑ a, nativeRow N packet tags pin pos ord teams scalar i v a j) =
    ∑ a, DiagonalTallyRAM.tallyRow ((numbered N packet tags pin pos ord teams i v).numberScalars scalar) a j :=
  (packet v.1).nativeRow_sum (tags v.1 v.2.1) (pin i v.1) pos v.2.2 teams (numberedLabelEquiv ord k size) scalar j

end Diagonal.CellEntries.Assigned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterIncidence
section
/-! # The native host bit clock is controlled by the physical team's raw group load

Every real copied endpoint belongs to its team's coordinate group. The two
endpoints of a cable can belong to the same group, which accounts for the
factor two when passing from endpoint incidences to the manuscript's raw load.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Physical Finset

private def twoEnds {n d : ℕ} (i : Fin (n+1)) (u : Fin d) (p : Label (n+1) d × Label (n+1) d) : ℕ :=
  (if p.1 i = u then 1 else 0) + (if p.2 i = u then 1 else 0)

private theorem sum_by_bin {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (bin : α → β) (w : α → ℕ) (cost : β → ℕ) :
    (∑ a, w a*cost (bin a)) = ∑ p, (∑ a, if bin a = p then w a else 0)*cost p := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [ite_mul]

private theorem ends_le_raw {n d r : ℕ} (i : Fin (n+1)) (u : Fin d)
    (bin : Fin r → Label (n+1) d × Label (n+1) d) (w : Fin r → ℕ) (S : ℕ)
    (cap : ∀ p, Physical.load bin w p ≤ S) :
    (∑ e, w e*twoEnds i u (bin e)) ≤ 2*groupRaw S i u := by
  rw [sum_by_bin,Fintype.sum_prod_type]
  simp only [groupRaw,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  apply Finset.sum_le_sum
  intro t _
  have h : (∑ e, if bin e = (s,t) then w e else 0) ≤ S := cap (s,t)
  by_cases hs : s i = u <;> by_cases ht : t i = u <;>
    simp [twoEnds,hs,ht] <;> omega

/-- Width of a row that actually crosses cells; padding and already absorbed rows
can be retained in the public numbering without consuming any group capacity. -/
def Layout.liveWidth (l : Layout) (before : ℕ → ℕ) (j : Fin l.count) :=
  if l.cell before j false = l.cell before j true then 0 else l.width before j

/-- Compute the native endpoint count from the physical group owners and padded capacity.
The owner agreement is required only on live crossing cables with positive width. -/
theorem Layout.incident_le_raw {n d S : ℕ} (l : Layout) (before : ℕ → ℕ) (i : Fin (n+1))
    (pair : Fin l.count → Label (n+1) d × Label (n+1) d) (owner : Fin d → ℕ)
    (cap : ∀ p, Physical.load pair (l.liveWidth before) p ≤ S)
    (owners : ∀ j : Fin l.count, l.width before j ≠ 0 → l.cell before j false ≠ l.cell before j true →
      l.owner before j false = owner ((pair j).1 i) ∧ l.owner before j true = owner ((pair j).2 i)) :
    l.incident before ≤ 2 * ∑ u : Fin d, if owner u = l.team then groupRaw S i u else 0 := by
  have bit (j : Fin l.count) (s : Bool) :
      l.bits before j s = if owner ((if s then (pair j).2 else (pair j).1) i) = l.team then
          l.liveWidth before j else 0 := by
    by_cases zero : l.width before j = 0
    · simp [Layout.bits,Layout.Owned,Layout.liveWidth,zero]
    by_cases same : l.cell before j false = l.cell before j true
    · simp [Layout.bits,Layout.Owned,Layout.liveWidth,same]
    · obtain ⟨hs,ht⟩ := owners j zero same
      cases s <;> simp [Layout.bits,Layout.Owned,Layout.liveWidth,zero,same,hs,ht]
  have per (j : Fin l.count) :
      l.bits before j false+l.bits before j true =
        ∑ u : Fin d, if owner u = l.team then l.liveWidth before j*twoEnds i u (pair j) else 0 := by
    simp_rw [twoEnds,mul_add,ite_add_zero]
    rw [Finset.sum_add_distrib,bit j false,bit j true]
    have once (x : Fin d) : (∑ u : Fin d, if owner u = l.team then
        if x = u then l.liveWidth before j else 0 else 0) = if owner x = l.team then l.liveWidth before j else 0 := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro u _ h
        simp [Ne.symm h]
      · simp
    simp [mul_ite,once]
  rw [Layout.incident,← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ j : Fin l.count, ∑ u : Fin d,
        if owner u = l.team then l.liveWidth before j*twoEnds i u (pair j) else 0 := Finset.sum_congr rfl fun j _ => per j
    _ = ∑ u : Fin d, if owner u = l.team then (∑ j, l.liveWidth before j*twoEnds i u (pair j)) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      split <;> simp_all
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u _
      split_ifs
      · exact ends_le_raw i u pair _ S cap
      · simp

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end
