-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0270x0
import OAI.Fused.B0248x2

-- SOURCE OAI.Computability.BorderVNP.TransmissionSourceRegion
section
/-! # Every populated literal or pin source is in its initialized processor array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open BorderVNP.RoutingISA
open private tail_field_bounds from OAI.Fused.B0270x0
open private literal_address_lt from OAI.Fused.B0270x0

private theorem live_offset (d : Layout) (lp : ℕ → ℕ × ℕ) (t p f k e : ℕ)
    (he : e < (d.liveRow lp t p f k).width) : (d.liveRow lp t p f k).offset + e < d.literal := by
  let a := p*d.stride+f*(d.literal+(d.teams-1)*d.link)
  let s := slice a d.literal d.block k
  change e < s.2 at he
  obtain ⟨_,hi,_,_⟩ := (mem_slice_iff a d.literal d.block k (s.1+e)).mp
    ⟨Nat.le_add_right ..,Nat.add_lt_add_left he _⟩
  change s.1+e < a+d.literal at hi
  change s.1-a+e < d.literal
  have h : a ≤ s.1 := le_max_left ..
  omega

/-- Compaction can remove empty slices, but every represented bit refers to a true
processor and to a fitted lane of its source field. -/
theorem Layout.populated_source_bounds (d : Layout) (pp lp : ℕ → ℕ × ℕ) {r : Row}
    (hr : r ∈ d.directory pp lp) (hp : 0 < d.processors) {e : ℕ} (he : e < r.width) :
    r.processor < d.processors ∧ r.offset+e < d.literal := by
  obtain ⟨i,_,rfl,_⟩ := (d.mem_directory_iff pp lp r).mp hr
  by_cases part : i < 2*d.entries <;> simp only [row,part,ite_true,ite_false] at he ⊢
  · exact ⟨Nat.mod_lt _ hp,(tail_field_bounds d pp _ _ _ he).2⟩
  · exact ⟨Nat.mod_lt _ hp,live_offset d lp _ _ _ _ _ he⟩

/-- Source-address protection requires just the ends of the processor input and
substitution arrays, uniformly in all populated data rows. -/
theorem Layout.source_below (d : Layout) (pp lp : ℕ → ℕ × ℕ) {r : Row}
    (hr : r ∈ d.directory pp lp) (hp : 0 < d.processors) {e : ℕ} (he : e < r.width)
    (L : Pins.Layout) (processors : d.processors = L.processors) (literal : d.literal = L.literal)
    (origin : ℕ) (input : L.processors*L.stride ≤ origin) (substitute : L.ibase+L.count ≤ origin) :
    r.sourceBase L + e < origin := by
  obtain ⟨pproc,off⟩ := d.populated_source_bounds pp lp hr hp he
  rw [processors] at pproc
  rw [literal] at off
  by_cases fld : r.field = 0
  · simpa [Row.sourceBase,fld,Nat.add_assoc] using (literal_address_lt L pproc off).trans_le input
  · have h : r.processor*L.literal+(r.offset+e) < L.count :=
      (Nat.add_lt_add_left off _).trans_le ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right L.literal pproc)
    simpa [Row.sourceBase,fld,Nat.add_assoc] using (Nat.add_lt_add_left h L.ibase).trans_le substitute

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionBudget
section
/-! # Uniform time constants for reading public ranges and their incident bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- An unrelated team pays only the descriptor overhead; an incident team scans its width
once even if both endpoints are local. -/
def Range.incident (row : Range w) (team : Word w) : ℕ :=
  if team = row.teamA ∨ team = row.teamB then row.width.val else 0

/-- The longest single-bit handler, including the full addressed two-hop calculation,
fits in a fixed 256-slot budget. -/
theorem bitCode_budget (mode : Role) : mode.bitCode.slots+2 ≤ 256 := by cases mode <;> decide

/-- Executing the payload on one team costs a constant times its incident bit width. -/
theorem Range.teamCost_le (row : Range w) (team : Word w) : row.teamCost team ≤ 256*row.incident team := by
  by_cases h : team = row.teamA ∨ team = row.teamB
  · rw [Range.teamCost,Range.incident,ite_eq_left h]
    cases row.selected team with
    | none => exact Nat.zero_le _
    | some role =>
      cases role with
      | none => exact Nat.zero_le _
      | some mode =>
        exact (Nat.mul_le_mul_left _ (bitCode_budget mode)).trans_eq (Nat.mul_comm ..)
  · have ha : team ≠ row.teamA := fun he => h (.inl he)
    have hb : team ≠ row.teamB := fun he => h (.inr he)
    have hs : row.selected team =
        if row.kind = 0 then some none else if row.kind = 1 then some none else none := by
      change (if row.kind = 0 then
        (if team = row.teamA then (if row.teamA=row.teamB then some (some Role.sharedHere) else some (some Role.receiveA))
         else if team=row.teamB then some (some Role.receiveB) else some none) else
         if row.kind=1 then (if team=row.teamA then (if row.teamA=row.teamB then some (some Role.dataHere) else some (some Role.sendData))
          else if team=row.teamB then some (some Role.receiveB) else some none) else none) = _
      simp [ha,hb]
    rw [Range.teamCost,hs,Range.incident,ite_eq_right h]
    split <;> first | rfl | split <;> rfl

/-- The concrete bound used when inserting the transmission fragment into the team clock.
It is linear in the number of public records plus the incident bit width at this team. -/
theorem directory_tick_bound (rows : ℕ → Range w) (team : Word w) (count : ℕ) :
    setup.slots + (20+decision.depth)*count +
      (∑ i ∈ Finset.range count, (rows i).teamCost team) + 1 ≤
      256*(1+count+∑ i ∈ Finset.range count, (rows i).incident team) := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range count) => (rows i).teamCost_le team)
  rw [← Finset.mul_sum] at h
  have hs : setup.slots + 1 ≤ 256 := by decide
  have hd : 20+decision.depth ≤ 256 := by decide
  have ht := Nat.mul_le_mul_right count hd
  omega

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end
