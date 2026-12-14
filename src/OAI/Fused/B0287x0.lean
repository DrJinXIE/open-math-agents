-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0270x0
import OAI.Fused.B0269x0
import OAI.Fused.B0269x1

-- SOURCE OAI.Computability.BorderVNP.TransmissionLastWrite
section
/-! # Final consumer words after all transmission rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The bank at a bit offset of the selected row, with its cursor in register 16. -/
def Range.bitBank (r : Range w) (team : Word w) (j : ℕ) : Bank w :=
  Function.update (r.bank team) 16 (Fin.ofNat _ j)

/-- Memory just before the bit handler reads its source, after all preceding rows
and the already processed slots of the current row. -/
def bitMemory (rows : ℕ → Range w) (team : Word w) (pub : Arg → Word w) (m : Memory w)
    (bits : ℕ → ℕ → Bool) (i : ℕ) (mode : Role) (j : ℕ) : Memory w :=
  rangeMemory mode pub ((rows i).bank team) (tableMemory rows team pub m bits i) (bits i) j

/-- A bit is the last physical writer of one consumer address in a table prefix. -/
structure LastWrite (rows : ℕ → Range w) (team : Word w) (count i : ℕ)
    (mode : Role) (j a : ℕ) : Prop where
  /-- The nominated writer belongs to the executed prefix. -/
  row_lt : i < count
  /-- The nominated offset is processed by its row. -/
  slot_lt : j < (rows i).width.val
  /-- The nominated role is the one selected on the executing team. -/
  selected : (rows i).selected team = some (some mode)
  /-- The nominated handler writes this address. -/
  hit : mode.writes ((rows i).bitBank team j) a
  /-- Later offsets of this row leave the address alone. -/
  laterBits : ∀ k, j < k → k < (rows i).width.val → ¬mode.writes ((rows i).bitBank team k) a
  /-- No selected role in any remaining row writes the address. -/
  laterRows : ∀ later, i < later → later < count → ∀ nextMode,
    (rows later).selected team = some (some nextMode) → ∀ k < (rows later).width.val,
      ¬nextMode.writes ((rows later).bitBank team k) a

private theorem row_preserves (r : Range w) (team : Word w) (pub : Arg → Word w)
    (m : Memory w) (bits : ℕ → Bool) (a : ℕ)
    (apart : ∀ mode, r.selected team = some (some mode) → ∀ j < r.width.val,
      ¬mode.writes (r.bitBank team j) a) : r.apply team pub m bits a = m a := by
  unfold Range.apply
  cases sel : r.selected team with
  | none => rfl
  | some role =>
    cases role with
    | none => rfl
    | some mode =>
      have keep (k : ℕ) (hk : k ≤ r.width.val) : rangeMemory mode pub (r.bank team) m bits k a = m a := by
        induction k with
        | zero => rfl
        | succ k ih =>
          have miss := apart mode sel k hk
          unfold Range.bitBank at miss
          rw [rangeMemory,Role.output_at,ite_eq_right miss]
          exact ih (Nat.le_of_succ_le hk)
      exact keep r.width.val le_rfl

/-- The final consumer word equals the payload read by its last writer from the
true intermediate memory of that physical row and bit. -/
theorem LastWrite.readback {rows : ℕ → Range w} {team : Word w} {count i : ℕ}
    {mode : Role} {j a : ℕ} (h : LastWrite rows team count i mode j a) (pub : Arg → Word w)
    (m : Memory w) (bits : ℕ → ℕ → Bool) :
    tableMemory rows team pub m bits count a =
      mode.payload pub ((rows i).bitBank team j) (bitMemory rows team pub m bits i mode j) (bits i j) := by
  have after (t : ℕ) (ht : i < t) (endAt : t ≤ count) :
      tableMemory rows team pub m bits t a =
        mode.payload pub ((rows i).bitBank team j) (bitMemory rows team pub m bits i mode j) (bits i j) := by
    induction t with
    | zero => omega
    | succ k ih =>
      rw [tableMemory]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with earlier | rfl
      · rw [row_preserves (rows k) team pub _ (bits k) a (h.laterRows k earlier endAt)]
        exact ih earlier (Nat.le_of_succ_le endAt)
      · exact (rows i).readback team pub _ _ h.selected h.slot_lt h.hit h.laterBits
  exact after count h.row_lt le_rfl

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDataImage
section
/-! # Reading a compiled data row from the scheduled transmission directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM Packing.Directory
open Packing.Directory.ISA (putWords putWords_append putWords_outside putWords_read)
open DiagonalResidueRAM (word)
open private prefix_length from OAI.Fused.B0270x0
open private addFieldVal cursorVal from OAI.Fused.B0269x1

variable {w : ℕ}

private theorem prefix_read (d : Layout) (m : Memory w) {i k : ℕ} (hi : i < k) (j : Fin 7) :
    putWords m d.output (emittedPrefix d m k) (d.output+i*7+j.val) = (encoded d m i)[j.val]'j.isLt := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [emittedPrefix,putWords_append,prefix_length]
    by_cases h : i = k
    · subst k; exact putWords_read _ _ (encoded d m i) ⟨j.val,j.isLt⟩
    · rw [putWords_outside _ _ _ _ (Or.inl (by have := j.isLt; omega))]
      exact ih (by omega)

/-- The published count and every column of every populated data transfer record are
present in the addressed memory handed to the shared-row append phase. -/
theorem publish_read (d : Layout) (pub : Arg → Word w) (m : Memory w)
    (separate : (pub 0).val+13 < d.output ∨ d.output+d.count*7 ≤ (pub 0).val+13) :
    publish d pub m ((pub 0).val+13) = word w d.count ∧ ∀ i < d.count, ∀ j : Fin 7,
      publish d pub m (d.output+i*7+j.val) = (encoded d m i)[j.val]'j.isLt := by
  refine ⟨Function.update_self ..,fun i hi j => ?_⟩
  have neq : d.output+i*7+j.val ≠ (pub 0).val+13 := by rcases separate with a | a <;> have := j.isLt <;> omega
  rw [publish,Function.update_of_ne neq,prefix_read d m hi]

/-- Data semantics of the complete seven words in a physical scheduler record. The
scheduler computes the extra ordinal in its separate table and leaves the source,
owner and both slot words intact. -/
theorem range_fields {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ} {after : Memory w}
    (image : l.Image row before (readings after)) (al : l.Allocated w) {i : ℕ} (hi : i < l.count)
    (d : Layout) (m : Memory w) (r : Row)
    (recorded : ∀ j : Fin 7, before (l.records+i*7+j.val) =
      (record d (readings m) r)[j.val]'j.isLt) :
    let v := tableRange l after i
    v.kind.val = 1 ∧ v.teamA.val = r.team ∧
      v.teamB.val = readings m (d.owners+r.cell*2) ∧ v.width.val = r.width ∧
      v.source.val = r.sourceBase d.pins ∧ v.dstA.val = 0 ∧
      v.dstB.val = readings m (d.owners+r.cell*2+1) + r.slot := by
  let base := cursorAt (Fin.ofNat _ l.records : Word w) 7 i
  have cap : l.records+i*7+6 < 2^w := by
    have := al.address (l.contains_record hi (by decide : 6 < 7)); omega
  have bv : base.val = l.records+i*7 := cursorVal l.records 7 i (by omega)
  have column (j : Fin 7) : readings after (base + Fin.ofNat _ j.val).val =
      (record d (readings m) r)[j.val]'j.isLt := by
    have h := l.contains_record hi j.isLt
    have inside : l.contains .records (l.records+i*7+j.val) := by
      convert h using 1; omega
    rw [addFieldVal _ _ (by have := j.isLt; omega),bv,
      image.outside _ (al.separate .records .widths _ (by decide) inside)
        (al.separate .records .ordinals _ (by decide) inside)
        (al.separate .records .offsets _ (by decide) inside)
        (al.separate .records .used _ (by decide) inside),recorded]
  refine ⟨?_,column 1,column 2,column 3,column 4,column 5,column 6⟩
  change readings after base.val = 1
  simpa [record] using column 0

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI
end
