-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0315x2
import OAI.Fused.B0315x0
import OAI.Fused.B0017
import OAI.Fused.B0302
import OAI.Fused.B0285x1
import OAI.Fused.B0289
import Mathlib.Data.Fin.VecNotation

-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryMarkers
section
/-! # Public marker and data rows in a power-of-two geometry rectangle

The start and end markers have fixed addresses, independently of the owners of
the intervening sparse rows. Padding receives a distinct key. The exact source
filter between a cell's markers contains precisely its live payload words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Markers

open PackedHistogram ParseBatchSort
open private key_stable from OAI.Fused.B0315x2

/-- Source rows before the key/ordinal Batcher sort. -/
inductive Row (C N : ℕ) where
  | start (cell : Fin C)
  | data (word : Fin N)
  | stop (cell : Fin C)
  | pad

/-- The order is all left markers, all public payload words in ordinal order,
all right markers, and the remaining holes of the power-of-two rectangle. -/
def row (C N i : ℕ) : Row C N :=
  if h₁ : i < C then .start ⟨i,h₁⟩
  else if h₂ : i-C < N then .data ⟨i-C,h₂⟩
  else if h₃ : i-(C+N) < C then .stop ⟨i-(C+N),h₃⟩ else .pad

/-- Marker keys are fixed, data keys come from the current public site locations,
and padding belongs to the spare bucket just above the real cells. -/
def key {C N : ℕ} (owner : Fin N → Fin C) : Row C N → ℕ
  | .start c | .stop c => c.val
  | .data j => (owner j).val
  | .pad => C

/-- Only data rows contribute public payload. The marker values themselves are
skipped by the native section-address calculation. -/
def word {C N : ℕ} (data : Fin N → ℕ) : Row C N → ℕ
  | .data j => data j
  | _ => 0

variable {C N b : ℕ} (fit : C+N+C ≤ 2^b)

/-- Hardwired source ordinal of the cell's left marker. -/
def start (c : Fin C) : Fin (2^b) := ⟨c.val,by have := c.isLt; omega⟩

/-- Hardwired source ordinal of the cell's right marker. -/
def stop (c : Fin C) : Fin (2^b) := ⟨C+N+c.val,by have := c.isLt; omega⟩

/-- Source ordinal of a physical payload word, independent of its cell. -/
def dataRow (j : Fin N) : Fin (2^b) := ⟨C+j.val,by have := j.isLt; omega⟩

@[simp] theorem row_start (c : Fin C) : row C N (start fit c).val = .start c := by simp [start,row,c.isLt]

@[simp] theorem row_stop (c : Fin C) : row C N (stop fit c).val = .stop c := by
  simp [stop,row,Nat.not_lt.mpr (by omega : C ≤ C+N+c.val),
    Nat.not_lt.mpr (by omega : N ≤ C+N+c.val-C),c.isLt]

@[simp] theorem row_data (j : Fin N) : row C N (dataRow fit j).val = .data j := by
  simp [dataRow,row,Nat.not_lt.mpr (Nat.le_add_right _ _),j.isLt]

/-- The compact source list for a cell, before translating any payload values. -/
theorem inside_rows (owner : Fin N → Fin C) (c : Fin C) :
    inside (fun i => key owner (row C N i.val)) (start fit c) (stop fit c) =
      ((List.finRange N).filter fun j => decide (owner j = c)).map (dataRow fit) := by
  let src := inside (fun i : Fin (2^b) => key owner (row C N i.val)) (start fit c) (stop fit c)
  let inCell := (List.finRange N).filter fun j => decide (owner j = c)
  have inj : Function.Injective (dataRow fit) := fun a z hz => Fin.ext (by
    have h := congrArg Fin.val hz; simp only [dataRow,Nat.add_right_inj] at h; exact h)
  have sortedFin (n : ℕ) : (List.finRange n).Pairwise (· ≤ ·) :=
    List.ofFn_id n ▸ (monotone_id : Monotone (id : Fin n → Fin n)).sortedLE_ofFn.pairwise
  have hpair : (inCell.map (dataRow fit)).Pairwise (· ≤ ·) := by
    apply List.Pairwise.map
    · intro i j hij
      exact Nat.add_le_add_left hij _
    · exact (sortedFin N).filter _
  have mem (i : Fin (2^b)) : i ∈ src ↔ i ∈ inCell.map (dataRow fit) := by
    simp only [src,inside,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,row_start,key,
      inCell,List.mem_map]
    constructor
    · rintro ⟨hkey,hl,hr⟩
      change c.val < i.val at hl
      change i.val < C+N+c.val at hr
      by_cases a : i.val < C
      · simp [row,a] at hkey; omega
      · by_cases z : i.val-C < N
        · let j : Fin N := ⟨i.val-C,z⟩
          have eqn : owner j = c := Fin.ext (by simpa [row,a,z,j] using hkey)
          exact ⟨j,eqn,Fin.ext (by change C+(i.val-C) = i.val; omega)⟩
        · have stopBound : i.val-(C+N) < C := by have := c.isLt; omega
          simp [row,a,z,stopBound] at hkey
          omega
    · rintro ⟨j,hj,rfl⟩
      simp only [row_data,Fin.val_inj]
      exact ⟨hj,by change c.val < C+j.val; have := c.isLt; omega,
        by change C+j.val < C+N+c.val; have := j.isLt; omega⟩
  have hp := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    (((List.nodup_finRange _).filter _).map inj)).mpr mem
  exact hp.eq_of_pairwise' ((sortedFin _).filter _) hpair

/-- Payloads inside the physical cell markers have exactly the filtered order of
the original sparse words. No reserved word of an unrelated cell is included. -/
theorem inside_words (owner : Fin N → Fin C) (data : Fin N → ℕ) (c : Fin C) :
    (inside (fun i => key owner (row C N i.val)) (start fit c) (stop fit c)).map
      (fun i => word data (row C N i.val)) =
    ((List.finRange N).filter fun j => decide (owner j = c)).map data := by
  rw [inside_rows, List.map_map]
  simp only [Function.comp_def,row_data,word]

/-- The real returned rank of a payload word is the start marker's rank plus one
and the word's ordinal among the cell's source rows. -/
theorem rank_payload (owner : Fin N → Fin C) (c : Fin C) (π : Equiv.Perm (Fin (2^b)))
    (ordered : Monotone fun i => 2*key owner (row C N (π i).val)*2^b+(π i).val)
    (j : Fin ((List.finRange N).filter (fun t => decide (owner t = c))).length) :
    (π.symm (dataRow fit (((List.finRange N).filter fun t => decide (owner t = c))[j.val]))).val =
      (π.symm (start fit c)).val+1+j.val := by
  let lo := start fit c
  let hi := stop fit c
  let keys := fun i : Fin (2^b) => key owner (row C N i.val)
  have equal : keys lo = keys hi := by simp [keys,lo,hi,key]
  have hs := (inside_sorted keys π ordered lo hi equal).trans (inside_rows fit owner c)
  have hcount := congrArg List.length hs
  simp only [List.length_ofFn,List.length_map] at hcount
  let pos : Fin ((π.symm hi).val-(π.symm lo).val-1) := ⟨j.val,hcount.symm ▸ j.isLt⟩
  have h := congrArg (fun xs : List (Fin (2^b)) => xs[j.val]?) hs
  simp only [List.getElem?_ofFn,List.getElem?_map,List.getElem?_eq_getElem j.isLt, Option.map_some] at h
  rw [dite_eq_left pos.isLt] at h
  have he := Option.some.inj h
  have hp := congrArg (fun v => (π.symm v).val) he.symm
  simpa [innerIndex,lo] using hp

/-- The returned position of a specified source word is the cell base plus the
number of preceding source words with the same cell key. -/
theorem rank_prefix (owner : Fin N → Fin C) (c : Fin C) (π : Equiv.Perm (Fin (2^b)))
    (ordered : Monotone fun i => 2*key owner (row C N (π i).val)*2^b+(π i).val)
    (i : Fin N) (belongs : owner i = c) :
    (π.symm (dataRow fit i)).val = (π.symm (start fit c)).val+1+
      (((List.finRange N).take i.val).filter fun t => decide (owner t = c)).length := by
  let xs := List.finRange N
  let f := fun t => decide (owner t = c)
  have h : xs.take i.val ++ i :: xs.drop (i.val+1) = xs := by
    have fit' : i.val < xs.length := by simp [xs]
    have eqn : xs[i.val] = i := by simp [xs]
    have split := List.drop_eq_getElem_cons fit'
    rw [eqn] at split
    rw [← split, List.take_append_drop]
  have split : (xs.take i.val).filter f ++ i :: (xs.drop (i.val+1)).filter f = xs.filter f := by
    simpa only [List.filter_append,List.filter_cons,show f i = true by simp [f,belongs],ite_true] using
      congrArg (List.filter f) h
  let n := ((xs.take i.val).filter f).length
  have bound : n < (xs.filter f).length := by rw [←split]; simp [n]
  have value : (xs.filter f)[n] = i := by
    have atN := congrArg (fun ls : List (Fin N) => ls[n]?) split
    rw [List.getElem?_eq_getElem bound] at atN
    simpa [n,List.getElem?_append_right] using atN.symm
  have pos := rank_payload fit owner c π ordered ⟨n,bound⟩
  change (π.symm (dataRow fit (xs.filter f)[n])).val = (π.symm (start fit c)).val+1+n at pos
  rwa [value] at pos

/-- The end marker follows the start marker even when a cell has no payload.
Consequently the exclusive end address is exactly the returned stop address. -/
theorem start_lt_stop (owner : Fin N → Fin C) (c : Fin C) (π : Equiv.Perm (Fin (2^b)))
    (ordered : Monotone fun i => 2*key owner (row C N (π i).val)*2^b+(π i).val) :
    π.symm (start fit c) < π.symm (stop fit c) := by
  apply (key_stable (fun i => key owner (row C N i.val)) π ordered (by simp [key])).mpr
  simp only [Equiv.apply_symm_apply]
  change c.val < C+N+c.val
  have := c.isLt
  omega

end CellPacketGeometry.Markers

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedLookup
section
/-! # Deterministic batched reads from a shared table

Each table address has one source row. The zero-weight request rows follow it
after sorting, so a source payload is propagated to every matching request.
The final sort restores every request to its original ordinal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Hardwired big-endian encoding of a legal address. -/
noncomputable def fixed {σ : Type*} {k : ℕ} (a : Fin (2^k)) : Fin k → Expr σ :=
  fun j => .const ((numberWords k).symm a j)

@[simp] theorem fixed_value {σ : Type*} {k : ℕ} (x : σ → Bool) (a : Fin (2^k)) :
    wordValue x (fixed a) = a.val := value_encode a

end PackedHistogram

namespace PackedLookup

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork

variable {U Q P σ : Type*} [Fintype U] [Fintype Q] [Fintype P] [Fintype σ] {b k w : ℕ}

/-- Hardwire each table row's unique address and read an arbitrary sparse batch of query words. -/
noncomputable def lookup (e : Fin (2^b) ≃ Rows U Q P) (index : U ↪ Fin (2^k))
    (table : U → Fin w → Expr σ) (requests : Q → Fin k → Expr σ) : Frame σ (Q × Fin w) :=
  queries e (fun u => fixed (index u)) table requests

omit [Fintype Q] [Fintype P] [Fintype σ] in
private theorem singleton_sum (index : U ↪ Fin (2^k)) (table : U → Fin w → Expr σ)
    (x : σ → Bool) (u : U) :
    (∑ l, if (index l).val = (index u).val then wordValue x (table l) else 0) = wordValue x (table u) := by
  classical
  simp [Fin.val_inj, index.injective.eq_iff]

/-- A valid read returns the addressed table word exactly, independently of all other reads. -/
theorem lookup_value (e : Fin (2^b) ≃ Rows U Q P) (index : U ↪ Fin (2^k))
    (table : U → Fin w → Expr σ) (requests : Q → Fin k → Expr σ) (x : σ → Bool)
    (q : Q) (u : U) (address : wordValue x (requests q) = (index u).val) :
    value (fun j => (lookup e index table requests).eval x (q,j)) = wordValue x (table u) := by
  have fits (a : ℕ) : (∑ l, if wordValue x (fixed (index l)) = a then wordValue x (table l) else 0) < 2^w := by
    simp only [fixed_value]
    by_cases h : ∃ v, (index v).val = a
    · obtain ⟨v,rfl⟩ := h
      rw [singleton_sum]
      exact value_lt _
    · have hn (v) : (index v).val ≠ a := fun he => h ⟨v,he⟩
      simp [hn]
  rw [lookup, queries_value _ _ _ _ _ fits]
  simp only [fixed_value, address]
  exact singleton_sum index table x u

/-- The complete Boolean payload is recovered bitwise, including leading zeroes. -/
theorem lookup_bits (e : Fin (2^b) ≃ Rows U Q P) (index : U ↪ Fin (2^k))
    (table : U → Fin w → Expr σ) (requests : Q → Fin k → Expr σ) (x : σ → Bool)
    (q : Q) (u : U) (address : wordValue x (requests q) = (index u).val) (j : Fin w) :
    (lookup e index table requests).eval x (q,j) = (table u j).eval x :=
  congrFun (value_injective w (lookup_value e index table requests x q u address)) j

end PackedLookup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistogramDeck
section
/-! # Circuit realizations of the deck fiber histograms

One hardwired query per residue reads its entire dynamic bin. Signed entries
are represented as the difference of two nonnegative channels.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchSort VPVNP.VerifierNetwork

variable {G H P σ : Type*} [Fintype G] [Fintype H] [Fintype P] [Fintype σ] [DecidableEq H]
variable {b k w : ℕ}

/-- Hardwire one marker per residue and sum every source row in its bucket. -/
noncomputable def deck (e : Fin (2^b) ≃ Rows G H P) (index : H ↪ Fin (2^k))
    (keys : G → Fin k → Expr σ) (entries : G → Fin w → Expr σ) : Frame σ (H × Fin w) :=
  queries e keys entries (fun c => fixed (index c))

/-- Per-residue integer bounds suffice for the bit circuit, including dynamically computed bins. -/
theorem deck_value (e : Fin (2^b) ≃ Rows G H P) (index : H ↪ Fin (2^k))
    (keys : G → Fin k → Expr σ) (entries : G → Fin w → Expr σ) (x : σ → Bool) (π : G → H)
    (hkey : ∀ u, wordValue x (keys u) = (index (π u)).val)
    (fits : ∀ h, CoverDeck.histogram π (fun u => wordValue x (entries u)) h < 2^w) (c : H) :
    value (fun j => (deck e index keys entries).eval x (c,j)) =
      CoverDeck.histogram π (fun u => wordValue x (entries u)) c := by
  classical
  have eq (h : H) : (∑ u, if wordValue x (keys u) = (index h).val then wordValue x (entries u) else 0) =
      CoverDeck.histogram π (fun u => wordValue x (entries u)) h := by
    simp [CoverDeck.histogram, CoverDeck.fiber, Finset.sum_filter, hkey, Fin.val_inj, index.injective.eq_iff]
  have hf (a : ℕ) : (∑ u, if wordValue x (keys u) = a then wordValue x (entries u) else 0) < 2^w := by
    by_cases ha : ∃ h, (index h).val = a
    · obtain ⟨h,rfl⟩ := ha
      exact (eq h).trans_lt (fits h)
    · have hn (u) : wordValue x (keys u) ≠ a := fun he => ha ⟨π u, (hkey u).symm.trans he⟩
      simp [hn]
  rw [deck, queries_value _ _ _ _ _ hf, fixed_value, eq]

/-- The difference of the two computed channels gives the signed integer histogram in §5.3. -/
theorem deck_signed (e : Fin (2^b) ≃ Rows G H P) (index : H ↪ Fin (2^k))
    (keys : G → Fin k → Expr σ) (positive negative : G → Fin w → Expr σ) (x : σ → Bool)
    (π : G → H) (entry : G → ℤ) (hkey : ∀ u, wordValue x (keys u) = (index (π u)).val)
    (hentry : ∀ u, (wordValue x (positive u) : ℤ) - wordValue x (negative u) = entry u)
    (hp : ∀ h, CoverDeck.histogram π (fun u => wordValue x (positive u)) h < 2^w)
    (hn : ∀ h, CoverDeck.histogram π (fun u => wordValue x (negative u)) h < 2^w) (c : H) :
    (value (fun j => (deck e index keys positive).eval x (c,j)) : ℤ) -
      value (fun j => (deck e index keys negative).eval x (c,j)) = CoverDeck.histogram π entry c := by
  rw [deck_value e index keys positive x π hkey hp, deck_value e index keys negative x π hkey hn]
  simp only [CoverDeck.histogram, Nat.cast_sum, ← Finset.sum_sub_distrib, hentry]

end PackedHistogram

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckScoreSum
section
/-! # Shared full-width binary dot products for the conditional deck scores -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

open PackedHistogram ParseBatchLookup ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {I σ : Type*} [Fintype I] [Fintype σ] {w : ℕ}

/-- The explicit per-batch gate count for direct source and request pins. -/
def queryCost (b k w : ℕ) : ℕ := 2^b * ((k+1+w) + ((w+b)+1+k) +
    b^2*(24*((w+b)+1+k)+1) + w*(60*k+16*w+33) + b^2*(24*(w+b)+1))

/-- Binary address width for a padded batch with these two kinds of rows. -/
def batchBits (U Q : Type*) [Fintype U] [Fintype Q] := Nat.clog 2 (Fintype.card U + Fintype.card Q)

/-- Width sufficient to sum every full-width unsigned product. -/
def sumBits (I : Type*) [Fintype I] (s : ℕ) := s + Nat.clog 2 (Fintype.card I + 1)

private theorem zeros (k : ℕ) : value (fun _ : Fin k => false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [value] using ih

private def extended (s : ℕ) (i : I) : Fin (sumBits I s) → Expr (I × Fin s) :=
  prepend (fun _ : Fin (Nat.clog 2 (Fintype.card I + 1)) => .const false) (fun j : Fin s => .input (i,j))

private theorem extended_value (s : ℕ) (i : I) (x : I × Fin s → Bool) :
    wordValue x (extended s i) = value (fun j => x (i,j)) := by
  have h := prepend_map (StatementCircuit.Expr.eval x)
    (fun _ : Fin (Nat.clog 2 (Fintype.card I + 1)) => (StatementCircuit.Expr.const false : Expr (I × Fin s)))
    (fun j : Fin s => StatementCircuit.Expr.input (i,j))
  exact (congrArg value h).trans (by simp [value_prepend, Function.comp_def, StatementCircuit.Expr.eval, zeros])

private theorem extended_size (s : ℕ) (i : I) (j : Fin (sumBits I s)) : (extended s i j).size = 1 := by
  let h := prepend_map StatementCircuit.Expr.size
    (fun _ : Fin (Nat.clog 2 (Fintype.card I + 1)) => (StatementCircuit.Expr.const false : Expr (I × Fin s)))
    (fun j : Fin s => StatementCircuit.Expr.input (i,j))
  have he := prepend_map (fun _ : Unit => (1:ℕ)) (fun _ : Fin (Nat.clog 2 (Fintype.card I+1)) => ())
    (fun _ : Fin s => ())
  exact congrFun (h.trans he.symm) j

/-- Sum all lanes in one circuit, with leading zero extension preventing overflow. -/
noncomputable def sumFrame (I : Type*) [Fintype I] (s : ℕ) :
    Frame (I × Fin s) (Fin (sumBits I s)) :=
  (queries (layout I Unit) (fun _ (j : Fin 0) => j.elim0) (extended s)
    (fun _ (j : Fin 0) => j.elim0)).select (fun j => ((),j))

theorem sumFrame_size (I : Type*) [Fintype I] (s : ℕ) :
    (sumFrame I s).size ≤ queryCost (batchBits I Unit) 0 (sumBits I s) := by
  simp only [sumFrame, Frame.select_size]
  simpa only [queryCost, batchBits, Nat.mul_one] using queries_size (layout I Unit)
    (fun _ (j : Fin 0) => j.elim0) (extended s) (fun _ (j : Fin 0) => j.elim0) 1 le_rfl
    (fun _ j => j.elim0) (fun i j => (extended_size s i j).le) (fun _ j => j.elim0)

/-- The summation circuit is exact for every input assignment. -/
theorem sumFrame_value (I : Type*) [Fintype I] (s : ℕ) (x : I × Fin s → Bool) :
    value ((sumFrame I s).eval x) = ∑ i, value (fun j => x (i,j)) := by
  have cap : (∑ i : I, value (fun j => x (i,j))) < 2^(sumBits I s) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (value_lt (fun j => x (i,j))).le)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    apply h.trans_lt
    rw [sumBits, pow_add, Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide : 1 < 2) _)) (Nat.two_pow_pos s)
  let keys := fun (_ : I) (j : Fin 0) => (j.elim0 : Expr (I × Fin s))
  let qs := fun (_ : Unit) (j : Fin 0) => (j.elim0 : Expr (I × Fin s))
  have hzero (f : Fin 0 → Expr (I × Fin s)) : wordValue x f = 0 := rfl
  have hfit (a : ℕ) : (∑ i, if wordValue x (keys i) = a then wordValue x (extended s i) else 0) < 2^(sumBits I s) := by
    by_cases ha : a = 0
    · simpa only [hzero, ha, ite_true, extended_value] using cap
    · simp [hzero, Ne.symm ha]
  have h := queries_value (layout I Unit) keys (extended s) qs x hfit ()
  have he : (sumFrame I s).eval x = fun j => (queries (layout I Unit) keys (extended s) qs).eval x ((),j) :=
    funext fun j => Frame.select_eval _ _ _ _
  rw [he, h]
  simp only [hzero, ite_true, extended_value]

/-- One independent full-width multiplication per lane, followed by the exact shared sum. -/
theorem dotFrames :
    ∃ C e : ℕ, ∀ (I : Type*) [Fintype I] (w : ℕ),
      ∃ f : Frame (I × (Fin w ⊕ Fin w)) (Fin (sumBits I (2*w))),
        f.size ≤ 1 + Fintype.card I*(C*(w+1)^e) + queryCost (batchBits I Unit) 0 (sumBits I (2*w)) ∧
        ∀ x, value (f.eval x) = ∑ i, value (fun j => x (i,.inl j)) * value (fun j => x (i,.inr j)) := by
  obtain ⟨C,e,mult⟩ := StackFrame.multiplicationFrames
  refine ⟨C,e,?_⟩
  intro I inst w
  obtain ⟨f,hf,he⟩ := mult w
  let row (i : I) : Frame (I × (Fin w ⊕ Fin w)) (Fin (2*w)) := f.subst (Frame.initial (fun j => (i,j)))
  obtain ⟨all,ha,hw⟩ := Crossing.exists_parallelFrames (out := fun _ : I => Fin (2*w)) row
  let product := all.select fun ij : I × Fin (2*w) => ⟨ij.1,ij.2⟩
  refine ⟨(sumFrame I (2*w)).subst product, ?_, ?_⟩
  · simp only [row, Frame.subst_size, Frame.initial_size, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ha
    simp only [Frame.subst_size, product, Frame.select_size]
    exact Nat.add_le_add (ha.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hf) _)) (sumFrame_size ..)
  · intro x
    have hval : ((sumFrame I (2*w)).subst product).eval x = (sumFrame I (2*w)).eval (product.eval x) :=
      funext fun j => Frame.subst_eval _ _ _ _
    rw [hval, sumFrame_value]
    apply Finset.sum_congr rfl
    intro i _
    have hz : (Frame.initial (fun j : Fin w ⊕ Fin w => (i,j))).eval x =
        Sum.elim (fun j => x (i,.inl j)) (fun j => x (i,.inr j)) := by
      funext j
      cases j <;> simp
    simpa only [product, Frame.select_eval, hw, row, Frame.subst_eval, hz] using
      he (fun j => x (i,.inl j)) (fun j => x (i,.inr j))

end PackedDeckScore

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckScore
section
/-! # Exact conditional-expectation score circuits at one deck refinement

The shifted addresses for a candidate are supplied by the deck multiplier on
the earlier shared frame. All tile rows are accessed through batched weighted
queries. Each relative bin and each of the boundedly many children costs one
pair of histogram batches and a linear number of binary multiplications.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork CoverDeck
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {B G H : Type*} [Fintype B] [Fintype G] [Fintype H] [DecidableEq H]
variable {m k w : ℕ}

/-- Nonnegative prior and candidate counts, plus all translated residue addresses. -/
abbrev Input (B G H : Type*) (m k w : ℕ) :=
  (Bool × B × G × Fin w) ⊕ (Fin m × H × Fin k)

/-- Physical count in a bin before the translation is applied. -/
def counts (x : Input B G H m k w → Bool) (side : Bool) (t : B) (g : G) : ℕ :=
  value fun j => x (.inl (side,t,g,j))

/-- Numerical label of a translated residue, supplied by the deck multiplier. -/
def translated (x : Input B G H m k w → Bool) (i : Fin m) (v : H) : ℕ :=
  value fun j => x (.inr (i,v,j))

/-- Sufficient accumulator width for all translated dot products in a score. -/
abbrev scoreBits (B H : Type*) [Fintype B] [Fintype H] (w : ℕ) := sumBits (B × H) (2*w)

private noncomputable def queryWord (index : H ↪ Fin (2^k)) (side : Bool) (i : Fin m) (v : H) :
    Fin k → Expr (Input B G H m k w) :=
  if side then fun j => .input (.inr (i,v,j)) else fixed (index v)

/-- The source labels and all unshifted query labels are hardwired. Shifted query labels
are input wires, so a variable candidate does not require a quadratic translation table. -/
noncomputable def part (π : G → H) (index : H ↪ Fin (2^k)) (side : Bool) (i : Fin m) (t : B) :
    Frame (Input B G H m k w) (H × Fin w) :=
  queries (layout G H) (fun g => fixed (index (π g))) (fun g j => .input (.inl (side,t,g,j))) (queryWord index side i)

omit [DecidableEq H] in
theorem part_size (π : G → H) (index : H ↪ Fin (2^k)) (side : Bool) (i : Fin m) (t : B) :
    (part (w := w) π index side i t).size ≤ queryCost (batchBits G H) k w := by
  apply (queries_size _ _ _ _ 1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) ?_).trans
  · simp [queryCost, batchBits]
  · intro h j
    cases side <;> exact le_rfl

/-- One translated or unshifted histogram, in the shared physical residue order. -/
theorem part_value [Mul H] (π : G → H) (index : H ↪ Fin (2^k)) (side : Bool) (i : Fin m) (t : B)
    (x : Input B G H m k w → Bool) (c : H)
    (haddr : ∀ v, translated x i v = (index (c*v)).val)
    (fits : ∀ v, histogram π (counts x side t) v < 2^w) (v : H) :
    value (fun j => (part π index side i t).eval x (v,j)) =
      histogram π (counts x side t) (if side then c*v else v) := by
  let vs (g : G) (j : Fin w) : Expr (Input B G H m k w) := .input (.inl (side,t,g,j))
  have src g : wordValue x (vs g) = counts x side t g := rfl
  have eq (h : H) : (∑ g, if (index (π g)).val = (index h).val then wordValue x (vs g) else 0) =
      histogram π (counts x side t) h := by
    simp [histogram, fiber, Finset.sum_filter, src, Fin.val_inj, index.injective.eq_iff]
  have hf (a : ℕ) : (∑ g, if wordValue x (fixed (index (π g))) = a then wordValue x (vs g) else 0) < 2^w := by
    simp only [fixed_value]
    by_cases h : ∃ v, (index v).val = a
    · obtain ⟨u,rfl⟩ := h
      exact (eq u).trans_lt (fits u)
    · have hn (g) : (index (π g)).val ≠ a := fun he => h ⟨π g,he⟩
      simp [hn]
  change value (fun j => (queries (layout G H) _ vs (queryWord index side i)).eval x (v,j)) = _
  rw [queries_value _ _ _ _ _ hf]
  have hq : wordValue x (queryWord index side i v) = (index (if side then c*v else v)).val := by
    cases side with
    | false => exact fixed_value x _
    | true => exact haddr v
  simp only [hq, fixed_value]
  exact eq _

/-- Explicit cost of one child: two histogram batches per relative bin, one binary
multiplication per residue and bin, and one wide shared sum. -/
def childCost (B G H : Type*) [Fintype B] [Fintype G] [Fintype H] (k w C e : ℕ) :=
  1 + (2*Fintype.card B)*queryCost (batchBits G H) k w +
    (1 + Fintype.card (B × H)*(C*(w+1)^e) + queryCost (batchBits (B × H) Unit) 0 (scoreBits B H w))

variable [Group G] [Group H]

/-- For all input-dependent children, compute their integer numerators in independent output
words. Child and residue address wires from an earlier frame can be spliced in once. -/
theorem exists_scores_uniform :
    ∃ C e : ℕ, ∀ (B : Type*) (G : Type*) (H : Type*)
      [Fintype B] [Fintype G] [Fintype H] [DecidableEq H] [Group G] [Group H] (m k w : ℕ) (π : G →* H) (index : H ↪ Fin (2^k)),
      ∃ f : Frame (Input B G H m k w) (Fin m × Fin (scoreBits B H w)),
        f.size ≤ 1 + m * childCost B G H k w C e ∧
        ∀ (x : Input B G H m k w → Bool) (child : Fin m → H),
          (∀ i v, translated x i v = (index (child i * v)).val) →
          (∀ side t v, histogram π (counts x side t) v < 2^w) →
          ∀ i, value (fun j => f.eval x (i,j)) = numerator π (counts x false) (counts x true) (child i) := by
  obtain ⟨C,e,dot⟩ := dotFrames
  refine ⟨C,e,?_⟩
  intro B G H instB instG instH decH groupG groupH m k w π index
  obtain ⟨d,hd,he⟩ := dot (B × H) w
  let hist (i : Fin m) (p : Bool × B) := part (w := w) (⇑π) index p.1 i p.2
  have hb (i : Fin m) := Crossing.exists_parallelFrames (out := fun _ : Bool × B => H × Fin w) (hist i)
  choose both hsize heval using hb
  let pick (p : (B × H) × (Fin w ⊕ Fin w)) : Σ _ : Bool × B, H × Fin w :=
    p.2.elim (fun j => ⟨(true,p.1.1),p.1.2,j⟩) (fun j => ⟨(false,p.1.1),p.1.2,j⟩)
  let one (i : Fin m) := d.subst ((both i).select pick)
  obtain ⟨all,hs,hv⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin m => Fin (scoreBits B H w)) one
  refine ⟨all.select (fun p => ⟨p.1,p.2⟩), ?_, ?_⟩
  · have per (i : Fin m) : (one i).size ≤ childCost B G H k w C e := by
      have h := Finset.sum_le_sum (s := Finset.univ) (fun (p : Bool × B) _ => part_size (w := w) (⇑π) index p.1 i p.2)
      change (∑ p : Bool × B, (hist i p).size) ≤ _ at h
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_bool, Nat.cast_id] at h
      simp only [one, Frame.subst_size, Frame.select_size, childCost]
      exact Nat.add_le_add ((hsize i).trans (Nat.add_le_add_left h _)) hd
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => per i)
    simpa only [Frame.select_size, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using
      hs.trans (Nat.add_le_add_left ht 1)
  · intro x child haddr fits i
    let z := ((both i).select pick).eval x
    have zout (j : Fin (scoreBits B H w)) : (all.select (fun p : Fin m × Fin (scoreBits B H w) => ⟨p.1,p.2⟩)).eval x (i,j) =
        d.eval z j := by simp only [Frame.select_eval, hv, one, Frame.subst_eval, z]
    simp only [zout, he, numerator, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro v _
    have left := part_value (⇑π) index true i t x (child i) (haddr i) (fits true t) v
    have right := part_value (⇑π) index false i t x (child i) (haddr i) (fits false t) v
    simp only [z, Frame.select_eval, pick, Sum.elim_inl, Sum.elim_inr, heval, hist]
    exact congrArg₂ Nat.mul left right

/-- Specialization of the universal cost constants to one tower level. -/
theorem exists_scores :
    ∃ C e : ℕ, ∀ (m k w : ℕ) (π : G →* H) (index : H ↪ Fin (2^k)),
      ∃ f : Frame (Input B G H m k w) (Fin m × Fin (scoreBits B H w)),
        f.size ≤ 1 + m * childCost B G H k w C e ∧
        ∀ (x : Input B G H m k w → Bool) (child : Fin m → H),
          (∀ i v, translated x i v = (index (child i * v)).val) →
          (∀ side t v, histogram π (counts x side t) v < 2^w) →
          ∀ i, value (fun j => f.eval x (i,j)) = numerator π (counts x false) (counts x true) (child i) := by
  obtain ⟨C,e,h⟩ := exists_scores_uniform
  exact ⟨C,e,h B G H⟩

end PackedDeckScore

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckCandidateWord
section
/-! # Fixed-width natural score expressions with shared binary multiplication

All operations compute their residues. Exact evaluation consequently requires
a capacity check only on the final result of the expression.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate.Word

open PackedHistogram ParseBatchLookup ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ I : Type*} [Fintype σ] [Fintype I] {w a : ℕ}

private theorem repack (v : Fin (w+a) → Bool) : prepend (v ∘ highPin w) (v ∘ lowPin a) = v := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    simpa [prepend, highPin, lowPin, Function.comp_def] using congrFun (ih (v ∘ Fin.succ)) i

/-- Discarding the high field computes reduction modulo the low word capacity. -/
theorem low_value (v : Fin (w+a) → Bool) :
    value (v ∘ lowPin a) = value v % 2^w := by
  have he := congrArg value (repack v)
  rw [value_prepend] at he
  rw [← he, Nat.mul_comm _ (2^w), Nat.mul_add_mod, Nat.mod_eq_of_lt (value_lt _)]

private theorem cast_value {s t : ℕ} (h : s=t) (v : Fin t → Bool) : value (v ∘ Fin.cast h) = value v := by
  subst t
  rfl

/-- Expose the low w bits of any sufficiently long word without adding a gate. -/
noncomputable def trim {s : ℕ} (h : w ≤ s) (f : Frame σ (Fin s)) : Frame σ (Fin w) :=
  f.select (Fin.cast (show w+(s-w)=s by omega) ∘ lowPin (s-w))

theorem trim_value {s : ℕ} (h : w ≤ s) (f : Frame σ (Fin s)) (x : σ → Bool) :
    value ((trim h f).eval x) = value (f.eval x) % 2^w := by
  let eq : w+(s-w)=s := by omega
  let v := f.eval x ∘ Fin.cast eq
  have hbit : (trim h f).eval x = v ∘ lowPin (s-w) := by
    funext j
    exact Frame.select_eval _ _ _ _
  rw [hbit, low_value, cast_value]

private def addExpr (w : ℕ) : Fin w → Expr (Fin w ⊕ Fin w) :=
  addWord (fun j => .input (.inl j)) (fun j => .input (.inr j))

private theorem add_value (x : Fin w ⊕ Fin w → Bool) :
    wordValue x (addExpr w) = (value (x ∘ Sum.inl) + value (x ∘ Sum.inr)) % 2^w := by
  let a : Fin w → Expr (Fin w ⊕ Fin w) := fun j => .input (.inl j)
  let b : Fin w → Expr (Fin w ⊕ Fin w) := fun j => .input (.inr j)
  have h := sumWord_value_carry x false a b
  change ((carryWord false a b).eval x).toNat*2^w + wordValue x (addExpr w) =
    value (x ∘ Sum.inl) + value (x ∘ Sum.inr) + 0 at h
  rw [Nat.add_zero] at h
  rw [← h, Nat.mul_comm _ (2^w), Nat.mul_add_mod]
  exact (Nat.mod_eq_of_lt (value_lt _)).symm

/-- A fixed arithmetic score expression over natural-valued fields. -/
inductive Formula (I : Type*) where
  | var (i : I) | num (n : ℕ) | add (a b : Formula I) | mul (a b : Formula I)

namespace Formula

/-- Unbounded natural semantics of the score expression. -/
def eval (x : I → ℕ) : Formula I → ℕ
  | .var i => x i | .num n => n | .add a b => a.eval x + b.eval x | .mul a b => a.eval x * b.eval x

omit [Fintype I] in
/-- Reducing all field inputs before arithmetic preserves the final residue. -/
theorem eval_mod (p : Formula I) (x : I → ℕ) (m : ℕ) :
    p.eval (fun i => x i % m) % m = p.eval x % m := by
  induction p with
  | var i => simp [eval]
  | num n => rfl
  | add a b ha hb =>
    simp only [eval]
    rw [Nat.add_mod, ha, hb, ← Nat.add_mod]
  | mul a b ha hb =>
    simp only [eval]
    rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

/-- Number of nodes in the fixed scalar score formula. -/
def nodes : Formula I → ℕ
  | .var _ | .num _ => 1 | .add a b | .mul a b => a.nodes + b.nodes + 1

/-- Compile one arithmetic expression using a full-width local binary multiplier. -/
noncomputable def compile (mul : Frame (Fin w ⊕ Fin w) (Fin (2*w))) : Formula I → Frame (I × Fin w) (Fin w)
  | .var i => Frame.initial (fun j => (i,j))
  | .num n => (Frame.initial id).step (fixed ⟨n%2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
  | .add a b => (Crossing.parallelFrame (a.compile mul) (b.compile mul)).step (addExpr w)
  | .mul a b => (trim (by omega : w ≤ 2*w) mul).subst (Crossing.parallelFrame (a.compile mul) (b.compile mul))

/-- The compiled expression gives the exact residue for every input, even if a subexpression overflows. -/
theorem compile_value (mul : Frame (Fin w ⊕ Fin w) (Fin (2*w)))
    (hm : ∀ x y, value (mul.eval (Sum.elim x y)) = value x * value y)
    (p : Formula I) (z : I × Fin w → Bool) :
    value ((p.compile mul).eval z) = p.eval (fun i => value (fun j => z (i,j))) % 2^w := by
  induction p with
  | var i =>
    have hz : (Frame.initial (fun j : Fin w => (i,j))).eval z = fun j => z (i,j) := funext (Frame.initial_eval _ _)
    simp [compile, hz, eval, Nat.mod_eq_of_lt (value_lt _)]
  | num n =>
    change value (fun j => ((Frame.initial id).step _).eval z j) = n%2^w
    simp only [Frame.step_eval, fixed, StatementCircuit.Expr.eval, ParseBatchCounts.value_encode]
  | add a b ha hb =>
    let t := (Crossing.parallelFrame (a.compile mul) (b.compile mul)).eval z
    have h := add_value t
    simp only [t, Function.comp_def, Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr, ha, hb] at h
    change value (fun j => ((Formula.add a b).compile mul).eval z j) = _
    simpa only [compile, Frame.step_eval, wordValue, eval, Nat.add_mod_mod, Nat.mod_add_mod] using h
  | mul a b ha hb =>
    let t := (Crossing.parallelFrame (a.compile mul) (b.compile mul)).eval z
    have he : t = Sum.elim ((a.compile mul).eval z) ((b.compile mul).eval z) := by
      funext j
      cases j <;> simp [t]
    have hz : ((Formula.mul a b).compile mul).eval z = (trim (by omega : w ≤ 2*w) mul).eval t :=
      funext fun j => Frame.subst_eval _ _ _ _
    rw [hz, trim_value, he, hm, ha, hb, Nat.mul_mod_mod, Nat.mod_mul_mod]
    rfl

/-- Word size times a local arithmetic cost bounds every node of a fixed expression. -/
theorem compile_size (mul : Frame (Fin w ⊕ Fin w) (Fin (2*w))) (p : Formula I) :
    (p.compile mul).size ≤ p.nodes * (mul.size + w*(16*w+22) + 1) := by
  induction p with
  | var i => simp [compile]
  | num n =>
    apply (Frame.step_size_le _ _ 1 (fun _ => le_rfl)).trans
    simp [nodes]
    nlinarith
  | add a b ha hb =>
    have h := Frame.step_size_le (Crossing.parallelFrame (a.compile mul) (b.compile mul)) (addExpr w) (16*w+22)
      (fun j => sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) j)
    simp only [Crossing.parallelFrame_size, Fintype.card_fin] at h
    exact h.trans (by simp only [nodes, Nat.add_mul, Nat.one_mul]; omega)
  | mul a b ha hb =>
    simp only [compile, trim, Frame.subst_size, Frame.select_size, Crossing.parallelFrame_size, nodes, Nat.add_mul, Nat.one_mul]
    omega

end Formula
end PackedDeckCandidate.Word

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckCandidateCompare
section
/-! # Comparing signed numerators by cross-adding nonnegative score channels -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open ParseBatchSort ParseBatchVerifier VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m s : ℕ}

/-- The positive and negative score words at each original candidate ordinal. -/
abbrev ScorePin (m s : ℕ) := Fin m × Bool × Fin s

/-- Value of a score channel. The false tag is positive and the true tag is negative. -/
def channel (x : ScorePin m s → Bool) (i : Fin m) (neg : Bool) : ℕ := value fun j => x (i,neg,j)

private def field (i : Fin m) (neg : Bool) : Fin (s+1) → Expr (ScorePin m s) :=
  Fin.cons (.const false) (fun j => .input (i,neg,j))

private theorem field_value (x : ScorePin m s → Bool) (i : Fin m) (neg : Bool) :
    wordValue x (field i neg) = channel x i neg := by
  simp [wordValue, field, value, channel, StatementCircuit.Expr.eval]

private theorem field_size (i : Fin m) (neg : Bool) (j : Fin (s+1)) : (field i neg j).size = 1 := by
  exact Fin.cases rfl (fun _ => rfl) j

private noncomputable def cross (m s : ℕ) : Frame (ScorePin m s) ((Fin m × Fin m) × Fin (s+1)) :=
  (Frame.initial id).step fun ijb => addWord (field ijb.1.1 false) (field ijb.1.2 true) ijb.2

private theorem cross_value (x : ScorePin m s → Bool) (i j : Fin m) :
    value (fun b => (cross m s).eval x ((i,j),b)) = channel x i false + channel x j true := by
  have hid : (Frame.initial (id : ScorePin m s → _)).eval x = x := funext (Frame.initial_eval id x)
  simp only [cross, Frame.step_eval, hid]
  change wordValue x (addWord _ _) = _
  have h₁ := value_lt (fun j : Fin s => x (i,false,j))
  have h₂ := value_lt (fun b : Fin s => x (j,true,b))
  rw [addWord_value, field_value, field_value]
  simp only [field_value, channel, pow_succ]
  omega

private def before (i : Fin m) : Expr ((Fin m × Fin m) × Fin (s+1)) :=
  every fun j : Fin m => if j < i then .not (leExpr (fun k => ((j,i),k)) (fun k => ((i,j),k)))
    else leExpr (fun k => ((i,j),k)) (fun k => ((j,i),k))

/-- One-hot first minimum with exact comparisons of signed channels, including ties. -/
noncomputable def compare (m s : ℕ) : Frame (ScorePin m s) (Fin m) := (cross m s).step before

theorem compare_size (m s : ℕ) : (compare m s).size ≤
    m*m*(s+1)*(16*(s+1)+22) + m*((15*(s+1)+3)*m+1) := by
  have hs := Frame.step_size_le (Frame.initial (id : ScorePin m s → _))
    (fun ijb : (Fin m × Fin m) × Fin (s+1) => addWord (field ijb.1.1 false) (field ijb.1.2 true) ijb.2)
    (16*(s+1)+22) (fun ijb => sumWord_size_le false _ _ 1 (fun j => (field_size ..).le) (fun j => (field_size ..).le) ijb.2)
  change (cross m s).size ≤ _ at hs
  simp only [Frame.initial_size, zero_add, Fintype.card_fin, Fintype.card_prod] at hs
  have hb (i : Fin m) : (before (s := s) i).size ≤ (15*(s+1)+3)*m+1 := by
    apply every_size _ (15*(s+1)+2)
    intro j
    split <;> simp [StatementCircuit.Expr.size, leExpr_size]
  have hc := Frame.step_size_le (cross m s) before _ hb
  simpa only [compare, Fintype.card_fin] using hc.trans (Nat.add_le_add_right hs _)

/-- The hardware comparison agrees with the actual first minimum of any score function whose
weak order is that of the cross sums. -/
theorem compare_eval {S : Type*} [LinearOrder S] (x : ScorePin m s → Bool) (f : Fin m → S)
    (order : ∀ i j, channel x i false + channel x j true ≤ channel x j false + channel x i true ↔ f i ≤ f j)
    (i : Fin m) : (compare m s).eval x i = true ↔ (List.finRange m).argmin f = some i := by
  let z := (cross m s).eval x
  have val (i j : Fin m) : value (z ∘ (fun b => ((i,j),b))) = channel x i false + channel x j true := cross_value x i j
  have one (j : Fin m) : ((if j < i then StatementCircuit.Expr.not (leExpr (fun k => ((j,i),k)) (fun k => ((i,j),k)))
        else leExpr (fun k => ((i,j),k)) (fun k => ((j,i),k)))).eval z = true ↔
      if j < i then f i < f j else f i ≤ f j := by
    by_cases h : j < i <;> simp [h, StatementCircuit.Expr.eval, leExpr_eval, val, order]
  rw [compare, Frame.step_eval]
  change (before i).eval z = true ↔ _
  simp only [before, every_eval, one, List.argmin_eq_some_iff, List.mem_finRange, true_and,
    true_implies, List.idxOf_finRange]
  constructor
  · intro h
    constructor
    · intro j
      by_cases hji : j < i
      · exact (show f i < f j by simpa [hji] using h j).le
      · simpa [hji] using h j
    · intro j hj
      by_contra! hji
      have hlt : j < i := hji
      exact (not_lt_of_ge hj) (by simpa [hlt] using h j)
  · rintro ⟨hm,ht⟩ j
    by_cases hji : j < i
    · rw [ite_eq_left hji]
      exact lt_of_not_ge (fun h => hji.not_ge (ht j h))
    · simpa [hji] using hm j

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckCandidateMoments
section
/-! # Shared moment computations for the initial finite list of candidates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open PackedDeckScore ParseBatchSort VPVNP.VerifierNetwork

variable {B G : Type*} [Fintype B] [Fintype G] {m w : ℕ}

/-- The prior array, one raw tile array per candidate, and the cleared binwise rational means. -/
abbrev Input (B G : Type*) (m w : ℕ) :=
  (Option (Fin m) × B × G × Fin w) ⊕ (B × Fin w)

/-- Read a count in the prior array or in one finite candidate's array. -/
def inputCounts (x : Input B G m w → Bool) (p : Option (Fin m)) (t : B) (g : G) : ℕ :=
  value fun j => x (.inl (p,t,g,j))

/-- Cleared numerator of the previously centered mean plus the current mean. -/
def meanNumerator (x : Input B G m w → Bool) (t : B) : ℕ := value fun j => x (.inr (t,j))

/-- The four scalar inputs to the per-bin score formula. -/
def moment (x : Input B G m w → Bool) (i : Fin m) (t : B) : Fin 4 → ℕ :=
  ![meanNumerator x t, ∑ g, inputCounts x none t g, ∑ g, inputCounts x (some i) t g,
    ∑ g, inputCounts x (some i) t g * inputCounts x (some i) t g]

/-- Explicit gates for the three wide aggregations in one bin. -/
def momentCost (G : Type*) [Fintype G] (w C e : ℕ) : ℕ :=
  2 + 2*queryCost (batchBits G Unit) 0 (sumBits G w) + Fintype.card G*(C*(w+1)^e) +
    queryCost (batchBits G Unit) 0 (sumBits G (2*w))

/-- One compiled frame returns all four moments, reduced to the installed working width. -/
theorem exists_moments :
    ∃ C e : ℕ, ∀ (B : Type*) (G : Type*) [Fintype B] [Fintype G] (m w : ℕ) (i : Fin m) (t : B),
      ∃ f : Frame (Input B G m w) (Fin 4 × Fin w), f.size ≤ momentCost G w C e ∧
        ∀ x l, value (fun j => f.eval x (l,j)) = moment x i t l % 2^w := by
  obtain ⟨C,e,hdot⟩ := dotFrames
  refine ⟨C,e,?_⟩
  intro B G instB instG m w i t
  obtain ⟨dot,hd,he⟩ := hdot G w
  have hw : w ≤ sumBits G w := by simp [sumBits]
  have hw₂ : w ≤ sumBits G (2*w) := by dsimp [sumBits]; omega
  let single (p : Option (Fin m)) : Frame (Input B G m w) (Fin w) :=
    (Word.trim hw (sumFrame G w)).subst
      (Frame.initial (fun gj => .inl (p,t,gj.1,gj.2)))
  let src (a : G × (Fin w ⊕ Fin w)) : Input B G m w := .inl (some i,t,a.1, a.2.elim id id)
  let square := (Word.trim hw₂ dot).subst (Frame.initial src)
  let direct : Frame (Input B G m w) (Fin w) := Frame.initial (fun j => .inr (t,j))
  let fs : Fin 4 → Frame (Input B G m w) (Fin w) := ![direct,single none,single (some i),square]
  obtain ⟨all,hs,hv⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin 4 => Fin w) fs
  refine ⟨all.select (fun lj => ⟨lj.1,lj.2⟩), ?_, ?_⟩
  · simp only [Frame.select_size]
    apply hs.trans
    rw [Fin.sum_univ_four]
    change 1 + (direct.size + (single none).size + (single (some i)).size + square.size) ≤ _
    simp only [direct, single, square, Word.trim, Frame.subst_size, Frame.initial_size,
      Frame.select_size, zero_add, momentCost]
    have h := sumFrame_size G w
    omega
  · intro x l
    have sumval (p : Option (Fin m)) : value ((single p).eval x) = (∑ g, inputCounts x p t g) % 2^w := by
      let z := fun gj : G × Fin w => x (.inl (p,t,gj.1,gj.2))
      have hzin : (Frame.initial (fun gj : G × Fin w => Sum.inl (p,t,gj.1,gj.2))).eval x = z :=
        funext (Frame.initial_eval _ _)
      have hs' : (single p).eval x = (Word.trim hw (sumFrame G w)).eval z := by
        funext j
        simp only [single, Frame.subst_eval, hzin]
      rw [hs']
      exact (Word.trim_value hw (sumFrame G w) z).trans (congrArg (· % 2^w) (sumFrame_value G w z))
    have sqval : value (square.eval x) = (∑ g, inputCounts x (some i) t g * inputCounts x (some i) t g) % 2^w := by
      have hs' : square.eval x = (Word.trim hw₂ dot).eval
          ((Frame.initial src).eval x) := funext (Frame.subst_eval _ _ _)
      rw [hs', Word.trim_value, he]
      simp [Frame.initial_eval, src, inputCounts]
    simp only [Frame.select_eval, hv]
    fin_cases l
    · simpa [fs, direct, moment, meanNumerator] using (Nat.mod_eq_of_lt (value_lt (fun j => x (.inr (t,j))))).symm
    · exact sumval none
    · exact sumval (some i)
    · exact sqval

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckChoiceCircuit
section
/-! # First exact conditional minimum in a bounded list of translated candidates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckChoice

open PackedDeckScore ParseBatchSort VPVNP.VerifierNetwork CoverDeck

variable {B G H : Type*} [Fintype B] [Fintype G] [Fintype H] [DecidableEq H] [Group G] [Group H]

/-- A real Boolean circuit produces the one-hot first minimizing child for the manuscript's
conditional score. The centered-array means can be arbitrary rational numbers per relative bin. -/
theorem exists_choices :
    ∃ C e : ℕ, ∀ (B : Type*) (G : Type*) (H : Type*)
      [Fintype B] [Fintype G] [Fintype H] [DecidableEq H] [Group G] [Group H]
      (m k w : ℕ) (π : G →* H) (_ : Function.Surjective π) (index : H ↪ Fin (2^k)),
      ∃ f : Frame (Input B G H m k w) (Fin m),
        f.size ≤ 1 + m*childCost B G H k w C e + m*((15*scoreBits B H w+3)*m+1) ∧
        ∀ (x : Input B G H m k w → Bool) (child : Fin m → H) (base mean : B → ℚ),
          (∀ i v, translated x i v = (index (child i * v)).val) →
          (∀ side t v, histogram π (counts x side t) v < 2^w) →
          ∀ i, f.eval x i = true ↔ (List.finRange m).argmin
            (fun j => conditionalScore π (fun t g => (counts x false t g : ℚ) - base t)
              (fun t g => (counts x true t g : ℚ)) mean (child j)) = some i := by
  obtain ⟨C,e,h⟩ := exists_scores_uniform
  refine ⟨C,e,?_⟩
  intro B G H instB instG instH decH groupG groupH m k w π hπ index
  obtain ⟨score,hs,he⟩ := h B G H m k w π index
  refine ⟨(firstMin m (scoreBits B H w)).subst score, ?_, ?_⟩
  · rw [Frame.subst_size]
    exact Nat.add_le_add hs (firstMin_size ..)
  · intro x child base mean haddr fits i
    rw [Frame.subst_eval, firstMin_eval]
    let a (j : Fin m) := numerator π (counts x false) (counts x true) (child j)
    let b (j : Fin m) := conditionalScore π (fun t g => (counts x false t g : ℚ) - base t)
        (fun t g => (counts x true t g : ℚ)) mean (child j)
    have ha : (fun l => value (fun d => score.eval x (l,d))) = a := funext (he x child haddr fits)
    rw [ha]
    change (List.finRange m).argmin a = some i ↔ (List.finRange m).argmin b = some i
    rw [argmin_congr a b (fun j l => (score_le_iff π hπ _ _ base mean (child j) (child l)).symm)]

omit [Fintype H] [DecidableEq H] [Group H] in
/-- Reading a flagged ordinal recovers exactly the selected child in the manuscript's list. -/
theorem chosen_child {m : ℕ} (child : Fin m → H) (s : H → ℚ) {i : Fin m}
    (h : (List.finRange m).argmin (s ∘ child) = some i) :
    chooseResidue s (List.ofFn child) = some (child i) := by
  simp only [chooseResidue, argmin_map, h, Option.map_some]

end PackedDeckChoice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckScoreCost
section
/-! # Output-linear bit costs of one conditional deck digit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

/-- Sorting-and-scan overhead is cubic in the index and record widths per physical lane. -/
theorem queryCost_le (b k w : ℕ) : queryCost b k w ≤ 2^b * (150*(b+k+w+1)^3) := by
  unfold queryCost
  apply Nat.mul_le_mul_left
  ring_nf
  omega

/-- Logarithmic batch widths together with the numerical input width control all score words. -/
def workBits (B G H : Type*) [Fintype B] [Fintype G] [Fintype H] (k w : ℕ) :=
  batchBits G H + batchBits (B × H) Unit + k + w + 1

private theorem padded_le (U Q : Type*) [Fintype U] [Fintype Q] :
    2^(batchBits U Q) ≤ 2*(Fintype.card U + Fintype.card Q + 1) := by
  by_cases h : 0 < Fintype.card U + Fintype.card Q
  · exact (PackedHistogram.layout_size U Q h).le.trans (by omega)
  · have hz : Fintype.card U + Fintype.card Q = 0 := by omega
    simp [batchBits, hz]

/-- A per-child estimate linear in the tile counts, up to a polynomial in the input word
width and the logarithms of the batch lengths. The factor involving the number of relative
bins is fixed throughout the product-cover tower. -/
theorem childCost_le (B G H : Type*) [Fintype B] [Fintype G] [Fintype H] (k w C e : ℕ) :
    childCost B G H k w C e ≤
      2 + 600*Fintype.card B*(Fintype.card G+Fintype.card H+1)*(workBits B G H k w)^3 +
      Fintype.card B*Fintype.card H*C*(w+1)^e +
      2400*(Fintype.card B*Fintype.card H+2)*(workBits B G H k w)^3 := by
  let b₁ := batchBits G H
  let b₂ := batchBits (B × H) Unit
  let L := workBits B G H k w
  have h₁ : b₁+k+w+1 ≤ L := by simp [b₁, L, workBits]
  have hwidth : scoreBits B H w = 2*w+b₂ := by simp [sumBits, batchBits, b₂]
  have h₂ : b₂+0+scoreBits B H w+1 ≤ 2*L := by rw [hwidth]; dsimp [L,workBits,b₂]; omega
  have q₁ : queryCost b₁ k w ≤ (2*(Fintype.card G + Fintype.card H + 1))*(150*L^3) :=
    (queryCost_le ..).trans (Nat.mul_le_mul (padded_le G H)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _)))
  have q₂ : queryCost b₂ 0 (scoreBits B H w) ≤
      (2*(Fintype.card B*Fintype.card H+2))*(150*(2*L)^3) := by
    apply (queryCost_le ..).trans
    apply Nat.mul_le_mul _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _))
    simpa only [Fintype.card_prod, Fintype.card_unit, Nat.add_assoc] using padded_le (B × H) Unit
  change 1 + (2*Fintype.card B)*queryCost b₁ k w +
    (1 + Fintype.card (B × H)*(C*(w+1)^e) + queryCost b₂ 0 (scoreBits B H w)) ≤ _
  calc
    _ ≤ 1 + (2*Fintype.card B)*((2*(Fintype.card G+Fintype.card H+1))*(150*L^3)) +
        (1 + Fintype.card (B × H)*(C*(w+1)^e) + (2*(Fintype.card B*Fintype.card H+2))*(150*(2*L)^3)) := by
      gcongr
    _ = _ := by simp only [Fintype.card_prod, L]; ring

end PackedDeckScore

end BorderVNP
end Computability
end OAI
end
