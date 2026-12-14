-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0315x1

-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySort
section
/-! # Sorting geometry word rows by current cell and stable word ordinal

The forward sort carries each whole word to the appropriate cell section. The second
sort returns the sorted position to its original row. Start and end marker rows thus
expose their true addresses in the output without a search by the receiving team.
Both passes use the shared Batcher circuit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open private first source code source_word code_rank source_size from OAI.Fused.B0315x1
open private restore from OAI.Fused.B0315x0

/-- One sorted payload array followed by the original-order array of position words. -/
abbrev Bank (b : ℕ) := Fin (2^b) ⊕ Fin (2^b)

private noncomputable def position (w : ℕ) (i : ℕ) : Fin w → Bool :=
  (numberWords w).symm (Fin.ofNat (2^w) i)

private def stampBits {b k w : ℕ} (i : Fin (2^b)) (pos : Fin w → Bool) :
    Fin (w+b) → Expr (Expanded b k w) :=
  prepend (fun j => .input (i,ordinalPin k w j)) (fun j => .const (pos j))

private noncomputable def stamped (b k w : ℕ) : Frame (Expanded b k w) (Pins b (w+b)) :=
  (Frame.initial id).step fun ij => stampBits ij.1 (position w ij.1.val) ij.2

private theorem stamp_eval {b k w : ℕ} (x : Expanded b k w → Bool) (i : Fin (2^b)) (j : Fin (w+b)) :
    (stamped b k w).eval x (i,j) = prepend (fun l => x (i,ordinalPin k w l)) (position w i.val) j := by
  simp only [stamped,Frame.step_eval,stampBits]
  rw [show (Frame.initial (id : Expanded b k w → _)).eval x = x from funext fun v => Frame.initial_eval id x v]
  exact congrFun (prepend_map (fun e : Expr (Expanded b k w) => e.eval x)
    (fun l => .input (i,ordinalPin k w l)) (fun l => .const (position w i.val l))) j

private noncomputable def inverse (b k w : ℕ) : Frame (Expanded b k w) (Pins b w) :=
  (phases b le_rfl (stamped b k w)).select fun ij => (ij.1,lowPin b ij.2)

/-- All payloads in ascending cell/ordinal order and all returned addresses share
a single execution of the first sort. -/
noncomputable def sortedFrame (b k w : ℕ) : Frame (Stable.Input b k w) (Bank b × Fin w) :=
  (((inverse b k w).withInput.select (fun p : Bank b × Fin w =>
    p.1.elim (fun i => .inl (i,weightPin k b p.2)) (fun i => .inr (i,p.2)))).subst (first b k w))

/-- The total overhead is linear in the number of physical words up to logarithmic
factors for the word widths and sorting depth. -/
theorem sortedFrame_size (b k w : ℕ) : (sortedFrame b k w).size ≤
    1 + 2^b * (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + (w+b) + b^2*(24*(w+b)+1)) := by
  have hh (i : Fin (2^b)) (j : Fin (w+b)) : (stampBits (k := k) i (position w i.val) j).size ≤ 1 := by
    let f (e : Expr (Expanded b k w)) := e.size
    have h := congrFun (prepend_map f (fun t => .input (i,ordinalPin k w t))
      (fun t => .const (position w i.val t))) j
    have eq : prepend (fun _ : Fin b => 1) (fun _ : Fin w => 1) = (fun _ => 1) := by
      have he := prepend_map (fun _ : Unit => (1 : ℕ)) (fun _ : Fin b => ()) (fun _ : Fin w => ())
      exact he.symm
    exact (h.trans (congrFun eq j)).le
  have hs := Frame.step_size_le (Frame.initial (id : Expanded b k w → _))
    (fun ij : Pins b (w+b) => stampBits ij.1 (position w ij.1.val) ij.2) 1 (fun ij => hh ij.1 ij.2)
  change (stamped b k w).size ≤ _ at hs
  simp only [Frame.initial_size, Pins,Fintype.card_prod,Fintype.card_fin,mul_one,zero_add] at hs
  have h₁ := expanded_size b k w
  have h₂ := phases_size b le_rfl (expanded b k w)
  have h₃ := phases_size b le_rfl (stamped b k w)
  have h₄ := source_size b k w
  simp only [sortedFrame, Frame.select_size,Frame.withInput_size,Frame.subst_size,inverse,first]
  nlinarith only [hs,h₁,h₂,h₃,h₄]

/-- The same permutation describes the ordered payloads and the returned marker
addresses. Equal cell keys retain original ordinal order. -/
theorem sortedFrame_values {b k w : ℕ} (x : Stable.Input b k w → Bool) (fit : 2^b ≤ 2^w) :
    ∃ π : Equiv.Perm (Fin (2^b)),
      Monotone (fun u => 2*Stable.key x (π u)*2^b+(π u).val) ∧
      (∀ u, value (fun j => (sortedFrame b k w).eval x (.inl u,j)) = Stable.weight x (π u)) ∧
      ∀ u, value (fun j => (sortedFrame b k w).eval x (.inr u,j)) = (π.symm u).val := by
  let y := (source b k w).eval x
  let s := (first b k w).eval x
  obtain ⟨π,hπ⟩ := phases_order (expanded b k w) y
  have wire (u j) : s (u,j) = code x (π u) j := by
    rw [show s (u,j) = (phases b le_rfl (expanded b k w)).eval y (u,j) from Frame.subst_eval _ _ _ _,
      hπ,expanded_eval,source_word]
  refine ⟨π,?_,?_,?_⟩
  · intro i j hij
    have hn := Nat.div_le_div_right (c := 2^w) (phases_monotone (expanded b k w) y hij)
    simpa only [hπ,expanded_eval,y,source_word,code_rank] using hn
  · intro u
    unfold Stable.weight
    apply congrArg value
    funext j
    simp only [sortedFrame,Frame.subst_eval,Frame.select_eval,Sum.elim_inl]
    change (inverse b k w).withInput.eval s (.inl (u,weightPin k b j)) = _
    rw [Frame.withInput_eval_inl,wire]
    simp [code]
  · intro u
    have bits (l j) : (stamped b k w).eval s (l,j) =
        prepend ((numberWords b).symm (π l)) (position w l.val) j := by
      rw [stamp_eval]
      simp only [wire,code,record_ordinal]
    have get (j : Fin w) : (sortedFrame b k w).eval x (.inr u,j) = position w (π.symm u).val j := by
      simp only [sortedFrame,Frame.subst_eval,Frame.select_eval,Sum.elim_inr]
      change (inverse b k w).withInput.eval s (.inr (u,j)) = _
      rw [Frame.withInput_eval_inr,inverse,Frame.select_eval]
      exact restore _ s π (fun i => position w i.val) bits u j
    simp only [get,position,value_encode,Fin.val_ofNat,Nat.mod_eq_of_lt ((π.symm u).isLt.trans_le fit)]

end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryRanges
section
/-! # Compact intervals of the public cell directory

Two rows at a cell key bracket its original word ordinals. Sorting all words globally
returns one contiguous interval between the two markers, in precisely the original
order within the cell. Zero-length sections have adjacent markers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort

/-- Words between two source ordinals in their common cell. Other cells and padding
can appear anywhere in the raw rectangle. -/
def inside {n : ℕ} (key : Fin n → ℕ) (lo hi : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (key i = key lo ∧ lo < i ∧ i < hi)

/-- Natural address of the indicated word after the left marker in the sorted table. -/
def innerIndex {n : ℕ} (lo hi : Fin n) (i : Fin (hi.val-lo.val-1)) : Fin n :=
  ⟨lo.val+1+i.val,by have := hi.isLt; have := i.isLt; omega⟩

private theorem key_mono {b : ℕ} (key : Fin (2^b) → ℕ) (π : Equiv.Perm (Fin (2^b)))
    (hrank : Monotone fun i => 2*key (π i)*2^b+(π i).val) : Monotone (key ∘ π) := by
  intro i j hij
  have h := hrank hij
  change 2*key (π i)*2^b+(π i).val ≤ 2*key (π j)*2^b+(π j).val at h
  change key (π i) ≤ key (π j)
  by_contra! hbad
  have hh := Nat.mul_le_mul_right (2^b) (show 2*key (π j)+1 ≤ 2*key (π i) by omega)
  rw [Nat.succ_mul] at hh
  have := (π j).isLt
  omega

private theorem key_stable {b : ℕ} (key : Fin (2^b) → ℕ) (π : Equiv.Perm (Fin (2^b)))
    (hrank : Monotone fun i => 2*key (π i)*2^b+(π i).val) {i j : Fin (2^b)}
    (eqn : key (π i) = key (π j)) : i < j ↔ π i < π j := by
  have weak (l r : Fin (2^b)) (hl : l ≤ r) (eq : key (π l) = key (π r)) : π l ≤ π r := by
    have h := hrank hl
    change 2*key (π l)*2^b+(π l).val ≤ 2*key (π r)*2^b+(π r).val at h
    rw [eq,Nat.add_le_add_iff_left] at h
    exact h
  exact ⟨fun h => lt_of_le_of_ne (weak i j h.le eqn) (π.injective.ne h.ne),
    fun h => lt_of_not_ge (fun hn => h.not_ge (weak j i hn eqn.symm))⟩

/-- In the actual sorted table, the rows between the returned marker positions are
exactly the cell's indicated raw words, with no holes and no change of order. -/
theorem inside_sorted {b : ℕ} (key : Fin (2^b) → ℕ) (π : Equiv.Perm (Fin (2^b)))
    (hrank : Monotone fun i => 2*key (π i)*2^b+(π i).val) (lo hi : Fin (2^b))
    (same : key lo = key hi) :
    List.ofFn (fun j => π (innerIndex (π.symm lo) (π.symm hi) j)) = inside key lo hi := by
  let l := π.symm lo
  let r := π.symm hi
  let pos := innerIndex l r
  let pick := π ∘ pos
  have left : π l = lo := π.apply_symm_apply lo
  have right : π r = hi := π.apply_symm_apply hi
  have eqKey (u : Fin (2^b)) (hu : l < u) (hv : u < r) : key (π u) = key lo := by
    have h₁ := key_mono key π hrank hu.le
    have h₂ := key_mono key π hrank hv.le
    change key (π l) ≤ key (π u) at h₁
    change key (π u) ≤ key (π r) at h₂
    rw [left] at h₁
    rw [right,← same] at h₂
    exact h₂.antisymm h₁
  have bounds (j : Fin (r.val-l.val-1)) : l < pos j ∧ pos j < r := by
    change l.val < l.val+1+j.val ∧ l.val+1+j.val < r.val
    have := j.isLt
    omega
  have strict : StrictMono pick := by
    intro i j h
    apply (key_stable key π hrank ((eqKey _ (bounds i).1 (bounds i).2).trans
      (eqKey _ (bounds j).1 (bounds j).2).symm)).mp
    change l.val+1+i.val < l.val+1+j.val
    omega
  have sameMem (u : Fin (2^b)) : u ∈ List.ofFn pick ↔ u ∈ inside key lo hi := by
    simp only [inside,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_ofFn]
    constructor
    · rintro ⟨j,rfl⟩
      have bds := bounds j
      have hk := eqKey _ bds.1 bds.2
      refine ⟨hk,?_,?_⟩
      · rw [← left]
        exact (key_stable key π hrank (left ▸ hk.symm)).mp bds.1
      · rw [← right]
        exact (key_stable key π hrank (hk.trans (right ▸ same))).mp bds.2
    · rintro ⟨hk,hl,hr⟩
      let i := π.symm u
      have eqn : π i = u := π.apply_symm_apply _
      have a : l < i := (key_stable key π hrank (by rw [left,eqn,hk])).mpr (by rwa [left,eqn])
      have z : i < r := (key_stable key π hrank (by rw [eqn,right,hk,same])).mpr (by rwa [eqn,right])
      let j : Fin (r.val-l.val-1) := ⟨i.val-(l.val+1),by change l.val < i.val at a; change i.val < r.val at z; omega⟩
      have hp : pos j = i := Fin.ext (by change l.val+1+(i.val-(l.val+1)) = i.val; change l.val < i.val at a; omega)
      exact ⟨j,by simp [pick,hp,eqn]⟩
  have hp := (List.perm_ext_iff_of_nodup (List.nodup_ofFn_ofInjective strict.injective)
    ((List.nodup_finRange _).filter _)).mpr sameMem
  have mono : Monotone (id : Fin (2^b) → Fin (2^b)) := monotone_id
  exact hp.eq_of_pairwise' strict.monotone.sortedLE_ofFn.pairwise
    (List.Pairwise.filter _ (List.ofFn_id _ ▸ mono.sortedLE_ofFn.pairwise))

/-- Width read by subtracting the two sorted marker addresses and skipping the
left marker. -/
theorem interval_count {b : ℕ} (key : Fin (2^b) → ℕ) (π : Equiv.Perm (Fin (2^b)))
    (hrank : Monotone fun i => 2*key (π i)*2^b+(π i).val) (lo hi : Fin (2^b))
    (same : key lo = key hi) :
    (π.symm hi).val-(π.symm lo).val-1 = (inside key lo hi).length := by
  simpa only [List.length_ofFn] using congrArg List.length (inside_sorted key π hrank lo hi same)

end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end
