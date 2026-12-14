-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0194x2
import OAI.Fused.B0177

-- SOURCE OAI.Computability.BorderVNP.ShortenStaticRowsOccupancy
section
/-!
# Occupancy of the static hook and retained rectangles

A charged, matched-prefix band occupies both hook rows. Every other band
occupies its retained row. A hook's seed is recovered from the original
bin by the inverse public direction permutation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable (e : PaidIdentity K D m) (p : Pack D P bits K)
variable {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

omit [Field K] [Fintype A] in
/-- Matched-prefix rows at the actual permuted source bin have one unique recovered seed. -/
theorem prefix_mem_iff (a : A) (d : Fin D) (c : p.layout.Edge) :
    (c, some (d,true)) ∈ (partition p.layout bin perm m).part a ↔ bin c = some (perm d a) := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2.2
  · exact fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,h⟩

omit [Field K] in
/-- The hook rectangle is occupied exactly for a direction prefix of a charged old cable. -/
theorem selected_iff (c : p.layout.Edge) (b : Band D) :
    (c,b) ∈ (partition p.layout bin perm m).selected ↔
      (bin c).isSome = true ∧ ∃ d : Fin D, b = some (d,true) := by
  constructor
  · intro h
    let t := partition p.layout bin perm m
    obtain ⟨⟨a,v⟩,he⟩ := t.edgeIndex.surjective ⟨(c,b),h⟩
    have hv : v.val = (c,b) := congrArg Subtype.val he
    have ha : (c,b) ∈ t.part a := hv ▸ v.property
    obtain ⟨hb,hc⟩ := (Finset.mem_filter.mp ha).2
    exact ⟨by rw [hc]; rfl, ⟨direction b,hb⟩⟩
  · rintro ⟨hc,d,rfl⟩
    cases h : bin c with
    | none => simp [h] at hc
    | some x =>
      let t := partition p.layout bin perm m
      have hs : (c, some (d,true)) ∈ t.part ((perm d).symm x) :=
        (prefix_mem_iff (m := m) p bin perm _ _ _).mpr (by rw [Equiv.apply_symm_apply]; exact h)
      exact (t.includeEdge _ ⟨(c,some (d,true)),hs⟩).property

omit [Field K] [Fintype A] in
private theorem prefix_preimage (a : A) (c : ↥((partition p.layout bin perm m).part a)) :
    ∃ (d : Fin D) (u : {u : p.layout.Edge // bin u = some (perm d a)}),
      (prefixEdge p.layout bin perm m a d u).val = c := by
  let d := direction c.val.2
  let u : {u : p.layout.Edge // bin u = some (perm d a)} := ⟨c.val.1, bin_selected p.layout bin perm m c⟩
  refine ⟨d,u,Subtype.ext ?_⟩
  change (c.val.1, some (d,true)) = c.val
  exact Prod.ext rfl (Finset.mem_filter.mp c.property).2.1.symm

/-- The explicit named hook rows exhaust the actual cut ports of the sewn graph. -/
theorem hook_exhaustive (u : (layout p.layout bin perm m).CutPorts (partition p.layout bin perm m).selected) :
    ∃ (a : A) (d : Fin D) (c : {c : p.layout.Edge // bin c = some (perm d a)}) (source : Bool),
      seedHook e p bin perm a d c source = Sum.inl u := by
  let t := partition p.layout bin perm m
  obtain ⟨⟨a,s⟩,hs⟩ := t.portIndex.surjective u
  cases s with
  | inl c =>
    obtain ⟨d,v,h⟩ := prefix_preimage p bin perm a c
    refine ⟨a,d,v,true,?_⟩
    change Sum.inl (t.includePort a (.inl (prefixEdge p.layout bin perm m a d v).val)) = Sum.inl u
    rw [h]
    exact congrArg Sum.inl hs
  | inr c =>
    obtain ⟨d,v,h⟩ := prefix_preimage p bin perm a c
    refine ⟨a,d,v,false,?_⟩
    change Sum.inl (t.includePort a (.inr (prefixEdge p.layout bin perm m a d v).val)) = Sum.inl u
    rw [h]
    exact congrArg Sum.inl hs

/-- The row number of a physical edge is identical in any two histogram branches. -/
theorem same_histogram_rows {nEdges nSeeds : ℕ} (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q r : Counts e p bin perm)
    (c : EdgeShape e p bin perm) :
    outputRows e p bin perm positive first q old seed c = outputRows e p bin perm positive first r old seed c := rfl

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenHookStaging
section
/-!
# Staging a cut hook separately at its two physical ends

Each incident cell ties its staging slice to the word of the physical hook.
The old end uses original-cable ordinals; the inserted end uses the common
crossing ordinals. The two records can therefore be evaluated in different
cell banks, with the hook itself carrying their shared cable word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing CellSparse

/-- Tie the appropriate staging slice to the actual cable word at one end of a physical hook. -/
def CutDescriptor.hookRow (d : CutDescriptor) (oldEnd : Bool) (copies : ℕ) (stage wire : Port) : Record :=
  .equal copies d.span (if oldEnd then d.oldPort stage else d.terminalPort stage) wire

/-- Semantic equality tested by a repeated slice-to-wire record in one cell bank. -/
def CutDescriptor.hookEq (d : CutDescriptor) (oldEnd : Bool) (copies : ℕ) (stage wire : Port)
    (bank : ℕ → Bool) : Prop :=
  ∀ copy < copies, ∀ i < d.span,
    bank ((if oldEnd then d.oldPort stage else d.terminalPort stage).atBit copy i) =
      bank (wire.atBit copy i)

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ) (positive : N.Edge → Bool) (a : A) (d : Fin D)
variable (e : {e : N.Edge // bin e = some (perm d a)})

/-- At the retained site, the sparse local equality record ties exactly the original cable
positions to their corresponding lanes of the hook word. -/
theorem oldHookEq_iff (copies : ℕ) (stage wire : Port) (bank : ℕ → Bool) :
    (descriptor N bin perm m binName e (some (d,true))).hookEq true copies stage wire bank ↔
      ∀ copy < copies, ∀ k : Fin ((layout N bin perm m).width (e.val,some (d,true))),
        bank (stage.atBit copy (N.bandOrder (label N bin perm m) e.val (some (d,true)) k).val.val) =
          bank (wire.atBit copy k.val) := by
  have hw := descriptor_width N bin perm m binName e (some (d,true))
  constructor
  · intro h copy hc k
    exact (congrArg bank (oldPort_atBit N bin perm m binName e (some (d,true)) stage copy k)).symm.trans
      (h copy hc k.val (k.isLt.trans_eq hw))
  · intro h copy hc i hi
    let k : Fin ((layout N bin perm m).width (e.val,some (d,true))) := ⟨i, hi.trans_eq hw.symm⟩
    exact (congrArg bank (oldPort_atBit N bin perm m binName e (some (d,true)) stage copy k)).trans (h copy hc k)

/-- At the inserted site, the local equality record uses the exact bundle ordinals of the
same hook. The orientation flag changes which terminal's staging area is supplied. -/
theorem terminalHookEq_iff (copies : ℕ) (stage wire : Port) (bank : ℕ → Bool) :
    (descriptor N bin perm m binName e (some (d,true))).hookEq false copies stage wire bank ↔
      ∀ copy < copies, ∀ k : Fin ((layout N bin perm m).width (e.val,some (d,true))),
        bank (stage.atBit copy ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).val) =
          bank (wire.atBit copy k.val) := by
  have hw := descriptor_width N bin perm m binName e (some (d,true))
  constructor
  · intro h copy hc k
    exact (congrArg bank (terminalPort_atBit N bin perm m binName positive a d e stage copy k)).symm.trans
      (h copy hc k.val (k.isLt.trans_eq hw))
  · intro h copy hc i hi
    let k : Fin ((layout N bin perm m).width (e.val,some (d,true))) := ⟨i, hi.trans_eq hw.symm⟩
    exact (congrArg bank (terminalPort_atBit N bin perm m binName positive a d e stage copy k)).trans (h copy hc k)

/-- Across all the interval records of one original cable, there is exactly one possible
staged old word for any given collection of physical band words. Empty bands need no bits. -/
theorem unique_oldStage (old : N.Edge)
    (read : ∀ b : Band D, Fin ((layout N bin perm m).width (old,b)) → Bool) :
    ∃! stage : Fin (N.width old) → Bool, ∀ b (k : Fin ((layout N bin perm m).width (old,b))),
      stage (N.bandOrder (label N bin perm m) old b k).val = read b k := by
  let E := N.bandIndex (label N bin perm m) old
  let get := fun q : Σ b : Band D, Fin ((layout N bin perm m).width (old,b)) => read q.1 q.2
  refine ⟨fun k => get (E.symm k),?_,?_⟩
  · intro b k
    exact congrArg get (E.symm_apply_apply ⟨b,k⟩)
  · intro stage hs
    funext k
    obtain ⟨⟨b,i⟩,rfl⟩ := E.surjective k
    exact (hs b i).trans (congrArg get (E.symm_apply_apply ⟨b,i⟩)).symm

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end
