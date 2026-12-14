-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0350a
import OAI.Fused.B0328
import OAI.Fused.B0211
import OAI.Computability.BorderVNP.PackedBankPhysical
import OAI.Fused.B0256

-- SOURCE OAI.Computability.BorderVNP.PackedOldDirectory
section
/-! # Producing the old-cable part of the successor directory

The incoming site pointers and charge/orientation bits are read at stable cable IDs.
Spans and inverse-seed numbers are computed in batches from the physical inputs. Together
they form the actual source of the old-band, hook and residual serializers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows
open VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

/-- Relabel only the actual cables before allocating their intervals in public row order. -/
noncomputable def densePack {D M : ℕ} {P R : Type*} {bits : P → ℕ} (p : Pack D P bits R)
    (slot : p.layout.Edge ↪ Fin M) : Pack D P bits R :=
  ⟨Names.denseLayout p.layout slot, Names.tables p.layout (Names.denseRank p.layout slot).toEmbedding
    (fun i => p.layout.src ((Names.denseRank p.layout slot).symm i)) p.2⟩

/-- Bit pins copied from the old site/edge table. Padding sites only enter virtual rows. -/
structure Columns (σ : Type*) (M D w : ℕ) where
  /-- True precisely when a sparse old ID carries a cable. -/
  occupied : Fin M → σ
  /-- Orientation of the old cable in the selected bin. -/
  positive : Fin M → σ
  /-- Stable names of its source and target sites. -/
  endpoint : Fin M → Bool → Fin w → σ
  /-- Stable destination site of a virtual slot. -/
  padding : Serializer.Row M D → Fin w → σ

private abbrev Stage (σ : Type*) (M D w : ℕ) :=
  σ ⊕ (((Fin M × Band D) × CutCircuit.Result × Fin w) ⊕ (Fin M × Fin D × Fin w))

private def select {σ : Type*} {M D k w : ℕ} [NeZero D] (p : PublicPopulation.Pins (Fin M) σ k w)
    (col : Columns σ M D w) (z : Serializer.Row M D × Serializer.DirectoryInput w) : Stage σ M D w :=
  let r := z.1
  match z.2 with
  | .inl .occupied => .inl (col.occupied r.1)
  | .inl .charged => .inl (p.active r.1)
  | .inl .positive => .inl (col.positive r.1)
  | .inr (.oldSrc,j) => .inl (col.endpoint r.1 true j)
  | .inr (.oldDst,j) => .inl (col.endpoint r.1 false j)
  | .inr (.pad,j) => .inl (col.padding r j)
  | .inr (.span,j) => .inr (.inl ((r.1,r.2.1),.span,j))
  | .inr (.seed,j) => .inr (.inr (r.1,r.2.1.elim 0 Prod.fst,j))

private theorem span_eq {D m M : ℕ} [NeZero D] {K : Type*} {P : Type*} {bits : P → ℕ}
    (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin M) {A : Type} (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (names : A → ℕ) (c : p.layout.Edge) (b : Band D) :
    (CutCircuit.liveDescriptor p.layout slot bin perm m names c b).span =
      (layout (densePack p slot).layout (CutCircuit.denseBin p.layout slot bin) perm m).width
        (Names.denseSlot p.layout slot c,b) := by
  cases hb : bin c with
  | none =>
    rw [CutCircuit.live_frozen p.layout slot bin perm m names c hb b]
    apply Eq.symm
    apply frozen_width
    simpa only [CutCircuit.denseBin,Function.comp_apply,Equiv.symm_apply_apply] using hb
  | some a =>
    rw [CutCircuit.live_charged p.layout slot bin perm m names c a hb b]
    exact (descriptor_width _ _ _ _ _ _ _).symm

/-- Assemble every row required by the old-band serializer on the same physical dense pack.
The frame is selected before the old layout, its table entries, bins and orientations. -/
theorem old_directory_frames {D m : ℕ} [NeZero D] {K : Type*} [Field K]
    (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ C E : ℕ, ∀ (nSites M nSeeds k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (col : Columns σ M D w) (code : A ↪ Fin (2^k))
      (seed : A ≃ Fin nSeeds) (perm : Fin D → Equiv.Perm A), nSeeds ≤ 2^w →
      ∃ f : Frame σ (Serializer.Row M D × Serializer.DirectoryInput w),
        f.size ≤ (PublicPopulation.offsets p).size +
          PoolCircuit.scatterCost (Fintype.card A) M D C E k w +
          M*Fintype.card (Band D)*(48*w) + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) +
          (1 + D * (2*(Fintype.card A+M+1)*PublicPopulation.laneCost
            (Nat.clog 2 (Fintype.card A+M)) k w)) ∧
        ∀ {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (bin : pack.layout.Edge → Option A)
          (positive : pack.layout.Edge → Bool) (oldSite : pack.layout.Site ↪ Fin nSites)
          (slot : pack.layout.Edge ↪ Fin M) (x : σ → Bool)
          (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e (densePack pack slot) A),
          PublicPopulation.Represents p pack.layout bin slot code x →
          (∀ a, count pack.layout bin a < 2^w) →
          (∀ c, value (x ∘ p.width (slot c)) = pack.layout.width c) →
          (∀ u, x (col.occupied u) = true ↔ u ∈ Set.range slot) →
          (∀ c, x (col.positive (slot c)) = positive c) →
          (∀ c, value (x ∘ col.endpoint (slot c) true) = (oldSite (pack.layout.src c)).val ∧
            value (x ∘ col.endpoint (slot c) false) = (oldSite (pack.layout.dst c)).val) →
          (∀ r, value (x ∘ col.padding r) = (siteRows e (densePack pack slot) oldSite seed.toEmbedding
            (dummy (Names.rowSlot (bandCandidate e nSeeds r.2.2 r.1 r.2.1)))).val) →
          ∀ r, Serializer.DirectoryRepresents e (densePack pack slot)
            (CutCircuit.denseBin pack.layout slot bin) perm (positive ∘ (Names.denseSlot pack.layout slot).symm)
            oldSite (CutCircuit.denseRows pack.layout slot) seed.toEmbedding dummy r
            (fun t => f.eval x (r,.inl t)) (fun t => value (fun j => f.eval x (r,.inr (t,j)))) := by
  obtain ⟨C,E,sc⟩ := CutCircuit.live_cut_frames D m hm
  refine ⟨C,E,fun nSites M nSeeds k w A σ _ _ p col code seed perm hn => ?_⟩
  obtain ⟨cuts,hc,ec⟩ := sc M k w p code perm
  obtain ⟨inv,hi,ei⟩ := PoolCircuit.inverse_seed_frames D k w p code
    (fun a => (seed a).castLE hn) perm
  let raw := parallelFrame (Frame.initial (id : σ → σ)) (parallelFrame cuts inv)
  let out := raw.select (select p col)
  refine ⟨out,?_,?_⟩
  · simp only [out,Frame.select_size,raw,parallelFrame_size,Frame.initial_size,zero_add]
    exact Nat.add_le_add hc (by simpa only [Fintype.card_fin] using hi)
  · intro P bits pack bin positive oldSite slot x dummy hx fit widths occupied orient endpoints pad r
    let L := (densePack pack slot).layout
    let f := CutCircuit.denseBin pack.layout slot bin
    let old := CutCircuit.denseRows pack.layout slot
    let q := Names.denseSlot pack.layout slot
    have hrow (c : pack.layout.Edge) : old (q c) = slot c := by simp [old,q,CutCircuit.denseRows]
    have hbin (c : pack.layout.Edge) : f (q c) = bin c := by simp [f,q,CutCircuit.denseBin]
    constructor
    · simp only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,Frame.initial_eval,id_eq,occupied]
      constructor
      · rintro ⟨c,h⟩
        exact ⟨q c,(hrow c).trans h⟩
      · rintro ⟨z,h⟩
        obtain ⟨c,rfl⟩ := q.surjective z
        exact ⟨c,(hrow c).symm.trans h⟩
    · intro z hz
      obtain ⟨c,rfl⟩ := q.surjective z
      have h := (hrow c).symm.trans hz
      simp only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,Frame.initial_eval,id_eq,← h]
      exact ⟨(hx.active c).trans (congrArg Option.isSome (hbin c).symm),
        (orient c).trans (congrArg positive (q.symm_apply_apply c).symm)⟩
    · intro z hz
      obtain ⟨c,rfl⟩ := q.surjective z
      have h := (hrow c).symm.trans hz
      simp only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,parallelFrame_eval_inr,
        Frame.initial_eval,id_eq,← h]
      have hsrc : L.src (q c) = pack.layout.src c := Names.src_slot _ _ _ c
      have hdst : L.dst (q c) = pack.layout.dst c := Names.dst_slot _ _ _ c
      refine ⟨(endpoints c).1.trans (congrArg (fun z => (oldSite z).val) hsrc.symm),
        (endpoints c).2.trans (congrArg (fun z => (oldSite z).val) hdst.symm),?_⟩
      exact (ec pack.layout bin slot x hx fit widths c r.2.1 .span).trans
        ((span_eq pack slot bin perm _ c r.2.1).trans (Serializer.emittedSpan_eq _ _ _ _ _ _).symm)
    · simpa only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,Frame.initial_eval,id_eq,Function.comp_def] using pad r
    · intro z hz d hband a ha
      obtain ⟨c,rfl⟩ := q.surjective z
      have h := (hrow c).symm.trans hz
      have key := hx.address c a ((hbin c).symm.trans ha)
      simpa only [out,Frame.select_eval,select,raw,parallelFrame_eval_inr,← h,hband,
        Option.elim_some,Fin.val_castLE,Equiv.toEmbedding_apply] using ei x (slot c) a key d

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankInheritedDense
section
/-! # Inherited site words in public sparse and dense cable order

The old private table uses its own cable addresses. Relabeling a cable in the
public array or compacting the occupied rows pulls back each original bit
with its original lane ordinal. Virtual rows have no lanes and introduce no
extra input or observation. The same formula holds for tagged and field tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals DirectoryCircuit
open Diagonal.CellEntries
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
  (rows : N.Edge ↪ Fin M) (dummy : Fin M → N.Site)

/-- Pull the site-local input words on a public cable array back to the live
old incidents and their actual bit indices. No virtual array entry is read. -/
noncomputable def liveWords (v : N.Site)
    (w : ∀ z : Incident (Names.layout N rows dummy) v, Fin ((Names.layout N rows dummy).width z.val) → Bool)
    (z : Incident N v) (k : Fin (N.width z.val)) : Bool :=
  w ⟨Names.slot N rows z.val, z.property.imp (fun h => (Names.src_slot N rows dummy z.val).trans h)
    (fun h => (Names.dst_slot N rows dummy z.val).trans h)⟩
    (Fin.cast (Names.width_slot N rows dummy z.val).symm k)

/-- Exact old row of a named physical array, pointwise before any private contraction. -/
theorem named_table {R : Type*} (t : N.Tables R) (v : N.Site)
    (w : ∀ z : Incident (Names.layout N rows dummy) v, Fin ((Names.layout N rows dummy).width z.val) → Bool)
    (port : ∀ u : {u : P // N.attach u = v}, Fin (bits u.val) → Bool) :
    Names.tables N rows dummy t v w port = t v (liveWords N rows dummy v w) port := rfl

/-- Unoccupied virtual rows contribute no bit to any old site. -/
theorem no_virtual_input (r : Fin M) (hr : r ∉ Set.range rows) :
    IsEmpty (Fin ((Names.layout N rows dummy).width (Names.rowSlot r))) := by
  rw [(Names.unused_row N rows dummy r hr).2.2]
  infer_instance

variable {K : Type*} [Field K] {m : ℕ} [NeZero D] (e : PaidIdentity K D m) (p : Pack D P bits K)
    (slot : p.layout.Edge ↪ Fin M) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

private noncomputable abbrev dense := densePack p slot
private noncomputable abbrev which := CutCircuit.denseBin p.layout slot bin
private noncomputable abbrev orient := positive ∘ (Names.denseSlot p.layout slot).symm

variable (q : Counts e (dense p slot) (which p slot bin) perm)

private noncomputable abbrev next := output e (dense p slot) (which p slot bin) perm (orient p slot positive) first q

/-- The reconstructed input of the original site after the actual dense-save,
band split, cut and simultaneous profile insertion. -/
noncomputable def denseOldWords (y : (next e p slot bin perm positive first q).layout.Assignment)
    (v : p.layout.Site) : ∀ z : Incident p.layout v, Fin (p.layout.width z.val) → Bool :=
  liveWords p.layout (Names.denseRank p.layout slot).toEmbedding
    (fun k => p.layout.src ((Names.denseRank p.layout slot).symm k)) v
    (oldWireWords e (dense p slot) (which p slot bin) perm (orient p slot positive) first q y v)

/-- The dense successor reads the original field table once at these old words
and at the original external port words, on every assignment. -/
theorem dense_old_read (y : (next e p slot bin perm positive first q).layout.Assignment)
    (x : Ports bits) (v : p.layout.Site) :
    let out := next e p slot bin perm positive first q
    out.layout.read out.table y x (.inl v) =
      p.table v (denseOldWords e p slot bin perm positive first q y v) (oldPortWords p x v) :=
  old_table_read e (dense p slot) (which p slot bin) perm (orient p slot positive) first q y x v

/-- Arbitrary original tagged rows survive dense-save and the actual tagged
combining round with their old internal and external input ordinals. -/
theorem dense_tagged_read {Param Gadget : Type*} (tags : p.layout.Tables (Entry Param Gadget))
    (position : e.Entry → Gadget) (y : (next e p slot bin perm positive first q).layout.Assignment)
    (x : Ports bits) (v : p.layout.Site) :
    let src : Pack D P bits (Entry Param Gadget) := densePack ⟨p.layout,tags⟩ slot
    let out := roundTags src (which p slot bin) perm e position (orient p slot positive) first q
    out.layout.read out.table y x (.inl v) =
      tags v (denseOldWords e p slot bin perm positive first q y v) (oldPortWords p x v) :=
  old_tagged_read e (dense p slot) (which p slot bin) perm (orient p slot positive) first q
    (densePack (⟨p.layout,tags⟩ : Pack D P bits (Entry Param Gadget)) slot).table position y x v

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoundProfiles
section
/-! # Matched-size and guessed-histogram words for a physical combining round

The same population used to cut the cables supplies the block number for every seed.
All other words come from the fixed guessed bits. The Boolean count checks and the tensor
summands therefore use exactly the same profile, including at seeds with zero blocks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open VPVNP.VerifierNetwork ParseBatchSort BankCircuit
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- All input words of the paid-bank computation, evaluated on the real profile bits. -/
theorem histogram_frames (hm : 0 < m) :
    ∃ C E : ℕ, ∀ (M k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (code : A ↪ Fin (2^k)) (perm : Fin D → Equiv.Perm A)
      (guess : A → Fin e.count → Fin w → σ),
      ∃ f : Frame σ (A × Option (Fin e.count) × Fin w),
        f.size ≤ (PublicPopulation.frame p code).size + 2 + Fintype.card A * (C*(w+1)^E) ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
          (slot : N.Edge ↪ Fin M) (x : σ → Bool),
          PublicPopulation.Represents p N bin slot code x → (∀ a, count N bin a < 2^w) →
          let j := blocks (Names.denseLayout N slot) (CutCircuit.denseBin N slot bin) perm m
          (∀ a, value (fun i => f.eval x (a,none,i)) = j a) ∧
          (∀ a t i, f.eval x (a,some t,i) = x (guess a t i)) := by
  obtain ⟨C,E,hdir⟩ := PoolCircuit.directory_frames D m hm
  refine ⟨C,E,fun M k w A σ _ _ p code perm guess => ?_⟩
  obtain ⟨dir,hs,he⟩ := hdir w perm
  let pop := PublicPopulation.frame p code
  let result := parallelFrame (Frame.initial (id : σ → σ)) (dir.subst pop)
  let read (z : A × Option (Fin e.count) × Fin w) : σ ⊕ (A × PoolCircuit.LocalWord D × Fin w) :=
    z.2.1.elim (.inr (z.1,.inl 2,z.2.2)) (fun t => .inl (guess z.1 t z.2.2))
  refine ⟨result.select read,?_,?_⟩
  · simp only [Frame.select_size,result,parallelFrame_size,Frame.initial_size,zero_add,Frame.subst_size]
    exact (Nat.add_le_add_left hs _).trans_eq (by dsimp [pop]; omega)
  · intro P bits N bin slot x hx fit j
    let L := Names.denseLayout N slot
    let labels := CutCircuit.denseBin N slot bin
    have hp := PublicPopulation.frame_count p L labels (CutCircuit.denseRows N slot) code x
      (CutCircuit.dense_represents N slot bin p code x hx)
      (fun a => (CutCircuit.dense_count N slot bin a).trans_lt (fit a))
    constructor
    · intro a
      simpa [read,result,Frame.subst_eval,PoolCircuit.localWord,j,L,labels] using
        he L labels (pop.eval x) hp a (.inl 2)
    · intro a t i
      simp [read,result]

/-- A fixed multiplier bounds the word widths of every seed-bank cable at an accepted profile. -/
noncomputable def widthMultiplier : ℕ := 1 + ∑ u : TemplateEdge e, (BankCircuit.operand e u).2

/-- Every seed profile has at most as many blocks as the total incoming width of one of its bins. -/
theorem blocks_le_count {P : Type*} {bits : P → ℕ} (N : Network D P bits) {A : Type}
    (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (a : A) :
    blocks N bin perm m a ≤ count N bin (perm 0 a) := by
  let f := fun i : Fin D => count N bin (perm i a) / D
  have hmin : Epoch.leastCount f ≤ f 0 := Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ 0))
  exact (Nat.div_le_self _ _).trans (hmin.trans (Nat.div_le_self _ _))

/-- The physical cable widths of the successor fit a word if the fixed bank multiplier times
each input population fits. This bound is independent of the history's actual histogram. -/
theorem physical_width_fits {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm) {nSites nEdges nSeeds w : ℕ}
    (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
    (room : ∀ a, widthMultiplier e * count p.layout bin a < 2^w) (a : A) (u : TemplateEdge e) :
    BankCircuit.physical e p bin perm positive first q oldSite old seed a u .width < 2^w := by
  let j := blocks p.layout bin perm m a
  have hterm (t : Fin e.count) : (q a).val t ≤ j :=
    (Finset.single_le_sum (f := (q a).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans_eq
      (profileCounts_total e _ q a)
  let mul := (BankCircuit.operand e u).2
  have hm : mul ≤ widthMultiplier e :=
    (Finset.single_le_sum (f := fun z => (BankCircuit.operand e z).2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ u)).trans (Nat.le_add_left _ _)
  have hwidth : BankCircuit.physical e p bin perm positive first q oldSite old seed a u .width ≤ mul*j := by
    rw [← BankCircuit.read_physical e p bin perm positive first q oldSite old seed a u .width]
    rcases u with u | ⟨t,v⟩ | ⟨t,z⟩
    · exact (Nat.mul_comm _ _).le
    · exact (Nat.mul_le_mul_right _ (hterm t)).trans_eq (Nat.mul_comm _ _)
    · exact (Nat.mul_le_mul_right _ (hterm t)).trans_eq (Nat.mul_comm _ _)
  exact hwidth.trans_lt ((Nat.mul_le_mul hm (blocks_le_count p.layout bin perm a)).trans_lt (room _))

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTaggedHistoryDense
section
/-! # Saving an adaptive physical step in stable public row order

The directory stores only live cable rows, ordered by their public
addresses. A row permutation carries its charge and midpoint with it.
The tensor, total charged length and the full vector of tile populations
are consequently preserved before preparing the next round.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedPack

open Crossing Cover Epoch Packing CombiningStep
open scoped BigOperators Classical

variable {D d r : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ} {K : Type*}
    (p : PlacedPack D P bits K I d) (number : p.pack.layout.Edge ↪ Fin r)

/-- Save the placed pack in the same live row order used by the public
directory, retaining the host site, charge and midpoint of each real cable. -/
noncomputable def dense : PlacedPack D P bits K I d where
  pack := DirectoryCircuit.densePack p.pack number
  site := p.site
  charged := p.charged ∘ (Names.denseSlot p.pack.layout number).symm
  midpoint := p.midpoint ∘ (Names.denseSlot p.pack.layout number).symm

/-- Every external tensor entry survives the actual dense save. -/
theorem dense_tensor [CommSemiring K] (x : Ports bits) :
    (p.dense number).pack.tensor x = p.pack.tensor x :=
  Names.value_denseLayout p.pack.layout number p.pack.table x

/-- Original endpoint coordinates at the stable live row. -/
theorem dense_endpoints (c : p.pack.layout.Edge) :
    (p.dense number).pack.layout.src (Names.denseSlot p.pack.layout number c) = p.pack.layout.src c ∧
    (p.dense number).pack.layout.dst (Names.denseSlot p.pack.layout number c) = p.pack.layout.dst c :=
  ⟨Names.src_slot p.pack.layout _ _ c, Names.dst_slot p.pack.layout _ _ c⟩

/-- The dense row keeps the original integral bit width. -/
theorem dense_width (c : p.pack.layout.Edge) :
    (p.dense number).pack.layout.width (Names.denseSlot p.pack.layout number c) = p.pack.layout.width c :=
  Names.width_slot p.pack.layout _ _ c

/-- The physical charge and chosen midpoint are carried at the saved row. -/
theorem dense_marks (c : p.pack.layout.Edge) :
    (p.dense number).charged (Names.denseSlot p.pack.layout number c) = p.charged c ∧
    (p.dense number).midpoint (Names.denseSlot p.pack.layout number c) = p.midpoint c := by
  exact ⟨congrArg p.charged ((Names.denseSlot p.pack.layout number).symm_apply_apply c),
    congrArg p.midpoint ((Names.denseSlot p.pack.layout number).symm_apply_apply c)⟩

/-- The charged length on the quotient host is preserved cable by cable. -/
theorem dense_length : (p.dense number).length = p.length := by
  unfold length chargedLength
  refine (Fintype.sum_equiv (Names.denseSlot p.pack.layout number) _ _ fun c => ?_).symm
  rw [(p.dense_marks number c).1, p.dense_width number c,
    (p.dense_endpoints number c).1, (p.dense_endpoints number c).2]
  rfl

/-- The positive-length and charged test with the actual chosen midpoint
selects exactly the old cable at each tile. -/
theorem dense_occupies (t : I → Deck (d+1)) (c : p.pack.layout.Edge) :
    (p.dense number).occupies t (Names.denseSlot p.pack.layout number c) ↔ p.occupies t c := by
  unfold occupies
  rw [(p.dense_marks number c).1, (p.dense_endpoints number c).1,
    (p.dense_endpoints number c).2, (p.dense_marks number c).2]
  rfl

/-- Each tile retains its exact integral population of positive-length
charged widths, including all boundary midpoint choices. -/
theorem dense_population (t : I → Deck (d+1)) :
    testedWidth (p.dense number).pack.layout.width ((p.dense number).occupies t) =
      testedWidth p.pack.layout.width (p.occupies t) := by
  unfold testedWidth
  refine (Fintype.sum_equiv (Names.denseSlot p.pack.layout number) _ _ fun c => ?_).symm
  rw [p.dense_occupies number t c, p.dense_width number c]

/-- The physical concentration read by the next round is identical. -/
theorem dense_concentration : (p.dense number).concentration = p.concentration := by
  unfold concentration
  simp_rw [p.dense_population number]

end Shortening.PlacedPack

namespace Shortening.Adaptive.Program

open Crossing

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    (e : PaidIdentity K D m)
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (step : ∀ (i : Fin b) (c : Fin k → Prepared good i.val),
      PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val))
    (size : ∀ (i : Fin b) (c : Fin k → Prepared good i.val), (step i c).Index e → ℕ)
    (number : ∀ (i : Fin b) (c : Fin k → Prepared good i.val) (q : (step i c).Index e),
      ((step i c).result e q).pack.layout.Edge ↪ Fin (size i c q))
    (closed : ∀ (i : Fin b) (c : Fin k → Prepared good i.val) (q : (step i c).Index e),
      good (i.val+1) (((step i c).result e q).dense (number i c q)))

/-- The actual successor is the densely saved output, using the live row
numbers derived at this histogram. Geometric closure only specifies the
admissible prepared states for the following step. -/
noncomputable def ofDenseClosed : Program (B := B) e (fun n (p : Prepared good n) => p.val) where
  step := step
  advance i c q := ⟨((step i c).result e q).dense (number i c q), closed i c q⟩
  tensor i c q x := ((step i c).result e q).dense_tensor (number i c q) x
  length i c q := ((step i c).result e q).dense_length (number i c q)
  concentration i c q := ((step i c).result e q).dense_concentration (number i c q)

/-- The saved successor of this concrete program supplies its tagged
history adapter at every node and histogram. -/
noncomputable def denseClosedStorage :
    Diagonal.CellEntries.ProgramStorage (ofDenseClosed e good step size number closed) :=
  fun i c q => Diagonal.CellEntries.Storage.dense ((step i c).result e q).pack.layout (number i c q)

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI
end
