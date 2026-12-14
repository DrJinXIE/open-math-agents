-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0030
import OAI.Computability.BorderVNP.PackedBankRoundSchema
import OAI.Fused.W0038
import OAI.Computability.BorderVNP.DiagonalTallyCellReports
import OAI.Computability.BorderVNP.PackedBankPublicNodes
import OAI.Fused.B0349x0
import OAI.Fused.W0027a
import OAI.Fused.W0035
import OAI.Fused.W0040
import OAI.Computability.BorderVNP.PackedInheritedWorkDirectory
import OAI.Computability.BorderVNP.PackedTerminalEndpointFields
import OAI.Computability.BorderVNP.PackedInheritedDenseOrder
import OAI.Fused.B0290
import OAI.Computability.BorderVNP.PackedInheritedFlatOrder
import OAI.Computability.BorderVNP.PackedInheritedParallelOrder
import OAI.Fused.B0348a
import OAI.Fused.B0242
import OAI.Fused.W0018a

-- SOURCE OAI.Computability.BorderVNP.PackedBankPrivateReplay
section
/-! # Induction on the original private-program replay

The property at a node is checked on its true normalized semantic state and
its actual saved private tapes. The base hypotheses are imposed independently
on each original leaf. No second enumeration of profiles or states is used.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round Diagonal.CellEntries Diagonal.ExternalSew
open scoped Classical
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {I P K : Type} [Fintype I] [Fintype P] [Field K]
  {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

variable (good : ∀ n (x : A n), Site.Programs (view n x).pack.layout → Prop)

/-- Restriction of the actual initial parallel bank to one group of its leaves,
including the physical incidence-width identification. -/
noncomputable def subInitial (n : ℕ) (a : Leaves k (A 0) (n+1))
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) (n+1) a).layout) (j : Fin k) :
    Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n (a j)).layout :=
  let children := fun j : Fin k => (parallelLeaves (fun x => (view 0 x).pack) n (a j)).layout
  fun v => (initial ⟨j,v⟩).castWidth ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq children j v))

/-- Base condition on the original leaves of the supplied parallel tape. -/
def LeavesWithin : (n : ℕ) → (a : Leaves k (A 0) n) →
    Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout → Prop
  | 0, a, initial => good 0 a (fun v => (initial v).castWidth (incoming_instances _ _))
  | n+1, a, initial => ∀ j, LeavesWithin n (a j) (subInitial (view := view) n a initial j)

set_option maxHeartbeats 1200000 in
/-- Induction through the literal existing replay. Each step uses the saved
programs of its selected children and its attained profile ordinal. -/
theorem replayPrivatePrograms_invariant
    (step : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
      (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout),
      (∀ j, good i.val (c j) (old j)) →
      good (i.val+1) (F.advance i c q) (F.savePrivatePrograms store rows number i c q old))
    (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (hleaf : LeavesWithin (view := view) good n a initial) (q : (F.system.histories n hn a).Index) :
    good n (RowTrace.state F.system n hn a q) (F.replayPrivatePrograms store rows number n hn a initial q) := by
  induction n with
  | zero => exact hleaf
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let i : Fin b := ⟨n,hl⟩
    let c (j : Fin k) := RowTrace.state F.system n hl.le (a j) (q.1 j)
    let old (j : Fin k) := F.replayPrivatePrograms store rows number n hl.le (a j)
      (subInitial (view := view) n a initial j) (q.1 j)
    apply step i c q.2 old
    intro j
    exact ih hl.le (a j) (subInitial (view := view) n a initial j) (hleaf j) (q.1 j)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankCellStatic
section
/-! # Static private-cell compiler premises for the actual sorted packet

The reports use the real little-endian count fields at the end of the
assignment. The record-count estimate counts one row per live incident
binding, independently of the number of generated guard nodes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing Shortening CellSparse CellAddresses InheritedBank DiagonalTallyCellReports
open scoped Classical
open private ordered_sum_le site_load_le from OAI.Fused.W0038
open private off from OAI.Fused.W0038

variable {D s n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
  (owner : Fin s → ℕ) (state : N.Site → Site)

private noncomputable abbrev load (c : ℕ) (ex : Bool) :=
  localRecords N ex (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) (fun v => cell v = c)

/-- A public row contributes one entry before the guard is expanded. All final
physical incidence ties together contribute at most one more local record
count, even in a cell containing self-loops or empty cables. -/
theorem record_count_le (c : ℕ) (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v) = cell v) :
    (directory owner N cell siteID edgeID portID state c reports).records.length ≤ 2*load N cell state c false := by
  let is := sites siteID owner c
  let rows (v : N.Site) := (state v).placedRows (off N cell siteID state v) (firstBox siteID owner state v) ++
    binding N cell siteID edgeID portID state v
  change (is.flatMap rows).length ≤ _
  rw [List.length_flatMap]
  apply ordered_sum_le N state false (fun v => cell v = c) is (sites_nodup _ _ _) (fun v hv =>
    (ho v).symm.trans (site_owner siteID owner hv)) (fun v => (rows v).length) 2
  intro v _
  let one := localRecords N false (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) (fun u => u = v)
  have h1 : (state v).rows.length ≤ one := by
    apply le_trans ?_ (site_load_le N state v).1
    unfold Site.staticNodes Directory.recordNodes
    omega
  have h2 := tieRows_le N false (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) (fun _ => True) v
  let equiv : Incident N v ≃ {z : N.Edge // True ∧ (N.src z = v ∨ N.dst z = v)} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩
  have cardEq : Fintype.card (Incident N v) + Fintype.card (Attached N v) = tieRows N (fun _ => True) v := by
    unfold tieRows
    apply congrArg₂ (· + ·) _ rfl
    convert! Fintype.card_congr equiv using 1
    congr! 2
  have ht : (binding N cell siteID edgeID portID state v).length ≤ one := by
    rw [binding,Placement.length_ties,cardEq]
    exact h2
  simp only [rows,List.length_append,Site.placedRows,List.length_map,two_mul]
  exact Nat.add_le_add h1 ht

/-- Report serialization contains exactly one fixed-width word per gadget. -/
theorem countFields_digits (base gadgets w : ℕ) :
    ((countFields base gadgets w).map List.length).sum = gadgets*w := by
  simp [countFields,List.map_ofFn,Function.comp_def]

/-- The actual compiler directory has its public, one-copy table, traversal
and list-length bounds at the paper's private-cell scales. -/
theorem compiler_static (c base gadgets digits M E : ℕ) (ho : ∀ v, owner (siteID v) = cell v)
    (schema : ∀ v, (state v).Schema) (hpub : load N cell state c false ≤ M) (hexp : load N cell state c true ≤ M)
    (hg : gadgets ≤ M+1) (hw : digits ≤ M+1) :
    let dir := directory owner N cell siteID edgeID portID state c (countFields base gadgets digits)
    dir.StaticBounds 1026 M ∧ Packet.storedMass dir ≤ 1026*(M+1)^2 ∧
      dir.records.length ≤ 4*(M+E+1)^3 ∧ dir.reportedCounts.length ≤ 4*(M+E+1)^3 ∧ dir.visitCount ≤ M := by
  intro dir
  obtain ⟨rec,box,store,visit⟩ := directory_load owner N cell siteID edgeID portID state c _ ho schema
  have len := record_count_le N cell siteID edgeID portID owner state c (countFields base gadgets digits) ho
  have square : M+1 ≤ (M+1)^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right (M+1) (Nat.succ_pos M)
  have hs : M ≤ 1026*(M+1)^2 := (Nat.le_succ M).trans (square.trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hc : M+1 ≤ (M+E+1)^3 :=
    (show M+1 ≤ M+E+1 by omega).trans (Nat.le_self_pow (by decide) (M+E+1))
  have hreport : dir.reportedCounts.length = gadgets := countFields_length _ _ _
  have hdigits : dir.reportWidth = gadgets*digits := countFields_digits _ _ _
  refine ⟨⟨?_,?_,?_,?_⟩,store.trans (hpub.trans hs),?_,?_,visit.trans hexp⟩
  · have h := Nat.mul_le_mul_left 1026 hpub
    have t := Nat.mul_le_mul_left 1026 square
    change dir.recordMass ≤ 1026*load N cell state c false+1 at rec
    omega
  · exact box.trans ((Nat.add_le_add_right hpub _).trans (Nat.le_mul_of_pos_left _ (by decide)))
  · rw [hdigits]
    exact (Nat.mul_le_mul hg hw).trans (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by decide))
  · exact hreport.le.trans (hg.trans (Nat.le_mul_of_pos_left _ (by decide)))
  · exact len.trans ((Nat.mul_le_mul_left 2 hpub).trans (Nat.mul_le_mul (by decide) ((Nat.le_succ M).trans hc)))
  · exact hreport.le.trans (hg.trans (hc.trans (Nat.le_mul_of_pos_left _ (by decide))))

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPublicCell
section
/-! # Public geometry load of the true final sorted site packet

Only public row words, guards, and the references to one-copy boxes are
charged in this pass. A private bottom truth table can be large while its
box contributes a single public reference. The final incidence bindings
add one fixed public equality for each live incident word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing Shortening CellSparse InheritedBank Finset
open scoped Classical
open private equalityCosts from OAI.Computability.BorderVNP.PackedBankBirthCharges
open private off from OAI.Fused.W0038
open private recordWordLength guardShift from OAI.Computability.BorderVNP.PackedBankInheritedPlacedMass

variable {D s n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
  (owner : Fin s → ℕ) (state : N.Site → Site)

/-- The public row and box-reference load used by the stable geometry frame. -/
noncomputable def publicLoad (c : ℕ) :=
  localRecords N false (fun v => (state v).publicNodes) (fun _ => 0) (fun v => cell v = c)

private noncomputable abbrev singleton (v : N.Site) :=
  localRecords N false (fun u => (state u).publicNodes) (fun _ => 0) (fun u => u = v)

private theorem group (c : ℕ) (ho : ∀ v, owner (siteID v) = cell v) (f : N.Site → ℕ) (C : ℕ)
    (one : ∀ v, f v ≤ C*singleton N state v) :
    ((sites siteID owner c).map f).sum ≤ C*publicLoad N cell state c := by
  let near := univ.filter fun v => cell v = c
  have h : (fun v => cell v = c) = (fun u => id u ∈ near) := by funext v; apply propext; simp [near]
  rw [publicLoad,h,localRecords_near,mul_sum,← List.sum_toFinset _ (sites_nodup siteID owner c)]
  apply (sum_le_sum (fun v _ => one v)).trans
  exact sum_le_sum_of_subset (fun v hv => by simpa [near] using (ho v).symm.trans (site_owner siteID owner (List.mem_toFinset.mp hv)))

private theorem site_le (v : N.Site) : (state v).publicNodes ≤ singleton N state v := by
  simp [singleton,localRecords,testedWidth,boxCost,recordCost]
  omega

/-- The public row-order cost of the final bindings uses the sparse structural
tile count, even if a previously supplied private factor table is much larger. -/
theorem binding_count_public (v : N.Site) :
    (binding N cell siteID edgeID portID state v).length ≤ singleton N state v := by
  rw [binding,Placement.length_ties]
  apply le_trans ?_ (tieRows_le N false (fun u => (state u).publicNodes) (fun _ => 0) (fun _ => True) v)
  unfold tieRows
  apply Nat.add_le_add_right
  let eq : Incident N v ≃ {z : N.Edge // True ∧ (N.src z = v ∨ N.dst z = v)} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩
  convert! (Fintype.card_congr eq).le using 1
  congr! 2

/-- The actual final public wiring word sequence, its guard syntax, and all
stored-box *references* have linear size in the public-only physical load. -/
theorem directory_public_load (c : ℕ) (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v) = cell v) :
    let dir := directory owner N cell siteID edgeID portID state c reports
    let M := publicLoad N cell state c
    (Packet.fieldList Packet.record dir.records).length ≤ 10*M+1 ∧
      dir.recordMass ≤ 1026*M+1 ∧ dir.boxes.length ≤ M := by
  intro dir M
  let is := sites siteID owner c
  let extra := binding N cell siteID edgeID portID state
  let rs (v : N.Site) := (state v).placedRows (off N cell siteID state v) (firstBox siteID owner state v) ++ extra v
  have each (v : N.Site) :
      ((rs v).flatMap Packet.record).length ≤ 10*singleton N state v ∧
      Directory.recordNodes (rs v) ≤ 1026*singleton N state v ∧ (state v).boxes.length ≤ singleton N state v := by
    let s := state v
    let placed := s.placedRows (off N cell siteID state v) (firstBox siteID owner state v)
    have words : (placed.flatMap Packet.record).length = (s.rows.flatMap Packet.record).length := by
      simp [placed,Site.placedRows,List.length_flatMap,Function.comp_def,recordWordLength]
    have guards : Directory.recordNodes placed = Directory.recordNodes s.rows := by
      simp only [placed,Site.placedRows,Directory.recordNodes,List.length_map,List.map_map,Function.comp_def,
        Record.rebaseBox_guardMassBound,guardShift]
    have h := equalityCosts (extra v) (by
      intro r hr; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr; exact ⟨_,_,_,_,rfl⟩)
    have links : (extra v).length ≤ singleton N state v := binding_count_public N cell siteID edgeID portID state v
    have ht := site_le N state v
    change (Packet.fieldList Packet.record s.rows).length + Directory.recordNodes s.rows + s.boxes.length ≤ _ at ht
    simp only [Packet.fieldList,List.length_cons] at ht
    change ((placed++extra v).flatMap Packet.record).length ≤ _ ∧ Directory.recordNodes (placed++extra v) ≤ _ ∧ s.boxes.length ≤ _
    rw [List.flatMap_append,List.length_append,words,h.1,Directory.recordNodes_append,guards,h.2]
    omega
  have words := group N cell siteID owner state c ho _ 10 (fun v => (each v).1)
  have guards := group N cell siteID owner state c ho _ 1026 (fun v => (each v).2.1)
  have boxes : (is.map (fun v => (state v).boxes.length)).sum ≤ M := by
    simpa only [one_mul] using group N cell siteID owner state c ho _ 1 (fun v => by simpa only [one_mul] using (each v).2.2)
  have records : dir.records = is.flatMap rs := rfl
  refine ⟨?_,(Directory.mergeSites_recordMass is _ rs reports).le.trans (Nat.add_le_add_right guards _),?_⟩
  · simp only [Packet.fieldList,List.length_cons,records,List.flatMap_assoc,List.length_flatMap]
    exact Nat.succ_le_succ (by simpa only [List.length_flatMap] using words)
  · change (is.flatMap fun v => (state v).boxes).length ≤ M
    exact (List.length_flatMap ..).le.trans boxes

/-- A site's marked geometry word tape occupies exactly its stored public
record word count, prior to final relocation. -/
theorem markedWords_le_public (s : Site) : s.markedWords.length ≤ s.publicNodes := by
  have h (r : Record) : (marked r).length = (Packet.record r).length := by
    have eq := congrArg List.length (marked_move 0 0 r)
    rw [List.length_map,recordWordLength] at eq
    exact eq
  have lengths : s.markedWords.length = (s.rows.flatMap Packet.record).length := by
    simp [Site.markedWords,List.length_flatMap,h]
  rw [lengths]
  have size := s.packetRows_le_publicNodes
  simp only [Packet.fieldList,List.length_cons] at size
  omega

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkHistogram
section
/-! # Work operands from the actual named histogram guess

The total count used by the origin and terminal programs is the sum of the
selected histogram. The individual paid counts are already wires of the
branch encoder. No new matched-count advice is required.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing ParseBatchSort VPVNP.VerifierNetwork Word Shortening Epoch Cover
open PackedHistoryCircuit.Normalized
open private totalExpr total_fits total_value total_nodes from OAI.Fused.B0290
open private zero zero_size from OAI.Fused.B0347
open scoped Classical

variable {S σ : Type*} [Fintype S] [Fintype σ] {count w : ℕ} (hist : Frame σ (S × Fin count × Fin w))

private noncomputable def optional (z : S × Option (Fin count) × Fin w) : (S × Fin count × Fin w) ⊕ Unit :=
  match z.2.1 with
  | none => .inr ()
  | some i => .inl (z.1,i,z.2.2)

/-- Recover the matched total and every paid multiplicity from the shared
physical guess columns. The total needs only the width of the accepted word. -/
theorem exists_counts :
    ∃ f : Frame σ (S × Option (Fin count) × Fin w), f.size ≤ hist.size + 2 +
      Fintype.card S*(2*count+1)*(100*(w+1)^2) ∧
      ∀ x a, let h := fun i => value (fun j => hist.eval x (a,i,j))
        (∑ i, h i) < 2^w → ∀ i : Option (Fin count),
          value (fun j => f.eval x (a,i,j)) = i.elim (∑ t, h t) h := by
  let src := (parallelFrame hist zero).select optional
  let expr := totalExpr (List.finRange count)
  obtain ⟨sum,hs,hf⟩ := exists_words (Frame.initial (id : S × Option (Fin count) × Fin w → _)) id (fun _ => expr)
  let pick (z : S × Option (Fin count) × Fin w) : (S × Option (Fin count) × Fin w) ⊕ (S × Fin w) :=
    z.2.1.elim (.inr (z.1,z.2.2)) (fun _ => .inl z)
  let f := (sum.withInput.select pick).subst src
  have hsrc : src.size ≤ hist.size+1 := by
    simpa only [src,Frame.select_size,parallelFrame_size] using Nat.add_le_add_left (zero_size (σ := σ)) hist.size
  have cost : sum.size ≤ 1 + Fintype.card S*(2*count+1)*(100*(w+1)^2) := by simpa [expr,total_nodes] using hs
  refine ⟨f,?_,?_⟩
  · simp only [f,Frame.subst_size,Frame.select_size,Frame.withInput_size]
    omega
  · intro x a h fit i
    cases i with
    | some i => simp [f,pick,src,optional,h]
    | none =>
      let env := fun i => value (fun j => src.eval x (a,i,j))
      have he (i : Fin count) : env (some i) = h i := by simp [env,h,src,optional]
      have hsum : ((List.finRange count).map (env ∘ some)).sum = ∑ t,h t := by
        rw [← List.ofFn_id,List.map_ofFn,List.sum_ofFn]
        exact Finset.sum_congr rfl fun i _ => he i
      have hg := hf (src.eval x) a
      simp only [Frame.initial_eval,id_eq] at hg
      have hh := hg (total_fits env _ (hsum.trans_lt fit))
      simpa only [f,pick,Frame.subst_eval,Frame.select_eval,Option.elim_none,Frame.withInput_eval_inr]
        using hh.trans ((total_value env _).trans hsum)

variable {D m k lev old : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {I B P : Type} [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I old}
variable (s : Stage m B lev child) (room : ∀ a, s.matched a < 2^w) (q : s.Index e)

/-- On the selected real histogram, the sum gate reads the matched count and
each paid template reads its own multiplicity. -/
theorem named_counts {src : Frame σ (((I → Deck (lev+1)) × B) × Fin e.count × Fin w)} {x : σ → Bool}
    (read : src.eval x = NamedReceipt.word s room q)
    (f : Frame σ (((I → Deck (lev+1)) × B) × Option (Fin e.count) × Fin w))
    (hf : ∀ a, let h := fun i => value (fun j => src.eval x (a,i,j))
      (∑ i, h i) < 2^w → ∀ t : Option (Fin e.count), value (fun j => f.eval x (a,t,j)) = t.elim (∑ i, h i) h) :
    ∀ a (t : Option (Fin e.count)), value (fun j => f.eval x (a,t,j)) = t.elim (s.matched a) (q a).val := by
  intro a t
  have h (i : Fin e.count) : value (fun j => src.eval x (a,i,j)) = (q a).val i := by
    rw [read]
    exact (NamedReceipt.word_value s room q a i).symm
  have ht : ∑ i, (q a).val i = s.matched a := (profile_iff_total (q a).val).mp (q a).property
  have hh := hf a
  dsimp only at hh
  simp only [h,ht] at hh
  exact hh (room a) t

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkStep
section
/-! # Permanent work/extent output of the actual named crossing node

The circuit reads the extents in the child rectangles, the physical guess
bits, and the stored cable rows. Its choice depends only on the static row
shapes and the port naming. Every attained dense output then has both
arithmetic words at its genuine site number.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicEndpoints
open Epoch Cover PackedHistoryCircuit PackedHistoryCircuit.Normalized
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m k V E n np w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A B σ : Type} [Fintype A] [Fintype σ] (seed : A ↪ Fin n)
local notation3 "sites" => siteCapacity e (k*V) n

/-- Pin aliases and static port attachment fields of the common gate input.
The geometry front-end and its validity bit may have been produced jointly
with other retained block operands. -/
structure NodeFields (B σ : Type) where
  /-- Input pin for one bit of the program extent at a given child site row. -/
  child : Fin k × Fin V × Fin w → σ
  /-- Input pin for a bit of the guessed multiplicity of a summand at a given seed. -/
  guess : A × Fin e.count × Fin w → σ
  /-- Input pins carrying the saved directory, including cable endpoints and widths. -/
  saved : Inputs B (siteCapacity e (k*V) n) E w w → σ
  /-- Site row to which each occupied external port slot is attached. -/
  host : Fin np → ℕ
  /-- Bit width of each external port slot, with zero width for unused slots on a valid input. -/
  width : Fin np → ℕ
  siteFit : siteCapacity e (k*V) n ≤ 2^w

variable (a : NodeFields (A := A) (k := k) (V := V) (E := E) (n := n) (np := np) (w := w) e B σ)

private noncomputable abbrev childRows := Frame.initial (Sum.inl ∘ a.child : Fin k × Fin V × Fin w → σ ⊕ Bool)
private noncomputable abbrev guesses := Frame.initial (Sum.inl ∘ a.guess : A × Fin e.count × Fin w → σ ⊕ Bool)
private noncomputable abbrev counts := (exists_counts (guesses e a)).choose
private noncomputable abbrev work := (exists_round e seed (parallelRows (childRows e a)) (counts e a)).choose
private abbrev physical := TerminalCells.endpointFields a.siteFit a.saved a.host a.width
private noncomputable abbrev words := (exists_directory (physical e a) (work e seed a)).choose

/-- Literal arithmetic side output for the common selected history node. -/
noncomputable def node : Frame σ (Fin (siteCapacity e (k*V) n) × Bool × Fin w) :=
  (words e seed a).subst (constants σ)

/-- Only one copy of the work circuit and the virtual incidence scan is charged. -/
theorem node_size : (node e seed a).size ≤ 7 +
    Fintype.card A*((2*e.count+1) + birthNodes e)*(100*(w+1)^2) +
    (Views.frame (physical e a)).size + sites*3*(100*(w+1)^2) := by
  have hc := (exists_counts (guesses e a)).choose_spec.1
  have hw := (exists_round e seed (parallelRows (childRows e a)) (counts e a)).choose_spec.1
  have he := (exists_directory (physical e a) (work e seed a)).choose_spec.1
  have hz := constants_size σ
  change (counts e a).size ≤ _ at hc
  change (work e seed a).size ≤ _ at hw
  change (words e seed a).size ≤ _ at he
  simp only [guesses,childRows,parallelRows,Frame.initial_size,Frame.select_size,zero_add] at hc hw
  rw [Nat.mul_add (Fintype.card A) (2*e.count+1) (birthNodes e),Nat.add_mul]
  simp only [node,Frame.subst_size]
  omega

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {lev d : ℕ} {Bin P : Type} [Fintype Bin] [Fintype P] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K (Cube D) d}
local notation3 "seeds" => ((Cube D → Deck (lev+1)) × Bin)
variable (s : Stage m Bin lev child) (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (q : s.Index e) (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
variable (seedID : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n)
variable (src : NodeFields (A := ((Cube D → Deck (lev+1)) × Bin)) (k := k) (V := V) (E := E)
    (n := n) (np := np) (w := w) e B σ)
variable (port : (Fin k × P) ↪ Fin np) (position : e.Entry → ℕ) (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ)
variable (old : ∀ i, (child i).pack.layout.Site → Site) (cuts : s.input.layout.Site → List Slice)
local notation3 "site" => siteRows e s.input (parallelName names) seedID
local notation3 "program" => roundSites e s.input s.label s.perm s.orient (0,false) q binName position
  pdir.sites pdir.cables port (fun z => old z.1 z.2) cuts
local notation3 "savedN" => ((s.result e q).dense pdir.cables).pack.layout

/-- Specialization to the actual named branch, including its dense cable save.
The external site pointers, widths and holes come from the static public
port rectangle. No private work word is supplied for the successor. -/
theorem node_covers (room : ∀ t, s.matched t < 2^w) (x : σ → Bool)
    (hsite : pdir.sites = site)
    (childOK : ∀ i, Covers (names i) (fun v => (old i v).size)
      (Frame.initial fun z => src.child (i,z)) x)
    (hist : x ∘ src.guess = NamedReceipt.word s room q)
    (ready : PublicEndpoints.Represents savedN pdir.dense.sites pdir.dense.cables pdir.dummy (x ∘ src.saved))
    (addr : ∀ p, src.host (port p) = (pdir.dense.sites ((savedN).attach p)).val)
    (sizes : ∀ p, src.width (port p) = bits p.2) (fits : ∀ i, src.width i < 2^w)
    (holes : ∀ i ∉ Set.range port, src.width i = 0) (space : ∀ v, (program v).size < 2^w) :
    Covers pdir.dense.sites (fun v => (program v).work) (column (node e seedID src) false) x ∧
      Covers pdir.dense.sites (fun v => (program v).size) (column (node e seedID src) true) x := by
  let y := (constants σ).eval x
  have prev := parallel_covers names (fun i v => (old i v).size) (childRows e src) y
    (fun i => by
      obtain ⟨hl,hh⟩ := childOK i
      constructor
      · simpa only [childRows,Frame.select_eval,Frame.initial_eval,Function.comp_apply,y,constants_eval,
          Sum.elim_inl] using hl
      · simpa only [childRows,Frame.select_eval,Frame.initial_eval,Function.comp_apply,y,constants_eval,
          Sum.elim_inl] using hh)
  have gg : (guesses e src).eval y = NamedReceipt.word s room q := by
    funext i
    simpa only [guesses,Frame.initial_eval,Function.comp_apply,y,constants_eval,Sum.elim_inl] using congrFun hist i
  have hh := named_counts e s room q gg (counts e src) ((exists_counts (guesses e src)).choose_spec.2 y)
  have cw := (exists_round e seedID (parallelRows (childRows e src)) (counts e src)).choose_spec.2 s.input s.label
    s.perm s.orient (0,false) q binName position (parallelName names) pdir.cables port _ cuts y prev hh (hsite ▸ space)
  have cp := TerminalCells.named_endpoints src.siteFit src.saved src.host src.width savedN pdir.dense.sites
    pdir.dense.cables pdir.dummy port x ready addr sizes fits holes
  simp only [Directory.dense_sites] at cp ⊢
  have hin (v) : (program v).incoming = incoming savedN v :=
    (roundSites_incoming e s.input s.label s.perm s.orient (0,false) q binName position pdir.sites pdir.cables port
      (fun z => old z.1 z.2) cuts v).trans (dense_incoming (s.result e q).pack.layout pdir.cables v).symm
  rw [← hsite] at cw
  have ⟨_,hw,he⟩ := (exists_directory (physical e src) (work e seedID src)).choose_spec
  have ok := directory_covers (physical e src) (work e seedID src) savedN pdir.sites pdir.dense.cables port cp
    program hin cw space (words e seedID src) (hw y) (he y)
  have transfer (b : Bool) (length : (savedN).Site → ℕ)
      (h : Covers pdir.sites length (column (words e seedID src) b) y) :
      Covers pdir.sites length (column (node e seedID src) b) x := by
    obtain ⟨live,unused⟩ := h
    constructor
    · simpa only [column,node,Frame.select_eval,Frame.subst_eval,y] using live
    · simpa only [column,node,Frame.select_eval,Frame.subst_eval,y] using unused
  exact ⟨transfer false _ ok.1,transfer true _ ok.2⟩

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkJoint
section
/-! # Work-width side output of a shared geometric node

The old width words, selected histogram, and saved endpoint pointers are
literal aliases in the joint selected-node frame. The geometric pass runs
once, and its guard and directory remain available for the following node.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening.StaticRows Shortening.PublicSegments
open PackedHistoryCircuit VPVNP.VerifierNetwork
open scoped Classical

variable {D m k V E n np w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A B Old : Type} [Fintype A] [Fintype B] [Fintype Old]

/-- Previous geometry, both previous site widths and the current guessed profile. -/
abbrev WidthInput (Old A : Type) (k V count w : ℕ) :=
  (Fin k × (Old ⊕ (Fin V × Bool × Fin w))) ⊕ (A × Fin count × Fin w)

/-- Geometric result of the normalized saved node in its padded rectangles. -/
abbrev SavedPins (B : Type) (V E w : ℕ) := Fin E ⊕ Raw B V E w w

local notation3 "outV" => siteCapacity e (k*V) n
local notation3 "Pre" => WidthInput Old A k V e.count w
local notation3 "Geo" => SavedPins B outV E w

variable (seed : A ↪ Fin n) (host width : Fin np → ℕ) (fit : siteCapacity e (k*V) n ≤ 2^w)

/-- Read the extents from the child inputs, the actual guess from the current
node, and the endpoint fields from its newly emitted geometric directory. -/
def jointFields : NodeFields (A := A) (k := k) (V := V) (E := E) (n := n) (np := np) (w := w) e B
    (WidthInput Old A k V e.count w ⊕ (SavedPins B (siteCapacity e (k*V) n) E w ⊕ Unit)) where
  child z := .inl (.inl (z.1,.inr (z.2.1,true,z.2.2)))
  guess z := .inl (.inr z)
  saved z := .inr (.inl (.inr (.inr z)))
  host := host
  width := width
  siteFit := fit

variable (geom : Frame ((Fin k × Old) ⊕ (A × Fin e.count × Fin w)) (SavedPins B (siteCapacity e (k*V) n) E w ⊕ Unit))

private noncomputable abbrev shape : Frame Pre (Geo ⊕ Unit) := geom.subst (Frame.initial (Sum.map (fun z => (z.1,Sum.inl z.2)) id))

/-- The selected geometric circuit and its true width emitter, with one
common evaluation of the predecessor and newly saved endpoint pins. -/
noncomputable def jointNode : Frame (WidthInput Old A k V e.count w)
    ((SavedPins B (siteCapacity e (k*V) n) E w ⊕ (Fin (siteCapacity e (k*V) n) × Bool × Fin w)) ⊕ Unit) :=
  Retained.joint (Frame.initial id) (shape e geom) (node e seed (jointFields e host width fit))

theorem jointNode_size : (jointNode e seed host width fit geom).size =
    geom.size + (node e seed (jointFields (Old := Old) (B := B) (E := E) e host width fit)).size := by
  simp [jointNode,Retained.joint_size,shape]

/-- The stored widths are precisely the gate result on the assigned old rows,
current histogram, and selected saved geometry of this same node. -/
theorem jointNode_words (x : Pre → Bool) (i : Fin (siteCapacity e (k*V) n)) (b : Bool) (j : Fin w) :
    (jointNode e seed host width fit geom).eval x (.inl (.inr (i,b,j))) =
      (node e seed (jointFields e host width fit)).eval
        (Sum.elim x ((shape e geom).eval x)) (i,b,j) := by
  have h := Retained.joint_words (Frame.initial id) (shape e geom) (node e seed (jointFields e host width fit)) x (i,b,j)
  have hx : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  simpa only [jointNode,hx] using h

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkPorts
section
/-! # Static port columns throughout the work-width replay

An argument keeps its host row through a subdivision and dense save. When
child rectangles are concatenated its new public host row acquires only
the child's rectangle offset. Thus the incidence scan can use constant
argument pointer/width columns fixed before any histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicCapacity
open Shortening.Adaptive Cover Epoch Epoch.Round PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- Public exterior pointer and width columns, independent of the selected histogram. -/
structure Ports (n : ℕ) where
  /-- Site row stored as the attachment pointer for each port slot. -/
  host : Fin n → ℕ
  /-- Width in bits of the port at each slot, including zero-width vacant slots. -/
  width : Fin n → ℕ

/-- Physical correctness of the static port columns, including unoccupied
slots. The host field of an empty port is irrelevant to the virtual scan. -/
structure Ports.Reads {n V D : ℕ} (p : Ports n) {P : Type} {bits : P → ℕ}
    (N : Network D P bits) (sites : N.Site ↪ Fin V) (id : P ↪ Fin n) : Prop where
  attach : ∀ a, p.host (id a) = (sites (N.attach a)).val
  size : ∀ a, p.width (id a) = bits a
  hole : ∀ i, i ∉ Set.range id → p.width i = 0

/-- The fixed port header of a parallel/sewn stage. The child pointer
offsets use the entire public site rectangle, including holes. -/
def Ports.parallel {n : ℕ} (p : Ports n) (k V : ℕ) : Ports (k*n) where
  host i := let z := finProdFinEquiv.symm i; z.1.val*V+p.host z.2
  width i := p.width (finProdFinEquiv.symm i).2

variable {D m k V E n np d lev : ℕ} [NeZero D] {K Bin P : Type} [Field K] [Fintype Bin] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (e : PaidIdentity K D m) (s : Stage m Bin lev child) (q : s.Index e)
variable (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (seed : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n)
variable (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
variable (p : Ports np) (id : P ↪ Fin np)

/-- Static exterior words of the selected dense output, obtained entirely
from the input columns and the fixed row-major placement. -/
theorem Ports.sewn (hs : pdir.sites = siteRows e s.input (parallelName names) seed)
    (old : ∀ i, p.Reads (child i).pack.layout (names i) id)
    (holes : ∀ i, i ∉ Set.range id → p.width i = 0) :
    (p.parallel k V).Reads ((s.result e q).dense pdir.cables).pack.layout pdir.dense.sites (Parallel.portRows k id) := by
  have pair (i : Fin k) (a : P) : finProdFinEquiv.symm (Parallel.portRows k id (i,a)) = (i,id a) :=
    finProdFinEquiv.symm_apply_apply _
  constructor
  · rintro ⟨i,a⟩
    simp only [Ports.parallel,pair,(old i).attach,Directory.dense_sites,hs]
    change i.val*V+(names i ((child i).pack.layout.attach a)).val = (names i ((child i).pack.layout.attach a)).val+V*i.val
    ac_rfl
  · rintro ⟨i,a⟩
    simpa only [Ports.parallel,pair] using (old i).size a
  · intro z hz
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective z
    have hr : r ∉ Set.range id := by rintro ⟨a,rfl⟩; exact hz ⟨(i,a),rfl⟩
    simpa only [Ports.parallel,Equiv.symm_apply_apply] using holes r hr

variable {s₀ : Shape} (N : Network D P bits) (rows : Rows s₀ N) (route : N.WireRoutes)
    (extra : ℕ) (fits : ∀ e, route.interior e ≤ extra)

omit [NeZero D] in
/-- Subdivision leaves the argument pointers at the original retained sites. -/
theorem Ports.subdivide (old : p.Reads N rows.site id) :
    p.Reads (N.subdivide route) (rows.subdivide route extra fits).site id := by
  exact ⟨old.attach,old.size,old.hole⟩

omit [NeZero D] [Field K] in
/-- Flattening an inner epoch only changes the exterior argument type. Its
source header and all its numerical row values are reused. -/
theorem Ports.flatten {b : ℕ} (pack : Pack D (Port k P b) (Adaptive.width bits k b) K)
    (sites : pack.layout.Site ↪ Fin V) (port : Port k P b ↪ Fin np) (old : p.Reads pack.layout sites port) :
    p.Reads (flattenPack b pack).layout sites (Flat.portRows b port) := by
  constructor
  · intro a; exact old.attach ((portEquiv k P b).symm a)
  · intro a
    change p.width (port ((portEquiv k P b).symm a)) = bits a.2
    simpa only [Equiv.apply_symm_apply] using (old.size ((portEquiv k P b).symm a)).trans (width_portEquiv bits k b _)
  · intro i hi
    apply old.hole i
    rintro ⟨u,rfl⟩
    apply hi
    exact ⟨portEquiv k P b u,congrArg port ((portEquiv k P b).symm_apply_apply u)⟩

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkPortPath
section
/-! # Fixed argument columns on all stages of an epoch

The public port directory at a stage consists of one copy of the previous
directory for every child. Only the static site rectangle size determines
its host displacements. Flattening retains the same integers and changes
their argument labels.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Shortening Shortening.Adaptive
open scoped Classical

/-- A length-only port header with its public argument enumeration. -/
structure PortTable (P : Type) where
  /-- Number of allocated rows in the argument directory, including vacant rows. -/
  count : ℕ
  /-- Assign each argument its distinct public directory row. -/
  row : P ↪ Fin count
  /-- Stored attachment pointer and bit width for every allocated row. -/
  fields : Ports count

/-- Concatenate argument directories in the stage's child order. -/
def PortTable.parallel {P : Type} (p : PortTable P) (fan sites : ℕ) : PortTable (Fin fan × P) :=
  ⟨fan*p.count,Parallel.portRows fan p.row,p.fields.parallel fan sites⟩

/-- Fixed header for each of the recursively nested internal-stage argument types. -/
def PortTable.path {P : Type} (p : PortTable P) (fan : ℕ) (sites : ℕ → ℕ) :
    (j : ℕ) → PortTable (Port fan P j)
  | 0 => p
  | j+1 => (p.path fan sites j).parallel fan (sites j)

/-- Reindex the root's port labels by their row-major leaf, preserving its
physical slot header for the next outer epoch. -/
def PortTable.flatten {P : Type} {k : ℕ} (b : ℕ) (p : PortTable (Port k P b)) : PortTable (Fin (k^b) × P) :=
  ⟨p.count,Flat.portRows b p.row,p.fields⟩

/-- Static width words, including the unique zero width at each unused row. -/
structure PortTable.Widths {P : Type} (p : PortTable P) (bits : P → ℕ) (w : ℕ) : Prop where
  live : ∀ a, p.fields.width (p.row a) = bits a
  holes : ∀ i, i ∉ Set.range p.row → p.fields.width i = 0
  fit : ∀ i, p.fields.width i < 2^w

/-- Repeating argument headers preserves their physical width and all holes. -/
theorem PortTable.Widths.parallel {P : Type} {p : PortTable P} {bits : P → ℕ} {w : ℕ} (h : p.Widths bits w)
    (k V : ℕ) : (p.parallel k V).Widths (fun a => bits a.2) w := by
  constructor
  · rintro ⟨i,a⟩
    change p.fields.width ((finProdFinEquiv.symm (finProdFinEquiv (i,p.row a))).2) = bits a
    simpa only [Equiv.symm_apply_apply] using h.live a
  · intro i hi
    obtain ⟨⟨j,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    have hv : r ∉ Set.range p.row := by rintro ⟨a,rfl⟩; exact hi ⟨(j,a),rfl⟩
    change p.fields.width ((finProdFinEquiv.symm (finProdFinEquiv (j,r))).2) = 0
    simpa only [Equiv.symm_apply_apply] using h.holes r hv
  · exact fun i => h.fit (finProdFinEquiv.symm i).2

/-- All nested width words are therefore known before a child or branch is selected. -/
theorem PortTable.Widths.path {P : Type} {p : PortTable P} {bits : P → ℕ} {w : ℕ} (h : p.Widths bits w)
    (k : ℕ) (V : ℕ → ℕ) (n : ℕ) : (p.path k V n).Widths (width bits k n) w := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.parallel k (V n)

/-- The original widths and all unused slots survive flattening. -/
theorem PortTable.Widths.flatten {P : Type} {k b w : ℕ} {p : PortTable (Port k P b)} {bits : P → ℕ}
    (h : p.Widths (width bits k b) w) : (p.flatten b).Widths (fun a => bits a.2) w := by
  constructor
  · intro a
    change p.fields.width (p.row ((portEquiv k P b).symm a)) = bits a.2
    simpa only [Equiv.apply_symm_apply] using (h.live ((portEquiv k P b).symm a)).trans (width_portEquiv bits k b _)
  · intro i hi
    apply h.holes i
    rintro ⟨v,rfl⟩
    exact hi ⟨portEquiv k P b v,congrArg p.row ((portEquiv k P b).symm_apply_apply _)⟩
  · exact h.fit

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenOldPorts
section
/-! # Grouped port pointers on the actual parallel source, before shortening -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Cover Crossing Shortening Shortening.PublicParallel PackedHistoryCircuit.Normalized
open scoped Classical

variable {D k V np lev w : ℕ} {P I K : Type} [Fintype I] {bits : P → ℕ}
    (children : Fin k → PlacedPack D P bits K I lev) (sites : ∀ j,(children j).pack.layout.Site ↪ Fin V)
    (port : P ↪ Fin np) (header : Ports np)

/-- Every original argument occupies its fixed parallel port slot. Its physical
host is the child's host displaced by the full child site rectangle. -/
theorem Ports.raw_parallel (old : ∀ j,header.Reads (children j).pack.layout (sites j) port)
    (width : (PortTable.mk np port header).Widths bits w) :
    (header.parallel k V).Reads (raw children).layout (parallelName sites) (Parallel.portRows k port) := by
  have full := width.parallel k V
  refine ⟨?_,full.live,full.holes⟩
  rintro ⟨j,p⟩
  change (finProdFinEquiv.symm (finProdFinEquiv (j,port p))).1.val*V+
    header.host (finProdFinEquiv.symm (finProdFinEquiv (j,port p))).2 =
      (parallelName sites ⟨j,(children j).pack.layout.attach p⟩).val
  rw [finProdFinEquiv.symm_apply_apply,(old j).attach]
  change _+_ = _+V*j.val
  ac_rfl

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkCapacity
section
/-! # Source record caps for the computed permanent work and extent words

The individual extent contains the work and one physical incidence area.
The merged cell additionally contains its canonical private and exterior
wires. Both fit the actual selected tile cap by fixed constants.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Epoch Epoch.Round Cover PackedHistoryCircuit.Normalized CellAddresses InheritedBank
open private site_load_le from OAI.Fused.W0038
open private localRecords_mono from OAI.Fused.B0242
open scoped Classical

variable {D : ℕ} {P : Type} {T : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (state : N.Site → Site) (owner : N.Site → T) (bound : ℕ)

/-- The physical expanded-record budget pays for each work prefix and each
incidence bit at its owning tile. -/
theorem size_le_cap (hin : ∀ v, (state v).incoming = incoming N v)
    (cap : ∀ t, localRecords N true (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
      (fun v => owner v = t) ≤ bound) (v : N.Site) : (state v).size ≤ 2*bound := by
  let one := localRecords N true (fun u => (state u).staticNodes) (fun u => (state u).expandedLoad) (fun u => u=v)
  have h1 : (state v).work ≤ one := (Nat.le_add_right _ _).trans (site_load_le N state v).2
  have h2 : (state v).incoming ≤ one := (hin v).le.trans
    (wireCapacity_le N id v (fun u => (state u).staticNodes) (fun u => (state u).expandedLoad))
  have hb : one ≤ bound := (localRecords_mono N true _ _ (fun u hu => congrArg owner (show u = v from hu))).trans
    (cap (owner v))
  exact (Nat.add_le_add (h1.trans hb) (h2.trans hb)).trans_eq (two_mul bound).symm

/-- The real merged cell directory with exactly the computed widths fits the
word addressing budget whenever three times the owning record cap fits. -/
theorem cell_room {C : Type} (cell : N.Site → C) (hin : ∀ v, (state v).incoming = incoming N v)
    (cap : ∀ c, localRecords N true (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
      (fun v => cell v = c) ≤ bound) {w : ℕ} (fit : 3*bound < 2^w) (c : C) :
    guessedSize N cell c + siteSize N cell c (fun v => (state v).size) + suppliedSize N cell c < 2^w :=
  (merged_bank_capacity N state cell c hin).trans_lt ((Nat.mul_le_mul_left 3 (cap c)).trans_lt fit)

variable {K : Type*} {I : Type} [Fintype I] {lev w : ℕ} (p : PlacedPack D P bits K I lev)

/-- A true cumulative cap on the selected placed pack supplies the exact
word-fit hypothesis of the work circuit. -/
theorem size_lt_of_within (site : p.pack.layout.Site → Site)
    (hin : ∀ v, (site v).incoming = incoming p.pack.layout v)
    (h : RecordsWithin p ⟨fun v => (site v).staticNodes,fun v => (site v).expandedLoad⟩ true bound)
    (room : 2*bound < 2^w) (v : p.pack.layout.Site) : (site v).size < 2^w := by
  apply (size_le_cap p.pack.layout site (fun v => productAddress lev (p.site v)) bound hin _ v).trans_lt room
  intro t
  exact (Nat.le_add_left _ 1).trans (h t)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedProgramBoxRoster
section
/-! # Public physical slot of each stored private factor

The rectangle for every seed is complete on every accepted histogram. Its
paid sites store one immutable template table even for multiplicity zero.
The old part of the rectangle keeps its original descriptors and its holes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.StaticRows Shortening.PublicParallel CellSparse
open scoped Classical

/-- Every retained program has precisely its birth site's one-copy factor tables. -/
theorem Site.Retention.boxes_eq {a s : Site} (h : a.Retention s) : s.boxes = a.boxes := by
  induction h <;> first | rfl | assumption

/-- All stages of this lineage refer to the same immutable factor bodies. -/
theorem Site.Lineage.boxes_eq_birth {w : ℕ} (s : Site.Lineage w) : s.program.boxes = s.birth.boxes :=
  s.retention.boxes_eq

namespace BoxRoster

/-- A fixed padded table specifies the real box bodies and fills every
unoccupied physical site with an empty list. -/
structure Realizes {X α : Type*} {s : ℕ} (row : X ↪ Fin s) (bodies : X → List α)
    (known : Fin s → List α) : Prop where
  live : ∀ v, known (row v) = bodies v
  hole : ∀ i, i ∉ Set.range row → known i = []

/-- Exact equality with the slot lookup used by the final sorted cell. -/
theorem Realizes.slots_eq {X : Type} {α : Type*} {s : ℕ} {row : X ↪ Fin s} {bodies : X → List α}
    {known : Fin s → List α} (h : Realizes row bodies known) (i : Fin s) :
    FinalCell.slots row bodies i = known i := by
  by_cases present : ∃ v, row v = i
  · obtain ⟨v,rfl⟩ := present
    rw [FinalCell.slots,Function.partialInv_left row.injective]
    exact (h.live v).symm
  · have hx : Function.partialInv row i = none := by
      cases he : Function.partialInv row i with
      | none => rfl
      | some v => exact (present ⟨v,(row.injective.isPartialInv v i).mp he⟩).elim
    rw [FinalCell.slots,hx,h.hole i present]
    rfl

/-- Reindex the padded public array along its scheduled capacity equality. -/
theorem Realizes.reindex {X α : Type*} {s t : ℕ} {a : X ↪ Fin s} {body : X → List α}
    {known : Fin s → List α} (h : Realizes a body known) (b : X ↪ Fin t) (f : Fin t ≃ Fin s)
    (eqn : ∀ v, f (b v) = a v) : Realizes b body (known ∘ f) := by
  constructor
  · intro v
    rw [Function.comp_apply,eqn,h.live]
  · intro r hr
    apply h.hole
    rintro ⟨v,hv⟩
    exact hr ⟨v,f.injective ((eqn v).trans hv)⟩

/-- Child-major rectangle of the previous public descriptors. -/
def parallel {α : Type*} {k s : ℕ} (known : Fin k → Fin s → List α) (r : Fin (k*s)) :=
  let z : Fin k × Fin s := finProdFinEquiv.symm r
  known z.1 z.2

/-- Each old slot stays live or empty at its exact parallel site index. -/
theorem Realizes.parallel {α : Type*} {k s : ℕ} {X : Fin k → Type*} {row : ∀ j, X j ↪ Fin s}
    {body : ∀ j, X j → List α} {known : Fin k → Fin s → List α} (h : ∀ j, Realizes (row j) (body j) (known j)) :
    Realizes (parallelName row) (fun v => body v.1 v.2) (BoxRoster.parallel known) := by
  constructor
  · rintro ⟨j,v⟩
    change (fun z : Fin k × Fin s => known z.1 z.2) (finProdFinEquiv.symm (finProdFinEquiv (j,row j v))) = _
    rw [Equiv.symm_apply_apply]
    exact (h j).live v
  · intro i absent
    obtain ⟨⟨j,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    change (fun z : Fin k × Fin s => known z.1 z.2) (finProdFinEquiv.symm (finProdFinEquiv (j,r))) = []
    rw [Equiv.symm_apply_apply]
    apply (h j).hole
    rintro ⟨v,rfl⟩
    exact absent ⟨⟨j,v⟩,rfl⟩

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (number : e.Entry → ℕ)

/-- The body fixed by each publicly named template. Its paid entry uses the
actual crossing identity's coefficient dictionary, for all profile counts. -/
noncomputable def template : TemplateSite e → List (List Factor)
  | .inl _ | .inr (.inl _) => []
  | .inr (.inr ⟨a,v⟩) => [[PaidBox.tableFactor e number a v]]

/-- Static descriptor rectangle after a complete seed population is installed. -/
noncomputable def sewn {s n : ℕ} (known : Fin s → List (List Factor)) (i : Fin (siteCapacity e s n)) :=
  match (finSumFinEquiv.symm i : Fin s ⊕ Fin (n*Fintype.card (TemplateSite e))) with
  | .inl r => known r
  | .inr t => template e number ((Fintype.equivFin _).symm (finProdFinEquiv.symm t).2)

/-- The native site roster after the fixed sequence of inner rectangles. At
each combining step the same predecessor array appears once per physical child. -/
noncomputable def steps {b k : ℕ} {V : ℕ → ℕ} (seeds : Fin b → ℕ)
    (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (seeds i))
    (base : Fin (V 0) → List (List Factor)) : (j : ℕ) → Fin (V j) → List (List Factor)
  | 0 => base
  | j+1 => if h : j<b then fun r =>
      let ix : Fin b := ⟨j,h⟩
      sewn (s := k*V j) (n := seeds ix) e number
        (parallel (k := k) (s := V j) (fun _ => steps seeds rect base j)) (Fin.cast (rect ix) r)
    else fun _ => []

variable [NeZero D] {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm) (names : A → ℕ) {s n ne np : ℕ}
    (oldSite : p.layout.Site ↪ Fin s) (seed : A ≃ Fin n) {ns : ℕ}
    (used : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edge : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- One actual physical combining step realizes the predetermined rectangle,
including all holes. No multiplicity or cable assignment enters its box roster. -/
theorem sewn_realizes (known : Fin s → List (List Factor)) (ho : Realizes oldSite (fun v => (old v).boxes) known) :
    let site := siteRows e p oldSite seed.toEmbedding
    Realizes site (fun v => (roundSites e p bin perm positive first q names number used edge port old cuts v).boxes)
      (sewn (n := n) e number known) := by
  intro site
  constructor
  · rintro (v|⟨a,t⟩)
    · have key : site (.inl v) = finSumFinEquiv (.inl (oldSite v)) := rfl
      simpa only [key,sewn,Equiv.symm_apply_apply,roundSites,Site.retain] using ho.live v
    · have key : site (.inr ⟨a,t⟩) = finSumFinEquiv (.inr (finProdFinEquiv (seed a,Fintype.equivFin _ t))) := rfl
      simp only [key,sewn,Equiv.symm_apply_apply]
      rcases t with ⟨⟩ | u | ⟨i,v⟩ <;> rfl
  · intro i hi
    obtain ⟨r,rfl⟩ := finSumFinEquiv.surjective i
    rcases r with r | z
    · rw [sewn,Equiv.symm_apply_apply]
      apply ho.hole
      rintro ⟨v,rfl⟩
      exact hi ⟨.inl v,rfl⟩
    · obtain ⟨⟨a,t⟩,rfl⟩ := finProdFinEquiv.surjective z
      obtain ⟨a,rfl⟩ := seed.surjective a
      obtain ⟨t,rfl⟩ := (Fintype.equivFin (TemplateSite e)).surjective t
      exact (hi ⟨.inr ⟨a,t⟩,rfl⟩).elim

end BoxRoster
end Packing.Inherited

end BorderVNP
end Computability
end OAI
end
