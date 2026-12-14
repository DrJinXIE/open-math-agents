-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0369x0
import OAI.Fused.B0022
import OAI.Fused.B0355x1
import OAI.Computability.BorderVNP.CellPacketGeometryDescriptorInverse
import OAI.Fused.B0357
import OAI.Computability.BorderVNP.PackedGridWidthBudget
import OAI.Fused.B0338
import OAI.Fused.B0076x4
import OAI.Fused.B0307x1
import OAI.Fused.B0346

-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryRegroupRefs
section
/-! # Invariance of public descriptor references under stable site-major grouping -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet LiveWords
open private reindex_span original_ref known_ref reference_payloads
  from OAI.Fused.B0369x0
open private referenceOwners from OAI.Fused.B0355x0

variable {s C : ℕ} {Orig E : Type}
variable (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
variable (allSites : D.sites = List.finRange s) (owns : ∀ i, D.owner (anchor i)=D.owner i)

include allSites owns in
/-- Sorting only the record block preserves the actual source capacity. -/
theorem Directory.regroup_wordCapacity : (D.regroup anchor).words.length = D.words.length := by
  obtain ⟨h,b,c,r⟩ := D.regroup_sections anchor allSites owns
  simp only [Directory.words,List.length_append,h,b,c,r,D.regroup_record_length anchor allSites]

/-- Every native descriptor belongs to the same real cell after the record sort,
including opaque private boxes and the three supplemental reservations. -/
theorem Directory.regroup_owners (pin : Orig → E) :
    ((D.regroup anchor).referenceRows pin).map Prod.fst = (D.referenceRows pin).map Prod.fst := by
  rw [referenceOwners,referenceOwners]
  rfl

include allSites in
/-- Stable reordering preserves every hardwired reference ordinal, the private
slot operand, the owner labels, and the numerical descriptor array capacity. -/
theorem Directory.regroup_refPayloads (pin : Orig → E) {K : ℕ} (h : D.words.length=K)
    (g : (D.regroup anchor).words.length=K) :
    (D.referenceRows pin).map (fun a => a.2.reindex h) =
      ((D.regroup anchor).referenceRows pin).map (fun a => a.2.reindex g) := by
  let G := D.regroup anchor
  have heads (c : Fin C) : (D.headerSpan c).reference.reindex h = ((G.headerSpan c).reference (E := E)).reindex g :=
    reindex_span _ _ _ _ ((D.header_ordinals c).1.trans (G.header_ordinals c).1.symm)
      ((D.header_ordinals c).2.trans (G.header_ordinals c).2.symm)
  have boxes (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) :
      (D.boxReference pin i j).reindex h = (G.boxReference pin i j).reindex g := by
    cases eqn : (D.boxes D.sites[i.val])[j.val] with
    | inr a =>
      rw [original_ref D pin i j a eqn,original_ref G pin i j a eqn]
      rfl
    | inl fs =>
      rw [known_ref D pin i j fs eqn,known_ref G pin i j fs eqn]
      exact reindex_span _ _ _ _ ((D.box_ordinals i j fs eqn).1.trans (G.box_ordinals i j fs eqn).1.symm)
        ((D.box_ordinals i j fs eqn).2.trans (G.box_ordinals i j fs eqn).2.symm)
  have lengths : (G.sites.map (fun i => ((G.rows i).flatMap record).length)).sum =
      (D.sites.map (fun i => ((D.rows i).flatMap record).length)).sum := by
    simpa only [Directory.recordRows,siteRows_length] using D.regroup_record_length anchor allSites
  have tails (c : Fin C) : (D.tailSpan c).reference.reindex h = ((G.tailSpan c).reference (E := E)).reindex g := by
    apply reindex_span
    · exact (D.tail_ordinals c).1.trans (G.tail_ordinals c).1.symm
    · rw [(D.tail_ordinals c).2,(G.tail_ordinals c).2]
      simp only [Directory.reportOffset,lengths]
      rfl
  rw [reference_payloads,reference_payloads]
  change (List.ofFn (fun c => (D.headerSpan c).reference.reindex h) ++
    (List.ofFn (fun i => List.ofFn (fun j => (D.boxReference pin i j).reindex h))).flatten ++
    (List.ofFn (fun c => [(D.tailSpan c).reference.reindex h,.blank,.blank,.blank])).flatten) = _
  simp only [heads,boxes,tails]
  rfl

end CellPacketGeometry.SiteWords

namespace CellPacketGeometry.LiveWords

open SiteWords
variable {s C : ℕ} {E I Orig Q : Type}

/-- The physical descriptor and private-slot gate table from the original fixed
template therefore also agrees exactly with the final site-major physical directory. -/
theorem Template.fixedReference_regroup (T : Template E I Orig s C) (baseOwner owner : Fin s → Fin C)
    (pin : Orig → Q) (args : E → ℕ) (fields : Fin s → I → ℕ) (anchor : Fin s → Fin s)
    (cell : ∀ i, owner (anchor i) = owner i) (i : Fin T.chunkLabels.length) :
    let D := T.directory owner args fields
    let G := D.regroup anchor
    let nEq := ((D.regroup_wordCapacity anchor rfl cell).trans (T.wordCapacity owner args fields)).symm
    let mEq : T.chunkLabels.length = (G.referenceRows pin).length := by
      simpa only [List.length_map] using congrArg List.length
        ((T.chunkLabels_eval owner args fields pin).trans (D.regroup_owners anchor pin).symm)
    cast (congrArg (fun n => Reference n Q) nEq)
      ((T.fixedReferences baseOwner pin).get (i.cast (T.fixedReferences_length baseOwner pin).symm)) =
        ((G.referenceRows pin).get (i.cast mEq)).2 := by
  intro D G nEq mEq
  have eqn := (T.fixedReferences_eq baseOwner owner pin args fields).trans
    (D.regroup_refPayloads anchor rfl pin (T.wordCapacity owner args fields) nEq.symm)
  have word := List.getElem_of_eq eqn (i.cast (T.fixedReferences_length baseOwner pin).symm).isLt
  simp only [List.getElem_map,Reference.reindex_eq_cast,Fin.val_cast] at word
  simp only [List.get_eq_getElem,Fin.val_cast,word,cast_cast]
  rfl

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
section
/-! # One additional stable sort of public record fields by final owning site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteSort

open PackedHistogram ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {N M R p q k w start : ℕ} {E : Type*} [Fintype E]

/-- Actual public pins and the final site ID of each original scalar in the
record-word block. The two cell-header and factor sections do not use these IDs. -/
abbrev Input (N M R q k w : ℕ) (E : Type*) := Schema.Pins N M k w E ⊕ (Fin R × Fin q)

/-- Word column of the unsorted public record section. -/
def pos (room : start+R ≤ N) (i : Fin R) : Fin N := ⟨start+i.val,by omega⟩

private def combined (room : start+R ≤ N) (i : Fin R) : Fin (w+k) → Input N M R q k w E :=
  prepend (fun j => .inl (.inl (pos room i,.inl j))) (fun j => .inl (.inl (pos room i,.inr j)))

private noncomputable def load (room : start+R ≤ N) (pad : Fin (2^q)) :
    Stable.Input p q (w+k) → Expr (Input N M R q k w E)
  | (i,j) => if h : i.val < R then
      .input (j.elim (fun a => .inr (⟨i.val,h⟩,a)) (combined room ⟨i.val,h⟩))
    else j.elim (fun a => .const ((numberWords q).symm pad a)) (fun _ => .const false)

private noncomputable def packed (room : start+R ≤ N) (pad : Fin (2^q)) :
    Frame (Input N M R q k w E) (Stable.Input p q (w+k)) :=
  (Frame.initial id).step (load room pad)

private def output (fit : R ≤ 2^p) :
    Schema.Pins N M k w E → (Input N M R q k w E) ⊕ (Bank p × Fin (w+k))
  | .inl (i,j) => if h : start ≤ i.val ∧ i.val-start < R then
      .inr (.inl ⟨i.val-start,by omega⟩,j.elim (highPin w) (lowPin k))
    else .inl (.inl (.inl (i,j)))
  | .inr z => .inl (.inl (.inr z))

/-- The extra Batcher pass operates only on actual scalar row fields. It
retains all other pins by wires, including the private pointers and report bank. -/
noncomputable def frame (room : start+R ≤ N) (fit : R ≤ 2^p) (pad : Fin (2^q)) :
    Frame (Input N M R q k w E) (Schema.Pins N M k w E) :=
  let sort := (sortedFrame p q (w+k)).subst (packed room pad)
  sort.withInput.select (output (start := start) fit)

/-- Exact finite gate cost of the extra sort up to the packed scalar input pins. -/
theorem frame_size (room : start+R ≤ N) (fit : R ≤ 2^p) (pad : Fin (2^q)) :
    (frame (M := M) (k := k) (w := w) (E := E) room fit pad).size ≤
      2^p*(q+(w+k))+(sortedFrame p q (w+k)).size := by
  have each (v : Stable.Input p q (w+k)) : (load (M := M) (E := E) room pad v).size ≤ 1 := by
    rcases v with ⟨i,j⟩
    by_cases h : i.val<R
    · simp [load,h,StatementCircuit.Expr.size]
    · cases j <;> simp [load,h,StatementCircuit.Expr.size]
  have h := Frame.step_size_le (Frame.initial (id : Input N M R q k w E → _)) (load room pad) 1 each
  simpa only [frame,Frame.select_size,Frame.withInput_size,Frame.subst_size,packed,Frame.initial_size,
    Stable.Input,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,mul_one,zero_add] using
    Nat.add_le_add_right h (sortedFrame p q (w+k)).size

/-- Unsorted key of a true field or of padding after all real site ordinals. -/
def key (sites : ℕ) (atSite : Fin R → ℕ) (i : Fin (2^p)) :=
  if h : i.val < R then atSite ⟨i.val,h⟩ else sites

private theorem packed_key (room : start+R ≤ N) (pad : Fin (2^q)) (x : Input N M R q k w E → Bool)
    (i : Fin (2^p)) : Stable.key ((packed room pad).eval x) i =
      key pad.val (fun a => value fun j => x (.inr (a,j))) i := by
  by_cases h : i.val<R
  · simp [Stable.key,packed,Frame.step_eval,load,h,key,StatementCircuit.Expr.eval]
  · simp [Stable.key,packed,Frame.step_eval,load,h,key,StatementCircuit.Expr.eval,value_encode]

private theorem packed_payload (room : start+R ≤ N) (pad : Fin (2^q)) (x : Input N M R q k w E → Bool)
    (i : Fin (2^p)) (hi : i.val < R) (j : Fin (w+k)) :
    (packed room pad).eval x (i,.inr j) =
      prepend (fun b => x (.inl (.inl (pos room ⟨i.val,hi⟩,.inl b))))
        (fun b => x (.inl (.inl (pos room ⟨i.val,hi⟩,.inr b)))) j := by
  simp only [packed,Frame.step_eval,load,hi,dite_eq_left,Sum.elim_inr,StatementCircuit.Expr.eval,Frame.initial_eval,id_eq,combined]
  exact congrFun (prepend_map x _ _) j

/-- A single actual sorting permutation controls both the final-cell label and
the numerical word of every real record. Other source and descriptor pins retain
their original values. -/
theorem frame_values (room : start+R ≤ N) (fit : R ≤ 2^p) (pad : Fin (2^q))
    (x : Input N M R q k w E → Bool) (width : 2^p ≤ 2^(w+k)) :
    let out := (frame room fit pad).eval x
    let sites := fun i : Fin R => value fun j => x (.inr (i,j))
    ∃ π : Equiv.Perm (Fin (2^p)),
      Monotone (fun i => 2*key pad.val sites (π i)*2^p+(π i).val) ∧
      (∀ i : Fin R, ∀ h : (π (i.castLE fit)).val < R, ∀ j : Fin k ⊕ Fin w,
        out (.inl (pos room i,j)) = x (.inl (.inl (pos room ⟨(π (i.castLE fit)).val,h⟩,j)))) ∧
      (∀ i : Fin N, (i.val < start ∨ start + R ≤ i.val) → ∀ j : Fin k ⊕ Fin w,
        out (.inl (i,j)) = x (.inl (.inl (i,j)))) ∧
      ∀ z, out (.inr z) = x (.inl (.inr z)) := by
  intro out sites
  let y := (packed (p := p) room pad).eval x
  obtain ⟨π,hπ,word,_⟩ := sortedFrame_values y width
  have keys (i : Fin (2^p)) : Stable.key y i = key pad.val sites i := packed_key room pad x i
  refine ⟨π,?_,?_,?_,?_⟩
  · simpa only [keys] using hπ
  · intro i hi j
    let target := i.castLE fit
    have bits := congrFun (value_injective (w+k) (word target))
    have range : start ≤ (pos room i).val ∧ (pos room i).val-start<R := by simp [pos]
    have back : (⟨(pos room i).val-start,by omega⟩ : Fin (2^p)) = target := Fin.ext (by simp [pos,target])
    have op : output (q := q) (M := M) (E := E) (start := start) fit (.inl (pos room i,j)) =
        .inr (.inl target,j.elim (highPin w) (lowPin k)) := by simp [output,range,back]
    simp only [out,frame,Frame.select_eval,op,Frame.withInput_eval_inr,Frame.subst_eval]
    change (sortedFrame p q (w+k)).eval y (.inl target,_) = _
    rw [bits]
    dsimp only [y]
    rw [packed_payload room pad x (π target) hi]
    cases j <;> simp [target]
  · intro i outside j
    have skip : ¬(start ≤ i.val ∧ i.val-start<R) := by omega
    simp [out,frame,output,skip]
  · intro z; simp [out,frame,output]

end CellPacketGeometry.SiteSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryRecordPins
section
/-! # Fixed positions of the scalar row block and its true site-owner source pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet Packing.BankPacket SiteWords
open private headers_length counts_length from OAI.Fused.B0355x1
open private row_length from OAI.Fused.B0369x0

variable {s C : ℕ} {E I Orig : Type}

/-- Start of the sole word block requiring a site-major stable sort. -/
def Template.recordStart (T : Template E I Orig s C) :=
  C*2+((List.finRange s).map fun i => (boxWords (T.boxes i)).length).sum+C

/-- One chronological piece-slot reference for each emitted scalar record word,
excluding the redundant count word of each piece. -/
def Template.recordSlots (T : Template E I Orig s C) : List (Fin s) :=
  (List.finRange s).flatMap fun i => List.replicate ((tape (T.format i)).length-1) i

/-- Numerical input and dynamic site labels never alter the block's first position. -/
theorem Template.recordStart_eq (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) :
    let D := T.directory owner args fields
    (D.headers++D.boxRows++D.counts).length = T.recordStart := by
  intro D
  simp only [List.length_append,headers_length,counts_length,Directory.boxRows,siteRows_length]
  rfl

/-- Reading the actual site owner of each fixed input reference recovers all
keys in the chronological physical scalar stream. -/
theorem Template.recordSlots_keys (T : Template E I Orig s C) (anchor : Fin s → Fin s)
    {cells : Fin s → Fin C} (args : E → ℕ) (fields : Fin s → I → ℕ) :
    T.recordSlots.map anchor = ((T.directory cells args fields).recordPieces anchor).map Prod.fst := by
  simp only [Template.recordSlots,Directory.recordPieces,List.map_flatMap,List.map_map,Function.comp_def]
  apply List.flatMap_congr
  intro i _
  simp only [tag,Template.directory,List.map_replicate,List.map_map,Function.comp_def,List.map_const',row_length]

/-- Total input field count of the site sort, including the fields of every
live origin, terminal, retained layer and physical padding row. -/
theorem Template.recordSlots_length (T : Template E I Orig s C) (anchor : Fin s → Fin s)
    {owner : Fin s → Fin C} (args : E → ℕ) (fields : Fin s → I → ℕ) :
    ((T.directory owner args fields).recordPieces anchor).length = T.recordSlots.length := by
  simpa only [List.length_map] using (congrArg List.length (T.recordSlots_keys (cells := owner) anchor args fields)).symm

/-- The hardwired word block fits inside the global sparse public source bank. -/
theorem Template.recordRoom (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) :
    T.recordStart+T.recordSlots.length ≤ T.atoms.length := by
  let D := T.directory baseOwner (fun _ => 0) (fun _ _ => 0)
  have hp : (D.headers++D.boxRows++D.counts).length = T.recordStart := T.recordStart_eq ..
  have hs : (D.recordPieces id).length = T.recordSlots.length := T.recordSlots_length id _ _
  have hr := congrArg List.length (D.recordPieces_words id)
  simp only [List.length_map] at hr
  have hw : D.words.length = T.atoms.length := T.wordCapacity ..
  simp only [Directory.words,List.length_append] at hp hw
  omega

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySiteSplice
section
/-! # Physical correctness of the stable site-sort inside the public word stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteSort

open ParseBatchSort VPVNP.VerifierNetwork
variable {s C N M R p q k w start : ℕ} {E : Type*} [Fintype E]

/-- The numerical final cell label and row word at one physical public source slot. -/
def pair (pins : Schema.Pins N M k w E → Bool) (i : Fin N) : ℕ × ℕ :=
  (value (fun j => pins (.inl (i,.inl j))),value (fun j => pins (.inl (i,.inr j))))

private theorem middle {A : Type*} (pre body post : List A) (j : ℕ) (hj : j<body.length) :
    (pre++body++post)[pre.length+j]? = body[j]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

private theorem outer {A : Type*} (pre old new post : List A) (same : old.length=new.length) (i : ℕ)
    (outside : i < pre.length ∨ pre.length + old.length ≤ i) :
    (pre++old++post)[i]? = (pre++new++post)[i]? := by
  rcases outside with early | late
  · rw [List.append_assoc,List.append_assoc,List.getElem?_append_left early,List.getElem?_append_left early]
  · rw [List.getElem?_append_right (by simp only [List.length_append]; omega),
      List.getElem?_append_right (by simp only [List.length_append]; omega)]
    simp [same]

/-- Reconstruct the whole actual source column after the site sort, including
the unchanged source prefix and suffix. Only site IDs and the original physical
scalar words enter the table. The stable permutation is computed by its gates. -/
theorem splice_values (pre post : List (Fin C × ℕ)) (raw : List (Fin s × (Fin C × ℕ)))
    (nPre : pre.length=start) (nRaw : raw.length=R) (room : start+R ≤ N) (fit : R ≤ 2^p)
    (pad : s < 2^q) (x : Input N M R q k w E → Bool) (width : 2^p ≤ 2^(w+k))
    (fields : ∀ i : Fin N, (pre++raw.map Prod.snd++post)[i.val]?.map (fun z => (z.1.val,z.2)) =
      some (pair (fun z => x (.inl z)) i))
    (sites : ∀ i : Fin R, (raw[i.val]?).map (fun z => z.1.val) = some (value fun j => x (.inr (i,j)))) :
    let result := (frame room fit ⟨s,pad⟩).eval x
    let sorted := (List.finRange s).flatMap fun a => raw.filterMap fun z => if z.1=a then some z.2 else none
    (∀ i : Fin N, (pre++sorted++post)[i.val]?.map (fun z => (z.1.val,z.2)) = some (pair result i)) ∧
      ∀ z, result (.inr z) = x (.inl (.inr z)) := by
  subst start R
  intro result sorted
  obtain ⟨π,order,moved,kept,rest⟩ := frame_values room fit ⟨s,pad⟩ x width
  have row (i : Fin raw.length) : value (fun j => x (.inr (i,j))) = raw[i.val].1.val := by
    simpa only [List.getElem?_eq_getElem i.isLt,Option.map_some,Option.some.injEq] using (sites i).symm
  have keys (i : Fin (2^p)) : key s (fun a => value fun j => x (.inr (a,j))) i = SiteOrder.rowKey raw i.val := by
    simp only [key,SiteOrder.rowKey,row]
  simp only [keys] at order
  have len : sorted.length = raw.length := SiteOrder.sorted_prefix_length raw fit π order
  refine ⟨fun i => ?_,rest⟩
  by_cases h : pre.length ≤ i.val ∧ i.val-pre.length < raw.length
  · let j : Fin raw.length := ⟨i.val-pre.length,h.2⟩
    have dest : pos room j = i := Fin.ext (by simp [pos,j]; omega)
    obtain ⟨hi,selected⟩ := SiteOrder.sorted_prefix_get raw fit π order j
    let src : Fin raw.length := ⟨(π (j.castLE fit)).val,hi⟩
    have source := fields (pos room src)
    change (pre++raw.map Prod.snd++post)[pre.length+src.val]?.map _ = _ at source
    rw [middle _ _ _ _ (by simp),List.getElem?_map,List.getElem?_eq_getElem src.isLt,
      Option.map_some,Option.map_some,Option.some.injEq] at source
    rw [← dest]
    change (pre++sorted++post)[pre.length+j.val]?.map _ = _
    rw [middle _ _ _ _ (j.isLt.trans_le len.ge),selected,Option.map_some,Option.some.injEq]
    have eqn : pair result (pos room j) = pair (fun z => x (.inl z)) (pos room src) :=
      Prod.ext (congrArg value (funext fun a => moved j hi (.inl a)))
        (congrArg value (funext fun a => moved j hi (.inr a)))
    exact source.trans eqn.symm
  · have outside : i.val < pre.length ∨ pre.length+raw.length ≤ i.val := by omega
    have old := fields i
    rw [outer pre (raw.map Prod.snd) sorted post (by simpa using len.symm) i.val (by simpa using outside)] at old
    have eqn : pair result i = pair (fun z => x (.inl z)) i :=
      Prod.ext (congrArg value (funext fun a => kept i outside (.inl a)))
        (congrArg value (funext fun a => kept i outside (.inr a)))
    exact old.trans (congrArg some eqn.symm)

end CellPacketGeometry.SiteSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryOrderedPins
section
/-! # Complete site-major sparse source frame for the final geometry pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open ParseBatchSort Packing.BankPacket Packing.Word VPVNP.VerifierNetwork SiteWords
variable {s C k w q b : ℕ} {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I]

private noncomputable def withAnchors (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) :
    Frame σ (SiteSort.Input T.atoms.length T.chunkLabels.length T.recordSlots.length q k w T.Fields) :=
  (Crossing.parallelFrame (T.sourcePins up) anchors).select (Sum.map id (fun z => (T.recordSlots.get z.1,z.2)))

/-- The static source frame now includes the additional stable sort by real final
site ID. The source layout, capacity and selection pins are fixed once. -/
noncomputable def Template.orderedPins (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C)
    (fit : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) :
    Frame σ (Schema.Pins T.atoms.length T.chunkLabels.length k w T.Fields) :=
  (SiteSort.frame (T.recordRoom baseOwner) fit ⟨s,pad⟩).subst (withAnchors T up anchors)

/-- Incremental cost beyond the live source pins and the actual site-anchor frame. -/
theorem Template.orderedPins_size (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C)
    (fit : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) :
    (T.orderedPins up anchors baseOwner fit pad).size ≤ (T.sourcePins up).size+anchors.size+
      2^b*(q+(w+k))+(sortedFrame b q (w+k)).size := by
  have h := SiteSort.frame_size (M := T.chunkLabels.length) (k := k) (w := w) (E := T.Fields)
    (T.recordRoom baseOwner) fit ⟨s,pad⟩
  simp only [Template.orderedPins,Frame.subst_size,withAnchors,Frame.select_size,Crossing.parallelFrame_size]
  omega

/-- Each physical word is now the word of the true final site-major directory.
Only the original public numerical fields, real site ID pins and live cell
labels are needed. The record block may contain repeated equal words. -/
theorem Template.orderedPins_values (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C)
    (fit : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) (wide : 2^b ≤ 2^(w+k))
    (x : σ → Bool) (owner : Fin s → Fin C) (anchor : Fin s → Fin s)
    (linked : ∀ i, owner (anchor i) = owner i)
    (real : ∀ i, value (fun j => anchors.eval x (i,j)) = (anchor i).val) :
    let g := up.eval x
    let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
    let fields := fun i e => value fun j => g (.inr (i,e,j))
    let D := T.directory owner args fields
    let G := D.regroup anchor
    let f := (T.orderedPins up anchors baseOwner fit pad).eval x
    (∀ i, value (fun j => g (.inl (.inl (i,j)))) = (owner i).val) → C < 2^k →
    (∀ c, (D.cellBoxes c).length < 2^w) → (∀ c, (D.cellRecords c).length < 2^w) →
    (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
    (∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2 = .literal n → n < 2^w) →
    (∀ i : Fin T.atoms.length, (G.words[i.val]?).map (fun z => (z.1.val,z.2)) = some (SiteSort.pair f i)) ∧
      ∀ z, f (.inr z) = (T.sourcePins up).eval x (.inr z) := by
  intro g args fields D G f keys keysFit boxes rows fits literals
  let data := (withAnchors T up anchors).eval x
  let pre := D.headers++D.boxRows++D.counts
  let raw := D.recordPieces anchor
  have left (z) : data (.inl z) = (T.sourcePins up).eval x z := by simp [data,withAnchors]
  have right (i : Fin T.recordSlots.length) (j) :
      data (.inr (i,j)) = anchors.eval x (T.recordSlots.get i,j) := by simp [data,withAnchors]
  have trueWord := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.2 x owner keys keysFit boxes rows fits literals
  have nums (i : Fin T.atoms.length) :
      (pre++raw.map Prod.snd++D.reportRows)[i.val]?.map (fun z => (z.1.val,z.2)) =
        some (SiteSort.pair (fun z => data (.inl z)) i) := by
    simp only [raw,D.recordPieces_words,pre,SiteSort.pair,left]
    exact trueWord.1 i
  have ids (i : Fin T.recordSlots.length) : (raw[i.val]?).map (fun z => z.1.val) =
      some (value fun j => data (.inr (i,j))) := by
    have key := congrArg (fun ys : List (Fin s) => ys[i.val]?) (T.recordSlots_keys (cells := owner) anchor args fields)
    have bound : i.val < raw.length := (T.recordSlots_length (owner := owner) anchor args fields).symm ▸ i.isLt
    change (raw[i.val]?).map _ = _
    change (T.recordSlots.map anchor)[i.val]? = (raw.map Prod.fst)[i.val]? at key
    simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem bound,Option.map_some,
      Option.some.injEq] at key
    simp only [List.getElem?_eq_getElem bound,Option.map_some,right,real,List.get_eq_getElem,key]
  obtain ⟨ordered,rest⟩ := SiteSort.splice_values pre D.reportRows raw (T.recordStart_eq owner args fields)
    (T.recordSlots_length anchor args fields) (T.recordRoom baseOwner) fit pad data wide nums ids
  obtain ⟨headers,boxRows,counts,report⟩ := D.regroup_sections anchor rfl linked
  have words : pre++((List.finRange s).flatMap (fun a => raw.filterMap (fun z => if z.1=a then some z.2 else none)))++
      D.reportRows = G.words := by
    rw [D.recordPieces_sorted anchor rfl linked]
    simp only [G,Directory.words,headers,boxRows,counts,report,pre]
  have ef : f = (SiteSort.frame (T.recordRoom baseOwner) fit ⟨s,pad⟩).eval data := by
    funext z
    exact Frame.subst_eval _ _ _ _
  rw [ef]
  refine ⟨?_,fun z => (rest z).trans (left (.inr z))⟩
  intro i
  have read := ordered i
  rw [words] at read
  exact read

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryOrderedRun
section
/-! # Native execution with exact physical site-major record order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open PackedHistogram ParseBatchSort Packing.Word Packing.BankPacket VPVNP.VerifierNetwork GeometryFrameEncoding
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C p d b q k w u : ℕ}

/-- Literal gate table with the site sort, the cell sort, and the three-word
descriptor sort. It depends only on the public shape and static source frames. -/
noncomputable def Template.orderedGeometry (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (cap : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) (d : ℕ) (fit : C+T.atoms.length+C ≤ 2^p)
    (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) :=
  compile (joint (Schema.source C p d (T.orderedPins up anchors baseOwner cap pad))
    (Schema.expression C d fit dest H (T.reference baseOwner pin))) pins

/-- The total charged geometry, including both true source frames and the
extra sort of the compact chronological record stream. -/
theorem Template.orderedGeometry_size (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (cap : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) (d : ℕ) (fit : C+T.atoms.length+C ≤ 2^p)
    (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) :
    (T.orderedGeometry up anchors baseOwner pin cap pad d fit dest H pins).size ≤
      4*((T.sourcePins up).size+anchors.size+2^b*(q+(w+k))+(sortedFrame b q (w+k)).size+
        2^p*(k+w)+2^d*k+Fintype.card T.Fields*w+1+(sortedFrame p k w).size+(sortedFrame d k w).size+
        1+5*2^d*(100*(w+1)^2)) := by
  have first := T.orderedPins_size up anchors baseOwner cap pad
  have second := Schema.joint_budget (d := d) (T.orderedPins up anchors baseOwner cap pad) fit dest H
    (T.reference baseOwner pin)
  exact (GeometryFrameEncoding.size_le _ pins).trans (Nat.mul_le_mul_left 4 (second.trans (by omega)))

/-- On every genuine input branch, the same native gate table reconstructs the
true site-major records and the ordered physical descriptor buffer of each cell.
All stable tie ordinals, header addresses and reserved supplemental words agree
with the subsequent sparse cell initializer. -/
theorem Template.execute_orderedGeometry (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (cap : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) (wide : 2^b ≤ 2^(w+k))
    (fit : C+T.atoms.length+C ≤ 2^p) (space : C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^d) (H : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : RoutingISA.Bank w) (mem : Memory w)
    (f : BroadcastFrame) (a : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (frameFits : f.Fits w (pub 0).val) (stripeFits : a.Fits f w (pub 0).val)
    (keysFit : C < 2^k) (sourceFit : l.dest+2^p < 2^w) (hd : 2^d ≤ 2^w)
    (header : H < 2^w) (one : 1 < 2^w) (owner : Fin s → Fin C) (anchor : Fin s → Fin s)
    (linked : ∀ i, owner (anchor i) = owner i) :
    let t := T.orderedGeometry up anchors baseOwner pin cap pad d fit l.dest H pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let g := up.eval input
    let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
    let fields := fun i e => value fun j => g (.inr (i,e,j))
    let D := T.directory owner args fields
    let G := D.regroup anchor
    let nEq := ((D.regroup_wordCapacity anchor rfl linked).trans (T.wordCapacity owner args fields)).symm
    let mEq : T.chunkLabels.length = (G.referenceRows pin).length := by
      simpa only [List.length_map] using congrArg List.length
        ((T.chunkLabels_eval owner args fields pin).trans (D.regroup_owners anchor pin).symm)
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub mem f a L P l base start src t x → g (.inl (.inr (.inr ()))) = true →
    (∀ i, value (fun j => anchors.eval input (i,j)) = (anchor i).val) →
    (∀ i, value (fun j => g (.inl (.inl (i,j)))) = (owner i).val) →
    (∀ c, (G.cellBoxes c).length < 2^w) → (∀ c, (G.cellRecords c).length < 2^w) →
    (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
    (∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2 = .literal n → n < 2^w) →
    ∃ es z mz, ∃ π : Equiv.Perm (Fin (2^p)), Runs pub mac reconstruct bank mem es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (Total p d) w w ∧
      Schema.Buffers G (nEq ▸ fit) (mEq ▸ space) l.dest H (fun i => ((G.referenceRows pin).get i).2)
        (fun i => ((G.referenceRows pin).get i).1) (T.arguments args fields) (readings mz) π ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ mem bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro t input g args fields D G nEq mEq layout physical valid actual keys boxFit rowFit fits lit
  have rows (c : Fin C) : (D.cellRecords c).length < 2^w := (D.regroup_counts anchor rfl linked c).symm.trans_lt (rowFit c)
  obtain ⟨_,labels,argsOk,ok⟩ := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.2
    input owner keys keysFit boxFit rows fits lit
  obtain ⟨words,rest⟩ := T.orderedPins_values up anchors baseOwner cap pad wide input owner anchor linked actual
    keys keysFit boxFit rows fits lit
  let sorted := T.orderedPins up anchors baseOwner cap pad
  have ids (i : Fin T.chunkLabels.length) : value (fun j => sorted.eval input (.inr (.inl (i,j)))) =
      ((G.referenceRows pin).get (i.cast mEq)).1.val := by
    have eqn := congrArg (fun ys : List (Fin C) => ys[i.val]?)
      ((T.chunkLabels_eval owner args fields pin).trans (D.regroup_owners anchor pin).symm)
    have bound : i.val < (G.referenceRows pin).length := (i.cast mEq).isLt
    change (T.chunkLabels.map (Sum.elim owner id))[i.val]? = ((G.referenceRows pin).map Prod.fst)[i.val]? at eqn
    simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem bound,
      Option.map_some,Option.some.injEq] at eqn
    exact (congrArg value (funext fun j => rest (.inl (i,j)))).trans ((labels i).trans (congrArg Fin.val eqn))
  obtain ⟨es,z,mz,π,run,time,buf,unique⟩ := Schema.execute_fixed fit space H (T.reference baseOwner pin)
    sorted pub mac bank mem f a L P l base start src pins x frameFits stripeFits keysFit sourceFit hd
    header one G pin nEq mEq (T.fixedReference_regroup baseOwner owner pin args fields anchor linked) layout physical
    ((rest _).trans (ok.trans valid)) words ids
  have he : (fun e => value fun j => sorted.eval input (.inr (.inr (.inl (e,j))))) = T.arguments args fields :=
    funext fun e => (congrArg value (funext fun j => rest (.inr (.inl (e,j))))).trans (argsOk e)
  exact ⟨es,z,mz,π,run,time,he ▸ buf,unique⟩

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryRate
section
/-! # Public volume and cubic logarithmic factor of the true native geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open ParseBatchSort Packing.BankPacket Packing.Word VPVNP.VerifierNetwork

/-- Least power-of-two padding of a possibly empty physical table. -/
theorem pow_clog_le (n : ℕ) : 2^(Nat.clog 2 n) ≤ 2*(n+1) := by
  cases h : Nat.clog 2 n with
  | zero => simp; omega
  | succ j =>
    have smaller : 2^j < n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega)
    rw [pow_succ]
    omega

/-- The sorter costs a cubic factor in a common index and operand width, per
actual padded row. A combined payload may contain two width-sized fields. -/
theorem sort_cubic {a k w W : ℕ} (ha : a≤W) (hk : k≤W) (hw : w≤2*W) :
    (sortedFrame a k w).size ≤ 1+2^a*(500*(W+1)^3) := by
  apply (sortedFrame_size a k w).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (((2*W+W)+1+W)+W^2*(24*((2*W+W)+1+W)+1)+(2*W+W)+W^2*(24*(2*W+W)+1)) := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]

/-- Same cubic factor for the two stable cell-count histograms. -/
theorem histogram_cubic {s C k w W : ℕ} (hb : Nat.clog 2 (s+C) ≤ W) (hk : k≤W) (hw : w≤W) :
    histogramBudget s C k w ≤ 2^(Nat.clog 2 (s+C))*(500*(W+1)^3) := by
  unfold histogramBudget
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ((W+1+W)+((W+W)+1+W)+W^2*(24*((W+W)+1+W)+1)+W*(60*W+16*W+33)+W^2*(24*(W+W)+1)) := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C k w q u : ℕ}

/-- Total public scalar volume before power-of-two padding. Private one-copy
body bits, multiplicities, and expanded repeated wire occurrences are excluded. -/
def Template.publicVolume (T : Template E I Orig s C) : ℕ :=
  1+s+C+T.atoms.length+T.recordSlots.length+T.chunkLabels.length+Fintype.card T.Fields+
    ∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes

/-- Canonical dimensions of the three native sorts. -/
def Template.publicDepth (T : Template E I Orig s C) := Nat.clog 2 (C+T.atoms.length+C)
/-- Power-of-two row width of the descriptor sort (three words per chunk). -/
def Template.chunkDepth (T : Template E I Orig s C) := Nat.clog 2 (C+3*T.chunkLabels.length+C)
/-- Power-of-two width of the chronological record-field source. -/
def Template.recordDepth (T : Template E I Orig s C) := Nat.clog 2 T.recordSlots.length

omit [Fintype I] in
/-- The exact geometry output arity is linear in the genuine public volume. -/
theorem Template.output_linear (T : Template E I Orig s C) :
    Total T.publicDepth T.chunkDepth ≤ 20*T.publicVolume := by
  have a := pow_clog_le (C+T.atoms.length+C)
  have b := pow_clog_le (C+3*T.chunkLabels.length+C)
  simp only [Total,Template.publicDepth,Template.chunkDepth,Template.publicVolume]
  omega

omit [Fintype E] [Fintype I] in
/-- The least padding dimensions always fit their three genuine public arrays. -/
theorem Template.sort_rooms (T : Template E I Orig s C) :
    C+T.atoms.length+C ≤ 2^T.publicDepth ∧ C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^T.chunkDepth ∧
      T.recordSlots.length ≤ 2^T.recordDepth := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_,Nat.le_pow_clog (by decide) _⟩
  simpa [Schema.coords,List.length_flatMap,Template.chunkDepth,Nat.mul_comm] using
    Nat.le_pow_clog (by decide : 1 < 2) (C+3*T.chunkLabels.length+C)

/-- The site-ordered packet frame before it is joined to the terminal routing
outputs. Keeping its shared Boolean gates here allows the combined geometry to
be lowered into a single native table. -/
noncomputable def Template.orderedFrame (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H : ℕ) : Frame σ (GeometryFrameEncoding.Outputs (Total T.publicDepth T.chunkDepth) w) :=
  joint (Schema.source C T.publicDepth T.chunkDepth (T.orderedPins up anchors baseOwner T.sort_rooms.2.2 pad))
    (Schema.expression C T.chunkDepth T.sort_rooms.1 dest H (T.reference baseOwner pin))

/-- Shared cubic bound for the actual frame, including the site, descriptor
and cell sorts and both histograms. -/
theorem Template.orderedFrame_cubic (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H W : ℕ)
    (wk : k≤W) (ww : w≤W) (wq : q≤W) (wp : T.publicDepth≤W) (wd : T.chunkDepth≤W) (wb : T.recordDepth≤W)
    (wh : Nat.clog 2 (s+C) ≤ W) :
    (T.orderedFrame up anchors baseOwner pin pad dest H).size ≤
      up.size+anchors.size+250000*T.publicVolume*(W+1)^3 := by
  let V := T.publicVolume
  let B := 500*(W+1)^3
  have hv : 1 ≤ V := by dsimp [V,Template.publicVolume]; omega
  have hN : T.atoms.length ≤ V := by dsimp [V,Template.publicVolume]; omega
  have hM : T.chunkLabels.length ≤ V := by dsimp [V,Template.publicVolume]; omega
  have hE : Fintype.card T.Fields ≤ V := by dsimp [V,Template.publicVolume]; omega
  have hnodes : (∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes) ≤ V := by dsimp [V,Template.publicVolume]; omega
  have capP : 2^T.publicDepth ≤ 10*V := (pow_clog_le _).trans (by dsimp [V,Template.publicVolume]; omega)
  have capD : 2^T.chunkDepth ≤ 10*V := (pow_clog_le _).trans (by dsimp [V,Template.publicVolume]; omega)
  have capB : 2^T.recordDepth ≤ 10*V := (pow_clog_le _).trans (by dsimp [V,Template.publicVolume]; omega)
  have capH : 2^(Nat.clog 2 (s+C)) ≤ 10*V := (pow_clog_le _).trans (by dsimp [V,Template.publicVolume]; omega)
  have sP := (sort_cubic wp wk (by omega : w≤2*W)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right B capP) 1)
  have sD := (sort_cubic wd wk (by omega : w≤2*W)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right B capD) 1)
  have sB := (sort_cubic wb wq (by omega : w+k≤2*W)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right B capB) 1)
  have sH := (histogram_cubic wh wk ww).trans (Nat.mul_le_mul_right B capH)
  have cubic : 100*(w+1)^2 ≤ B := by dsimp [B]; nlinarith [Nat.mul_le_mul ww ww,Nat.zero_le (W^3)]
  have width : q+(w+k) ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have kw : k+w≤B := by omega
  have kc : k≤B := by omega
  have wc : w≤B := by omega
  have hb : 1 ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (W^3),Nat.zero_le (W^2)]
  have mass : 1 ≤ V*B := Nat.mul_le_mul hv hb
  have live := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.1
  change (T.sourcePins up).size ≤ _ at live
  have hn := Nat.mul_le_mul hnodes cubic
  have nh := Nat.mul_le_mul hN kw
  have md := Nat.mul_le_mul hM kc
  have eh := Nat.mul_le_mul hE wc
  have pb := Nat.mul_le_mul capB width
  have pn := Nat.mul_le_mul capP kw
  have dm := Nat.mul_le_mul capD kc
  have dcost := Nat.mul_le_mul (Nat.mul_le_mul_left 5 capD) cubic
  have dc : 5*2^T.chunkDepth*(100*(w+1)^2) ≤ 50*(V*B) := dcost.trans_eq (by ring)
  have first := T.orderedPins_size up anchors baseOwner T.sort_rooms.2.2 pad
  have second := Schema.joint_budget (d := T.chunkDepth) (T.orderedPins up anchors baseOwner T.sort_rooms.2.2 pad)
    T.sort_rooms.1 dest H (T.reference baseOwner pin)
  have all : (T.orderedFrame up anchors baseOwner pin pad dest H).size ≤ up.size+anchors.size+500*(V*B) := by
    change (joint _ _).size ≤ _
    simp only [Nat.mul_assoc] at sP sD sB sH pb pn dm
    omega
  exact all.trans_eq (by dsimp [V,B]; ring)

/-- The true native table with least possible sort padding costs the two input
frames plus public scalar volume times a cubic logarithmic factor. -/
theorem Template.orderedGeometry_cubic (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (W : ℕ)
    (wk : k≤W) (ww : w≤W) (wq : q≤W) (wp : T.publicDepth≤W) (wd : T.chunkDepth≤W) (wb : T.recordDepth≤W)
    (wh : Nat.clog 2 (s+C) ≤ W) :
    (T.orderedGeometry up anchors baseOwner pin T.sort_rooms.2.2 pad T.chunkDepth T.sort_rooms.1 dest H pins).size ≤
      4*(up.size+anchors.size)+1000000*T.publicVolume*(W+1)^3 := by
  have h := T.orderedFrame_cubic up anchors baseOwner pin pad dest H W wk ww wq wp wd wb wh
  have compiled := GeometryFrameEncoding.size_le (T.orderedFrame up anchors baseOwner pin pad dest H) pins
  exact compiled.trans ((Nat.mul_le_mul_left 4 h).trans_eq (by ring))

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryVolume
section
/-! # Charging the true padded public geometry by its declared sparse row formats -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet Packing.BankPacket SiteWords
open private headers_length counts_length from OAI.Fused.B0355x1

variable {s C : ℕ} {E I Orig : Type} [Fintype E]

omit [Fintype E] in
/-- The chronological word count is the sum of the fixed body lengths after
removing each source site's own record count. -/
theorem Template.recordSlots_sum (T : Template E I Orig s C) :
    T.recordSlots.length = ∑ i, ((tape (T.format i)).length-1) := by
  simp [Template.recordSlots,List.length_flatMap,←List.ofFn_eq_map,List.sum_ofFn]

/-- Site-tape and raw scalar source columns occur once in the source frame. -/
theorem Template.fields_count (T : Template E I Orig s C) :
    Fintype.card T.Fields = Fintype.card E+s+T.recordSlots.length := by
  have each (i : Fin s) : (tape (T.format i)).length = 1+((tape (T.format i)).length-1) := by simp [tape,Nat.add_comm]
  have summed := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => each i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    mul_one,←Template.recordSlots_sum] at summed
  simp only [Template.Fields,Template.RowPin,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,summed]
  omega

omit [Fintype E] in
/-- Raw source stream arity counts public boxes, fixed record fields and actual
report address vectors. Opaque factor payloads contribute no words. -/
theorem Template.atoms_count (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) :
    T.atoms.length = 3*C+(∑ i, (boxWords (T.boxes i)).length)+T.recordSlots.length+
      ∑ c, T.reportWordCount c := by
  let args : E → ℕ := fun _ => 0
  let fields : Fin s → I → ℕ := fun _ _ => 0
  let D := T.directory baseOwner args fields
  have raw := D.recordPieces_words id
  have records : D.recordRows.length = T.recordSlots.length := by
    rw [← raw,List.length_map]
    exact T.recordSlots_length id args fields
  have boxes : D.boxRows.length = ∑ i, (boxWords (T.boxes i)).length := by
    simp only [Directory.boxRows,siteRows_length,D,Template.directory,←List.ofFn_eq_map,List.sum_ofFn]
  have reports : D.reportRows.length = ∑ c, T.reportWordCount c := by
    simp only [Directory.reportRows,cellRows,siteRows_length,←List.ofFn_eq_map,List.sum_ofFn]
    exact Finset.sum_congr rfl fun c _ => (T.reportWordCount_eq baseOwner args fields c).symm
  have eqn : D.words.length = T.atoms.length := T.wordCapacity baseOwner args fields
  simp only [Directory.words,List.length_append,headers_length,counts_length,boxes,records,reports] at eqn
  omega

/-- Expanded public volume in the exact true input shapes. The formula can be
applied before site assignments are known, including inactive sparse row slots. -/
theorem Template.publicVolume_fields (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) :
    T.publicVolume = 1+2*s+9*C+3*T.recordSlots.length+Fintype.card E+
      (∑ i, (T.boxes i).length)+(∑ i, (boxWords (T.boxes i)).length)+(∑ c, T.reportWordCount c)+
      ∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes := by
  rw [Template.publicVolume,T.atoms_count baseOwner,T.chunkLabels_length,T.fields_count]
  simp only [List.length_flatMap,←List.ofFn_eq_map,List.sum_ofFn]
  omega

/-- A bounded number of expression nodes per scalar gives a pure sparse
shape estimate suitable for the physical time envelope. -/
theorem Template.publicVolume_le (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) (nodes : ℕ)
    (fields : ∀ z : T.RowPin, (tape (T.format z.1))[z.2].nodes ≤ nodes) :
    T.publicVolume ≤ 1+2*s+9*C+3*T.recordSlots.length+Fintype.card E+
      (∑ i, (T.boxes i).length)+(∑ i, (boxWords (T.boxes i)).length)+(∑ c, T.reportWordCount c)+
      (s+T.recordSlots.length)*nodes := by
  rw [T.publicVolume_fields baseOwner]
  apply Nat.add_le_add_left
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => fields i)
  have card : Fintype.card T.RowPin = s+T.recordSlots.length := by
    have eqn := T.fields_count
    simp only [Template.Fields,Fintype.card_sum] at eqn
    omega
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,card] using h

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryTaskMarkers
section
/-! # The actual two physical task-marker indices in a site-major packet sort -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open ParseBatchSort VPVNP.VerifierNetwork

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C q k w : ℕ}

/-- The ordered template's second sort contains one start and one stop
marker for every cell, separated by the three physical words per chunk.
Both original indices and their returned positions fit the descriptor bank. -/
theorem Template.descriptorMarkerRanks (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H : ℕ) (x : σ → Bool) (wide : 2^T.chunkDepth ≤ 2^w) (mem : ℕ → ℕ)
    (output : ∀ i : Fin (Total T.publicDepth T.chunkDepth), mem (dest+i.val) =
      value (fun j => (T.orderedFrame up anchors baseOwner pin pad dest H).eval x (.inl (i,j)))) :
    let padded := 2^T.chunkDepth
    let rank := descriptorBank dest T.publicDepth+padded
    let stops := C+3*T.chunkLabels.length
    (C ≤ stops ∧ stops+C ≤ padded) ∧
      ∀ c < C, mem (rank+c) < padded ∧ mem (rank+(stops+c)) < padded := by
  intro padded rank stops
  obtain ⟨π,inverse⟩ := descriptorInverse_of_output _ _ x dest mem wide output
  have cap := T.sort_rooms.2.1
  rw [Schema.coords_length] at cap
  refine ⟨⟨Nat.le_add_right ..,cap⟩,fun i hi => ?_⟩
  let c : Fin C := ⟨i,hi⟩
  let start := Markers.start T.sort_rooms.2.1 c
  let stop := Markers.stop T.sort_rooms.2.1 c
  have atStart := (inverse start).trans_lt (π.symm start).isLt
  have atStop := (inverse stop).trans_lt (π.symm stop).isLt
  exact ⟨atStart,by simpa only [stop,Markers.stop,Schema.coords_length] using atStop⟩

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockMergeRanks
section
/-! # Separation of consecutive descriptor sections in the actual sorted bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding

/-- A stable sort places the stop marker of a smaller cell before the start
marker of a larger cell, regardless of their original input ordinals. -/
theorem marker_rank_lt {C N d : ℕ} (space : C+N+C ≤ 2^d) (owner : Fin N → Fin C)
    (π : Equiv.Perm (Fin (2^d)))
    (sorted : Monotone fun i => 2*Markers.key owner (Markers.row C N (π i).val)*2^d+(π i).val)
    {c c' : Fin C} (h : c<c') : (π.symm (Markers.stop space c)).val < (π.symm (Markers.start space c')).val := by
  by_contra! rev
  have rank := sorted (show π.symm (Markers.start space c') ≤ π.symm (Markers.stop space c) from rev)
  simp only [Equiv.apply_symm_apply,Markers.row_start,Markers.row_stop,Markers.key] at rank
  have gap := Nat.mul_le_mul_right (2^d) (show 2*c.val+1 ≤ 2*c'.val by change c.val<c'.val at h; omega)
  rw [Nat.add_mul,one_mul] at gap
  have stop := (Markers.stop space c).isLt
  omega

/-- The descriptor sort writes its actual inverse permutation into the second
half of the descriptor bank. Reading those two words gives disjoint sections
for any two different cells in their native order. -/
theorem descriptor_ranks_of_output {σ E : Type} [Fintype σ] [Fintype E] {C N M p d k w : ℕ}
    (fit : C+N+C ≤ 2^p) (space : C+(coords M).length+C ≤ 2^d)
    (dest H : ℕ) (refs : Fin M → Reference N E) (upstream : Frame σ (Pins N M k w E)) (x : σ → Bool)
    (wordOwner : Fin N → Fin C) (partOwner : Fin M → Fin C)
    (keysFit : C<2^k) (sourceFit : dest+2^p<2^w) (hd : 2^d≤2^w) (header : H<2^w) (one : 1<2^w)
    (pw : ∀ i, value (fun j => upstream.eval x (.inl (i,.inl j)))=(wordOwner i).val)
    (pr : ∀ i, value (fun j => upstream.eval x (.inr (.inl (i,j))))=(partOwner i).val)
    (mem : ℕ → ℕ) (output : ∀ i : Fin (Total p d), mem (dest+i.val)=
      value (fun j => (joint (source C p d upstream) (expression C d fit dest H refs)).eval x (.inl (i,j)))) :
    ∀ c c' : Fin C, c<c' →
      mem (descriptorBank dest p+2^d+(C+(coords M).length+c.val)) <
      mem (descriptorBank dest p+2^d+c'.val) := by
  let sf := source C p d upstream
  let expr := expression C d fit dest H refs
  let up := sf.eval x
  let down := fun i : Fin (coords M).length => partOwner ((coords M)[i.val]).1
  have dk := (source_values (p:=p) (d:=d) upstream x wordOwner partOwner keysFit pw pr).2.2.1
  obtain ⟨π,_,_,_,second⟩ := joint_values sf expr x (by omega) hd
  obtain ⟨τ,order,_,ranks⟩ := second (fun i => expression_fits fit dest H refs up π i sourceFit header one)
  have sorted : Monotone fun i => 2*Markers.key down (Markers.row C (coords M).length (τ i).val)*2^d+(τ i).val := by
    simpa only [sf,dk] using order
  have pos (i : Fin (2^d)) : mem (descriptorBank dest p+2^d+i.val)=(τ.symm i).val := by
    simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,finSumFinEquiv_apply_right,Fin.val_natAdd] using
      (output (outputIndex (.inr (.inr i)))).trans (ranks i)
  intro c c' h
  change mem (descriptorBank dest p+2^d+(Markers.stop space c).val) < mem (descriptorBank dest p+2^d+(Markers.start space c').val)
  rw [pos,pos]
  exact marker_rank_lt space down τ sorted h

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedResourceRate
section
/-!
# Actual one-copy resource scales for a private verifier grid

The common congestion width covers each input interval and bounds the fine
site capacity. On the rounded initial cover, its magnitude is the per-site
verifier volume times the cubic word-length routing cost.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover GridPlacement CoverScale TeamScales Filter Diagonal.ExternalSew
open scoped Classical

/-- The width installed on every directed neighbor channel of the wired grid. -/
noncomputable def seedChannelWidth (n r q depth : ℕ) :=
  cableWidth (Fin q → Deck (depth+2)) (endpointBudget (r*n) (batchVolume n r) (GridHosts.tileCount q depth))
    (q*(1+3*depth^3))

/-- Both fine-site occupancy terms and the true grouped input width fit in
the actual common channel budget. -/
theorem seed_capacity_le (n r q depth : ℕ) :
    GridHosts.inputBlockWidth r n q depth ≤ seedChannelWidth n r q depth ∧
    seedSiteCapacity n r q depth ≤ 2*seedChannelWidth n r q depth := by
  let V := GridHosts.tileCount q depth
  let g := blockWidth (r*n) V
  let s := blockWidth (batchVolume n r) V
  let h := q*(1+3*depth^3)
  have hs : g+s ≤ 8*(3*(g+s))*(h+1) := by nlinarith
  change g ≤ 8*(3*(g+s))*(h+1)+Nat.clog 2 V ∧
    g+s+(8*(3*(g+s))*(h+1)+Nat.clog 2 V) ≤ 2*(8*(3*(g+s))*(h+1)+Nat.clog 2 V)
  omega

/-- The explicit ParseBatch verifier volume obeys the paper's input budget
uniformly over processor counts in the stated subexponential range. -/
theorem eventually_batch_volume {τ : ℝ} (ht : 0 < τ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      (batchVolume n r : ℝ) ≤ volume τ r n := by
  obtain ⟨ω,hω,hpoly⟩ := exists_polylog_budget 3 (show 0 < τ/40 by positivity)
  refine ⟨ω,hω,?_⟩
  filter_upwards [hpoly,eventually_rpow_gap (show τ/40 < τ/20 by linarith) (180000000*64),
    eventually_ge_atTop 1] with n hp hc hn
  intro r hr hmax
  let L := logWidth r n
  have hlen : L = Nat.clog 2 (2*n*r) := Shortening.PublicCapacity.public_logWidth n r
  have hL : 1 ≤ L := hlen ▸ ((by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith : 2 ≤ 2*n*r)))
  have hlog : Nat.clog 2 (2*n*r)+3 ≤ 4*L := by omega
  have hcube : (((Nat.clog 2 (2*n*r)+3)^3 : ℕ) : ℝ) ≤ 64*(L:ℝ)^3 := by
    have h := Nat.pow_le_pow_left hlog 3
    rw [mul_pow] at h
    exact_mod_cast h
  have hterm : 180000000*((Nat.clog 2 (2*n*r)+3)^3 : ℕ) ≤ (n:ℝ)^(τ/20) := by
    calc
      _ ≤ (180000000*64:ℝ)*(L:ℝ)^3 := by linarith
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hp r hr hmax) (by positivity)).trans hc
  unfold batchVolume volume
  push_cast
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [Real.rpow_add hn',Real.rpow_one]
  convert! mul_le_mul_of_nonneg_left hterm (show 0 ≤ (r:ℝ)*n by positivity) using 1 <;> push_cast <;> ring

private theorem site_count (q depth : ℕ) : sites (Fin q) (depth+1) = GridHosts.tileCount q depth := by
  unfold sites GridHosts.tileCount
  simp only [← Nat.card_eq_fintype_card]

set_option maxHeartbeats 1500000 in
/-- The actual fixed channel width on the chosen initial cover. The level and
both rounding operations are preserved. The constant is uniform in n and r. -/
theorem seedChannelWidth_le {q n r depth : ℕ} [NeZero q] {τ : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (ht : 0 ≤ τ)
    (small : (GridHosts.tileCount q depth : ℝ) ≤ r*(n : ℝ)^(9/10:ℝ))
    (large : (r : ℝ)*(n : ℝ)^(9/10:ℝ)/factor (Fin q) < GridHosts.tileCount q depth)
    (volumeBound : (batchVolume n r : ℝ) ≤ volume τ r n) :
    (seedChannelWidth n r q depth : ℝ) ≤
      ((96*(4*q+1)+1 : ℝ)*factor (Fin q)) * (n:ℝ)^(1/10+τ/20) * (logWidth r n : ℝ)^3 := by
  let V := GridHosts.tileCount q depth
  let H := seedChannelWidth n r q depth
  let L := (logWidth r n : ℝ)
  let A := (96*(4*q+1)+1 : ℝ)
  let B := (factor (Fin q) : ℝ)
  have hV : (sites (Fin q) (depth+1) : ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := by rw [site_count]; exact small
  have hraw := grid_width_budget (Fin q) (q := q) (d := depth) hn hr ht hV volumeBound
  dsimp only at hraw
  rw [site_count] at hraw
  have hraw' : (V:ℝ)*H ≤ A*volume τ r n*L^3 := by
    simpa only [V,H,A,L,seedChannelWidth,GridPlacement.cableWidth,← Nat.card_eq_fintype_card] using hraw
  have hB : 0 < B := by
    change 0 < (factor (Fin q) : ℝ)
    exact_mod_cast (Nat.zero_lt_of_lt (one_lt_factor (Fin q)))
  have hv : (r:ℝ)*(n:ℝ)^(9/10:ℝ) ≤ V*B := (div_lt_iff₀ hB).mp large |>.le
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have hp : 0 < (r:ℝ)*(n:ℝ)^(9/10:ℝ) := mul_pos hr' (Real.rpow_pos_of_pos hn' _)
  apply (le_of_mul_le_mul_left _ hp)
  calc
    (r:ℝ)*(n:ℝ)^(9/10:ℝ)*H ≤ (V*B)*H := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)
    _ = B*((V:ℝ)*H) := by ring
    _ ≤ B*(A*volume τ r n*L^3) := mul_le_mul_of_nonneg_left hraw' hB.le
    _ = (r:ℝ)*(n:ℝ)^(9/10:ℝ)*(A*B*(n:ℝ)^(1/10+τ/20)*L^3) := by
      rw [volume,show (1:ℝ)+τ/20 = 9/10+(1/10+τ/20) by ring,Real.rpow_add hn']; ring

/-- Eventual one-copy capacities for the level actually selected from the
initial scale, with no choices depending on the private witness. -/
theorem eventually_seed_capacity (q : ℕ) [NeZero q] {τ : ℝ} (ht : 0 < τ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      ∀ depth : ℕ, depth+1 = initialDepth (Fin q) r n →
      (seedChannelWidth n r q depth : ℝ) ≤
        ((96*(4*q+1)+1:ℝ)*factor (Fin q))*(n:ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^3 ∧
      GridHosts.inputBlockWidth r n q depth ≤ seedChannelWidth n r q depth ∧
      seedSiteCapacity n r q depth ≤ 2*seedChannelWidth n r q depth := by
  obtain ⟨ω,hω,hbatch⟩ := eventually_batch_volume ht
  refine ⟨ω,hω,?_⟩
  filter_upwards [hbatch,eventually_rpow_gap (show (0:ℝ)<9/10 by norm_num) (sites (Fin q) 1),
    eventually_ge_atTop 1] with n hB hcover hn
  intro r hr hmax depth hd
  have hR : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hcover' : (sites (Fin q) 1 : ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) :=
    (by simpa only [Real.rpow_zero,mul_one] using hcover : (sites (Fin q) 1 : ℝ) ≤ (n:ℝ)^(9/10:ℝ)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hR)
  have h := initial_sites (Fin q) hcover'
  rw [← hd,site_count] at h
  exact ⟨seedChannelWidth_le hn hr ht.le h.2 h.1 (hB r hr hmax),seed_capacity_le ..⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedTapeRate
section
/-! # Literal space for the full original private site tape

One string carries the length header, the padded one-copy box body, and one three-word
sidecar record per possible weighted occurrence. The zero-count sidecar still carries
its own header. All bottom copies at the same site share this string.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

/-- Common one-copy tape width, independent of the verifier and its private routes. -/
noncomputable def seedDescriptionWidth (n r q depth H bodyCap : ℕ) :=
  H + bodyCap + H*(1 + 3*seedSiteCapacity n r q depth)

/-- Every actual sidecar fits the published site tape. -/
theorem sidecar_room {n r q depth : ℕ} (H bodyCap : ℕ) (ps : List TallySidecar.Position)
    (fits : ps.length ≤ seedSiteCapacity n r q depth) :
    H+bodyCap+(TallySidecar.bits H ps).length ≤ seedDescriptionWidth n r q depth H bodyCap := by
  rw [TallySidecar.bits_length]
  unfold seedDescriptionWidth
  gcongr

private theorem seedTape_le (n r q depth H bodyCap A L D : ℕ) (head : H ≤ A*L^D)
    (body : bodyCap ≤ A*(seedChannelWidth n r q depth+1)*L^D) :
    seedDescriptionWidth n r q depth H bodyCap ≤ 9*A*(seedChannelWidth n r q depth+1)*L^D := by
  let C := seedChannelWidth n r q depth
  have cap := (seed_capacity_le n r q depth).2
  change seedSiteCapacity n r q depth ≤ 2*C at cap
  change bodyCap ≤ A*(C+1)*L^D at body
  change H+bodyCap+H*(1+3*seedSiteCapacity n r q depth) ≤ 9*A*(C+1)*L^D
  nlinarith only [head,body,Nat.mul_le_mul_left H (Nat.mul_le_mul_left 3 cap),
    Nat.mul_le_mul_right (6*C) head,Nat.zero_le (A*L^D),Nat.zero_le (A*L^D*C)]

private theorem batch_mono {r n : ℕ} (hn : 1 ≤ n) {v w : ℝ} (small : v ≤ w)
    (rmax : (r:ℝ) ≤ 2^((n:ℝ)^v)) : (r:ℝ) ≤ 2^((n:ℝ)^w) :=
  rmax.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn) small))

/-- At the actual selected cover level a padded box with a bounded number of word fields
per incident fine factor fits in one processor half-literal. All original bundles'
full strings, including their sidecars, simultaneously fit in the reserved tails.
The same bound supplies the per-site payload used by the expanded record accounting. -/
theorem eventually_seed_tapes {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (hτ' : τ < α/100) (q D : ℕ) [NeZero q] :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → ∀ depth : ℕ, depth+1 = initialDepth (Fin q) r n →
      ∀ H bodyCap K : ℕ, H ≤ A*(logWidth r n)^D →
        bodyCap ≤ A*(seedChannelWidth n r q depth+1)*(logWidth r n)^D →
        let V := GridHosts.tileCount q depth
        let dB := seedDescriptionWidth n r q depth H bodyCap
        (dB:ℝ) ≤ B*(n:ℝ)^(1/10+τ/20)*(logWidth r n:ℝ)^(D+3) ∧
        ((V*dB : ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^(D+3) ∧
        dB ≤ literal α n/2 ∧ K^epochs τ n * V * dB ≤ teams α τ K n*r*(literal α n/2) := by
  obtain ⟨u,hu,seed⟩ := eventually_seed_capacity q hτ
  obtain ⟨v,hv,tails⟩ := eventually_private_directory_fits hα hα' hτ hτ' (D+3)
  obtain ⟨w,hw,poly⟩ := exists_polylog_budget (D+3) (show 0 < τ/2000 by positivity)
  let ω := min (min u v) w
  refine ⟨ω,lt_min (lt_min hu hv) hw,fun A => ?_⟩
  let C : ℝ := (96*(4*q+1)+1:ℝ)*factor (Fin q)
  let B := (9*A:ℝ)*(C+1)
  have hB : 0 ≤ B := by dsimp [B,C]; positivity
  refine ⟨B,hB,?_⟩
  have short := eventually_le_rounded_width
    (show 1/10+τ/20+τ/2000 < 1-α/3 by linarith) (show 0 < 1-α/3 by linarith)
    (show (0:ℝ) < 1/2 by norm_num) B
  filter_upwards [seed,tails B hB,poly,short,eventually_ge_atTop 1,
    eventually_rpow_gap (show (0:ℝ) < 9/10 by norm_num) (sites (Fin q) 1)] with n seedN tailN polyN shortN hn coverN
  intro r hr rmax depth hd H bodyCap K head body V dB
  let L := logWidth r n
  let θ := (1/10+τ/20:ℝ)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hLN : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact (show 1 = Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hLN
  have hθ : 1 ≤ (n:ℝ)^θ := Real.one_le_rpow hn1 (by dsimp [θ]; positivity)
  have hc := (seedN r hr (batch_mono hn ((min_le_left _ _).trans (min_le_left _ _)) rmax) depth hd).1
  have hc1 : (seedChannelWidth n r q depth:ℝ)+1 ≤ (C+1)*(n:ℝ)^θ*L^3 := by
    have one := one_le_mul_of_one_le_of_one_le hθ (one_le_pow₀ hl (n:=3))
    change (seedChannelWidth n r q depth:ℝ) ≤ C*(n:ℝ)^θ*L^3 at hc
    linarith
  have raw := seedTape_le n r q depth H bodyCap A L D head body
  have sized : (dB:ℝ) ≤ B*(n:ℝ)^θ*L^(D+3) := calc
    _ ≤ (9*A:ℝ)*((seedChannelWidth n r q depth:ℝ)+1)*L^D := by exact_mod_cast raw
    _ ≤ (9*A:ℝ)*((C+1)*(n:ℝ)^θ*L^3)*L^D := by gcongr
    _ = _ := by rw [pow_add]; dsimp [B]; ring
  have cover : (sites (Fin q) 1:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) :=
    (by simpa only [Real.rpow_zero,mul_one] using coverN : (sites (Fin q) 1:ℝ) ≤ (n:ℝ)^(9/10:ℝ)).trans
      (le_mul_of_one_le_left (by positivity) hr1)
  have hV := (initial_sites (Fin q) cover).2
  rw [←hd] at hV
  have siteEq : sites (Fin q) (depth+1) = V := by
    dsimp only [V,sites,GridHosts.tileCount]
    simp only [← Nat.card_eq_fintype_card]
  rw [siteEq] at hV
  have total : ((V*dB:ℕ):ℝ) ≤ B*volume τ r n*(L:ℝ)^(D+3) := calc
    _ ≤ (r*(n:ℝ)^(9/10:ℝ))*(B*(n:ℝ)^θ*L^(D+3)) := by push_cast; gcongr
    _ = _ := by
      rw [volume, show (1+τ/20:ℝ) = 9/10+θ by dsimp [θ]; ring,Real.rpow_add hn0 (9/10) θ]; ring
  have small := polyN r hr (batch_mono hn (min_le_right _ _) rmax)
  have smallTape : (dB:ℝ) ≤ (1/2:ℝ)*literal α n := calc
    _ ≤ B*(n:ℝ)^θ*(n:ℝ)^(τ/2000) := sized.trans (mul_le_mul_of_nonneg_left small (by positivity))
    _ = B*(n:ℝ)^(θ+τ/2000) := by rw [Real.rpow_add hn0 θ (τ/2000)]; ring
    _ ≤ _ := shortN
  have fit : dB ≤ literal α n/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    exact_mod_cast (show (dB:ℝ)*2 ≤ literal α n by linarith)
  exact ⟨sized,total,fit,tailN r K V dB hr (batch_mono hn ((min_le_left _ _).trans (min_le_right _ _)) rmax) total⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingTraffic
section
/-! # Traffic of the native geometry, private-prefix, and demand-table stages

The private pass touches only its counters and slots. The directory pass then
publishes the exact positive rows. The sparse chooser on this memory therefore
uses the loads of the genuine crossed cables and grouped literal/pin deliveries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open BorderVNP.Cube Cube.LabelIndex Cube.Physical DiagonalResidueRAM ParseBatchSort
open scoped Classical

variable {D s m n C d k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}

/-- Every cable word emitted by geometry survives the native private prefix pass. -/
theorem Image.cable_after_private {W : ℕ} (hk : k ≤ w) (wFit : w ≤ W) (old : Fin J → Fin s)
    (ports : Fin A → Fin n) (head origin desc gap : ℕ) (before : ℕ → ℕ) (mz : Memory W)
    (h : Image F old ports x origin before)
    (run : (privateLayout head origin m C J desc gap).Image before J (readings mz))
    (a : Fin (m*3)) : mz (origin+a.val) = word W (value fun j => (CableTriples.frame F hk le_rfl).eval x (a,j)) := by
  let u := finProdFinEquiv.symm a
  have ord : CableTriples.index u.1 u.2 = a := finProdFinEquiv.apply_symm_apply a
  have addr : a.val = u.1.val*3+u.2.val := (congrArg Fin.val ord).symm.trans (CableTriples.index_val ..)
  have preserve : readings mz (origin+a.val) = before (origin+a.val) := by
    apply run.outside
    · intro i hi
      dsimp [privateLayout,bases]
      have := a.isLt
      omega
    · left
      dsimp [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]
      have := a.isLt
      omega
  apply Fin.ext
  rw [word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) wFit))]
  calc
    _ = before (origin+a.val) := preserve
    _ = CableTriples.get (CableTriples.row F x u.1) u.2 := by simpa only [addr,Nat.add_assoc] using h.cable u.1 u.2
    _ = _ := by rw [←ord,CableTriples.frame_value]

/-- The real prefix and demand writers preserve the cable array and produce precisely
the incoming rows at their actual physical cells. -/
theorem after_private_placement {W : ℕ} (l : LabelIndex.Layout) (N : Network D P bits)
    (cell : N.Site → Fin l.cells) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin l.cableCount) (portID : P ↪ Fin n)
    (F : Fields s l.cableCount n l.cells d k w σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (hk : k ≤ w) (wFit : w ≤ W) (cells : 0 < l.cells)
    (dir : Directory.Layout) (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (width : ∀ k, bits (live k) = dir.block) (bound : dir.DestinationBounds)
    (head gap : ℕ) (before : ℕ → ℕ) (mz : Memory W) :
    let q := privateLayout head l.cables l.cableCount l.cells dir.entries dir.description gap
    let pairs := bases l.cables l.cableCount l.cells dir.entries
    let pp := Directory.ISA.placement (readings mz) q.raw
    let lp := Directory.ISA.placement (readings mz) pairs.livePairs
    let rows := dir.directory pp lp
    let mem := readings (Directory.ISA.publish mz head l.deliveries rows)
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x l.cables before →
    q.Image before dir.entries (readings mz) → q.Fits W before →
    rows.length = l.deliveryCount → head+9 < l.cables → head+9 < l.deliveries →
    (l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*l.deliveryCount ≤ l.cables) →
    (∀ i : Fin rows.length, ∀ a ∈ rows[i.val].words, a < 2^W) →
    ∃ recv : Fin rows.length → Fin l.cells, (∀ i, (recv i).val = rows[i.val].cell) ∧
      ∃ ep : Endpoints l mem, ∃ dataOrd : Fin rows.length ≃ Fin l.deliveryCount,
        MeanChoice.RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables l mem ep)
          (Equiv.refl _) ((CableTriples.wireOrd N cell edgeID).sumMap dataOrd.toEmbedding) := by
  intro q pairs pp lp rows mem h run room count headC headD sep rawFit
  let place := h.networkPlacement N cell aux siteID edgeID portID F net code fit dir original live width
    head l.cables gap before (readings mz) run room
  have legal (key : dir.DestinationKey) : (dir.keyPlacement pp lp key).1 < l.cells := by
    have eq := congrArg Prod.fst (place.entry key)
    exact eq ▸ Fin.isLt _
  have cable := h.cable_after_private F hk wFit _ _ head l.cables dir.description gap before mz run
  obtain ⟨ep,chosen⟩ := CableTriples.published_placement N l cell aux siteID edgeID portID F hk le_rfl wFit
    net code cells mz head cable dir pp lp bound legal count headC headD sep rawFit
  exact ⟨_,fun _ => rfl,ep,finCongr count,chosen⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end
