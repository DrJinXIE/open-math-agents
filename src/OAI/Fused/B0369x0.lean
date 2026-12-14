-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0355x0
import OAI.Fused.B0355x1

-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryFixedReferences
section
/-! # Branch-independent descriptor operands of the live geometry frame

The row labels depend on the current site placement. The first/last word indices,
private operand pins, and blank reservations are the same for every placement and
every scalar input to a fixed record-code template.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

variable {N M : ℕ} {Q : Type}

/-- Transport the fixed public ordinals of a reference across an equality of
word-bank capacities; the private slot operands are retained verbatim. -/
def Reference.reindex (h : N=M) : Reference N Q → Reference M Q
  | .words a b => .words (a.cast h) (b.cast h)
  | .site q => .site q
  | .blank => .blank

/-- The public-index transport is the ordinary type cast along the size equality. -/
theorem Reference.reindex_eq_cast (h : N=M) (r : Reference N Q) :
    r.reindex h = cast (congrArg (fun n => Reference n Q) h) r := by
  subst M
  cases r <;> rfl

namespace LiveWords

open CellSparse CellSparse.Packet Packing.BankPacket SiteWords

variable {E I Orig : Type} {s C : ℕ}

/-- The public bank capacity equals the same number of source pins on every branch. -/
theorem Template.wordCapacity (T : Template E I Orig s C) (owner : Fin s → Fin C) (args : E → ℕ)
    (fields : Fin s → I → ℕ) : (T.directory owner args fields).words.length = T.atoms.length := by
  simpa only [List.length_map] using (congrArg List.length (T.atoms_eval owner args fields)).symm

private theorem reindex_span {raw raw' : List (Fin C × ℕ)} {pos pos' n n' K : ℕ} {a b : Fin C}
    (sp : Span raw a pos n) (sp' : Span raw' b pos' n')
    (h : raw.length=K) (h' : raw'.length=K) (first : sp.first.ordinal.val=sp'.first.ordinal.val)
    (last : sp.last.ordinal.val=sp'.last.ordinal.val) :
    (sp.reference (E := Q)).reindex h = sp'.reference.reindex h' :=
  congrArg₂ Reference.words (Fin.ext first) (Fin.ext last)

private theorem original_ref (D : Directory (Fin s) Orig C) (pin : Orig → Q)
    (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) (q : Orig)
    (eqn : (D.boxes D.sites[i.val])[j.val] = Sum.inr q) : D.boxReference pin i j = .site (pin q) := by
  unfold Directory.boxReference
  split <;> rename_i e <;> rw [eqn] at e <;> cases e
  rfl

private theorem known_ref (D : Directory (Fin s) Orig C) (pin : Orig → Q)
    (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) (fs : List Factor)
    (eqn : (D.boxes D.sites[i.val])[j.val] = Sum.inl fs) :
    D.boxReference pin i j = (D.boxSpan i j fs eqn).reference := by
  unfold Directory.boxReference
  split <;> rename_i e <;> rw [eqn] at e <;> cases e
  rfl

private theorem report_length (T : Template E I Orig s C) (args : E → ℕ) (c : Fin C) :
    (fieldList vector ((T.reports c).map (List.map args))).length =
      1+((T.reports c).map (fun v => v.length+1)).sum := by
  simp [fieldList,vector,List.length_flatMap,List.map_map,Function.comp_def,Nat.add_comm]

private theorem row_length (T : Template E I Orig s C) (fields : Fin s → I → ℕ) (i : Fin s) :
    (((T.format i).map (RecordCode.read (fields i))).flatMap record).length = (tape (T.format i)).length-1 := by
  have h := congrArg List.length (tape_eval (fields i) (T.format i))
  simp only [fieldList,List.length_map,List.length_cons] at h
  omega

private theorem reference_payloads (D : Directory (Fin s) Orig C) (pin : Orig → Q)
    {K : ℕ} (h : D.words.length=K) :
    (D.referenceRows pin).map (fun x => x.2.reindex h) =
      List.ofFn (fun c => (D.headerSpan c).reference.reindex h) ++
      (List.ofFn (fun i : Fin D.sites.length => List.ofFn (fun j =>
        (D.boxReference pin i j).reindex h))).flatten ++
      (List.ofFn fun c => [(D.tailSpan c).reference.reindex h,.blank,.blank,.blank]).flatten := by
  simp only [Directory.referenceRows,List.map_append,List.map_flatten,List.map_ofFn,Function.comp_def,
    Directory.siteReferences,List.map_cons,List.map_nil,Reference.reindex,Span.reference]

/-- All public chunk intervals and private operand pins agree across every two
evaluations of the same template. The proof computes their raw source offsets. -/
theorem Template.reference_payloads_eq (T : Template E I Orig s C) (pin : Orig → Q)
    (o o' : Fin s → Fin C) (a a' : E → ℕ) (f f' : Fin s → I → ℕ) :
    ((T.directory o a f).referenceRows pin).map
      (fun x => x.2.reindex (T.wordCapacity o a f)) =
    ((T.directory o' a' f').referenceRows pin).map
      (fun x => x.2.reindex (T.wordCapacity o' a' f')) := by
  let D := T.directory o a f
  let G := T.directory o' a' f'
  let h := T.wordCapacity o a f
  let h' := T.wordCapacity o' a' f'
  have heads (c : Fin C) : (D.headerSpan c).reference.reindex h =
      ((G.headerSpan c).reference (E := Q)).reindex h' :=
    reindex_span _ _ _ _ ((D.header_ordinals c).1.trans (G.header_ordinals c).1.symm)
      ((D.header_ordinals c).2.trans (G.header_ordinals c).2.symm)
  have boxes (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) :
      (D.boxReference pin i j).reindex h = (G.boxReference pin i j).reindex h' := by
    cases eqn : (D.boxes D.sites[i.val])[j.val] with
    | inr q => rw [original_ref D pin i j q eqn,original_ref G pin i j q eqn]; rfl
    | inl fs =>
      rw [known_ref D pin i j fs eqn,known_ref G pin i j fs eqn]
      apply reindex_span
      · exact (D.box_ordinals i j fs eqn).1.trans (G.box_ordinals i j fs eqn).1.symm
      · exact (D.box_ordinals i j fs eqn).2.trans (G.box_ordinals i j fs eqn).2.symm
  have tails (c : Fin C) : (D.tailSpan c).reference.reindex h =
      ((G.tailSpan c).reference (E := Q)).reindex h' := by
    apply reindex_span
    · exact (D.tail_ordinals c).1.trans (G.tail_ordinals c).1.symm
    · rw [(D.tail_ordinals c).2,(G.tail_ordinals c).2]
      simp only [D,G,Directory.reportOffset,Template.directory,row_length,report_length]
  rw [reference_payloads,reference_payloads]
  change (List.ofFn (fun c => (D.headerSpan c).reference.reindex h) ++
    (List.ofFn (fun i => List.ofFn (fun j => (D.boxReference pin i j).reindex h))).flatten ++
    (List.ofFn (fun c => [(D.tailSpan c).reference.reindex h,.blank,.blank,.blank])).flatten) = _
  simp only [heads,boxes,tails]
  rfl

/-- Descriptor operand table chosen once, before site labels or word values are
known. Any fixed initial placement gives the same list. -/
def Template.fixedReferences (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) (pin : Orig → Q) :
    List (Reference T.atoms.length Q) :=
  ((T.directory baseOwner (fun _ => 0) (fun _ _ => 0)).referenceRows pin).map fun x =>
    x.2.reindex (T.wordCapacity baseOwner (fun _ => 0) (fun _ _ => 0))

/-- The fixed operands denote the true linked public intervals of every input. -/
theorem Template.fixedReferences_eq (T : Template E I Orig s C) (baseOwner owner : Fin s → Fin C)
    (pin : Orig → Q) (args : E → ℕ) (fields : Fin s → I → ℕ) :
    T.fixedReferences baseOwner pin = ((T.directory owner args fields).referenceRows pin).map fun x =>
      x.2.reindex (T.wordCapacity owner args fields) :=
  T.reference_payloads_eq pin baseOwner owner _ _ _ _

/-- The two static descriptor columns have the same length. -/
theorem Template.fixedReferences_length (T : Template E I Orig s C) (baseOwner : Fin s → Fin C)
    (pin : Orig → Q) : (T.fixedReferences baseOwner pin).length = T.chunkLabels.length := by
  have eqn := congrArg List.length (T.chunkLabels_eval baseOwner (fun _ => 0) (fun _ _ => 0) pin)
  simpa only [Template.fixedReferences,List.length_map] using eqn.symm

/-- Raw row count on any branch equals the static descriptor-label count. -/
theorem Template.referenceCapacity (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (pin : Orig → Q) (args : E → ℕ) (fields : Fin s → I → ℕ) :
    T.chunkLabels.length = ((T.directory owner args fields).referenceRows pin).length := by
  simpa only [List.length_map] using congrArg List.length (T.chunkLabels_eval owner args fields pin)

/-- Pointwise identification of the hardwired descriptor operand used in the physical
gate table with the reference proved linked on the actual runtime branch. -/
theorem Template.fixedReference_get (T : Template E I Orig s C) (baseOwner owner : Fin s → Fin C)
    (pin : Orig → Q) (args : E → ℕ) (fields : Fin s → I → ℕ) (i : Fin T.chunkLabels.length) :
    let D := T.directory owner args fields
    let nEq := (T.wordCapacity owner args fields).symm
    let mEq := T.referenceCapacity owner pin args fields
    cast (congrArg (fun n => Reference n Q) nEq)
      ((T.fixedReferences baseOwner pin).get (i.cast (T.fixedReferences_length baseOwner pin).symm)) =
      ((D.referenceRows pin).get (i.cast mEq)).2 := by
  intro D nEq mEq
  have e := List.getElem_of_eq (T.fixedReferences_eq baseOwner owner pin args fields)
    (i.cast (T.fixedReferences_length baseOwner pin).symm).isLt
  simp only [List.getElem_map,Reference.reindex_eq_cast,Fin.val_cast] at e
  simp only [List.get_eq_getElem,Fin.val_cast,e,cast_cast]
  rfl

end LiveWords
end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryLiveRun
section
/-! # One fixed native geometry table for all branches of the sparse initializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open PackedHistogram ParseBatchSort Packing.Word Packing.BankPacket VPVNP.VerifierNetwork GeometryFrameEncoding
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C p d k w u : ℕ}

/-- The source stage consists of the single site-word arithmetic frame and the
two histogram frames. Its output labeling depends only on the template. -/
noncomputable def Template.sourcePins (T : Template E I Orig s C) (up : Frame σ (Base s k w E I)) :
    Frame σ (Schema.Pins T.atoms.length T.chunkLabels.length k w T.Fields) :=
  (T.exists_liveFrame up T.chunkLabels.get).choose

/-- Hardwired reference selected by the static global chunk ordinal. -/
def Template.reference (T : Template E I Orig s C) (baseOwner : Fin s → Fin C)
    (pin : Orig → T.Fields) (i : Fin T.chunkLabels.length) : Reference T.atoms.length T.Fields :=
  (T.fixedReferences baseOwner pin).get (i.cast (T.fixedReferences_length baseOwner pin).symm)

/-- One table for all choices of input, owner cells, and private one-copy bodies. -/
noncomputable def Template.geometry (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields) (d : ℕ) (fit : C+T.atoms.length+C ≤ 2^p)
    (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) :=
  compile (joint (Schema.source C p d (T.sourcePins up))
    (Schema.expression C d fit dest H (T.reference baseOwner pin))) pins

/-- A bound on the compiled literal gate table. The two sort budgets are shared
across all sections; each fixed record operand contributes its own expression size. -/
theorem Template.geometry_size (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields) (d : ℕ) (fit : C+T.atoms.length+C ≤ 2^p)
    (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) :
    (T.geometry up baseOwner pin d fit dest H pins).size ≤
      4*(up.size + 1 + (∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes)*(100*(w+1)^2) +
      2*histogramBudget s C k w + T.atoms.length*(k+w) + T.chunkLabels.length*k + Fintype.card T.Fields*w + 1 +
      2^p*(k+w) + 2^d*k + Fintype.card T.Fields*w + 1 +
      (sortedFrame p k w).size + (sortedFrame d k w).size + 1 + 5*2^d*(100*(w+1)^2)) := by
  have a := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.1
  change (T.sourcePins up).size ≤ _ at a
  have b := Schema.joint_budget (d := d) (T.sourcePins up) fit dest H (T.reference baseOwner pin)
  exact (GeometryFrameEncoding.size_le _ pins).trans (Nat.mul_le_mul_left 4 (b.trans (by omega)))

/-- Running the literal fixed table on an accepted input constructs the actual
compact public source buffer and native chunk directory in RAM for every cell.
The table's source is individual site labels and fixed record operands. Both
the private factors and their repetition counts remain outside the public table. -/
theorem Template.execute_geometry (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields) (fit : C+T.atoms.length+C ≤ 2^p)
    (space : C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^d) (H : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : RoutingISA.Bank w) (mem : Memory w)
    (f : BroadcastFrame) (a : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (frameFits : f.Fits w (pub 0).val) (stripeFits : a.Fits f w (pub 0).val)
    (keysFit : C < 2^k) (sourceFit : l.dest+2^p < 2^w) (hd : 2^d ≤ 2^w)
    (header : H < 2^w) (one : 1 < 2^w) (owner : Fin s → Fin C) :
    let t := T.geometry up baseOwner pin d fit l.dest H pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let g := up.eval input
    let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
    let fields := fun i e => value fun j => g (.inr (i,e,j))
    let D := T.directory owner args fields
    let nEq := (T.wordCapacity owner args fields).symm
    let mEq := T.referenceCapacity owner pin args fields
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub mem f a L P l base start src t x → g (.inl (.inr (.inr ()))) = true →
    (∀ i, value (fun j => g (.inl (.inl (i,j)))) = (owner i).val) →
    (∀ c, (D.cellBoxes c).length < 2^w) → (∀ c, (D.cellRecords c).length < 2^w) →
    (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
    (∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2 = .literal n → n < 2^w) →
    ∃ es z mz, ∃ π : Equiv.Perm (Fin (2^p)), Runs pub mac reconstruct bank mem es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (Total p d) w w ∧
      Schema.Buffers D (nEq ▸ fit) (mEq ▸ space) l.dest H (fun i => ((D.referenceRows pin).get i).2)
        (fun i => ((D.referenceRows pin).get i).1) (T.arguments args fields) (readings mz) π ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ mem bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro t input g args fields D nEq mEq layout physical valid keys boxFit rowFit fits literals
  obtain ⟨words,owners,arg,accept⟩ := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.2
    input owner keys keysFit boxFit rowFit fits literals
  have own (i : Fin T.chunkLabels.length) : value (fun j => (T.sourcePins up).eval input (.inr (.inl (i,j)))) =
      ((D.referenceRows pin).get (i.cast mEq)).1.val := by
    have eqn := congrArg (fun a : List (Fin C) => a[i.val]?) (T.chunkLabels_eval owner args fields pin)
    have hi : i.val < (D.referenceRows pin).length := (i.cast mEq).isLt
    simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,Option.map_some] at eqn
    change some _ = Option.map Prod.fst (D.referenceRows pin)[i.val]? at eqn
    rw [List.getElem?_eq_getElem hi,Option.map_some,Option.some.injEq] at eqn
    exact (owners i).trans (congrArg Fin.val eqn)
  obtain ⟨es,z,mz,π,run,time,buf,unique⟩ := Schema.execute_fixed fit space H (T.reference baseOwner pin)
    (T.sourcePins up) pub mac bank mem f a L P l base start src pins x frameFits stripeFits keysFit sourceFit hd
    header one D pin nEq mEq (T.fixedReference_get baseOwner owner pin args fields) layout physical
    (accept.trans valid) words own
  have he : (fun e => value fun j => (T.sourcePins up).eval input (.inr (.inr (.inl (e,j))))) =
      T.arguments args fields := funext arg
  exact ⟨es,z,mz,π,run,time,he ▸ buf,unique⟩

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryRegroup
section
/-! # The true site-major directory after stable sorting the record section -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
variable {s C : ℕ} {Orig : Type} {A : Type*}

/-- Gather each chronological row piece at its real final site. Anchors occur
in increasing final site order and all other public sections retain their slots. -/
def Directory.regroup (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) : Directory (Fin s) Orig C :=
  {D with rows := fun a => (owned a anchor D.sites).flatMap D.rows}

private theorem cell_group_counts (owner : Fin s → Fin C) (atSite : Fin s → Fin s)
    (vals : Fin s → List A) (xs : List (Fin s)) (c : Fin C) :
    (∑ a : Fin s, if owner a=c then ((owned a atSite xs).flatMap vals).length else 0) =
      ((owned c (owner ∘ atSite) xs).flatMap vals).length := by
  induction xs with
  | nil => simp [owned]
  | cons z xs ih =>
    have eqn (a : Fin s) : (if owner a=c then ((owned a atSite (z::xs)).flatMap vals).length else 0) =
        (if a=atSite z then (if owner (atSite z)=c then (vals z).length else 0) else 0) +
        (if owner a=c then ((owned a atSite xs).flatMap vals).length else 0) := by
      by_cases same : a=atSite z
      · subst a; by_cases h : owner (atSite z)=c <;> simp [owned,h]
      · simp [owned,same,Ne.symm same]
    simp only [eqn,Finset.sum_add_distrib,ih]
    by_cases h : owner (atSite z)=c <;> simp [owned,h]

/-- The regrouped directory has exactly the actual original merged number of rows
per cell. The key lookup binds each piece to the cell of its true site anchor. -/
theorem Directory.regroup_counts (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
    (sites : D.sites = List.finRange s) (owner : ∀ i, D.owner (anchor i) = D.owner i) (c : Fin C) :
    ((D.regroup anchor).cellRecords c).length = (D.cellRecords c).length := by
  have ow : D.owner ∘ anchor = D.owner := funext owner
  change ((owned c D.owner D.sites).flatMap (fun a => (owned a anchor D.sites).flatMap D.rows)).length = _
  rw [sites,← LiveWords.merged_length]
  unfold LiveWords.total
  rw [cell_group_counts,ow,←sites]
  rfl

/-- The source suffix and all box/header/count sections are literally preserved. -/
theorem Directory.regroup_sections (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
    (sites : D.sites = List.finRange s) (owner : ∀ i, D.owner (anchor i) = D.owner i) :
    (D.regroup anchor).headers = D.headers ∧ (D.regroup anchor).boxRows = D.boxRows ∧
      (D.regroup anchor).counts = D.counts ∧ (D.regroup anchor).reportRows = D.reportRows := by
  refine ⟨rfl,rfl,?_,rfl⟩
  simp only [Directory.counts,D.regroup_counts anchor sites owner]

/-- Record fields of each individual source piece in source order, labeled
with the final site that owns it and its actual final cell. -/
def Directory.recordPieces (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) :
    List (Fin s × (Fin C × ℕ)) :=
  D.sites.flatMap fun i => (tag (D.owner i) ((D.rows i).flatMap record)).map (Prod.mk (anchor i))

/-- Erasing the site key gives exactly the original chronological word stream. -/
theorem Directory.recordPieces_words (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) :
    (D.recordPieces anchor).map Prod.snd = D.recordRows := by
  simp [Directory.recordPieces,Directory.recordRows,siteRows,List.map_flatMap,List.map_map,Function.comp_def]

private theorem select_piece (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) (a : Fin s)
    (owner : ∀ i, D.owner (anchor i)=D.owner i) :
    ((D.recordPieces anchor).filterMap fun z => if z.1=a then some z.2 else none) =
      tag (D.owner a) (((D.regroup anchor).rows a).flatMap record) := by
  unfold Directory.recordPieces Directory.regroup
  generalize D.sites = xs
  induction xs with
  | nil => simp [owned,tag]
  | cons i xs ih =>
    by_cases h : anchor i=a
    · have ow : D.owner i = D.owner a := (owner i).symm.trans (congrArg D.owner h)
      simp [List.filterMap_map,Function.comp_def,h,owned,tag,ow,List.flatMap_append]
      simpa [tag,owned,Function.comp_def] using ih
    · simp [List.filterMap_map,h,owned,ih]

/-- The exact site-major target of the Batcher pass, with chronological scalar
order within every site and its actual merged cell key. -/
theorem Directory.recordPieces_sorted (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
    (sites : D.sites = List.finRange s) (owner : ∀ i, D.owner (anchor i)=D.owner i) :
    (List.finRange s).flatMap (fun a => (D.recordPieces anchor).filterMap fun z => if z.1=a then some z.2 else none) =
      (D.regroup anchor).recordRows := by
  simp only [select_piece D anchor _ owner,Directory.recordRows,siteRows]
  change _ = D.sites.flatMap _
  rw [sites]
  rfl

/-- Both streams have the same number of scalar row words. -/
theorem Directory.regroup_record_length (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
    (sites : D.sites = List.finRange s) : (D.regroup anchor).recordRows.length = D.recordRows.length := by
  let vals := fun i => (D.rows i).flatMap record
  have groups := owned_sum D.sites anchor vals
  have all : ((List.finRange s).flatMap (fun a => (owned a anchor D.sites).flatMap vals)).length =
      ∑ a : Fin s, ((owned a anchor D.sites).flatMap vals).length := by
    simp [List.length_flatMap,List.sum_ofFn,←List.ofFn_eq_map]
  simp only [Directory.recordRows,siteRows_length,Directory.regroup,List.flatMap_assoc]
  change (D.sites.map (fun a => ((owned a anchor D.sites).flatMap vals).length)).sum = _
  rw [show (D.sites.map (fun a => ((owned a anchor D.sites).flatMap vals).length)).sum =
      ((List.finRange s).flatMap fun a => (owned a anchor D.sites).flatMap vals).length by simp only [List.length_flatMap]; rw [sites]]
  rw [all,groups,List.length_flatMap]

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI
end
