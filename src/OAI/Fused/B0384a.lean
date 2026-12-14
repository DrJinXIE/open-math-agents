-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0369x0
import OAI.Fused.B0365
import OAI.Fused.B0355x1
import OAI.Fused.B0304a
import OAI.Fused.B0363x0
import OAI.Fused.B0357
import OAI.Fused.B0364
import OAI.Fused.B0321x1
import OAI.Fused.B0014
import OAI.Fused.B0282x1b
import OAI.Fused.B0293x2
import OAI.Fused.B0355x0
import OAI.Fused.B0312
import OAI.Fused.B0339
import OAI.Fused.B0192x2

-- SOURCE OAI.Computability.BorderVNP.CellTeamGeometryCharge
section
/-! # Public words, delivered sites and supplemental bindings of a team

The public words and the reserved descriptors are disjoint sections of the
true sparse geometry arrays. Delivered one-copy strings and bottom bundles
are indexed by their actual source ordinals. The additional count vectors
charge their existing public address words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry Cube.TeamRowClock DiagonalTallyCellReports
open scoped Classical

/-- Restriction of an actual group load to the team's selected cells. -/
theorem assigned_eq_sum {I : Type*} [Fintype I] (owner : I → ℕ) (team : ℕ) (f : I → ℕ) :
    assignedSum owner team f = ∑ i ∈ Finset.univ.filter (fun i => owner i=team), f i := by
  rw [assignedSum,Finset.sum_filter]

/-- Each selected item ordinal occurs once in its declared delivery range. -/
theorem delivered_ordinals {C A : Type*} [Fintype C] [Fintype A]
    (owner : C → ℕ) (team desc : ℕ) (num : C → ℕ) (recv : A → C) (width : A → ℕ)
    (item : ((c : C) × Fin (num c)) ↪ A) (route : ∀ c j, recv (item ⟨c,j⟩)=c)
    (span : ∀ c j, desc ≤ width (item ⟨c,j⟩)) :
    desc*assignedSum owner team num ≤ assignedSum (owner ∘ recv) team width := by
  let I := (c : C) × Fin (num c)
  have h := assignedSum_subitems item (fun x : I => x.1) recv owner team (fun _ => desc) width
    (fun x => route x.1 x.2) (fun x => span x.1 x.2)
  apply le_trans _ h
  rw [assignedSum,assignedSum,Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  by_cases own : owner c=team
  · simp [own,Nat.mul_comm]
  · simp [own]

/-- The word count of the geometry packet pays for both of the physical sorts,
including the bit-width cost of examining a public word in a cell initializer. -/
theorem geometry_words_le_ticks (p d k u b w : ℕ) (hb : 1 ≤ b) (hw : 1 ≤ w) :
    (w+1)*(2^p+2^d) ≤ GeometryAdviceRate.ticks k u (Total p d) b w := by
  let o := Total p d
  have oSize : o = 2*(2^p+2^d) := by dsimp [o,Total]; ring
  have oBits : o ≤ o*b := Nat.le_mul_of_pos_right _ hb
  have words : o ≤ GeometryAdviceRate.packetWords k u o b := by unfold GeometryAdviceRate.packetWords; omega
  have copies : 1 ≤ GeometryAdvice.copyStripeBit.slots+1 := by omega
  have stripe := Nat.mul_le_mul (Nat.mul_le_mul_right w words) copies
  have base : (w+1)*(2^p+2^d) ≤ (o*w)*1 := by
    rw [oSize,mul_one]
    have c : 2^p+2^d ≤ (2^p+2^d)*w := Nat.le_mul_of_pos_right _ hw
    nlinarith only [c]
  apply base.trans (stripe.trans ?_)
  unfold GeometryAdviceRate.ticks
  change _ ≤ GeometryAdvice.beginStripe.slots + GeometryAdviceRate.packetWords k u o b*w*(GeometryAdvice.copyStripeBit.slots+1)+1+
    GeometryAdvicePrepare.stageTicks u k (GeometryAdviceRate.packetWords k u o b) w+GeometryOutput.ticks o b
  omega

/-- Agreement of the real per-cell public fields with their shared live geometry
sections. The four fields come from the frozen merged site streams. -/
structure SourceShape {Site S : Type} {C : ℕ} (p : Fin C → Placed Site) (D : SiteWords.Directory S Site C) : Prop where
  privateWires : ∀ c, (p c).privateWires=D.privateWires c
  boxes : ∀ c, (p c).boxes=D.cellBoxes c
  records : ∀ c, (p c).rows=D.cellRecords c
  reports : ∀ c, (p c).reports=D.reports c

/-- The public sort pays the full word count, and the descriptor sort pays
the box count of each cell. These counts allow a stable reorder of public
records within a cell, as performed by the frozen history emitter. -/
structure SourceFootprint {Site J : Type} {C : ℕ} (p : Fin C → Placed Site) (D : SiteWords.Directory J Site C) : Prop where
  /-- Total number of actual published source packet words. -/
  publicWords : (∑ c, ((p c).parts.flatMap Part.publicBuffer).length)=D.words.length
  /-- Actual one-copy box count at each original cell. -/
  boxes : ∀ c, (p c).boxes.length=(D.cellBoxes c).length

/-- Pointwise typed source replay supplies the public footprint immediately. -/
theorem SourceShape.footprint {Site J : Type} {C : ℕ} {p : Fin C → Placed Site} {D : SiteWords.Directory J Site C}
    (source : SourceShape p D) : SourceFootprint p D :=
  ⟨by simpa only [Placed.parts,source.privateWires,source.boxes,source.records,source.reports] using D.public_sum,
    fun c => congrArg List.length (source.boxes c)⟩

/-- Actual public field counts and all base and spare descriptors of the owned
cell array are bounded by the two geometry sort sizes. -/
theorem geometry_counts_of_footprint {s C p d : ℕ} {E I Site : Type}
    (T : LiveWords.Template E I Site s C) (cell : Fin s → Fin C) (args : E → ℕ) (fields : Fin s → I → ℕ)
    (places : Fin C → Placed Site) (shape : SourceFootprint places (T.directory cell args fields))
    (fit : C+T.atoms.length+C ≤ 2^p) (space : C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^d)
    (owner : Fin C → ℕ) (team : ℕ) :
    assignedSum owner team (fun c => ((places c).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner team (fun c => (places c).boxes.length+6) ≤ 2^d := by
  let selected := Finset.univ.filter fun c => owner c=team
  let D := T.directory cell args fields
  have total := shape.publicWords.trans (T.wordCapacity cell args fields)
  have pub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ selected)
    (fun c _ _ => Nat.zero_le (((places c).parts.flatMap Part.publicBuffer).length))
  have paid := pub.trans_eq total
  have headers := T.descriptors_sum_le cell args fields space selected
  rw [assigned_eq_sum,assigned_eq_sum]
  constructor
  · exact paid.trans (by omega)
  · apply le_trans _ headers
    apply Finset.sum_le_sum
    intro c _
    change (places c).boxes.length+6 ≤ 3*((plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).length+3)
    rw [shape.boxes c]
    change (D.cellBoxes c).length+6 ≤ _
    simp [plan]
    omega


/-- Actual public field counts and all base and spare descriptors of the owned
cell array are bounded by the two geometry sort sizes. -/
theorem geometry_counts {s C p d : ℕ} {E I Site : Type}
    (T : LiveWords.Template E I Site s C) (cell : Fin s → Fin C) (args : E → ℕ) (fields : Fin s → I → ℕ)
    (places : Fin C → Placed Site) (shape : SourceShape places (T.directory cell args fields))
    (fit : C+T.atoms.length+C ≤ 2^p) (space : C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^d)
    (owner : Fin C → ℕ) (team : ℕ) :
    assignedSum owner team (fun c => ((places c).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner team (fun c => (places c).boxes.length+6) ≤ 2^d :=
  geometry_counts_of_footprint T cell args fields places shape.footprint fit space owner team

/-- The physical owner scan stops before the terminal emitter's spare row.
Give this sentinel a different owner to restrict the emitted buffer counts
exactly to the actual cells, including when there are no real cells. -/
theorem real_geometry_counts_of_footprint {s C p d : ℕ} {E I Site : Type} (T : LiveWords.Template E I Site s (C+1))
    (cell : Fin s → Fin (C+1)) (arg : E → ℕ) (fields : Fin s → I → ℕ) (places : ℕ → Placed Site)
    (shape : SourceFootprint (fun c : Fin (C+1) => places c.val) (T.directory cell arg fields))
    (pf : (C+1)+T.atoms.length+(C+1) ≤ 2^p)
    (df : (C+1)+(Schema.coords T.chunkLabels.length).length+(C+1) ≤ 2^d)
    (owner : Fin C → ℕ) (team : ℕ) :
    assignedSum owner team (fun c => ((places c.val).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner team (fun c => (places c.val).boxes.length+6) ≤ 2^d := by
  let full : Fin (C+1) → ℕ := Fin.lastCases (team+1) owner
  have eqn (size : ℕ → ℕ) : assignedSum full team (fun c => size c.val) = assignedSum owner team (fun c => size c.val) := by
    unfold assignedSum
    rw [Fin.sum_univ_castSucc]
    simp only [full,Fin.lastCases_castSucc,Fin.val_castSucc,Fin.lastCases_last,Nat.add_one_ne_self,ite_false,add_zero]
  obtain ⟨pub,box⟩ := geometry_counts_of_footprint T cell arg fields (fun c => places c.val) shape pf df full team
  exact ⟨(eqn (fun c => ((places c).parts.flatMap Part.publicBuffer).length)).symm.trans_le pub,
    (eqn (fun c => (places c).boxes.length+6)).symm.trans_le box⟩

/-- Restriction to emitted real cells of an exactly replayed public directory. -/
theorem real_geometry_counts {s C p d : ℕ} {E I Site : Type} (T : LiveWords.Template E I Site s (C+1))
    (cell : Fin s → Fin (C+1)) (arg : E → ℕ) (fields : Fin s → I → ℕ) (places : ℕ → Placed Site)
    (shape : SourceShape (fun c : Fin (C+1) => places c.val) (T.directory cell arg fields))
    (pf : (C+1)+T.atoms.length+(C+1) ≤ 2^p)
    (df : (C+1)+(Schema.coords T.chunkLabels.length).length+(C+1) ≤ 2^d)
    (owner : Fin C → ℕ) (team : ℕ) :
    assignedSum owner team (fun c => ((places c.val).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner team (fun c => (places c.val).boxes.length+6) ≤ 2^d :=
  real_geometry_counts_of_footprint T cell arg fields places shape.footprint pf df owner team

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellTeamPreparedUnits
section
/-! # Complete sparse input charge for the Section 11 owned cell tasks

The common geometry packet pays for its public words, its box ordinals and all
count addresses. Both original-site tables and per-bundle binding records charge
the delivered source intervals. Extra individual-use bits are indexed by their
original batch, parameter and binary place.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open BorderVNP.Cube Cube.Physical Cube.TeamRowClock Crossing Packing.CellAddresses CellPacket
open DiagonalTallyCellReports CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacketGeometry
open scoped Classical

private theorem report_width {l : ReportLayout} {Site : Type} (p : Placed Site)
    (number : p.reports.length=l.gadgets) (widths : ∀ v ∈ p.reports, v.length=l.countWidth) :
    l.gadgets*l.countWidth ≤ (p.parts.flatMap Part.publicBuffer).length := by
  have eq : (p.reports.map List.length).sum = p.reports.length*l.countWidth := by
    rw [List.map_congr_left (g := fun _ => l.countWidth) (fun v h => widths v h)]
    simp
  rw [←number,←eq]
  exact count_digits_le_public p

/-- Account for the genuine public and private parts of a supplemented packet.
The true external input may be either a contiguous field or a compressed stream. -/
theorem prepared_by_width {Site A : Type} [Fintype A] {dim blocks b K h : ℕ}
    {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ} {D : LengthDeclaration dim g.groups}
    {label : Fin g.cells → Label (dim+1) g.groups} {recv : A → Fin g.cells} {incoming : A → ℕ}
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X w description : ℕ) (positive : 1 ≤ description)
    (pass : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (places : Fin g.cells → Placed Site) (p d : ℕ)
    (counts : ∀ owner team, assignedSum owner team (fun c => ((places c).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner team (fun c => (places c).boxes.length+6) ≤ 2^d)
    (l : ReportLayout) (r : Fin g.cells → ReportCell l) (cursor : Fin g.cells → LocalReportCursor)
    (bundleBase : Fin g.cells → ℕ) (memory : Fin g.cells → ℕ → ℕ)
    (rc : ∀ c, (places c).reports.length=l.gadgets)
    (digits : ∀ c, ∀ v ∈ (places c).reports, v.length=l.countWidth)
    (supply : Fin g.cells → ℕ) (limit : ℕ)
    (exterior : ∀ c, assigned (teams.owners+(label c D.1).val)=team.val →
      (places c).external.length=supply c+(r c).tailWidth)
    (hidden : BitDelivery (fun j : (c : Fin g.cells) × Fin ((places c).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => description) recv incoming)
    (bundles : BitDelivery (fun j : (c : Fin g.cells) × Fin (r c).bundles.length => j.1) (fun _ => description) recv incoming)
    (R H B : ℕ) :
    let owner := fun c : Fin g.cells => assigned (teams.owners+(label c D.1).val)
    assignedSum owner team.val supply ≤ limit →
    (∀ c, owner c=team.val → bundleInputs w l description (r c).bundles (cursor c) (bundleBase c) (memory c)) →
    (((c : {c : Fin g.cells // owner c=team.val}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) →
    assignedSum owner team.val (fun c => Supplement.units (places c) (bindingRows (r c).bundles (cursor c)) w description) ≤
      2*(w+1)*(2^p+2^d) + 18*(w+1)*X + 2*X + limit + R*(H*B) := by
  intro owner supplied bundleInput original
  let selected := Finset.univ.filter fun c => owner c=team.val
  let Pwords (c : Fin g.cells) := ((places c).parts.flatMap Part.publicBuffer).length
  let Box (c : Fin g.cells) := (places c).boxes.length+6
  let O (c : Fin g.cells) := ((places c).boxes.filterMap Sum.getRight?).length
  let Fwords (c : Fin g.cells) := ((bindingRows (r c).bundles (cursor c)).flatMap record).length
  let U (c : Fin g.cells) := ((r c).bundles.map ReportBundle.useCount).sum
  let weight (f : Fin g.cells → ℕ) := ∑ c ∈ selected, f c
  have re (f : Fin g.cells → ℕ) : assignedSum owner team.val f = weight f := assigned_eq_sum ..
  obtain ⟨pub,box⟩ := counts owner team.val
  change assignedSum owner team.val Pwords ≤ 2^p at pub
  change assignedSum owner team.val Box ≤ 2^d at box
  rw [re] at pub box
  obtain ⟨del,_⟩ := assigned_input_bounds schedule image team X pass
  change assignedSum (owner ∘ recv) team.val incoming ≤ X at del
  have o := (hidden.ordinal_load O description owner team.val).trans del
  have ob := (bundles.ordinal_load (fun c => (r c).bundles.length) description owner team.val).trans del
  rw [re] at o ob
  have Fbound : weight Fwords ≤ 18*X := by
    have each (c : Fin g.cells) (hc : c ∈ selected) :
        Fwords c ≤ 18*description*(r c).bundles.length := by
      have h := binding_words_le l _ _ _ _ (bundleInput c (Finset.mem_filter.mp hc).2)
      exact h.trans (Nat.mul_le_mul_right _ (by omega))
    have h := Finset.sum_le_sum (s:=selected) each
    rw [←Finset.mul_sum,Nat.mul_assoc] at h
    exact h.trans (Nat.mul_le_mul_left 18 ob)
  have metadataCost : (description+1)*weight O ≤ 2*X := by
    have bound := Nat.le_mul_of_pos_left (weight O) positive
    rw [Nat.add_mul,Nat.one_mul]; omega
  rw [re] at supplied
  have uses := owned_use_le owner team.val (fun c => (r c).bundles) original
  change assignedSum owner team.val U ≤ R*(H*B) at uses
  rw [re] at uses
  have countBits : weight (fun _ => l.gadgets*l.countWidth) ≤ weight Pwords :=
    Finset.sum_le_sum (fun c _ => report_width (places c) (rc c) (digits c))
  have eq (c : Fin g.cells) (hc : owner c=team.val) : Supplement.units (places c) (bindingRows (r c).bundles (cursor c)) w description =
      (w+1)*(Pwords c+Box c+Fwords c) + (description+1)*O c + supply c + l.gadgets*l.countWidth + U c := by
    rw [Supplement.units,Placed.units_plan,exterior c hc,ReportCell.tailWidth]
    dsimp only [Pwords,Box,Fwords,O,U]
    ring
  rw [assigned_eq_sum]
  change (∑ c ∈ selected, _) ≤ _
  rw [Finset.sum_congr rfl (fun c (hc : c ∈ selected) => eq c (Finset.mem_filter.mp hc).2)]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  rw [show l.gadgets*(∑ _ ∈ selected,l.countWidth) = weight (fun _ => l.gadgets*l.countWidth) from Finset.mul_sum ..]
  change (w+1)*(weight Pwords+weight Box+weight Fwords)+(description+1)*weight O+weight supply+
    weight (fun _ => l.gadgets*l.countWidth)+weight U ≤ _
  have geom := Nat.mul_le_mul_left (w+1) (Nat.add_le_add pub box)
  have extra := Nat.mul_le_mul_left (w+1) Fbound
  have pay : weight Pwords ≤ (w+1)*(2^p+2^d) := pub.trans ((Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (by omega)))
  rw [Nat.mul_add (w+1) _ (weight Fwords)]
  calc
    _ ≤ (w+1)*(2^p+2^d)+(w+1)*(18*X)+2*X+limit+(w+1)*(2^p+2^d)+R*(H*B) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add geom extra) metadataCost) supplied)
        (countBits.trans pay)) uses
    _ = _ := by ring

/-- True source ordinals, geometry sections and group-schedule loads bound the sum
of every native input unit in the owned supplemental tasks. The hypothesis about
power slots is a map on individual marked uses and preserves their multiplicity. -/
theorem prepared_units {Site E I A P : Type} [Fintype A] [Fintype P] {z s dim edges blocks b K h : ℕ}
    {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ} {D : LengthDeclaration dim g.groups}
    {label : Fin g.cells → Label (dim+1) g.groups} {recv : A → Fin g.cells} {incoming : A → ℕ}
    {bits : P → ℕ} (N : Network z P bits) (cell : N.Site → Fin g.cells) (ord : N.CrossingEdge cell ≃ Fin edges)
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X w description : ℕ) (positive : 1 ≤ description)
    (pass : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (capacity : ∀ pair, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) pair ≤ blocks*(h*b))
    (portDelivery : BitDelivery (cell ∘ N.attach) bits recv incoming)
    (T : LiveWords.Template E I Site s g.cells) (site : Fin s → Fin g.cells) (arg : E → ℕ)
    (fields : Fin s → I → ℕ) (places : Fin g.cells → Placed Site) (shape : SourceShape places (T.directory site arg fields))
    (p d : ℕ) (pf : g.cells+T.atoms.length+g.cells ≤ 2^p)
    (df : g.cells+(Schema.coords T.chunkLabels.length).length+g.cells ≤ 2^d)
    (l : ReportLayout) (r : Fin g.cells → ReportCell l) (cursor : Fin g.cells → LocalReportCursor)
    (bundleBase : Fin g.cells → ℕ) (memory : Fin g.cells → ℕ → ℕ)
    (rc : ∀ c, (places c).reports.length=l.gadgets)
    (digits : ∀ c, ∀ v ∈ (places c).reports, v.length=l.countWidth)
    (exterior : ∀ c, (places c).external.length=suppliedSize N cell c+(r c).tailWidth)
    (hidden : BitDelivery (fun j : (c : Fin g.cells) × Fin ((places c).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => description) recv incoming)
    (bundles : BitDelivery (fun j : (c : Fin g.cells) × Fin (r c).bundles.length => j.1) (fun _ => description) recv incoming)
    (R H B : ℕ) :
    let owner := fun c : Fin g.cells => assigned (teams.owners+(label c D.1).val)
    (∀ c, owner c=team.val → bundleInputs w l description (r c).bundles (cursor c) (bundleBase c) (memory c)) →
    (((c : {c : Fin g.cells // owner c=team.val}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) →
    assignedSum owner team.val (fun c => Supplement.units (places c) (bindingRows (r c).bundles (cursor c)) w description) ≤
      2*(w+1)*(2^p+2^d) + 18*(w+1)*X + 3*X + 2*(1000000*X/256) + R*(H*B) := by
  intro owner bundleInput original
  have supplied := supplied_le N cell ord schedule image team X pass capacity portDelivery
  have paid := prepared_by_width schedule image team X w description positive pass places p d
    (geometry_counts T site arg fields places shape pf df) l r cursor bundleBase memory rc digits (fun c => suppliedSize N cell c) (2*(1000000*X/256)+X)
    (fun c _ => exterior c) hidden bundles R H B supplied bundleInput original
  dsimp only [owner]
  omega

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellTeamOccurrenceClock
section
/-! # Native report-clock charge from original metadata and checked power slots -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA CellPacket CellSparse.Packet CellSparse.Packet.Source Cube.TeamRowClock
open scoped Classical

/-- A delivered sidecar pays for decoding its actual header and one-copy positions.
The field width is paid only once per such physical bit. -/
theorem original_decode_le {w description : ℕ} {l : ReportLayout} (bs : List ReportBundle) (q : LocalReportCursor)
    (p : ℕ) (m : ℕ → ℕ) (input : bundleInputs w l description bs q p m) :
    originalFields bs*(l.fieldWidth+1) ≤ 2*(description+1)*bs.length := by
  induction bs generalizing q p m with
  | nil => simp [originalFields]
  | cons b bs ih =>
    have size := input.1.descriptionRoom
    rw [TallySidecar.bits_length] at size
    have width := input.1.marked_le
    have tail := ih _ _ _ input.2
    have head : (1+b.positions.length)*(l.fieldWidth+1) ≤ 2*(description+1) := by
      nlinarith only [size,width,Nat.zero_le (b.positions.length*l.fieldWidth)]
    change (1+b.positions.length+originalFields bs)*(l.fieldWidth+1) ≤ 2*(description+1)*(bs.length+1)
    rw [Nat.add_mul,Nat.mul_succ]
    exact (Nat.add_le_add head tail).trans_eq (Nat.add_comm ..)

/-- This also holds for the complete chronological report input, including every
source's actual intermediate memory after the previous scans. -/
theorem original_team_le {w description : ℕ} {l : ReportLayout} (cs : List (ReportCell l))
    (q : ReportCursor) (p : ℕ) (m : ℕ → ℕ) (input : cellInputs w description cs q p m) :
    teamOriginal cs*(l.fieldWidth+1) ≤ 2*(description+1)*(cs.map (fun c => c.bundles.length)).sum := by
  induction cs generalizing q p m with
  | nil => simp [teamOriginal]
  | cons c cs ih =>
    have head := original_decode_le c.bundles (c.localStart q) _ _ input.1.1.bundles
    have tail := ih _ _ _ input.2
    change (originalFields c.bundles+teamOriginal cs)*(l.fieldWidth+1) ≤ 2*(description+1)*(c.bundles.length+_)
    rw [Nat.add_mul,Nat.mul_add (2*(description+1))]
    exact Nat.add_le_add head tail

/-- The vector length header and every actual count-bit address are public words. -/
theorem count_fields_le_public {Site : Type} (p : Placed Site) :
    p.reports.length+(p.reports.map List.length).sum ≤ (p.parts.flatMap Part.publicBuffer).length := by
  have bound (rs : List (List ℕ)) : rs.length+(rs.map List.length).sum ≤ (fieldList vector rs).length := by
    induction rs with
    | nil => simp [fieldList]
    | cons r rs ih =>
      simp only [fieldList,List.flatMap_cons,List.length_cons,List.length_append,vector,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have h := bound p.reports
  simp only [Placed.parts,plan,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,Part.publicBuffer,
    List.length_append,List.length_cons,List.length_nil,List.append_nil]
  omega

/-- The actual compact task order exactly reindexes the assigned global group load. -/
theorem report_sum {C count : ℕ} {α : Type} (owner : Fin C → ℕ) (team : ℕ)
    (order : Fin count ≃ {c : Fin C // owner c=team}) (row : Fin C → α) (f : α → ℕ) :
    ((List.ofFn (fun i => row (order i).val)).map f).sum = assignedSum owner team (f ∘ row) := by
  rw [List.map_ofFn,List.sum_ofFn,TypedBatch.assigned_eq_sum,
    Finset.sum_subtype (p:=fun c => owner c=team) _ (fun _ => by simp)]
  exact order.sum_comp (fun c => f (row c.val))

/-- All per-cell count headers and their digits occupy disjoint public words.
This compares the exact owning team's compact cell count to the sorted capacity. -/
theorem count_public_capacity {Site : Type} {C count p : ℕ} (owner : Fin C → ℕ) (team : ℕ)
    (order : Fin count ≃ {c : Fin C // owner c=team}) (l : ReportLayout) (places : Fin C → Placed Site)
    (number : ∀ c, (places c).reports.length=l.gadgets) (width : ∀ c, ∀ v ∈ (places c).reports, v.length=l.countWidth)
    (pub : assignedSum owner team (fun c => ((places c).parts.flatMap Part.publicBuffer).length) ≤ 2^p) :
    count*(l.gadgets+l.gadgets*l.countWidth) ≤ 2^p := by
  have both (c : Fin C) : l.gadgets+l.gadgets*l.countWidth ≤ ((places c).parts.flatMap Part.publicBuffer).length := by
    have len : ((places c).reports.map List.length).sum = l.gadgets*l.countWidth := by
      rw [List.map_congr_left (g:=fun _ => l.countWidth) (fun x hx => width c x hx)]
      simp [number c]
    have h := count_fields_le_public (places c)
    rwa [number c,len] at h
  let selected := Finset.univ.filter (fun c => owner c=team)
  let cs := List.ofFn (fun i => (order i).val)
  have size : cs.length=count := List.length_ofFn
  have cnt := report_sum owner team order id (fun _ => l.gadgets+l.gadgets*l.countWidth)
  change (cs.map (fun _ => l.gadgets+l.gadgets*l.countWidth)).sum = _ at cnt
  simp [size] at cnt
  rw [TypedBatch.assigned_eq_sum] at pub cnt
  have pay := Finset.sum_le_sum (s:=selected) fun c _ => both c
  exact cnt.trans_le (pay.trans pub)

/-- The ordinary clock for the genuine report-byte guesses and the occurrence
descriptor/bit stores is charged to the sorted public words, the original delivered
source bits and the individually indexed expanded power slots. -/
theorem occurrence_charge {Site A : Type} [Fintype A] {C p count : ℕ}
    (owner : Fin C → ℕ) (team w description X : ℕ) (positive : 1 ≤ description)
    (order : Fin count ≃ {c : Fin C // owner c=team}) (l : ReportLayout) (r : Fin C → ReportCell l)
    (recv : A → Fin C) (incoming : A → ℕ) (load : assignedSum (owner ∘ recv) team incoming ≤ X)
    (bundles : BitDelivery (fun j : (c : Fin C) × Fin (r c).bundles.length => j.1) (fun _ => description) recv incoming)
    (places : Fin C → Placed Site)
    (pub : assignedSum owner team (fun c => ((places c).parts.flatMap Part.publicBuffer).length) ≤ 2^p)
    (number : ∀ c, (places c).reports.length=l.gadgets) (width : ∀ c, ∀ v ∈ (places c).reports, v.length=l.countWidth)
    (R H B : ℕ) (original : ((c : {c : Fin C // owner c=team}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) (q : ReportCursor) (base : ℕ) (m : ℕ → ℕ) :
    let cs := List.ofFn (fun i => r (order i).val)
    cellInputs w description cs q base m →
    prepareSetup.slots+cellTicks cs q+(writeFrame 32 60 61 35).slots ≤
      54+79*count+105*2^p+516*X+131*(R*(H*B)) := by
  intro cs input
  have size : cs.length=count := List.length_ofFn
  have bound := original_team_le cs q base m input
  have del := (bundles.ordinal_load (fun c => (r c).bundles.length) description owner team).trans load
  have eq := report_sum owner team order r (fun c => c.bundles.length)
  change (cs.map (fun c => c.bundles.length)).sum = assignedSum owner team (fun c => (r c).bundles.length) at eq
  rw [←eq] at del
  have one := Nat.le_mul_of_pos_left (cs.map (fun c => c.bundles.length)).sum positive
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at bound
  have orig : teamOriginal cs*(l.fieldWidth+1) ≤ 4*X := by omega
  have use := owned_use_le owner team (fun c => (r c).bundles) original
  have corr := report_sum owner team order r (fun c => weightedCopies c.bundles)
  change teamWeighted cs = _ at corr
  have weighted : teamWeighted cs ≤ R*(H*B) := corr.trans_le use
  have gp := count_public_capacity owner team order l places number width pub
  have e := prepare_sparse_charge cs q
  rw [size] at e
  have paid : (105*l.gadgets+16*(l.gadgets*l.countWidth))*count ≤ 105*(2^p) := by
    apply le_trans _ (Nat.mul_le_mul_left 105 gp)
    calc
      _ ≤ (105*(l.gadgets+l.gadgets*l.countWidth))*count := Nat.mul_le_mul_right count (by omega)
      _ = _ := by ring
  nlinarith only [e,paid,orig,weighted]
end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorLoads
section
/-! # Actual per-team width of the native sparse cable and live-delivery stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open RoutingISA SparseExterior Packing.Directory Crossing Packing.CellAddresses BorderVNP.Cube Cube.Physical Cube.TeamRowClock
open private incidence from OAI.Computability.BorderVNP.CellTeamExteriorCharge
open scoped Classical

/-- Bit volume physically copied by the RLE encoder for a single list of nonempty intervals. -/
def activeWidth (ss : List Span) := (ss.map (fun s => s.bits.length)).sum

private def pay (cells : Finset ℕ) (q : Quad) := if q.cell∈cells then q.width else 0

private theorem count_selected (cells : Finset ℕ) (qs : List Quad) (data : ℕ → ℕ → Bool) :
    (∑ c ∈ cells, activeWidth (spans qs data c))=(qs.map (pay cells)).sum := by
  induction qs with
  | nil => simp [spans,activeWidth]
  | cons q qs ih =>
    have item (c : ℕ) : activeWidth (spans (q::qs) data c) =
        (if c=q.cell then q.width else 0)+activeWidth (spans qs data c) := by
      by_cases eq : q.cell=c
      · subst c; simp [spans,activeWidth,Quad.span]
      · simp [spans,activeWidth,Quad.span,eq,Ne.symm eq]
    simp only [item,Finset.sum_add_distrib,ih,List.map_cons,List.sum_cons,pay]
    simp

private def optPay (cells : Finset ℕ) : Option Quad → ℕ
  | none => 0
  | some q => pay cells q

private theorem filter_pay {α : Type*} (cells : Finset ℕ) (xs : List α) (f : α → Option Quad) :
    ((xs.filterMap f).map (pay cells)).sum = (xs.map (fun x => optPay cells (f x))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : f x <;> simp [e,ih,optPay]

private theorem range_pay (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [←ExactQuantumFactoring.ofFn_val_range,List.map_ofFn,List.sum_ofFn]
  rfl

variable {z C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network z P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (l : HostScatter.Layout) (mem : ℕ → ℕ) (rect : CableRows N cell edgeID portID l mem)

include rect in
private theorem cable_charge (cells : Finset ℕ) (side : Bool) :
    (((List.range l.count).filterMap (cable l mem side)).map (pay cells)).sum =
      ∑ e : N.CrossingEdge cell, if (endpointCell N cell side e).val ∈ cells then N.width e.val else 0 := by
  rw [filter_pay,rect.count,range_pay]
  symm
  apply Fintype.sum_of_injective (Packing.CableTriples.wireOrd N cell edgeID) (Packing.CableTriples.wireOrd N cell edgeID).injective
  · intro i outside
    rw [rect.unused side i outside]
    rfl
  · intro e
    change _ = optPay cells (cable l mem side (edgeID e.val).val)
    rw [rect.crossing]
    by_cases pos : 0<N.width e.val
    · simp only [ite_eq_left pos,optPay,pay,actualQuad]
    · simp [Nat.eq_zero_of_not_pos pos,optPay]

private theorem live_charge (cells : Finset ℕ) (rows : List Row) (supplied base : ℕ → ℕ) :
    ((rows.filterMap (live supplied base)).map (pay cells)).sum ≤
      (rows.map (fun r => if r.cell∈cells then r.width else 0)).sum := by
  rw [filter_pay]
  apply List.sum_le_sum
  intro r _
  unfold live
  split <;> simp [optPay,pay]

include rect in
/-- A single real cell receives only its true crossing cable ends and the occupied
intervals among the rows delivered to that cell. -/
theorem cell_active_le (c : Fin C) (supplied : ℕ → ℕ) (rows : List Row) (data : ℕ → ℕ → Bool) :
    activeWidth (spans (stream l mem supplied rows) data c.val) ≤
      (∑ e : N.CrossingEdge cell, if endpointCell N cell false e=c then N.width e.val else 0)+
      (∑ e : N.CrossingEdge cell, if endpointCell N cell true e=c then N.width e.val else 0)+
      (rows.map (fun r => if r.cell=c.val then r.width else 0)).sum := by
  have sum := count_selected {c.val} (stream l mem supplied rows) data
  simp only [Finset.sum_singleton] at sum
  rw [sum]
  simp only [stream,List.map_append,List.sum_append]
  rw [cable_charge N cell edgeID portID l mem rect {c.val} false,cable_charge N cell edgeID portID l mem rect {c.val} true]
  simp only [Finset.mem_singleton,Fin.val_inj]
  apply Nat.add_le_add_left
  simpa only [Finset.mem_singleton] using live_charge {c.val} rows supplied (fun i => mem (l.cells+2*i+1))

/-- Directly sum the actual three-pass source stream over the assigned host cells.
The private metadata rows need not occupy one interval per original site. -/
theorem active_load {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
    {dim blocks b K h m' : ℕ} {D : LengthDeclaration dim g.groups} {label : Fin g.cells → Label (dim+1) g.groups}
    {A : Type*} [Fintype A] {recv : A → Fin g.cells} {incoming : A → ℕ}
    {bits : P → ℕ} (N : Network z P bits) (cell : N.Site → Fin g.cells)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (ord : N.CrossingEdge cell ≃ Fin m')
    (l : HostScatter.Layout) (mem supplied : ℕ → ℕ) (rows : List Row) (data : ℕ → ℕ → Bool)
    (rect : CableRows N cell edgeID portID l mem)
    (installed : RowLocations rows (Fin.val : Fin g.cells → ℕ) recv incoming)
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming) (team : Fin (teams.r+1)) (X : ℕ)
    (pass : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (cap : ∀ pair, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) pair ≤ blocks*(h*b)) :
    let who := fun c : Fin g.cells => assigned (teams.owners+(label c D.1).val)
    assignedSum who team.val (fun c => activeWidth (spans (stream l mem supplied rows) data c.val)) ≤
      2*(1000000*X/256)+X := by
  intro who
  let selected := Finset.univ.filter (fun c : Fin g.cells => who c=team.val)
  let numeric := selected.image Fin.val
  have select (c : Fin g.cells) : c.val∈numeric ↔ who c=team.val := by
    change c.val ∈ selected.image Fin.val ↔ _
    constructor
    · intro h; obtain ⟨a,ha,e⟩ := Finset.mem_image.mp h
      exact Fin.ext e ▸ (Finset.mem_filter.mp ha).2
    · intro h; exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ c,h⟩,rfl⟩
  rw [TypedBatch.assigned_eq_sum]
  change (∑ c ∈ selected, activeWidth (spans (stream l mem supplied rows) data c.val)) ≤ _
  have imageSum : (∑ c ∈ numeric, activeWidth (spans (stream l mem supplied rows) data c)) =
      ∑ c ∈ selected, activeWidth (spans (stream l mem supplied rows) data c.val) :=
    Finset.sum_image (fun _ _ _ _ e => Fin.ext e)
  rw [←imageSum,count_selected]
  simp only [stream,List.map_append,List.sum_append]
  change ((((List.range l.count).filterMap (cable l mem false)).map (pay numeric)).sum +
    (((List.range l.count).filterMap (cable l mem true)).map (pay numeric)).sum) +
    ((rows.filterMap (live supplied fun c => mem (l.cells+2*c+1))).map (pay numeric)).sum ≤ _
  rw [cable_charge N cell edgeID portID l mem rect numeric false,cable_charge N cell edgeID portID l mem rect numeric true]
  simp_rw [select]
  let owner := fun u : Fin g.groups => assigned (teams.owners+u.val)
  have inc := incidence (blocks*(h*b)) D.1 (cablePair ord (crossSrc N cell) (crossDst N cell) label)
    (crossWidth N cell ∘ ord.symm) owner team.val cap
  have re (side : Bool) : (∑ e : N.CrossingEdge cell, if who (endpointCell N cell side e)=team.val then N.width e.val else 0) =
      ∑ i : Fin m', if who (endpointCell N cell side (ord.symm i))=team.val then N.width (ord.symm i).val else 0 :=
    (ord.symm.sum_comp _).symm
  rw [re false,re true]
  have ⟨del,raw⟩ := assigned_input_bounds schedule image team X pass
  apply Nat.add_le_add (inc.trans (Nat.mul_le_mul_left 2 raw))
  apply (live_charge numeric rows supplied _).trans
  have mapped := assignedSum_subitems installed.ordinal (fun i => recv (installed.ordinal i)) recv who team.val
    (fun i => (rows.get i).width) incoming (fun _ => rfl) (fun i => (installed.span i).ge)
  apply le_trans _ (mapped.trans del)
  conv_lhs => rw [←List.ofFn_get rows,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_le_sum
  intro i _
  have cellEq := installed.cell i
  change (recv (installed.ordinal i)).val=(rows.get i).cell at cellEq
  simp only [Function.comp_apply]
  rw [←cellEq]
  simp only [select,le_refl]

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorTeamCost
section
/-! # The native compression time and the bytes passed to the typed initializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open RoutingISA SparseExterior Packing.Directory BorderVNP.Cube

/-- Each descriptor emitted in the three native passes represents at least one live bit. -/
theorem stream_positive (l : HostScatter.Layout) (mem supplied : ℕ → ℕ) (rows : List Row)
    (data : ℕ → ℕ → Bool) (c : ℕ) (s : Span) (hs : s ∈ spans (stream l mem supplied rows) data c) :
    0 < s.bits.length := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  have h := (stream_located l mem supplied rows q (List.mem_filter.mp hq).1).1
  simpa only [Quad.span,List.length_ofFn] using h

/-- The number of positive descriptors is bounded by the number of copied bits. -/
theorem span_count (ss : List Span) (pos : ∀ s ∈ ss, 0 < s.bits.length) : ss.length ≤ activeWidth ss := by
  induction ss with
  | nil => simp [activeWidth]
  | cons s ss ih =>
    have head := pos s (by simp)
    have tail := ih (fun x hx => pos x (by simp [hx]))
    simp only [activeWidth,List.map_cons,List.sum_cons,List.length_cons] at tail ⊢
    omega

end Diagonal.ExternalSew.Fragments

namespace RoutingISA.SparseExterior

open Cube.TeamRowClock Diagonal.ExternalSew.Fragments DiagonalTallyCellReports CellPacket
open scoped Classical

/-- The sparse field before the verbatim raw report suffix. -/
def Field.prefix (f : Field) := encode f.width [] 0 f.spans

/-- The report suffix has no framing cost beyond the already emitted end marker. -/
theorem Field.bytes_eq (f : Field) : f.bytes = f.prefix ++ f.tail := by
  have go (pos : ℕ) (ss : List Span) : encode f.width f.tail pos ss = encode f.width [] pos ss ++ f.tail := by
    induction ss generalizing pos with
    | nil => simp [encode]
    | cons s ss ih => simp [encode,ih,List.append_assoc]
  exact go 0 f.spans

private theorem prefix_charge (w : ℕ) (f : Field) (ordered : Ordered f.width 0 f.spans)
    (fit : f.width < 2^w) (pos : ∀ s ∈ f.spans, 0 < s.bits.length) :
    f.prefix.length ≤ (6*(w+1))*(activeWidth f.spans+1) := by
  have h := encode_length (w:=w) [] f.spans ordered fit
  change f.prefix.length ≤ (2*w+4)*(f.spans.length+1)+2*activeWidth f.spans+0 at h
  have pay := Nat.mul_le_mul_left (2*w+4) (Nat.add_le_add_right (span_count f.spans pos) 1)
  nlinarith only [h,pay,Nat.zero_le (w*activeWidth f.spans),Nat.zero_le w]

/-- Sum of the genuine compressed supplied fields, excluding their report suffixes.
Logical lengths of omitted zero runs are only read as word-sized integers. -/
theorem team_prefix {C : ℕ} (owner : Fin C → ℕ) (team w volume : ℕ) (f : Fin C → Field)
    (ordered : ∀ c, owner c=team → Ordered (f c).width 0 (f c).spans) (fit : ∀ c, owner c=team → (f c).width < 2^w)
    (pos : ∀ c, owner c=team → ∀ s ∈ (f c).spans, 0 < s.bits.length)
    (load : assignedSum owner team (fun c => activeWidth (f c).spans) ≤ volume) :
    assignedSum owner team (fun c => (f c).prefix.length) ≤ 6*(w+1)*(volume+C) := by
  let owned := Finset.univ.filter fun c => owner c=team
  have card : owned.card ≤ C := (Finset.card_le_card (Finset.filter_subset ..)).trans_eq (by simp)
  have sum := Finset.sum_le_sum (s:=owned) fun c hc =>
    let h := (Finset.mem_filter.mp hc).2
    prefix_charge w (f c) (ordered c h) (fit c h) (pos c h)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at sum
  rw [TypedBatch.assigned_eq_sum] at load ⊢
  exact sum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add load card))

/-- The actual owned order reindexes all natural-valued physical row charges. -/
theorem owned_sum {C count : ℕ} (owner : Fin C → ℕ) (team : ℕ) (order : Fin count ≃ {c : Fin C // owner c=team})
    (weight : Fin C → ℕ) :
    (∑ i : Fin count, weight (order i).val) = assignedSum owner team weight := by
  have h := report_sum owner team order id weight
  simpa only [id_eq,List.map_ofFn,List.sum_ofFn,Function.comp_def] using h

/-- The raw report suffix contains the actual public count positions and one bit
per source-indexed original use. -/
theorem team_tails {Site : Type} {C count p R H B : ℕ} (owner : Fin C → ℕ) (team : ℕ)
    (order : Fin count ≃ {c : Fin C // owner c=team}) (l : ReportLayout) (r : Fin C → ReportCell l)
    (places : Fin C → Placed Site) (number : ∀ c, (places c).reports.length=l.gadgets)
    (width : ∀ c, ∀ v ∈ (places c).reports, v.length=l.countWidth)
    (pub : assignedSum owner team (fun c => ((places c).parts.flatMap CellSparse.Packet.Source.Part.publicBuffer).length) ≤ 2^p)
    (original : ((c : {c : Fin C // owner c=team}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) :
    assignedSum owner team (fun c => (r c).tailWidth) ≤ 2^p+R*(H*B) := by
  have uses := owned_use_le owner team (fun c => (r c).bundles) original
  have counts := count_public_capacity owner team order l places number width pub
  rw [←owned_sum owner team order] at uses ⊢
  simp only [ReportCell.tailWidth,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  have paid := Nat.mul_le_mul_left count (Nat.le_add_left (l.gadgets*l.countWidth) l.gadgets)
  omega

private theorem row_charge (o : Owned) (w : ℕ) (pos : ∀ s ∈ o.field.spans, 0 < s.bits.length) :
    o.charge w ≤ 200*(w+1)*(activeWidth o.field.spans+1)+7*o.field.tail.length := by
  have rows := Nat.mul_le_mul_left (20+11*w) (Nat.add_le_add_right (span_count o.field.spans pos) 1)
  change 1+readOwned.slots+(4+((20+11*w)*(o.field.spans.length+1)+7*activeWidth o.field.spans+7*o.field.tail.length))+publish.slots ≤ _
  have read : readOwned.slots=30 := by decide
  have out : publish.slots=6 := by decide
  rw [read,out]
  nlinarith only [rows,Nat.zero_le (w*activeWidth o.field.spans),Nat.zero_le w]

/-- The instruction-level budget in `prepare_run`, with charges for the true
owned cell spans, report bits and populated row headers. -/
theorem team_prepare {C count : ℕ} (owner : Fin C → ℕ) (team w volume reports : ℕ)
    (order : Fin count ≃ {c : Fin C // owner c=team}) (f : Fin C → Field) (os : ℕ → Owned)
    (fields : ∀ i : Fin count, (os i.val).field=f (order i).val)
    (pos : ∀ c, owner c=team → ∀ s ∈ (f c).spans, 0 < s.bits.length)
    (load : assignedSum owner team (fun c => activeWidth (f c).spans) ≤ volume)
    (tail : assignedSum owner team (fun c => (f c).tail.length) ≤ reports) :
    setup.slots+(∑ i ∈ Finset.range count, (os i).charge w)+1 ≤ 40+200*(w+1)*(C+volume)+7*reports := by
  have nrows : count ≤ C :=
    (Fintype.card_fin count ▸ Fintype.card_le_of_injective (fun i => (order i).val)
      (Subtype.val_injective.comp order.injective)).trans_eq (Fintype.card_fin C)
  have hs (i : Fin count) := row_charge (os i.val) w (fields i ▸ pos (order i).val (order i).property)
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hs i)
  simp only [fields,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id,mul_one] at sum
  rw [←owned_sum owner team order] at load tail
  have both := Nat.mul_le_mul_left (200*(w+1)) (Nat.add_le_add load nrows)
  rw [Nat.add_comm volume C] at both
  have seven := Nat.mul_le_mul_left 7 tail
  rw [← Fin.sum_univ_eq_sum_range]
  have st : setup.slots ≤ 39 := by decide
  omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellTeamOperandClock
section
/-! # Exact input size of the true physically emitted tally descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyMaterialize DiagonalTallyOperandArray Cube.TeamRowClock

private theorem bundle_digits (bs : List ReportBundle) (q : ReportCursor) (ext : ℕ) :
    ((bundleOperands bs q ext).map (fun o => o.digits.length)).sum = weightedCopies bs := by
  induction bs generalizing q ext with
  | nil => simp [bundleOperands,weightedCopies]
  | cons b bs ih =>
    simp [bundleOperands,weightedCopies,List.map_ofFn,Function.comp_def,ReportBundle.operand,unaryOperand,ih]

/-- Each actual unary descriptor reads exactly one bit, and each count descriptor
reads its own complete width. This counts the materializer's dereferences. -/
theorem actual_operand_sizes {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    (cellOperands cs q).length = cs.length*l.gadgets+teamWeighted cs ∧
    ((cellOperands cs q).map (fun o => o.digits.length)).sum = cs.length*(l.gadgets*l.countWidth)+teamWeighted cs := by
  induction cs generalizing q with
  | nil => simp [cellOperands,teamWeighted]
  | cons c cs ih =>
    obtain ⟨rows,digits⟩ := ih (c.after q)
    simp only [cellOperands,List.length_append,ReportCell.operands,List.map_append,List.sum_append,rows,digits,
      List.length_ofFn,bundleOperands_length,bundle_digits,List.map_ofFn,Function.comp_def,Frame.countRow,
      Frame.countDigits,List.length_reverse,ReportCell.countFrame,List.length_cons,teamWeighted,
      List.map_cons,List.sum_cons]
    simp only [List.ofFn_const,List.sum_replicate,nsmul_eq_mul,Nat.cast_id,Nat.succ_mul]
    unfold teamWeighted at rows digits
    constructor <;> omega

/-- One true physical cube record adds one descriptor and one bit dereference to
the preceding owned-cell data. Relocating its data pointers does not alter these lengths. -/
theorem materialize_charge {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (vertices : ℕ) (record : Fin vertices → Operand) (cube : ∀ j, (record j).digits.length=1)
    (pub powers : ℕ) (countFields : cs.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pub)
    (use : teamWeighted cs ≤ powers) :
    let os := cellOperands cs q ++ List.ofFn record
    DiagonalTallyMaterialize.setup.slots+21*os.length+8*(os.map (fun o => o.digits.length)).sum+1 ≤
      DiagonalTallyMaterialize.setup.slots+1+21*pub+29*(powers+vertices) := by
  intro os
  obtain ⟨rows,digits⟩ := actual_operand_sizes cs q
  have one : ((List.ofFn record).map (fun o => o.digits.length)).sum = vertices := by
    simp [List.map_ofFn,Function.comp_def,cube]
  dsimp only [os]
  rw [List.length_append,rows,List.length_ofFn,List.map_append,List.sum_append,digits,one]
  rw [Nat.mul_add] at countFields
  omega

/-- Exact common constants for the ordinary global control and task-row producers.
Both scan the global cell array once. -/
theorem header_task_charge (cells : ℕ) :
    CellControlRows.setup.slots+cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots+
      (TypedTaskBuilder.setup.slots+cells*(TypedTaskBuilder.body.slots+1)+2) ≤ 512*(cells+1) := by
  have a : CellControlRows.setup.slots+1+CellControlRows.finish.slots+TypedTaskBuilder.setup.slots+2 ≤ 512 := by decide
  have b : CellControlRows.body.slots+1+(TypedTaskBuilder.body.slots+1) ≤ 512 := by decide
  have h := Nat.mul_le_mul_left cells b
  rw [Nat.mul_add] at h
  omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellTeamSupplementalClock
section
/-! # Native clock of the complete owned supplemental task preparation and calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM CellDispatch CellSparse CellSparse.Packet CellMacro.Generator CompactMachine

variable {w count table controls : ℕ} {Site : Type}

/-- The true task data resulting from all the preceding owned supplemental writes. -/
theorem patchedSource (m : Memory w) (owned : ℕ → Owned Site) (frame : ℕ)
    (init : ∀ i < count, Initial (owned i) table controls i m) (alloc : Allocation frame table controls count w owned)
    (i : ℕ) (hi : i < count) : (owned i).typed.cell.Stored (written m (fun j => (owned j).cell) count) := by
  have h := init i hi
  exact typed_stored m (fun j => (owned j).cell) hi (owned i).placed (owned i).geometry
    (owned i).callRow (owned i).extra rfl h.report h.prefixEnd h.stored h.mergeRoom h.original
    h.separateCount (alloc.originals i hi) (alloc.patched i hi)

/-- The actual prepass, seven-word initializer and three-word call-directory allowances,
including the probes of the words published by the initializer. -/
def nativeCharge (owned : ℕ → Owned Site) (f : Frame) (mt : Memory w) (count : ℕ) :=
  17+62*count+TypedBatch.loadDirectory.slots+TypedBatch.setup.slots+
      (∑ j ∈ Finset.range count, TypedBatch.rowCharge (fun k => (owned k).typed.cell.cost w) j)+1+
    (17+7*f.count+4*(f.ownedRows mt 0 f.count).length+
      ∑ j ∈ Finset.range count, ((owned j).typed.cell.burst w).length)

/-- The charge uses the initializer's actual source memory and the dispatch frame
read after initialization. This also applies when a native pass repoints the exterior. -/
theorem nativeCharge_of_stored (m : Memory w) (owned : ℕ → Owned Site) (description : ℕ)
    (f : Frame) (mt : Memory w) (hw : 0 < w) (stored : ∀ i < count, (owned i).typed.cell.Stored m)
    (body : ∀ i < count, ∀ j, (owned i).placed.headerWidth+(Source.boxBody ((owned i).placed.factors j)).length ≤ description) :
    nativeCharge owned f mt count ≤ 64+11*f.count+100*count+
      308*(∑ i ∈ Finset.range count, units (owned i).placed (owned i).extra w description) := by
  let q (i : ℕ) := ((owned i).typed.cell.burst w).length
  let charge (i : ℕ) := TypedBatch.rowCharge (fun k => (owned k).typed.cell.cost w) i
  have each (i : ℕ) (hi : i < count) :
      charge i+q i ≤ TypedBatch.fetch.slots+TypedBatch.publish.slots+2+308*units (owned i).placed (owned i).extra w description := by
    obtain ⟨c,_,b⟩ := limits (owned i).placed (owned i).layout (owned i).geometry (owned i).extra
      m description hw (stored i hi) (body i hi)
    have div := Nat.div_le_self (8*units (owned i).placed (owned i).extra w description) w
    change (owned i).typed.cell.cost w ≤ _ at c
    change q i ≤ _ at b
    dsimp only [charge,TypedBatch.rowCharge]
    omega
  have total := Finset.sum_le_sum (s:=Finset.range count) fun i hi => each i (Finset.mem_range.mp hi)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum] at total
  have length : (f.ownedRows mt 0 f.count).length ≤ f.count := (List.length_filter_le ..).trans_eq (List.length_range' ..)
  change 17+62*count+TypedBatch.loadDirectory.slots+TypedBatch.setup.slots+(∑ j ∈ Finset.range count,charge j)+1+
    (17+7*f.count+4*(f.ownedRows mt 0 f.count).length+∑ j ∈ Finset.range count,q j) ≤ _
  norm_num [TypedBatch.loadDirectory,TypedBatch.setup,TypedBatch.fetch,TypedBatch.publish,Code.block,Code.slots,
    readFrame] at total ⊢
  omega

/-- Charge the true sized bursts resulting from the exclusive supplemental tail
patches, using the source image produced by that prepass. -/
theorem nativeCharge_le (m : Memory w) (owned : ℕ → Owned Site) (description frame : ℕ)
    (f : Frame) (mt : Memory w) (hw : 0 < w) (init : ∀ i < count, Initial (owned i) table controls i m)
    (alloc : Allocation frame table controls count w owned)
    (body : ∀ i < count, ∀ j, (owned i).placed.headerWidth+(Source.boxBody ((owned i).placed.factors j)).length ≤ description) :
    nativeCharge owned f mt count ≤ 64+11*f.count+100*count+
      308*(∑ i ∈ Finset.range count, units (owned i).placed (owned i).extra w description) :=
  nativeCharge_of_stored (written m (fun j => (owned j).cell) count) owned description f mt hw
    (patchedSource m owned frame init alloc) body

/-- The true compact row order in the produced tasks charges precisely the same
sum as the all-cell filtered geometry bound. Absolute relocations do not affect lengths. -/
theorem produced_units (l : CellControlRows.Layout) (mem : ℕ → ℕ) (p : ℕ → Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List Record) (w description : ℕ) :
    (∑ i ∈ Finset.range (l.before mem l.cells),
      units (produced l mem p geom extra i).placed (produced l mem p geom extra i).extra w description) =
    Cube.TeamRowClock.assignedSum (fun c : Fin l.cells => l.owner mem c.val) l.team
      (fun c => units (p c.val) (extra c.val) w description) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact TypedTaskBuilder.sum_owned l.toLayout mem (fun c => units (p c) (extra c) w description)

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellTeamSignedScales
section
/-! # Absorbing true cell preparation and original unary occurrences into the team clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open TeamScales VPVNP ParseTable CellPacketGeometry

/-- In the actual degree-`n` coefficient chart the number of batch/parameter pairs
fits the replication budget of the stretched sequence. -/
theorem chart_pairs_le (k s r R : ℕ) (teams : R ≤ k+1) (rep : (k+1+s+2)^24 ≤ r) :
    R*Branch.parameterCount (2*(k+1)) k s ≤ r := by
  let n := k+1
  let M := n+s+2
  have two : 2 ≤ M := by dsimp [M]; omega
  have small : n ≤ M := by dsimp [M]; omega
  have vars : 2*n+s+1 ≤ 2*M := by dsimp [M]; omega
  have par : Branch.parameterCount (2*n) k s ≤ (2*n+s+1)*(2*n) + n^2*(2*n+s+1)^3 := by
    simpa only [Branch.parameterCount,Fintype.card_fin] using parameter_count_le (Fin (2*n)) k s
  have deg : M^2 ≤ M^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have factor : 12 ≤ M^4 := (by decide : 12 ≤ 2^4).trans (Nat.pow_le_pow_left two 4)
  have coeff : Branch.parameterCount (2*n) k s ≤ 12*M^5 := calc
    _ ≤ (2*M)*(2*M)+M^2*(2*M)^3 := par.trans (by gcongr)
    _ ≤ _ := by nlinarith only [deg]
  calc
    R*Branch.parameterCount (2*(k+1)) k s ≤ M*(12*M^5) := Nat.mul_le_mul (teams.trans small) coeff
    _ ≤ M*(M^4*M^5) := Nat.mul_le_mul_left M (Nat.mul_le_mul_right _ factor)
    _ = M^10 := by ring
    _ ≤ M^24 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ r := rep

/-- The request-count bit width in Section 11 fits the true logarithmic address
scale. This includes the final `+1` inside the binary ceiling. -/
theorem request_bits_le {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Nat.clog 2 (r*(2*n-1)+1) ≤ logWidth r n := by
  have h : (2*n-1)+1=2*n := by omega
  have step : r*((2*n-1)+1)=r*(2*n-1)+r := by ring
  rw [h] at step
  have rep : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  rw [rep]
  apply Nat.clog_mono_right
  rw [Nat.mul_comm (2*n)]
  omega

/-- The global number of potential expanded power positions is paid by one
logarithmic factor times the true batch length. -/
theorem chart_power_le (k s r R : ℕ) (hr : 1 ≤ r) (teams : R ≤ k+1) (rep : (k+1+s+2)^24 ≤ r) :
    R*(Branch.parameterCount (2*(k+1)) k s*Nat.clog 2 (r*(2*(k+1)-1)+1)) ≤ r*logWidth r (k+1) := by
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul (chart_pairs_le k s r R teams rep) (request_bits_le (by omega) hr)

/-- Summing the native prepared-call and report allowances from the physical
geometry, ownership, incoming bits and power-slot bounds. -/
theorem signed_cell_charge {p d w X R H B global localCount U prep reports : ℕ}
    (fit : global ≤ 2^p) (localFit : localCount ≤ global)
    (units : U ≤ 2*(w+1)*(2^p+2^d)+18*(w+1)*X+3*X+2*(1000000*X/256)+R*(H*B))
    (prepared : prep ≤ 64+11*global+100*localCount+308*U)
    (occurrence : reports ≤ 54+79*localCount+105*2^p+516*X+131*(R*(H*B))) :
    prep+reports ≤ 1200*((w+1)*(2^p+2^d)) + 700000000*((w+1)*X) + 439*(R*(H*B)) := by
  have big := Nat.div_le_self (1000000*X) 256
  have pub : 2^p ≤ (w+1)*(2^p+2^d) := (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (by omega))
  have one := Nat.one_le_two_pow (n:=p)
  have live : X ≤ (w+1)*X := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_assoc 2] at units
  rw [Nat.mul_assoc 18] at units
  omega

/-- Charge fixed multiples of the public geometry work, the live exterior bits and
the original parameter positions to the true logarithmic team scale. -/
theorem cell_scale (publicFactor liveFactor useFactor : ℕ) (p d k u b w a D n r R : ℕ) (α ξ A L : ℝ)
    (hL : 0 ≤ L) (hn : 1 ≤ n) (hr : 1 ≤ r) (hξ : ξ ≤ 1) (hD : 1 ≤ D)
    (bw : 1 ≤ b) (ww : 1 ≤ w)
    (geo : (GeometryAdviceRate.ticks k u (Total p d) b w : ℝ) ≤ A*publicWork a α r n R)
    (words : (w:ℝ)+1 ≤ L*(logWidth r n:ℝ)^D)
    (positions : ℕ) (origin : positions ≤ r*logWidth r n) (cost : ℕ)
    (physical : cost ≤ publicFactor*((w+1)*(2^p+2^d)) + liveFactor*((w+1)*exterior ξ r n) + useFactor*positions) :
    (cost : ℝ) ≤ publicFactor*A*publicWork a α r n R+(liveFactor*L+useFactor)*localWork a D α ξ r n R := by
  let X : ℝ := exterior ξ r n
  let scale : ℝ := (logWidth r n:ℝ)^D
  have geot := TypedBatch.geometry_words_le_ticks p d k u b w bw ww
  have g : (((w+1)*(2^p+2^d):ℕ):ℝ) ≤ A*publicWork a α r n R :=
    (by exact_mod_cast geot : (((w+1)*(2^p+2^d):ℕ):ℝ) ≤ (GeometryAdviceRate.ticks k u (Total p d) b w:ℝ)).trans geo
  have xp : 0 ≤ X := by dsimp [X]; positivity
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have oneWidth : 1 ≤ width n (1-ξ) :=
    Nat.le_floor (by simpa using Real.one_le_rpow npos (sub_nonneg.mpr hξ))
  have rx : (r:ℝ) ≤ X := by
    dsimp only [X]
    exact_mod_cast (Nat.le_mul_of_pos_right r oneWidth : r ≤ exterior ξ r n)
  have logs : 1 ≤ (logWidth r n:ℝ) := by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1
  have pow : (logWidth r n:ℝ) ≤ scale := by simpa only [pow_one] using pow_le_pow_right₀ logs hD
  have locBound : X*scale ≤ localWork a D α ξ r n R := by
    unfold localWork
    change X*scale ≤ (X+((Routing.labelCount a α n:ℝ)+R)^10)*scale
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by dsimp [scale]; positivity)
  have charged : ((w:ℝ)+1)*X ≤ L*localWork a D α ξ r n R := calc
    _ ≤ (L*scale)*X := mul_le_mul_of_nonneg_right words xp
    _ = L*(X*scale) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left locBound hL
  have use : (positions:ℝ) ≤ localWork a D α ξ r n R := calc
    _ ≤ (r:ℝ)*(logWidth r n:ℝ) := by exact_mod_cast origin
    _ ≤ X*scale := mul_le_mul rx pow (by positivity) xp
    _ ≤ _ := locBound
  have h : (cost:ℝ) ≤ publicFactor*(((w+1)*(2^p+2^d):ℕ):ℝ)+liveFactor*(((w:ℝ)+1)*X)+useFactor*positions := by
    dsimp only [X]; exact_mod_cast physical
  have pbound := mul_le_mul_of_nonneg_left g (show 0 ≤ (publicFactor:ℝ) by positivity)
  have lbound := mul_le_mul_of_nonneg_left charged (show 0 ≤ (liveFactor:ℝ) by positivity)
  have ubound := mul_le_mul_of_nonneg_left use (show 0 ≤ (useFactor:ℝ) by positivity)
  linarith only [h,pbound,lbound,ubound]

/-- Applying the public geometry allowance and the logarithmic word-width bound to
the signed native cell clocks at the rounded exterior scale. -/
theorem signed_cell_scale (p d k u b w a D n r R : ℕ) (α ξ A L : ℝ)
    (hL : 0 ≤ L) (hn : 1 ≤ n) (hr : 1 ≤ r) (hξ : ξ ≤ 1) (hD : 1 ≤ D)
    (bw : 1 ≤ b) (ww : 1 ≤ w)
    (geo : (GeometryAdviceRate.ticks k u (Total p d) b w : ℝ) ≤ A*publicWork a α r n R)
    (words : (w:ℝ)+1 ≤ L*(logWidth r n:ℝ)^D)
    (positions : ℕ) (origin : positions ≤ r*logWidth r n) (cost : ℕ)
    (physical : cost ≤ 1200*((w+1)*(2^p+2^d)) + 700000000*((w+1)*exterior ξ r n) + 439*positions) :
    (cost : ℝ) ≤ 1200*A*publicWork a α r n R+(700000000*L+439)*localWork a D α ξ r n R := by
  simpa using cell_scale 1200 700000000 439 p d k u b w a D n r R α ξ A L hL hn hr hξ hD bw ww
    geo words positions origin cost physical
end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end
