-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.CubeISAOwnedDeliveredView
import OAI.Fused.B0354
import OAI.Fused.B0376x1
import OAI.Fused.B0370x1
import OAI.Fused.B0363x0
import OAI.Fused.B0298x0
import OAI.Fused.B0307x2
import OAI.Fused.B0282x1b
import OAI.Fused.B0256
import OAI.Fused.B0374x1
import OAI.Fused.B0379
import OAI.Fused.B0378x0
import OAI.Fused.B0384ba
import OAI.Fused.B0239
import OAI.Fused.B0340x0
import OAI.Computability.BorderVNP.PackedNativeDemandLabels
import OAI.Fused.B0223

-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedDeliveredPrefix
section
/-! # The raw prefix observed at an actual unvalidated receiver view -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRowSources

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h : ℕ} {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- The common raw prefix of a genuinely transmitted row is resident in either
directed owner view at the actual current cursor. Only the advertised frame and
the fixed prefix width are used, so this also applies to malformed cut lengths
and to prefixes which the selector reader will reject. -/
theorem SharedWriters.raw_prefix (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) (p : Symbols q) (high : Bool)
    (power : ℕ) (m : Memory w) :
    let u := if high then group p.val.2 else group p.val.1
    let l := TeamRowPrepare.Layout.ofShared g u.val
    let k := key (oriented p high)
    let width := rowSelectorBits a q blocks K h decl.1 (Sym2.mk p.val.1 p.val.2)
    let raw := (f.receivedRows g group p).take width
    (∀ j ∈ source l power a, m j = (H u).history.val.2.2 j) →
      raw.length = 2*blocks*(q.choose 2)^a*Tally.selectorWidth a K h ∧
      Resident (source l power a) m (l.view k) raw := by
  intro u l k width raw previous
  let base := if high then g.view p.val.2 p.val.1 else g.view p.val.1 p.val.2
  obtain ⟨_,_,size,lower,upper⟩ := writer.declaredRows frame p
  have resident : Resident (pairRegion g) (H u).history.val.2.2 base (f.receivedRows g group p) := by
    cases high
    · exact lower
    · exact upper
  have ptr : l.view k = base := by
    rw [TeamRowPrepare.Layout.ofShared_view,frame.groups,(key_digits (oriented p high)).1,(key_digits (oriented p high)).2]
    cases high <;> rfl
  have region : Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d)) = pairRegion g := by
    simp only [l,TeamRowPrepare.Layout.ofShared,pairRegion,pow_two]
  have widthFit : width ≤ (f.receivedRows g group p).length := size ▸ Nat.le_add_right ..
  have spelling : raw.length = width := by simp only [raw,List.length_take,Nat.min_eq_left widthFit]
  have lifted : Resident (source l power a) (H u).history.val.2.2 (l.view k) (f.receivedRows g group p) :=
    resident_views (region ▸ ptr ▸ resident)
  refine ⟨spelling.trans ?_,?_⟩
  · rw [show width = _ from Physical.Owned.strict_rowSelectorBits K h decl.1 p]
    simp [Tally.selectorWidth,VPVNP.MotifWidths.selectorBits,Selector]
  · simpa only [rawChunk,List.drop_zero,Nat.add_zero,raw] using
      ((lifted.congr previous).chunk 0 width (Nat.zero_le _))

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenSort
section
/-! # The marked bundle sort in the signed joint geometry return

The signed emitter first publishes routing and private placement views, then
the 37 task controls. Its remaining geometry can place further words before
and after the two marked bundle banks. The positions and six original words
of each retained header are identified from that one physical profile and the
actual placement and receiving-cell memory images.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA GeometryFrameEncoding ParseBatchSort
open Packing BottomReports BundleSort RoutingOutputs Crossing CellAddresses CellAddressCircuit
open CellAddressPhysical CellPacketGeometry Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport

variable {S Z : Type*} [Fintype S] [Fintype Z] {s edges n d k w W J A b q o D : ℕ}
variable (banks : CellBanks.Layout) (F : Fields s edges n banks.cells d k w (S ⊕ Bool)) (hk : k ≤ w)
variable (old : Fin J → Fin s) (ports : Fin A → Fin n) (desc gap : ℕ) (shape : Fin J → Shape)
variable (valid : Frame (S ⊕ Bool) Unit) (first : Frame (S ⊕ Bool) (Fin q × Fin w))
variable (rest : Frame (S ⊕ Bool) (Outputs o w)) (sewn : Frame Z S)
variable (primary : Fin 28 → Fin (2^w)) (extra : Fin 9 → Fin (2^w)) (input : Z → Bool)
variable (origin : ℕ) (profile : Memory W) (width : w ≤ W)
include width

/-- A word-addressed portion of the signed profile output contains the two
sort banks of the six original bundle scalars, after all 37 controls and
the preceding geometry words. The routing image is from the same output. -/
theorem profile_headerBanks :
    let headers := withHeaderBanks banks F b old desc gap shape valid rest
    let suffix := GeometryOutput.prepend first headers
    let emit := controlEmitter F hk old ports (withControls extra suffix) sewn primary
    let dest := controlsBase origin edges banks.cells J A+37+q
    let x := (withSewnFields sewn).eval input
    let up := geometryHeaders F old desc (bankConfig banks gap valid) shape
    (∀ i, readings profile (origin+i.val)=value (fun j => emit.eval input (i,j))) →
      Image F old ports x origin (readings profile) ∧
      ∀ i : Fin (2^b+2^b), readings profile (dest+i.val)=value (fun j => (geometry (source banks.cells b up)).eval x (.inl (i,j))) := by
  intro headers suffix emit dest x up words
  obtain ⟨image,_,_⟩ := profile_controls F hk old ports (withControls extra suffix) sewn primary input origin profile width words
  obtain ⟨_,_,tail⟩ := sparse_argument_controls F hk old ports suffix sewn primary extra input origin profile width words
  refine ⟨image,fun i => ?_⟩
  have raw := tail (Fin.natAdd q (i.castAdd o))
  simpa only [suffix,headers,withHeaderBanks,GeometryOutput.prepend_rest,GeometryOutput.prepend_first,
    Fin.val_natAdd,Fin.val_castAdd,headerBanks,Frame.select_eval,Nat.add_assoc,dest,up,x] using raw

variable {P : Type} [Fintype P] {bits : P → ℕ} {N M : Network D P bits}
variable (retain : Retains N M) (cell : M.Site → Fin banks.cells) (aux : M.Site → ℕ)
variable (siteID : M.Site ↪ Fin s) (edgeID : M.Edge ↪ Fin edges) (portID : P ↪ Fin n)
variable (original : Fin J → N.Site) (live : Fin A → P)

/-- The actual signed profile output, native private-prefix image, and native
cell-bank directory determine the marker ranks and the ordered six-word header
groups. The absolute header slot fits by the real cell's reserved input width. -/
theorem profile_header_sections (frame : ℕ) (placed mid : ℕ → ℕ)
    (rect : banks.cells+6*J+banks.cells ≤ 2^b) (keysFit : banks.cells < 2^k)
    (positionsFit : 2^b ≤ 2^w) (fitBanks : banks.Fits w)
    (descFit : desc < 2^w) (scanFit : 2^Nat.clog 2 J*desc < 2^w) (copies : ∀ i, (shape i).copies < 2^w)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^w)
    (codes : ∀ c, (F.cells c).val=c.val)
    (room : ∀ c, guessedSize M cell c+siteSize M cell c aux+suppliedSize M cell c < 2^w) :
    let x := (withSewnFields sewn).eval input
    let host := fun i => retain.site (original i)
    let old := siteID ∘ host
    let l := privateLayout frame origin edges banks.cells J desc gap
    let after := banks.written mid banks.cells
    let hs := fun i => geometryHeader retain siteID F (x:=x) l after banks.dest original i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    let headers := withHeaderBanks banks F b old desc gap shape valid rest
    let suffix := GeometryOutput.prepend first headers
    let emit := controlEmitter F hk old (portID ∘ live) (withControls extra suffix) sewn primary
    let dest := controlsBase origin edges banks.cells J A+37+q
    CellAddressPhysical.Represents M cell aux siteID edgeID portID F x →
    l.Image (readings profile) J placed → l.Fits w (readings profile) →
    (∀ i : Fin J, mid (l.raw+2*i.val)=placed (l.raw+2*i.val) ∧ mid (l.raw+2*i.val+1)=placed (l.raw+2*i.val+1)) →
    (l.raw+2*J ≤ banks.dest ∨ banks.dest+2*banks.cells ≤ l.raw) →
    (∀ c : Fin banks.cells, readings profile (l.supplied+c.val)+gap+
      PrivatePlacement.prefixCounts (l.owner (readings profile)) desc J c.val ≤ banks.stride) →
    (∀ i, readings profile (origin+i.val)=value (fun j => emit.eval input (i,j))) →
      SectionSpec rect (cell ∘ host) hs (readings profile) dest := by
  intro x host old l after hs headers suffix emit dest net place fit keep apart capacity words
  obtain ⟨image,sort⟩ := profile_headerBanks banks F hk old (portID ∘ live) desc gap shape valid first rest sewn
    primary extra input origin profile width words
  apply SectionSpec.of_cellBanks retain banks cell aux siteID edgeID portID F net codes room frame origin desc gap original
    live valid shape (readings profile) placed mid (readings profile) dest rect keysFit positionsFit
    (fun c => bankConfig_fits banks fitBanks gap (by have h := capacity c; omega) c) descFit scanFit copies stride image place fit keep apart _ sort
  intro i
  exact bankHeader_fits banks l fitBanks (readings profile) placed mid fit rfl place keep apart capacity i _ _ _ _ _

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocatedCube
section
/-! # Using the ordered global reservations for the native lookup and cube suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyAllocation

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

/-- Concrete selected-ID producer frame. The previously generated physical triples and
fixed recipes are read in place, while the two generated output arrays use the fresh arena. -/
def AfterTasks.packetFrame (a : AfterTasks) (count triples recipes zeroAddr oneAddr vertices : ℕ) : Frame :=
  ⟨count,triples,recipes,a.lookupRefs,a.lookupRows,zeroAddr,oneAddr,a.bound.cubeWidth,vertices⟩

/-- The generated lookup data and result words fit and have the ordering needed by the actual
lookup instructions. They also end below all persistent packed cell metadata. -/
theorem AfterTasks.lookup_separated (a : AfterTasks) {count : ℕ} (hv : count ≤ a.bound.vertices) :
    a.lookupRows+2*count ≤ a.lookupRefs ∧ a.lookupRefs+count*a.bound.cubeWidth ≤ a.ids ∧
    a.ids+count<a.packed ∧ a.packed<a.refs ∧ a.refs<a.descriptors ∧ a.descriptors<a.fresh := by
  have mul := Nat.mul_le_mul_right a.bound.cubeWidth hv
  simp only [lookupRows,lookupRefs,ids,packed,refs,descriptors,fresh]
  omega

/-- Every actual row and reference produced by the compiled cube lookup is within
the allocated finite table. The argument uses the real selected vertices and the
physical packet-relative addresses encoded by their recipes. -/
theorem AfterTasks.packetFits {w n b h K s : ℕ} (a : AfterTasks) (count triples recipes zeroAddr oneAddr dir : ℕ)
    (m : ℕ → ℕ) (vs : Fin count → Visit n b h K s) (countBound : count ≤ a.bound.vertices)
    (frameBelow : dir+85 ≤ a.start) (tripleBelow : triples+3*a.bound.vertices ≤ a.start)
    (recipeBelow : recipes+Fintype.card (Selector n K h)*Fintype.card (Vertex (n+1))*a.bound.cubeWidth ≤ a.start)
    (slices : Fintype.card (Selector n K h)*Fintype.card (Vertex (n+1))<2^w) (room : a.fresh<2^w)
    (hr : (a.packetFrame count triples recipes zeroAddr oneAddr (Fintype.card (Vertex (n+1)))).recipeAt m n b h K s)
    (ht : ∀ i, (vs i).tripleAt m (triples+3*i.val))
    (old : ∀ i, ∀ r∈recipe (vs i).selector (vs i).vertex b s, r.address (vs i).base zeroAddr oneAddr<a.start) :
    (a.packetFrame count triples recipes zeroAddr oneAddr (Fintype.card (Vertex (n+1)))).Fits m w dir := by
  let V := Fintype.card (Vertex (n+1))
  let S := Fintype.card (Selector n K h)
  let f := a.packetFrame count triples recipes zeroAddr oneAddr V
  change f.Fits m w dir
  obtain ⟨sep,out,idEnd,packEnd,refEnd,descEnd⟩ := a.lookup_separated countBound
  have rowBound (i : Fin count) : m (triples+3*i.val+1)*V+m (triples+3*i.val+2)<S*V := by
    obtain ⟨_,hu,hv⟩ := ht i
    rw [hu,hv]
    have su := (selectorOrder n K h (vs i).selector).isLt
    have vv := (vertexOrder _ (vs i).vertex).isLt
    change _<S at su
    change _<V at vv
    have prod := Nat.mul_le_mul_right V (Nat.succ_le_of_lt su)
    rw [Nat.succ_mul] at prod
    omega
  refine ⟨frameBelow,?_,?_,sep,?_,?_,?_⟩
  · change triples+3*count ≤ a.start
    omega
  · intro i hi j hj
    let row := m (triples+3*i+1)*V+m (triples+3*i+2)
    have hrow : row<S*V := rowBound ⟨i,hi⟩
    have mul := Nat.mul_le_mul_right a.bound.cubeWidth (Nat.succ_le_of_lt hrow)
    rw [Nat.succ_mul] at mul
    change j<a.bound.cubeWidth at hj
    change recipes+row*a.bound.cubeWidth+j<a.start
    change recipes+S*V*a.bound.cubeWidth ≤ a.start at recipeBelow
    omega
  · change a.lookupRefs+count*a.bound.cubeWidth<2^w
    omega
  · intro k hk
    change k<count*f.width at hk
    have pos : 0<f.width := by
      by_contra! bad
      have eq : f.width=0 := by omega
      simp [eq] at hk
    let i : Fin count := ⟨k/f.width,(Nat.div_lt_iff_lt_mul pos).mpr hk⟩
    have j := Nat.mod_lt k pos
    have decomp : i.val*f.width+k%f.width=k := Nat.div_add_mod' _ _
    rw [← decomp,(vs i).generatedRef f m i.val hr (ht i) j]
    apply lt_trans (old i _ (List.getElem_mem ..))
    change a.lookupRows<2^w
    omega
  · intro i hi
    exact (rowBound ⟨i,hi⟩).trans slices

/-- Concrete cube suffix shares the descriptor base with the true earlier cell operands. -/
def AfterTasks.suffixFrame (a : AfterTasks) (prior count zeroAddr parameters : ℕ) :
    DiagonalTallyCubeSuffix.Frame := ⟨prior,count,a.descriptors,a.ids,zeroAddr,parameters⟩

/-- The real suffix has space for every emitted row and cannot touch the selected ID bank. -/
theorem AfterTasks.suffix_room (a : AfterTasks) {prior count : ℕ}
    (hp : prior ≤ a.bound.cells*a.bound.gadgets+a.bound.uses) (hc : count ≤ a.bound.vertices)
    (zeroAddr parameters : ℕ) :
    let f := a.suffixFrame prior count zeroAddr parameters
    f.start+5*count<a.fresh ∧ f.ids+count<f.start := by
  intro f
  obtain ⟨_,_,ids,p,r,_⟩ := a.lookup_separated hc
  change a.descriptors+5*prior+5*count<a.fresh ∧ a.ids+count<a.descriptors+5*prior
  rw [AfterTasks.fresh,Bounds.operands]
  omega

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportReadExtent
section
/-! # Locating every word probed by an emitted cell operand -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyOperandArray TallySidecar

/-- A concrete word in one of the actual successive native write ranges. -/
def writtenWord (ws : List ReportWrite) (a : ℕ) :=
  ∃ w∈ws, w.address ≤ a ∧ a<w.address+w.data.length

private theorem writtenWord_mem {xs ys : List ReportWrite} {a : ℕ} (h : writtenWord xs a)
    (subset : ∀ x∈xs,x∈ys) : writtenWord ys a := by
  obtain ⟨x,hx,lo,hi⟩ := h
  exact ⟨x,subset x hx,lo,hi⟩

/-- Splitting a physical operand stream retains the starting pointer of the second part. -/
theorem reads_append (p a : ℕ) (xs ys : List Operand) :
    operandReads p (xs++ys) a ↔ operandReads p xs a ∨ operandReads (p+5*xs.length) ys a := by
  induction xs generalizing p with
  | nil => simp [operandReads]
  | cons o os ih =>
    simp only [List.cons_append,operandReads,ih,List.length_cons,Nat.mul_succ]
    rw [show p+(5*os.length+5)=p+5+5*os.length by omega]
    simp only [or_assoc]

private theorem reads_ofFn {n : ℕ} (p a : ℕ) (os : Fin n → Operand) (read : operandReads p (List.ofFn os) a) :
    ∃ i, operandReads (p+5*i.val) [os i] a := by
  induction n generalizing p with
  | zero => simp [operandReads] at read
  | succ n ih =>
    rw [List.ofFn_succ,← List.singleton_append,reads_append] at read
    rcases read with head|tail
    · exact ⟨0,by simpa using head⟩
    · obtain ⟨i,hi⟩ := ih (p+5) (fun i => os i.succ) (by simpa using tail)
      exact ⟨i.succ,by simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hi⟩

private theorem descriptor_word (f : DiagonalTallyOperandArray.Frame) (k : Kind) {a : ℕ} (lo : f.descriptors ≤ a)
    (hi : a<f.descriptors+5*f.nrows k) : writtenWord (operandWrites f k) a :=
  ⟨⟨f.descriptors,List.ofFn fun i : Fin (5*f.nrows k) => f.field k i.val⟩,
    by simp [operandWrites],lo,by simpa using hi⟩

private theorem reference_word (f : DiagonalTallyOperandArray.Frame) (k : Kind) {a : ℕ} (lo : f.refs ≤ a)
    (hi : a<f.refs+f.nrefs k) : writtenWord (operandWrites f k) a :=
  ⟨⟨f.refs,List.ofFn fun i : Fin (f.nrefs k) => f.refValue k i.val⟩,
    by simp [operandWrites],lo,by simpa using hi⟩

private theorem count_reads {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (a : ℕ)
    (read : operandReads q.descriptors (List.ofFn fun g => (c.countFrame q).countRow g (c.counts g)) a) :
    writtenWord (operandWrites (c.countFrame q) .count) a ∨ a=l.zeroAddr ∨
      c.external+c.supplied ≤ a ∧ a<c.external+c.supplied+l.gadgets*l.countWidth := by
  obtain ⟨g,hg⟩ := reads_ofFn _ _ _ read
  have gi := g.isLt
  change g.val<l.gadgets at gi
  have endG := Nat.mul_le_mul_right l.countWidth gi
  rw [Nat.succ_mul] at endG
  simp only [operandReads,Frame.countRow,Frame.countDigits,List.length_reverse,List.length_ofFn,
    List.mem_reverse,List.mem_ofFn,or_false,ReportCell.countFrame] at hg
  rcases hg with d|z|z|r|⟨p,⟨j,rfl⟩,rfl⟩
  · left
    apply descriptor_word _ .count
    · change q.descriptors ≤ a; omega
    · change a<q.descriptors+5*l.gadgets; omega
  · exact .inr (.inl z)
  · exact .inr (.inl z)
  · left
    apply reference_word _ .count
    · change q.refs ≤ a; omega
    · change a<q.refs+l.gadgets*l.countWidth; omega
  · right; right
    have ji := j.isLt
    change c.external+c.supplied ≤ c.external+c.supplied+g.val*l.countWidth+j.val ∧
      c.external+c.supplied+g.val*l.countWidth+j.val<c.external+c.supplied+l.gadgets*l.countWidth
    omega

private theorem unary_reads (l : ReportLayout) (b : ReportBundle) (q : LocalReportCursor) (a : ℕ)
    (read : operandReads q.descriptors (List.ofFn (b.operand q.toReportCursor q.external)) a) :
    writtenWord (b.writes l q) a ∨ q.external ≤ a ∧ a<q.external+b.useCount := by
  obtain ⟨i,h⟩ := reads_ofFn _ _ _ read
  have hi := i.isLt
  have hb : 0<b.header.copies := by
    by_contra! bad
    have z : b.header.copies=0 := by omega
    simp [ReportBundle.useCount,z] at hi
  have j : i.val/b.header.copies<b.positions.length := (Nat.div_lt_iff_lt_mul hb).mpr hi
  simp only [operandReads,ReportBundle.operand,unaryOperand,List.length_cons,List.length_nil,
    List.mem_singleton,exists_eq_left,or_false,Nat.zero_add] at h
  let f := b.frame l q.toReportCursor q.external
  have sub {x : ℕ} (e : writtenWord (operandWrites f .unary) x) : writtenWord (b.writes l q) x :=
    writtenWord_mem e fun _ hx => List.mem_append_right _ hx
  have src {x : ℕ} (lo : q.packed ≤ x) (hi : x<q.packed+1+3*b.positions.length) : writtenWord (b.writes l q) x :=
    ⟨⟨q.packed,fields b.positions⟩,List.mem_append_left _ List.mem_cons_self,lo,by simpa [fields_length,Nat.add_assoc] using hi⟩
  rcases h with d|p|p|r|e
  · left; apply sub; apply descriptor_word f .unary
    · change q.descriptors ≤ a; omega
    · change a<q.descriptors+5*b.useCount; omega
  · left; exact src (by omega) (by omega)
  · left; exact src (by omega) (by omega)
  · left; apply sub; apply reference_word f .unary
    · change q.refs ≤ a; omega
    · change a<q.refs+b.useCount; omega
  · right; change q.external+i.val=a at e; omega

private theorem use_reads (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor) (a : ℕ)
    (read : operandReads q.descriptors (bundleOperands bs q.toReportCursor q.external) a) :
    writtenWord (bundleWrites l bs q) a ∨ q.external ≤ a ∧ a<q.external+weightedCopies bs := by
  induction bs generalizing q with
  | nil => exact False.elim read
  | cons b bs ih =>
    rw [bundleOperands,reads_append] at read
    simp only [List.length_ofFn] at read
    have amount : weightedCopies (b::bs)=b.useCount+weightedCopies bs := rfl
    rw [amount]
    rcases read with h|h
    · rcases unary_reads l b q a h with h|h
      · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_left _ hx)
      · right; omega
    · rcases ih (q.advance b) h with h|h
      · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_right _ hx)
      · change q.external+b.useCount ≤ a ∧ a<q.external+b.useCount+weightedCopies bs at h
        right; omega

/-- Every indirect or descriptor word read for this owned cell was actually written by
its preparation, except the separately installed constant zero. -/
theorem ReportCell.reads_covered {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (a : ℕ)
    (read : operandReads q.descriptors (c.operands q) a) : writtenWord (c.writes q) a ∨ a=l.zeroAddr := by
  have fromBits (lo : c.external+c.supplied ≤ a) (hi : a<c.external+c.supplied+c.tailWidth) :
      writtenWord (c.writes q) a :=
    ⟨⟨c.external+c.supplied,c.bits.map Bool.toNat⟩,
      List.mem_append_right _ (by simp [finalWrites]),lo,by simpa [c.bits_length] using hi⟩
  rw [operands,reads_append] at read
  rcases read with h|h
  · rcases count_reads c q a h with h|h|h
    · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_left _ (List.mem_append_left _ hx))
    · exact .inr h
    · exact .inl (fromBits h.1 (by unfold tailWidth; omega))
  · simp only [List.length_ofFn] at h
    rcases use_reads l c.bundles (c.localStart q) a h with h|h
    · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_left _ (List.mem_append_right _ hx))
    · change c.external+c.supplied+l.gadgets*l.countWidth ≤ a ∧
        a<c.external+c.supplied+l.gadgets*l.countWidth+weightedCopies c.bundles at h
      exact .inl (fromBits (by omega) (by simpa [tailWidth,weightedCopies,Nat.add_assoc] using h.2))

/-- Concrete coverage for the entire native input stream, enabling preservation through
the separate typed-task windows and generated cube-ID output interval. -/
theorem cell_reads_covered {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (a : ℕ)
    (read : operandReads q.descriptors (cellOperands cs q) a) : writtenWord (cellWrites cs q) a ∨ a=l.zeroAddr := by
  induction cs generalizing q with
  | nil => exact False.elim read
  | cons c cs ih =>
    rw [cellOperands,reads_append] at read
    rcases read with h|h
    · rcases c.reads_covered q a h with h|h
      · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_left _ hx)
      · exact .inr h
    · rw [← c.after_descriptors] at h
      rcases ih (c.after q) h with h|h
      · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_right _ hx)
      · exact .inr h

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportOperandBounds
section
/-! # Arithmetic of every emitted count and shifted-use operand -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyMaterialize DiagonalTallyRAM DiagonalTallyOperandArray

private theorem bundle_digits_end (bs : List ReportBundle) (q : ReportCursor) (external : ℕ)
    (o : Operand) (mem : o∈bundleOperands bs q external) : o.digitsAddr+o.digits.length ≤ q.refs+weightedCopies bs := by
  induction bs generalizing q external with
  | nil => simp [bundleOperands] at mem
  | cons b bs ih =>
    rw [bundleOperands,List.mem_append] at mem
    change _ ≤ q.refs+(b.useCount+weightedCopies bs)
    rcases mem with first|rest
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp first
      change q.refs+i.val+1 ≤ q.refs+(b.useCount+weightedCopies bs)
      have hi := i.isLt
      omega
    · have later := ih (q.afterBundle b) (external+b.useCount) rest
      change _ ≤ q.refs+b.useCount+weightedCopies bs at later
      omega

/-- This bound includes the empty indirect digit array of a zero-width count. -/
theorem cell_digits_end {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (o : Operand) (mem : o∈cellOperands cs q) :
    o.digitsAddr+o.digits.length ≤ (cs.foldl (fun a c => c.after a) q).refs := by
  induction cs generalizing q with
  | nil => simp [cellOperands] at mem
  | cons c cs ih =>
    rw [cellOperands,List.mem_append] at mem
    dsimp only [List.foldl_cons]
    rcases mem with first|rest
    · obtain ⟨_,next,_⟩ := cell_after_fields c q
      obtain ⟨_,last,_⟩ := cells_fold_fields cs (c.after q)
      rw [ReportCell.operands,List.mem_append] at first
      rcases first with count|use
      · obtain ⟨g,rfl⟩ := List.mem_ofFn.mp count
        have gi := g.isLt
        change g.val<l.gadgets at gi
        have mult := Nat.mul_le_mul_right l.countWidth gi
        rw [Nat.succ_mul] at mult
        simp only [Frame.countRow,Frame.countDigits,List.length_reverse,List.length_ofFn,ReportCell.countFrame]
        omega
      · have h := bundle_digits_end _ _ _ _ use
        change _ ≤ q.refs+l.gadgets*l.countWidth+weightedCopies c.bundles at h
        omega
    · exact ih (c.after q) rest

private theorem read_member {o : Operand} (p : ℕ) (os : List Operand) (mem : o∈os) (a : ℕ)
    (indirect : a=o.offsetAddr ∨ a=o.placeAddr ∨ ∃ r∈o.digits,r.1=a) : operandReads p os a := by
  induction os generalizing p with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|hx
    · rcases indirect with h|h|h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (ih (p+5) hx)))))

/-- The actual reached words and terminal reference cursor suffice for the full physical
address bound, even when an individual reference range is empty. -/
theorem before_of_read_extent {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (limit : ℕ)
    (reads : ∀ a, operandReads q.descriptors (cellOperands cs q) a → a<limit)
    (refEnd : (cs.foldl (fun a c => c.after a) q).refs ≤ limit) :
    ∀ o∈cellOperands cs q,o.before limit := by
  intro o mem
  exact ⟨reads _ (read_member _ _ mem _ (.inl rfl)),reads _ (read_member _ _ mem _ (.inr (.inl rfl))),
    (cell_digits_end cs q o mem).trans refEnd,fun r hr => reads _ (read_member _ _ mem _ (.inr (.inr ⟨r,hr,rfl⟩)))⟩

private theorem bundle_fits (bs : List ReportBundle) (q : ReportCursor) (external w : ℕ)
    (source : ∀ b∈bs,∀ p∈b.positions,p.parameter<2^w ∧ p.place<w) :
    ∀ o∈bundleOperands bs q external,o.fits w := by
  induction bs generalizing q external with
  | nil => simp [bundleOperands]
  | cons b bs ih =>
    intro o mem
    rw [bundleOperands,List.mem_append] at mem
    rcases mem with first|rest
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp first
      have hi := source b List.mem_cons_self (b.source i) (List.getElem_mem ..)
      simp only [ReportBundle.operand,Operand.fits,unaryOperand_pair]
      refine ⟨hi.1,hi.2,?_⟩
      split
      · exact Nat.pow_lt_pow_right (by decide) hi.2
      · positivity
    · exact ih (q.afterBundle b) (external+b.useCount) (fun x hx => source x (.tail _ hx)) o rest

/-- The machine shift width and count width come from the actual one-copy records and
length controls. Each native increment fits even for an arbitrary guessed report stream. -/
theorem cell_fits {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (w : ℕ)
    (wpos : 0<w) (dim : l.parameters+l.gadgets ≤ 2^w) (width : l.countWidth ≤ w)
    (source : ∀ c∈cs,∀ b∈c.bundles,∀ p∈b.positions,p.parameter<2^w ∧ p.place<w) :
    ∀ o∈cellOperands cs q,o.fits w := by
  induction cs generalizing q with
  | nil => simp [cellOperands]
  | cons c cs ih =>
    intro o mem
    rw [cellOperands,List.mem_append] at mem
    rcases mem with first|rest
    · rw [ReportCell.operands,List.mem_append] at first
      rcases first with count|use
      · obtain ⟨g,rfl⟩ := List.mem_ofFn.mp count
        rw [Operand.fits,(c.countFrame q).count_pair g (c.counts g)]
        have gi := g.isLt
        change g.val<l.gadgets at gi
        change l.parameters+g.val<2^w ∧ 0<w ∧ VPVNP.TapeWord.value (List.ofFn (c.counts g))<2^w
        have h := VPVNP.TapeWord.value_lt (List.ofFn (c.counts g))
        rw [List.length_ofFn] at h
        exact ⟨by omega,wpos,h.trans_le (Nat.pow_le_pow_right (by decide) width)⟩
      · exact bundle_fits _ _ _ w (source c List.mem_cons_self) o use
    · exact ih (c.after q) (fun z hz => source z (.tail _ hz)) o rest

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDenseStagePayload
section
/-!
# Scalar multiplicities in a field-specialized dense crossing

The tag at a retained site is the child table at its reconstructed local
wires. Each new paid box contributes one scalar factor per selected copy,
exactly the population charged to that site's sewn payload. This bound
applies to every assignment of the local inputs of the actual tagged table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Shortening.SeedIntervals Packing PackedHistoryCircuit.Normalized
open scoped BigOperators Classical

variable {Param Gadget : Type*}

private theorem guarded_counter (ok : Prop) [Decidable ok] (g : Gadget) :
    (counters (if ok then (1 : Entry Param Gadget) else 0)).2 g ≤ 0 := by
  split <;> rfl

/-- Every copy contributes at most one occurrence of a fixed scalar
position, including when different addresses use the same position. -/
theorem gadget_product_count_le {n : ℕ} (position : Fin n → Gadget) (g : Gadget) :
    (counters (∏ i, gadget (Param := Param) (position i))).2 g ≤ n := by
  rw [counters_prod (fun i => gadget (Param := Param) (position i)) (fun _ => WithZero.coe_ne_zero),
    counters_passed,Finsupp.finsetSum_apply]
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℕ) := Finset.sum_le_sum fun i _ => by
      simp only [gadget,counters_passed,Finsupp.single_apply]
      split <;> omega
    _ = _ := by simp

/-- The two Boolean guard types have zero scalar count. Each paid tensor
box has count bounded by the number of occurrences of its selected term. -/
theorem profileTags_payloadBound {D m : ℕ} {E : Type*} [Field E] (e : PaidIdentity E D m)
    (position : e.Entry → Gadget) (j : ℕ) (p : Fin e.count → ℕ) (first : Fin D × Bool) :
    PayloadBound (profileTags (Param := Param) e position j p first) (bankUses e j p) := by
  intro v z x g
  rcases v with ⟨⟩ | u | ⟨a,v⟩
  · exact guarded_counter _ g
  · exact guarded_counter _ g
  · exact gadget_product_count_le (n := p a) _ g

namespace DenseReplay

variable {D m k d next exp : ℕ} [NeZero D] {I P B : Type} [Fintype I] [Fintype B]
    {bits : P → ℕ} {Team Param Gadget K E : Type} [Fintype Team] [Fintype Param] [Field K] [Field E]
    {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B next child) (input : ∀ i, Tracked Team Param Gadget exp (child i).pack.layout)
    (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

omit [Field K] in
/-- The unaltered old-site counter bound after parallel joining and
sorting all sparse cable IDs into the interval allocator's order. -/
theorem ordered_payloadBound (payload : ∀ i, (child i).pack.layout.Site → ℕ)
    (old : ∀ i, PayloadBound (input i).tags (payload i)) :
    PayloadBound (ordered s input).tags (fun v => payload v.1 v.2) := by
  have mergedBound : PayloadBound (merged input).tags (fun v => payload v.1 v.2) :=
    fun v _ _ g => old v.1 v.2 _ _ g
  exact mergedBound.stored (Storage.dense (raw child).layout s.slot)

set_option maxHeartbeats 600000 in
/-- For every histogram of the reference-field physical stage, each scalar
count in the actual specialized tagged output is bounded by its particular
retained payload or paid term-copy charge. Different entries may use the same scalar position. -/
theorem stageOutput_payloadBound (q : s.Index e) (payload : ∀ i, (child i).pack.layout.Site → ℕ)
    (old : ∀ i, PayloadBound (input i).tags (payload i)) :
    PayloadBound (stageOutput s input e y hy pos q).tags (s.resultPayload e q payload) := by
  have h := ordered_payloadBound s input payload old
  intro v z x g
  rcases v with v | ⟨a,v⟩
  · dsimp only [stageOutput,roundTags,seedTags,Network.sewTables,Network.cutTables,roundPieces,
      Network.bandTables,Stage.resultPayload,sewnPayload,Sum.elim_inl]
    exact h v _ _ g
  · dsimp only [stageOutput,roundTags,seedTags,Network.sewTables,seedInner,AddressPartition.parallelTables,
      Bundle.exposeTables,Stage.resultPayload,sewnPayload,Sum.elim_inr]
    apply (profileTags_payloadBound (e.specialize y hy) pos (s.matched a) (q a).val (0,false) v _ _ g).trans_eq
    rcases v with v | v | ⟨term,v⟩ <;> rfl

end DenseReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsSources
section
/-! # Physical sources of finite cell packets after report guessing and task placement

The supplied boundary bits arrive before the report pass. The report code appends
its guesses at the canonical offset. The typed task builder publishes the argument
row and preserves the combined bank, original geometry and zero supplement counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket RoutingISA.CellPacket.Supplement
open CellSparse CellSparse.Packet TeamRAM

variable {Site : Type} {w : ℕ}

/-- Physical readback of the whole argument's supplied bank, including the
boundary delivered before the guess pass and the subsequently appended bits. -/
theorem source_after_tasks (l : Layout) (b : TypedTaskBuilder.Layout) (early late : List Row)
    (r : Row) (supplied : List Bool) (initial after : Memory w)
    (published : readings after=b.published (image l (early++r::late) (readings initial)))
    (width : r.canonical=supplied.length) (incoming : CompactWrite.Source initial r.base supplied)
    (sep : r.Separated l) (apart : ∀ z ∈ late, ∀ a, ¬ r.Outside l a → z.Outside l a)
    (incomingApart : ∀ i < supplied.length, ∀ z ∈ early++r::late, z.Outside l (r.base+i))
    (taskApart : ∀ i < (supplied++r.bits).length, ¬ b.outputAt (r.base+i)) :
    CompactWrite.Source after r.base (supplied++r.bits) := by
  intro i hi
  change readings after (r.base+i)=_
  rw [published,Batch.task_published_outside _ _ _ (taskApart i hi)]
  by_cases left : i < supplied.length
  · rw [List.getElem_append_left left,image_outside _ _ _ (incomingApart i left)]
    exact incoming i left
  · have len : i-supplied.length < r.bits.length := by rw [List.length_append] at hi; omega
    have right : supplied.length ≤ i := by omega
    rw [List.getElem_append_right right]
    have get := (final_readback l early late r (readings initial) sep apart).2.2.2 ⟨i-supplied.length,len⟩
    simpa only [Row.start,width,Fin.getElem_fin,show r.base+supplied.length+(i-supplied.length)=r.base+i by omega] using get

/-- The true bit width and the two zero private sidecar counters survive
publication of the compact seven-word task directory. -/
theorem counters_after_tasks (l : Layout) (b : TypedTaskBuilder.Layout) (early late : List Row)
    (r : Row) (initial after : Memory w)
    (published : readings after=b.published (image l (early++r::late) (readings initial)))
    (sep : r.Separated l) (apart : ∀ z ∈ late, ∀ a, ¬ r.Outside l a → z.Outside l a)
    (taskApart : ∀ a ∈ [l.tails+r.number,l.counters+2*r.number,l.counters+2*r.number+1], ¬ b.outputAt a) :
    readings after (l.tails+r.number)=r.bits.length ∧ readings after (l.counters+2*r.number)=0 ∧
      readings after (l.counters+2*r.number+1)=0 := by
  have eq (a : ℕ) (h : a ∈ [l.tails+r.number,l.counters+2*r.number,l.counters+2*r.number+1]) :
      readings after a=image l (early++r::late) (readings initial) a := by
    rw [published,Batch.task_published_outside _ _ _ (taskApart _ h)]
  have h := final_readback l early late r (readings initial) sep apart
  exact ⟨(eq _ (by simp)).trans h.1,(eq _ (by simp)).trans h.2.1,(eq _ (by simp)).trans h.2.2.1⟩

/-- Static source words of this owned cell, excluding its subsequently guessed
bits, the runtime counter words, and the task builder's output row. -/
def staticAt (o : Batch.Owned Site) (controls i a : ℕ) : Prop :=
  (controls+4*i ≤ a ∧ a < controls+4*i+4) ∨ a=o.layout.tail+1 ∨ a=o.layout.tail+2 ∨
  (o.placed.descriptorBase ≤ a ∧ a < o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length) ∨
  (∃ c ∈ prefixChunks o.placed, c.base ≤ a ∧ a < c.endSource) ∨
  (o.geometry ≤ a ∧ a < o.geometry+(fieldList record o.placed.rows++fieldList vector o.placed.reports).length)

/-- Geometry controls, public record list and previously delivered private boxes
present before the report pass and the seven-word task producer. -/
structure Static (o : Batch.Owned Site) (controls i : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Four words selecting supplemental source, counter, merged count and report field count. -/
  controlsAt : WordsAt m (controls+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords]
  /-- Geometry word addressed by the initial tail descriptor. -/
  tailBase : m (o.layout.tail+1)=o.geometry
  /-- Word count of the public rows and field-report metadata. -/
  tailLength : m (o.layout.tail+2)=1+(o.placed.rows.flatMap record).length+o.layout.reportWords
  /-- Public descriptors for the original private and public source chunks. -/
  descriptors : WordsAt m o.placed.descriptorBase (CellPacket.descriptors (prefixChunks o.placed))
  /-- Actual length-delimited box and natural-word contents referenced by the descriptors. -/
  boxes : ∀ c ∈ prefixChunks o.placed, c.Stored m
  /-- Public immutable sparse record and bit-major report-address lists. -/
  geometry : WordsAt m o.geometry (fieldList record o.placed.rows++fieldList vector o.placed.reports)

/-- The preparer establishes the complete pre-splice source certificate for
one genuinely owned finite cell. The old geometry supplies only immutable
fields. The seven-word task row, zero counts and scalar bits are obtained
from the two native stages' physical memory images. -/
theorem initial_after_tasks (l : Layout) (b : TypedTaskBuilder.Layout) (early late : List Row)
    (r : Row) (o : Batch.Owned Site) (controls i : ℕ) (supplied : List Bool) (initial after : Memory w)
    (published : readings after=b.published (image l (early++r::late) (readings initial)))
    (room : b.Room (image l (early++r::late) (readings initial)) w)
    (rank : i < b.before (image l (early++r::late) (readings initial)) b.cells)
    (task : let mem := image l (early++r::late) (readings initial)
      b.row mem (TypedTaskBuilder.globalCell b mem i)=TypedTaskBuilder.parameters o.typed)
    (old : Static o controls i (readings initial)) (clear : ∀ a, staticAt o controls i a →
      (∀ z ∈ early++r::late, z.Outside l a) ∧ ¬ b.outputAt a)
    (empty : o.extra=[]) (counter : o.layout.counters=l.counters+2*r.number)
    (report : o.layout.reportWords=(fieldList vector o.placed.reports).length)
    (prefixEnd : o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length=o.layout.tail)
    (mergeRoom : Batch.Room o.cell w) (typedRoom : o.typed.callRow+2 < 2^w ∧ o.typed.cell.Room w)
    (separateCount : o.layout.merged < o.layout.tail ∨ o.layout.tail+12 ≤ o.layout.merged)
    (start : o.placed.externalBase=r.base) (external : o.placed.external=supplied++r.bits)
    (width : r.canonical=supplied.length) (incoming : CompactWrite.Source initial r.base supplied)
    (sep : r.Separated l) (apart : ∀ z ∈ late, ∀ a, ¬ r.Outside l a → z.Outside l a)
    (incomingApart : ∀ j < supplied.length, ∀ z ∈ early++r::late, z.Outside l (r.base+j))
    (bank : ∀ j < (supplied++r.bits).length, ¬ b.outputAt (r.base+j))
    (countersApart : ∀ a ∈ [l.tails+r.number,l.counters+2*r.number,l.counters+2*r.number+1], ¬ b.outputAt a) :
    Batch.Initial o b.tasks controls i after := by
  have keep (a : ℕ) (ha : staticAt o controls i a) : readings after a=readings initial a := by
    rw [published,Batch.task_published_outside _ _ _ (clear a ha).2,image_outside _ _ _ (clear a ha).1]
  have counts := counters_after_tasks l b early late r initial after published sep apart countersApart
  refine ⟨TypedTaskBuilder.stored_parameters b _ room after published rank o.typed task,?_,
    (keep _ (.inr (.inl rfl))).trans old.tailBase,(keep _ (.inr (.inr (.inl rfl)))).trans old.tailLength,
    by simpa [empty,counter] using counts.2.1,by simpa [empty,counter] using counts.2.2,
    report,prefixEnd,?_,mergeRoom,typedRoom,separateCount⟩
  · intro j
    rw [keep _ (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left j.isLt _⟩)]
    exact old.controlsAt j
  · refine ⟨?_,?_,?_,?_,?_⟩
    · intro j
      rw [keep _ (.inr (.inr (.inr (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left j.isLt _⟩))))]
      exact old.descriptors j
    · intro c hc
      exact (old.boxes c hc).congr (fun a lo hi => keep a (.inr (.inr (.inr (.inr (.inl ⟨c,hc,lo,hi⟩))))))
    · intro j
      rw [keep _ (.inr (.inr (.inr (.inr (.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left j.isLt _⟩)))))]
      exact old.geometry j
    · rw [empty]; intro j; exact Fin.elim0 j
    · rw [start,external]
      exact source_after_tasks l b early late r supplied initial after published width incoming sep apart incomingApart bank

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsParameters
section
/-! # The seven finite task parameters from the sorted geometry and real report image

Report preparation changes tail lengths and supplies new bits. Original ownership,
descriptor markers, supplied-bank addresses and canonical widths survive. Thus the
task producer sees the same owned ordinal as the six-word producer and the correct
external length in the actual seven-word initializer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open RoutingISA RoutingISA.CellPacket RoutingISA.CellPacket.Supplement TeamRAM

variable {Site : Type}

/-- All local ownership ranks remain valid after the native field report pass. -/
theorem before_after_reports (l : Layout) (b : TypedTaskBuilder.Layout) (rows : List Row) (m : ℕ → ℕ)
    (owners : ∀ c < b.cells, ∀ z ∈ rows, z.Outside l (b.banks+2*c)) {c : ℕ} (hc : c ≤ b.cells) :
    b.before (image l rows m) c=b.before m c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have own : b.owner (image l rows m) c=b.owner m c := image_outside l rows m (owners c (by omega))
    simp only [TypedTaskBuilder.Layout.before,own,ih (by omega)]

/-- The local six-word header and the subsequently produced seven-word task
refer to the same global cell, using the actual unchanged owner column. -/
theorem global_after_reports (l : Layout) (b : TypedTaskBuilder.Layout) (rows : List Row) (m : ℕ → ℕ)
    (owners : ∀ c < b.cells, ∀ z ∈ rows, z.Outside l (b.banks+2*c)) {i : ℕ} (rank : i < b.before m b.cells) :
    TypedTaskBuilder.globalCell b (image l rows m) i=TypedTaskBuilder.globalCell b m i := by
  let c := TypedTaskBuilder.globalCell b m i
  obtain ⟨size,own,position⟩ := TypedTaskBuilder.global_spec b m rank
  have same : b.owner (image l rows m) c=b.owner m c := image_outside l rows m (owners c size)
  have pos : b.before (image l rows m) c=i := (before_after_reports l b rows m owners size.le).trans position
  have result := TypedTaskBuilder.global_at b (image l rows m) size (same.trans own)
  change TypedTaskBuilder.globalCell b (image l rows m) (b.before (image l rows m) c)=c at result
  rwa [pos] at result

/-- The physical layout of one ordinary finite task before report preparation.
The sorted geometry reserves four descriptors for the supplemental splice. -/
structure TaskGeometry (b : TypedTaskBuilder.Layout) (r : Row) (o : Batch.Owned Site) (m : ℕ → ℕ) : Prop where
  /-- The descriptor range begins after its true sorted start marker. -/
  first : b.sorted+m (b.sorted+b.padded+r.number)+1=o.placed.descriptorBase
  /-- The exclusive stop marker includes the immutable prefix and four tail descriptors. -/
  past : b.sorted+m (b.sorted+b.padded+(b.stops+r.number))=o.placed.descriptorBase+3*((prefixChunks o.placed).length+4)
  /-- The physical delivered bank starts at the address emitted by the bank producer. -/
  bank : m (b.banks+2*r.number+1)=r.base
  /-- The external width emitted by the edge-offset scan counts the preexisting supplied bits. -/
  canonical : m (b.offsets+2*b.cables+r.number)=r.canonical
  /-- The placed task starts in that physical supplied bank. -/
  start : r.base=o.placed.externalBase
  /-- The reserved scratch arena of this global cell. -/
  scratch : b.scratch+b.scratchStride*r.number=o.placed.scratchBase
  /-- The retained private-burst arena of this global cell. -/
  burst : b.bursts+b.burstStride*r.number=o.placed.burstBase
  /-- Actual global three-word private-call row selected by the owned initializer. -/
  call : b.call r.number=o.callRow

/-- All seven words emitted after the real scalar report pass match the
argument of the supplemental initializer. The fourth word includes both
the canonical width and the true appended tail read from its updated bank. -/
theorem parameters_after_reports (l : Layout) (b : TypedTaskBuilder.Layout) (early late : List Row)
    (r : Row) (o : Batch.Owned Site) (supplied : List Bool) (m : ℕ → ℕ) {i : ℕ}
    (rank : i < b.before m b.cells) (number : TypedTaskBuilder.globalCell b m i=r.number)
    (owners : ∀ c < b.cells, ∀ z ∈ early++r::late, z.Outside l (b.banks+2*c))
    (geom : TaskGeometry b r o m) (tails : b.tails=l.tails) (width : r.canonical=supplied.length)
    (external : o.placed.external=supplied++r.bits) (sep : r.Separated l)
    (apart : ∀ z ∈ late, ∀ a, ¬ r.Outside l a → z.Outside l a)
    (stable : ∀ a ∈ [b.sorted+b.padded+r.number,b.sorted+b.padded+(b.stops+r.number),
        b.banks+2*r.number+1,b.offsets+2*b.cables+r.number], ∀ z ∈ early++r::late, z.Outside l a) :
    let mt := image l (early++r::late) m
    b.row mt (TypedTaskBuilder.globalCell b mt i)=TypedTaskBuilder.parameters o.typed := by
  intro mt
  rw [global_after_reports l b (early++r::late) m owners rank,number]
  have keep (a : ℕ) (h : a ∈ [b.sorted+b.padded+r.number,b.sorted+b.padded+(b.stops+r.number),
      b.banks+2*r.number+1,b.offsets+2*b.cables+r.number]) : mt a=m a := image_outside _ _ _ (stable _ h)
  have tail : mt (b.tails+r.number)=r.bits.length := tails ▸ (final_readback l early late r m sep apart).1
  have length : (o.typed.cell.chunks).length=(prefixChunks o.placed).length+4 := by
    simp [Batch.Owned.typed,Supplement.task,tailChunks]
  change [b.sorted+mt (b.sorted+b.padded+r.number)+1,b.sorted+mt (b.sorted+b.padded+(b.stops+r.number)),
    mt (b.banks+2*r.number+1),mt (b.offsets+2*b.cables+r.number)+mt (b.tails+r.number),
    b.scratch+b.scratchStride*r.number,b.bursts+b.burstStride*r.number,b.call r.number]=
    [o.placed.descriptorBase,o.placed.descriptorBase+3*o.typed.cell.chunks.length,o.placed.externalBase,
    o.placed.external.length,o.placed.scratchBase,o.placed.burstBase,o.callRow]
  rw [keep _ (by simp),keep _ (by simp),keep _ (by simp),keep _ (by simp),tail,length,geom.first,geom.past,
    geom.bank,geom.start,geom.canonical,width,external,List.length_append,geom.scratch,geom.burst,geom.call]

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsAllocation
section
/-! # Disjoint physical regions of the finite report preparer

Each owned global cell has one fixed-stride receiving bank, one tail width
and two supplement counters. These same allocated intervals supply all
chronological header reads, including when the field-report width is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open RoutingISA DiagonalTallyAllocation

/-- Actual frame pointers of the finite preparer in the public pre-task allocation. -/
def allocatedLayout (pre : BeforeTasks) (frame control scalars digits : ℕ) : Layout :=
  ⟨frame,control,pre.six,pre.counters,pre.tailWidths,scalars,digits⟩

/-- This row lies in the receive-bank reservation for its true global cell. -/
def Row.InBank (r : Row) (banks : CellBanks.Layout) : Prop :=
  r.number < banks.cells ∧ r.base=banks.bank r.number ∧ r.canonical+r.bits.length ≤ banks.stride

variable {pre : BeforeTasks} {banks : CellBanks.Layout} {frame control scalars digits : ℕ}
local notation "alloc" => allocatedLayout pre frame control scalars digits

private theorem prefixBounds (pre : BeforeTasks) :
    pre.tailWidths=pre.start ∧ pre.tailWidths+pre.bound.cells ≤ pre.counters ∧
    pre.counters+2*pre.bound.cells ≤ pre.four ∧ pre.four+4*pre.bound.cells=pre.six ∧
    pre.six+6*pre.bound.cells ≤ pre.limit := by
  simp only [BeforeTasks.tailWidths,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.four,
    BeforeTasks.merged,BeforeTasks.six,BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges]
  exact ⟨trivial,by omega,by omega,trivial,by omega⟩

private theorem bankEnd {r : Row} (hr : r.InBank banks) :
    r.start+r.bits.length ≤ banks.bankStart+banks.cells*banks.stride := by
  obtain ⟨num,base,len⟩ := hr
  have endBank := Nat.mul_le_mul_right banks.stride (show r.number+1 ≤ banks.cells by omega)
  simp only [Nat.add_mul,Nat.one_mul] at endBank
  simp only [Row.start,base,CellBanks.Layout.bank]
  omega

/-- The counter pair, width, and guessed bits of an actual row are separated
using the single receive-bank and pre-task partition endpoints. -/
theorem row_separated_le {r : Row} (hr : r.InBank banks) (cells : banks.cells ≤ pre.bound.cells)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start) : r.Separated alloc := by
  have hb := bankEnd hr
  have num := hr.1
  have ⟨ts,tc,cf,_,_⟩ := prefixBounds pre
  unfold Row.Separated
  simp only [allocatedLayout]
  refine ⟨⟨by omega,by omega⟩,?_⟩
  intro a h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h <;> right <;> omega

private theorem bankApart {r z : Row} (hr : r.InBank banks) (hz : z.InBank banks)
    (distinct : r.number ≠ z.number) : r.start+r.bits.length ≤ z.base ∨ z.start+z.bits.length ≤ r.base := by
  obtain ⟨_,rb,rf⟩ := hr
  obtain ⟨_,zb,zf⟩ := hz
  simp only [Row.start,rb,zb,CellBanks.Layout.bank]
  rcases lt_or_gt_of_ne distinct with h|h
  · have bound := Nat.mul_le_mul_right banks.stride (show r.number+1 ≤ z.number by omega)
    simp only [Nat.add_mul,Nat.one_mul] at bound
    left; omega
  · have bound := Nat.mul_le_mul_right banks.stride (show z.number+1 ≤ r.number by omega)
    simp only [Nat.add_mul,Nat.one_mul] at bound
    right; omega

/-- Specialization to an allocation of exactly the physical cell count. -/
theorem row_separated {r : Row} (hr : r.InBank banks) (cells : banks.cells=pre.bound.cells)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start) : r.Separated alloc :=
  row_separated_le hr cells.le bankBefore

/-- Distinct genuine global row numbers ensure that every write of one row
lies outside every write of the other, even for adjacent counter pairs. -/
theorem row_apart_le {r z : Row} (hr : r.InBank banks) (hz : z.InBank banks)
    (cells : banks.cells ≤ pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (distinct : r.number ≠ z.number) (a : ℕ) (ha : ¬ r.Outside alloc a) : z.Outside alloc a := by
  have rEnd := bankEnd hr
  have zEnd := bankEnd hz
  have rn := hr.1
  have zn := hz.1
  have ⟨ts,tc,cf,_,_⟩ := prefixBounds pre
  have adj := bankApart hr hz distinct
  unfold Row.Outside at ha ⊢
  simp only [allocatedLayout] at ha ⊢
  have rstart : r.base ≤ r.start := Nat.le_add_right ..
  have zstart : z.base ≤ z.start := Nat.le_add_right ..
  omega

/-- Specialization to an allocation of exactly the physical cell count. -/
theorem row_apart {r z : Row} (hr : r.InBank banks) (hz : z.InBank banks)
    (cells : banks.cells=pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (distinct : r.number ≠ z.number) (a : ℕ) (ha : ¬ r.Outside alloc a) : z.Outside alloc a :=
  row_apart_le hr hz cells.le bankBefore distinct a ha

/-- Previously delivered input bits survive all row stores, including the
new report bits for the same cell. -/
theorem supplied_outside_of_banks {r z : Row} (hr : r.InBank banks) (hz : z.InBank banks)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (same : r.number=z.number → r=z) {i : ℕ} (hi : i < r.canonical) : z.Outside alloc (r.base+i) := by
  have rend := bankEnd hr
  have zn := hz.1
  have ⟨ts,tc,_,_,_⟩ := prefixBounds pre
  by_cases eq : r.number=z.number
  · obtain rfl := same eq
    simp only [Row.Outside,allocatedLayout,Row.start] at *
    omega
  · have adj := bankApart hr hz eq
    simp only [Row.Outside,allocatedLayout,Row.start] at *
    omega

/-- Specialization to an allocation of exactly the physical cell count. -/
theorem supplied_outside {r z : Row} (hr : r.InBank banks) (hz : z.InBank banks)
    (cells : banks.cells=pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (same : r.number=z.number → r=z) {i : ℕ} (hi : i < r.canonical) : z.Outside alloc (r.base+i) := by
  have rend := bankEnd hr
  have zn := hz.1
  have ⟨ts,tc,_,_,_⟩ := prefixBounds pre
  by_cases eq : r.number=z.number
  · obtain rfl := same eq
    simp only [Row.Outside,allocatedLayout,Row.start] at *
    omega
  · have adj := bankApart hr hz eq
    simp only [Row.Outside,allocatedLayout,Row.start] at *
    omega

/-- The entire report and counter region precedes every word in the public
four- and six-word tables and all subsequent memory. -/
theorem beyond_four_outside_le {r : Row} (hr : r.InBank banks) (cells : banks.cells ≤ pre.bound.cells)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start) {a : ℕ} (after : pre.four ≤ a) :
    r.Outside alloc a := by
  have bound := bankEnd hr
  have num := hr.1
  have ⟨ts,tc,cf,_,_⟩ := prefixBounds pre
  simp only [Row.Outside,allocatedLayout]
  omega

/-- Specialization to an allocation of exactly the physical cell count. -/
theorem beyond_four_outside {r : Row} (hr : r.InBank banks) (cells : banks.cells=pre.bound.cells)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start) {a : ℕ} (after : pre.four ≤ a) :
    r.Outside alloc a :=
  beyond_four_outside_le hr cells.le bankBefore after

/-- Each occupied header and its counter and receive-bank addresses fit even
when the physical cells are a strict subset of the reserved public capacity. -/
theorem row_fits_of_allocation {w : ℕ} {r : Row} {i : ℕ} (hr : r.InBank banks)
    (cells : banks.cells ≤ pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (fit : pre.limit < 2^w) (rank : i < pre.bound.cells) (width : r.bits.length=scalars*digits) :
    r.Fits alloc w (pre.six+6*i) := by
  have rend := bankEnd hr
  have num := hr.1
  obtain ⟨ts,tc,cf,fs,stop⟩ := prefixBounds pre
  simp only [Row.Fits,allocatedLayout]
  exact ⟨by omega,by omega,by omega,by omega,width⟩

/-- Numeric row room and immutable actual headers suffice for the chronological
native inputs also when additional unused cells are reserved. -/
theorem inputs_allocated_le {w : ℕ} (rows : List Row) (m : ℕ → ℕ)
    (cells : banks.cells ≤ pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (fit : pre.limit < 2^w) (count : rows.length ≤ pre.bound.cells)
    (incoming : ∀ i : Fin rows.length, rows[i].InBank banks)
    (width : ∀ i : Fin rows.length, rows[i].bits.length=scalars*digits)
    (stored : ∀ i : Fin rows.length, rows[i].Stored (pre.six+6*i.val) m) :
    Inputs alloc w rows pre.six m := by
  apply inputs_from_stored _ _ _ _ _ stored
  · intro i
    exact row_fits_of_allocation (incoming i) cells bankBefore fit (i.isLt.trans_le count) (width i)
  · intro i j _ k
    apply beyond_four_outside_le (incoming i) cells bankBefore
    have h := (prefixBounds pre).2.2.2.1
    omega

/-- Numeric row room and immutable actual headers suffice for the entire
chronological native report input predicate. No pairwise read/write
separation condition on headers is needed. -/
theorem inputs_allocated {w : ℕ} (rows : List Row) (m : ℕ → ℕ)
    (cells : banks.cells=pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (fit : pre.limit < 2^w) (count : rows.length ≤ pre.bound.cells)
    (incoming : ∀ i : Fin rows.length, rows[i].InBank banks)
    (width : ∀ i : Fin rows.length, rows[i].bits.length=scalars*digits)
    (stored : ∀ i : Fin rows.length, rows[i].Stored (pre.six+6*i.val) m) :
    Inputs alloc w rows pre.six m :=
  inputs_allocated_le rows m cells.le bankBefore fit count incoming width stored

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorOwnedReportRows
section
/-! # Actual compact scalar-report rows of the native control publisher -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation

/-- The zero bit string fixes the public shape of one row. The report
interpreter fills these positions from its own chronological guesses. -/
noncomputable def controlRows (ctl : CellControlRows.Layout) (source : ℕ → ℕ) (scalars digits : ℕ) : List Row :=
  List.ofFn fun j : Fin (ctl.before source ctl.cells) =>
    let c := TypedTaskBuilder.globalCell ctl.toLayout source j.val
    ⟨c,source (ctl.banks+2*c+1),source (ctl.offsets+2*ctl.cables+c),List.replicate (scalars*digits) false⟩

variable {ctl : CellControlRows.Layout} {source : ℕ → ℕ} {scalars digits w : ℕ} {pre : BeforeTasks} {banks : CellBanks.Layout}
local notation "rows" => controlRows ctl source scalars digits

/-- Physical numbering, original receive base and canonical width at each
true compact index. The last three header fields remain in the same six-word row. -/
theorem controlRow_at (i : Fin (rows).length) :
    let c := TypedTaskBuilder.globalCell ctl.toLayout source i.val
    rows[i.val].number=c ∧ rows[i.val].base=source (ctl.banks+2*c+1) ∧
      rows[i.val].canonical=source (ctl.offsets+2*ctl.cables+c) ∧ rows[i.val].bits.length=scalars*digits := by
  simp only [controlRows,List.getElem_ofFn,List.length_replicate,and_self]

/-- Different compact ordinals name different globally owned cells. -/
theorem controlRow_injective : Function.Injective (fun i : Fin (rows).length => rows[i.val].number) := by
  intro i j eq
  have hi : i.val < ctl.before source ctl.cells := by simpa [controlRows] using i.isLt
  have hj : j.val < ctl.before source ctl.cells := by simpa [controlRows] using j.isLt
  change rows[i.val].number = rows[j.val].number at eq
  rw [(controlRow_at i).1,(controlRow_at j).1] at eq
  exact Fin.ext ((TypedTaskBuilder.global_spec ctl.toLayout source hi).2.2.symm.trans
    ((congrArg (ctl.before source) eq).trans (TypedTaskBuilder.global_spec ctl.toLayout source hj).2.2))

/-- All compact rows use the allocated bank of their actual global cell. -/
theorem controlRow_bank (cells : ctl.cells=banks.cells)
    (bases : ∀ c < ctl.cells, source (ctl.banks+2*c+1)=banks.bank c)
    (widths : ∀ c < ctl.cells, source (ctl.offsets+2*ctl.cables+c)+scalars*digits ≤ banks.stride)
    (i : Fin (rows).length) : rows[i.val].InBank banks := by
  have valid : i.val < ctl.before source ctl.cells := by simpa [controlRows] using i.isLt
  have c := (TypedTaskBuilder.global_spec ctl.toLayout source valid).1
  obtain ⟨number,base,canonical,length⟩ := controlRow_at i
  exact ⟨number ▸ cells ▸ c,base.trans ((bases _ c).trans (congrArg banks.bank number.symm)),
    by rw [canonical,length]; exact widths _ c⟩

/-- Complete report-start ABI at the output of the six-word controller. The
public allocation can reserve more cells than the actual directory contains. -/
theorem controlRows_start (pub : Arg → Word w) (m : Memory w)
    (same : readings m=ctl.published source) (ptr : (pub 0).val=ctl.frame)
    (six : ctl.six=pre.six) (room : ctl.Room w) (count : banks.cells ≤ pre.bound.cells)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start) (top : pre.limit < 2^w)
    (cells : ctl.cells=banks.cells) (bases : ∀ c < ctl.cells, source (ctl.banks+2*c+1)=banks.bank c)
    (widths : ∀ c < ctl.cells, source (ctl.offsets+2*ctl.cables+c)+scalars*digits ≤ banks.stride)
    (seed : (allocatedLayout pre ctl.frame ctl.control scalars digits).Seed (ctl.before source ctl.cells) (readings m))
    (control : ctl.control+27 < 2^w) :
    Start pub m (allocatedLayout pre ctl.frame ctl.control scalars digits) rows := by
  have len : (rows).length=ctl.before source ctl.cells := List.length_ofFn
  have bound : (rows).length ≤ ctl.cells := len ▸ ctl.toLayout.before_le source ctl.cells
  have fit := room.frame.1
  have endRows := room.result.2
  rw [six] at endRows
  have inBank := controlRow_bank cells bases widths
  refine ⟨ptr,len ▸ seed,by change ctl.frame+92 < 2^w; omega,control,by change pre.six+6*(rows).length < 2^w; omega,?_,?_,?_⟩
  · intro i
    have valid : i.val < ctl.before source ctl.cells := i.isLt.trans_eq len
    have stored := controller_header ctl source room valid (List.replicate (scalars*digits) false)
    change rows[i.val].Stored (pre.six+6*i.val) (readings m)
    simpa only [same,allocatedLayout,controlRows,List.getElem_ofFn,six] using stored
  · intro i
    exact row_fits_of_allocation (inBank i) count bankBefore top (i.isLt.trans_le ((bound.trans cells.le).trans count)) (controlRow_at i).2.2.2
  · intro i j _ k
    apply beyond_four_outside_le (inBank i) count bankBefore
    change pre.four ≤ pre.six+6*j.val+k.val
    have e : pre.four+4*pre.bound.cells=pre.six := rfl
    omega

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNativeDemandPacket
section
/-! # The signed physical packet for the numbered cell and cable directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal Diagonal.CellEntries BorderVNP.Cube Cube.Physical
open scoped Classical

variable {D C ne np r : ℕ} {P Team K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds)
    (cube : FixedCube K) (teams : Fin (r+1) ≃ Team) {d : ℕ} (hd : 0<d) {volume : ℝ} {cap : ℕ}

local notation "list" => rows N cell edge port dir old live gap
local notation "recv" => receiver N cell edge port dir old live gap bounds
local notation3 (prettyPrint := false) "cost" => fun i : Fin (list).length => (list)[i.val].width

/-- The selected packet uses physical sparse-cable order and the native ascending
cell scan. Its greedy scheduling sees exactly the certified delivery list. -/
noncomputable def packet
    (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1))) :
    PacketPlacement Team cube.pred d cube.b cube.h cube.copies N :=
  PacketPlacement.ofNativeMean teams cube.width N cell recv cost (cableOrder N cell edge)
    (List.finRange C) (List.nodup_finRange _) (by ext; simp) hd cube.block_pos budget

/-- Deterministic native team stored for every selector and every group
of the common signed packet, including groups with zero outgoing volume. -/
theorem packet_owner (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1)))
    (sel : Packet cube.pred d (blocksFor volume (cube.h*cube.b) (d^(cube.pred+1))) →
      Selector cube.pred cube.copies cube.h) (g : Fin d) :
    teams.symm ((packet N cell edge port dir old live gap bounds cube teams hd budget).team sel g) =
      greedyOwner r cube.b cube.width (meanPackedLabel N cell recv cost (List.finRange C) cube.pred d hd)
        recv cost sel g :=
  teams.symm_apply_apply _

/-- The physical scheduler writes the owner of the packet selected on this
same published geometry, for the actual passing length declaration. -/
theorem packet_owner_stored {l : GroupWeights.Layout} {tl : TeamNative.Layout}
    (teamOrder : Fin (tl.r+1) ≃ Team) (positive : 0<l.groups)
    (budget : PackedLabelBudget N cell recv cost volume cap (l.groups^(cube.pred+1)))
    (ids : Fin C ≃ Fin l.cells) {before after : ℕ → ℕ}
    (scheduled : GroupWeights.ScheduleResult l tl before after)
    (sel : Packet cube.pred l.groups (blocksFor volume (cube.h*cube.b) (l.groups^(cube.pred+1))) →
      Selector cube.pred cube.copies cube.h)
    {decl : LengthDeclaration cube.pred l.groups} (accepted : passesLengths cube.b cube.width sel decl)
    (image : GroupWeights.PhysicalImage l before (blocksFor volume (cube.h*cube.b) (l.groups^(cube.pred+1)))
      cube.b cube.copies cube.h decl (meanPackedLabel N cell recv cost (List.finRange C) cube.pred l.groups positive ∘ ids.symm)
      (ids ∘ recv) cost) (g : Fin l.groups) :
    after (tl.owners+g.val) =
      (teamOrder.symm ((packet N cell edge port dir old live gap bounds cube teamOrder positive budget).team sel g)).val :=
  PacketPlacement.ofNativeMean_owner_stored teamOrder cube.width N cell recv cost ids (cableOrder N cell edge)
    (List.finRange C) (List.nodup_finRange _) (by ext; simp) positive cube.block_pos budget scheduled sel accepted image g

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end
