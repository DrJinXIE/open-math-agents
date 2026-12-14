-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0378x0
import OAI.Fused.B0384ba
import OAI.Fused.B0384a
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Fused.B0376x1
import OAI.Fused.B0374x0
import OAI.Fused.B0376x0
import OAI.Computability.BorderVNP.PackedNativeDemandLabels
import OAI.Fused.B0374x1

-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSparseInput
section
/-! # The prepared finite field evaluator on actual compressed cell arguments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.CompactMachine RoutingISA.TypedTaskBuilder
open RoutingISA.CellPacket RoutingISA.CellPacket.Supplement
open scoped Classical

variable {Site : Type} {F : Type*} [Fintype F]

/-- The local scalar packer reads the raw report suffix of the physical sparse
field. The signed validator restores the dense mathematical input by its true
global cell ordinal. -/
noncomputable def sparseInputs (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Supplement.Batch.Owned Site)
    (fields : ℕ → SparseExterior.Field) (digits : ℕ → ℕ)
    (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool) : Cells.Inputs F :=
  { inputs l raw owned (fun i => (fields (globalCell l raw i)).prefix) digits claims with
    cells := fun c => { TypedBatch.cellInput (owned (l.before raw c)).placed with external := (fields c).values } }

/-- The metadata retained across the sparse pass, including the actual tail
width at the original dense-bank header and the true call owner. -/
def SparseMetaOutside (l : TypedTaskBuilder.Layout) (sl : SparseExterior.Layout) (rows : ℕ → SparseExterior.Owned) : Prop :=
  ∀ j < sl.count,
    (∀ k < 112, (rows j).Outside sl j (l.frame+k)) ∧
    (∀ k < 8, (rows j).Outside sl j (l.control+k)) ∧
    (∀ k < l.cells, (rows j).Outside sl j (l.tails+k) ∧ (rows j).Outside sl j (l.call k))

/-- The real sparse pass publishes the typed row's encoded pointer and length.
The original scalar metadata and the protected patched descriptors suffice,
including when the logical supplied bank contains unoccupied positions. -/
theorem sparsePrepared {w n : ℕ} (pub : Arg → Word w) (m mt : Memory w)
    (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (src : ℕ → Supplement.Batch.Owned Site)
    (sl : SparseExterior.Layout) (os : ℕ → SparseExterior.Owned) (fields : ℕ → SparseExterior.Field)
    (digits : ℕ → ℕ) (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool)
    (ptr : (pub 0).val=l.frame) (frame : l.Fields (readings m)) (width : (m (l.frame+30)).val=w)
    (num : (m (l.frame+90)).val=l.before raw l.cells) (count : sl.count=l.before raw l.cells)
    (tasks : sl.tasks=l.tasks) (post : readings mt=SparseExterior.written sl os (readings m) sl.count)
    (safe : SparseExterior.Protected sl os (fun i => (src i).typed)) (apart : SparseMetaOutside l sl os)
    (room : l.Room raw w) (arena : l.Arenas raw w (fun i => (os i).typed sl (src i).typed))
    (control : l.SourceRange l.control 8) (tails : l.SourceRange l.tails l.cells)
    (header : ∀ i < sl.count, (src i).typed.Stored m sl.tasks i)
    (desc : ∀ i < sl.count, WordsAt (readings m) (src i).typed.cell.descriptorBase (descriptors (src i).typed.cell.chunks))
    (chunks : ∀ i < sl.count, ∀ c ∈ (src i).typed.cell.chunks, c.Stored (readings m))
    (owner : ∀ c < l.cells, (m (l.call c)).val=l.owner raw c)
    (call : ∀ i < sl.count, (src i).callRow=l.call (globalCell l raw i))
    (zero : ∀ i < sl.count, (src i).extra=[])
    (field : ∀ i < sl.count, (os i).field=fields (globalCell l raw i))
    (data : ∀ i < sl.count, (fields (globalCell l raw i)).tail=FiniteScalarRounds.stream F (claims i))
    (tail : ∀ i < sl.count, (m (l.tails+globalCell l raw i)).val=(FiniteScalarRounds.stream F (claims i)).length)
    (scalar : ∀ i < sl.count, 2*digits i*Fintype.card F < nativeClock n)
    (cap : ∀ i < sl.count, (((os i).typed sl (src i).typed).cell.burst w).length ≤ TeamScales.width n (1/2))
    (legal : ∀ i < sl.count, (src i).placed.directory.ProfileWidths ∧
      SparseExterior.clock w (src i).placed.directory (src i).placed.privateWires (os i).field ≤ n^25) :
    let rows := fun i => (os i).supplemental sl (src i)
    Cells.Prepared (sparseInputs l raw rows fields digits claims) pub mt n (.sparse fields) := by
  intro rows
  have keep (a : ℕ) (h : ∀ j < sl.count, (os j).Outside sl j a) : readings mt a=readings m a := by
    rw [post]; exact SparseExterior.written_preserve sl os (readings m) (i:=0) (Nat.zero_le _) _ (fun j _ hj => h j hj)
  have outer (j : ℕ) (hj : j<112) := keep (l.frame+j) (fun i hi => (apart i hi).1 j hj)
  have inner (j : ℕ) (hj : j<8) := keep (l.control+j) (fun i hi => (apart i hi).2.1 j hj)
  have live : l.Fields (readings mt) := by
    constructor
    · obtain ⟨a,b,c,d,e,f,g,h⟩ := frame.outer
      exact ⟨(outer 0 (by decide)).trans a,(outer 7 (by decide)).trans b,(outer 14 (by decide)).trans c,
        (outer 15 (by decide)).trans d,(outer 72 (by decide)).trans e,(outer 87 (by decide)).trans f,
        (outer 89 (by decide)).trans g,(outer 92 (by decide)).trans h⟩
    · obtain ⟨a,b,c,d,e,f,g,h⟩ := frame.header
      exact ⟨(inner 0 (by decide)).trans a,(inner 1 (by decide)).trans b,(inner 2 (by decide)).trans c,
        (inner 3 (by decide)).trans d,(inner 4 (by decide)).trans e,(inner 5 (by decide)).trans f,
        (inner 6 (by decide)).trans g,(inner 7 (by decide)).trans h⟩
  have dispatch : CellDispatch.Frame.ofMemory pub mt=⟨l.team,l.calls,l.cells⟩ := by
    unfold CellDispatch.Frame.ofMemory; rw [ptr]
    congr 1
    · exact live.outer.1
    · exact live.outer.2.2.1
    · exact live.outer.2.2.2.1
  have address (i : ℕ) : (CellDispatch.Frame.ofMemory pub mt).address i=l.call i := by
    rw [dispatch]; simp [CellDispatch.Frame.address,TypedTaskBuilder.Layout.call,Nat.mul_comm,Nat.add_comm]
  have rank (c : ℕ) (hc : c < (CellDispatch.Frame.ofMemory pub mt).count)
      (hm : (mt ((CellDispatch.Frame.ofMemory pub mt).address c)).val=(CellDispatch.Frame.ofMemory pub mt).team) :
      l.before raw c<sl.count ∧ globalCell l raw (l.before raw c)=c := by
    rw [address,dispatch] at hm
    rw [dispatch] at hc
    have chosen : l.owner raw c=l.team :=
      (owner c hc).symm.trans ((keep _ (fun j hj => ((apart j hj).2.2 c hc).2)).symm.trans hm)
    exact ⟨count ▸ l.before_strict raw hc chosen,global_at l raw hc chosen⟩
  have stored (i : ℕ) (hi : i<sl.count) := SparseExterior.stored_after sl os (fun j => (src j).typed) m mt post safe
    i hi (header i hi) (desc i hi) (chunks i hi)
  have owned (i : ℕ) (hi : i<l.before raw l.cells) : i<sl.count := count ▸ hi
  refine ⟨ptr,live,(outer 30 (by decide)).trans width,(outer 90 (by decide)).trans num,
    room,arena,control,tails,fun _ _ => rfl,?_,?_,?_,?_,fun _ _ => rfl,?_,?_,?_⟩
  · intro i hi
    exact tasks ▸ (stored i (owned i hi)).1
  · intro i hi
    exact (stored i (owned i hi)).2
  · intro i hi
    change (os i).field.bytes=(fields (globalCell l raw i)).prefix++FiniteScalarRounds.stream F (claims i)
    rw [field i (owned i hi),SparseExterior.Field.bytes_eq,data i (owned i hi)]
  · intro i hi
    have bound := (global_spec l raw hi).1
    exact (keep _ (fun j hj => ((apart j hj).2.2 _ bound).1)).trans (tail i (owned i hi))
  · intro i hi; exact scalar i (owned i hi)
  · refine ⟨?_,fun i hi => cap i (owned i hi)⟩
    intro c hc hm
    obtain ⟨hi,e⟩ := rank c hc hm
    let i := l.before raw c
    have index : i < l.before raw l.cells := count ▸ hi
    refine ⟨i,index,(call i hi).trans ((congrArg l.call e).trans (address c).symm),?_⟩
    change (Supplement.task (src i).layout ((os i).placed sl (src i).placed) (src i).geometry (src i).extra).payload =
      CellSparse.Packet.input (src i).placed.directory (src i).placed.privateWires (fields c).bytes
    rw [Supplement.payload_eq,zero i hi,List.append_nil]
    change CellSparse.Packet.input _ _ (os i).field.bytes=_
    rw [field i hi,e]
    rfl
  · intro c hc hm
    obtain ⟨hi,e⟩ := rank c hc hm
    let i := l.before raw c
    have valid := legal i hi
    rw [field i hi,e] at valid
    exact ⟨valid.1,valid.2,rfl⟩

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNativeDemandDestination
section
/-! # Both placement words at each original opaque descriptor or live field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Directory Directory.PrivateBank
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)

/-- Each real prefix computes the same opaque or live destination as the signed
history, including a key with no occupied transmitted bits. -/
theorem placed_destination {s d k w word : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (F : Fields s ne np C d k w σ) (x : σ → Bool) (head origin : ℕ) (before after : ℕ → ℕ)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (width : ∀ p, bits (live p) = dir.block)
    (img : Image F (siteID ∘ old) (portID ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin ne C dir.entries dir.description gap).Image before dir.entries after)
    (room : (privateLayout head origin ne C dir.entries dir.description gap).Fits word before) (z : dir.DestinationKey) :
    let t := destination N cell edgeID portID dir old live gap z
    dir.keyPlacement (ISA.placement after (bases origin ne C dir.entries).privatePairs)
      (ISA.placement after (bases origin ne C dir.entries).livePairs) z = (t.1.val,t.2) := by
  let run₀ := img.networkPlacement N cell aux siteID edgeID portID F net code fit dir old live width
    head origin gap before after run room
  cases z with
  | inl j => exact run₀.entry (.inl j)
  | inr j => exact run₀.entry (.inr j)

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNativeDemandBundleHeader
section
/-! # Header addresses at an original's attained native private placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal.ExternalSew CellAddresses CellAddressPhysical CellAddressCircuit BottomReports RoutingISA
open VPVNP.VerifierNetwork
open scoped Classical

variable {D C m n s d k w J : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (sid : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n) (dir : Directory.Layout)
    (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    {σ : Type} [Fintype σ] (F : Fields s m n C d k w σ) (x : σ → Bool)
    (net : Represents N cell aux sid edge port F x) (code : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)

include net code fit in
/-- The public geometry header uses the very receiving-bank and local work
offset of the original that occurs in the native demand directory. -/
theorem placed_bundle_header (head origin recv bank stride logicalWord : ℕ)
    (before placed after : ℕ → ℕ) (shape : Fin dir.entries → BundleSort.Shape)
    (width : ∀ p, bits (live p) = dir.block)
    (image : Image F (sid ∘ old) (port ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin m C dir.entries dir.description gap).Image before dir.entries placed)
    (room : (privateLayout head origin m C dir.entries dir.description gap).Fits logicalWord before)
    (keep : ∀ i : Fin dir.entries, let raw := (bases origin m C dir.entries).privatePairs
      after (raw+2*i.val)=placed (raw+2*i.val) ∧ after (raw+2*i.val+1)=placed (raw+2*i.val+1))
    (banks : ∀ c : Fin C, after (recv+2*c.val+1)=bank+c.val*stride) (j : Fin dir.entries) :
    let l := privateLayout head origin m C dir.entries dir.description gap
    let sh := shape j
    let slot := bank+(cell (old j)).val*stride+(destination N cell edge port dir old live gap (.inl j)).2
    let base := siteBase N cell (cell (old j)) sid aux ⟨old j,rfl⟩
    geometryHeader (Retains.id N) sid F (x:=x) l after recv old j sh.copies sh.fine sh.incoming sh.cap =
      sh.header slot base := by
  intro l sh slot base
  have placement := placed_destination N cell edge port dir old live gap aux sid F x head origin before placed
    net code fit width image run room (.inl j)
  let raw := (bases origin m C dir.entries).privatePairs
  have coords : (placed (raw+j.val*2),placed (raw+j.val*2+1))=
      ((cell (old j)).val,(destination N cell edge port dir old live gap (.inl j)).2) := placement
  rw [Nat.mul_comm j.val 2] at coords
  have hi : after (raw+2*j.val)=(cell (old j)).val := (keep j).1.trans (congrArg Prod.fst coords)
  have lo : after (raw+2*j.val+1)=(destination N cell edge port dir old live gap (.inl j)).2 :=
    (keep j).2.trans (congrArg Prod.snd coords)
  have address : (geometryHeader (Retains.id N) sid F (x:=x) l after recv old j sh.copies sh.fine sh.incoming sh.cap).siteSlot=slot := by
    change after (recv+2*after (raw+2*j.val)+1)+after (raw+2*j.val+1)=_
    rw [hi,lo,banks]
  have offset := geometry_base (Retains.id N) cell aux sid edge port F net fit l after recv old j
    sh.copies sh.fine sh.incoming sh.cap
  exact congrArg₂ sh.header address offset

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsPlacement
section
/-! # The true one-copy private placement supplies each allocated scanner site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA Packing.BottomReports Packing.BundleDirectory

/-- The site intervals follow from the actual slot writes of the private placement pass.
The original supplied count and fixed report gap precede the cumulative private string
volume of this cell, including descriptions with identical six-word headers. -/
theorem siteIntervals_of_placement {w : ℕ} {l : ReportLayout} (cs : List (ReportCell l))
    (place : PrivatePlacement.Layout) (before placed : ℕ → ℕ) (img : place.Image before place.entries placed)
    (fit : place.Fits w before) (receive stride : ℕ) {C : ℕ}
    (owner : Fin place.entries → Fin C) (src : Fin place.entries → ReportBundle)
    (owns : ∀ j, place.owner before j.val=(owner j).val)
    (grouped : ∀ c∈cs, c.bundles=(sourceRows owner c.number).map src)
    (physical : ∀ j, (src j).header.siteSlot =
      placed (receive+2*placed (place.raw+2*j.val)+1)+placed (place.raw+2*j.val+1))
    (banks : ∀ c∈cs, c.external=placed (receive+2*c.number+1) ∧ c.supplied=before (place.supplied+c.number))
    (tailGap : ∀ c∈cs, c.tailWidth ≤ place.gap)
    (volume : ∀ c∈cs, c.supplied+place.gap+placed (place.scratch+c.number) ≤ stride) :
    SiteIntervals cs place.desc stride := by
  intro c hc b hb
  rw [grouped c hc,List.mem_map] at hb
  obtain ⟨j,hj,rfl⟩ := hb
  have realOwner := (owns j).trans (mem_sourceRows.mp hj)
  have hn : c.number < place.cells := realOwner ▸ fit.owners j.val j.isLt
  have addr := physical j
  rw [img.owner_eq fit j.isLt,img.slots _ j.isLt,realOwner] at addr
  obtain ⟨bank,supplied⟩ := banks c hc
  rw [←bank,←supplied] at addr
  let cnt := fun i => PrivatePlacement.prefixCounts (place.owner before) place.desc i c.number
  have mono : Monotone cnt := monotone_nat_of_le_succ fun i => by
    simp [cnt,PrivatePlacement.prefixCounts,Finset.sum_range_succ]
  have succ : cnt (j.val+1)=cnt j.val+place.desc := by simp [cnt,PrivatePlacement.prefixCounts,Finset.sum_range_succ,realOwner]
  have bound := mono j.isLt
  rw [succ] at bound
  have total := img.counters c.number hn
  change placed (place.scratch+c.number)=cnt place.entries at total
  change (src j).header.siteSlot=c.external+(c.supplied+place.gap+cnt j.val) at addr
  have gap := tailGap c hc
  have endAddr := volume c hc
  omega

/-- A physical bottom bundle, including the padded grid's reportBundle, has the
native private-row arithmetic bounds from its actual original marked sources and
reserved one-copy lane capacity. -/
theorem physicalBundle_siteRoom (h : BundleHeader) (body original : List CellSparse.Factor) (bank : ℕ → Bool)
    (l : ReportLayout) (w description : ℕ)
    (bodyRoom : (CellSparse.Packet.Source.boxBody body).length ≤ l.bodyCap)
    (descriptionRoom : l.fieldWidth+l.bodyCap+(TallySidecar.bits l.fieldWidth (positions h.orig original)).length ≤ description)
    (values : TallySidecar.Fits l.fieldWidth (positions h.orig original))
    (capacity : count original ≤ h.cap) (endAddr : h.boxBase+(h.orig+h.cap)<2^w) :
    (physicalBundle h body original bank).SiteRoom l w description := by
  refine ⟨bodyRoom,descriptionRoom,values,?_,?_,?_⟩
  · simpa only [physicalBundle,positions_length] using capacity
  · simp only [physicalBundle,positions_length]
    omega
  · intro i hi
    change i < (positions h.orig original).length at hi
    have hcount : i<count original := (positions_length h.orig original) ▸ hi
    have entry := congrArg (fun xs : List ℕ => xs[i]?) (positions_ranks h.orig original)
    have hg : i < (List.range' h.orig (count original)).length := by simpa using hcount
    simp only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hg,Option.map_some,
      Option.some.injEq,List.getElem_range'] at entry
    simp only [ReportBundle.relative,physicalBundle,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,entry]
    omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCableOrderCast
section
/-! # Reindexing the padded sparse cable directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical

variable {D C ne ne' : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (he : ne=ne')

/-- Transporting the length of the ambient sparse cable table preserves
the order of the occupied crossing edges. -/
theorem cableOrder_cast :
    cableOrder N cell (edge.trans (finCongr he).toEmbedding) = cableOrder N cell edge := by
  subst ne'
  rfl

/-- On the transported table each live bit occupies its original directed
packet slot, including its ordinal within the cable. -/
theorem packedSlotEmbedding_cast_cables {n d : ℕ} (labels : Fin C → Label (n+1) d) (blocks bc : ℕ)
    (pack : ∀ u, load (cablePair (cableOrder N cell edge) (crossSrc N cell) (crossDst N cell) labels)
      (crossWidth N cell ∘ (cableOrder N cell edge).symm) u ≤ blocks*bc)
    (pack' : ∀ u, load (cablePair (cableOrder N cell (edge.trans (finCongr he).toEmbedding))
      (crossSrc N cell) (crossDst N cell) labels)
      (crossWidth N cell ∘ (cableOrder N cell (edge.trans (finCongr he).toEmbedding)).symm) u ≤ blocks*bc) :
    packedSlotEmbedding N cell (cableOrder N cell (edge.trans (finCongr he).toEmbedding)) labels blocks bc pack' =
      packedSlotEmbedding N cell (cableOrder N cell edge) labels blocks bc pack := by
  subst ne'
  rfl

variable [Fintype P] {np : ℕ} (port : P ↪ Fin np) (dir : Directory.Layout)
    (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    (bounds : dir.DestinationBounds)

/-- Every native destination key retains both its receiving cell and its
slab address under a transport of the padded cable count. -/
theorem destination_cast_cables :
    destination N cell (edge.trans (finCongr he).toEmbedding) port dir old live gap =
      destination N cell edge port dir old live gap := by
  subst ne'
  rfl

local notation3 (prettyPrint := false) "demand[" e "]" => rows N cell e port dir old live gap
local notation3 (prettyPrint := false) "labels[" e "," n "," d "," hd "]" =>
  meanPackedLabel N cell (receiver N cell e port dir old live gap bounds)
    (fun i : Fin (demand[e]).length => (demand[e])[i.val].width) (List.finRange C) n d hd

/-- The selected product labels use the genuine occupied demand widths and
receiver cells. Reindexing the padded cable interval fixes that entire choice. -/
theorem meanPackedLabel_cast_cables (n d : ℕ) (hd : 0<d) :
    labels[edge.trans (finCongr he).toEmbedding,n,d,hd] = labels[edge,n,d,hd] := by
  subst ne'
  rfl

local notation3 (prettyPrint := false) "ordered[" e "]" => cableOrder N cell e
local notation3 (prettyPrint := false) "bins[" e "," n "," d "," hd "]" =>
  cablePair (ordered[e]) (crossSrc N cell) (crossDst N cell) labels[e,n,d,hd]
local notation3 (prettyPrint := false) "castEdge" => edge.trans (finCongr he).toEmbedding

/-- The true demand labels on the transported table have the original
capacity and send every occupied bit to the prescribed target slot. -/
theorem existsOpenedSlot_cast_cables (n d : ℕ) (hd : 0 < d) (blocks bc : ℕ)
    (target : LiveBit N cell ↪ Slot n d blocks bc)
    (pack : ∀ j, load bins[edge,n,d,hd] (crossWidth N cell ∘ (ordered[edge]).symm) j ≤ blocks*bc)
    (same : packedSlotEmbedding N cell (ordered[edge]) labels[edge,n,d,hd] blocks bc pack = target) :
    ∃ pack' : ∀ j, load bins[castEdge,n,d,hd] (crossWidth N cell ∘ (ordered[castEdge]).symm) j ≤ blocks*bc,
      packedSlotEmbedding N cell (ordered[castEdge]) labels[castEdge,n,d,hd] blocks bc pack' = target := by
  subst ne'
  exact ⟨pack,same⟩

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFundedWriterCableIndex
section
/-! # Cable indices in the funded writer's native table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical

/-- Casting the entire cable-name table agrees with reindexing each named edge. -/
theorem fundedCableCast_eq {m m' : ℕ} {E : Type*} (same : m = m') (edges : E ↪ Fin m) :
    cast (congrArg (fun count => E ↪ Fin count) same) edges =
      edges.trans (finCongr same).toEmbedding := by
  subst m'
  rfl

/-- The edge in a reindexed cable rectangle has its original numerical name. -/
theorem fundedCableName_val {m m' : ℕ} {E : Type*} (same : m = m')
    (edges : E ↪ Fin m) (e : E) :
    ((edges.trans (finCongr same).toEmbedding) e).val = (edges e).val := rfl

/-- The native geometry, cell numbers, wire bound and routing image use the
same cells and ports when the planner reindexes the cable rows. -/
theorem fundedWriterCableIndex {D s m m' n C d k b J A : ℕ}
    {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ} {N : Network D P bits}
    {cell : N.Site → Fin C} {aux : N.Site → ℕ} {sites : N.Site ↪ Fin s}
    {edges : N.Edge ↪ Fin m} {ports : P ↪ Fin n} {F : Fields s m n C d k b σ}
    {x : σ → Bool} {old : Fin J → Fin s} {live : Fin A → Fin n} {origin : ℕ} {ram : ℕ → ℕ}
    (same : m = m') (net : Represents N cell aux sites edges ports F x)
    (ids : ∀ c, (F.cells c).val = c.val)
    (width : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^b)
    (image : Image F old live x origin ram) :
    let fields := cast (congrArg (fun count => Fields s count n C d k b σ) same) F
    Represents N cell aux sites (edges.trans (finCongr same).toEmbedding) ports fields x ∧
      (∀ c, (fields.cells c).val = c.val) ∧
      (∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^b) ∧
      Image fields old live x origin ram := by
  subst m'
  exact ⟨net, ids, width, image⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNativeDemandCableCast
section
/-! # Reindexing the private and live placement tables of native demands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing

variable {D C ne ne' np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (he : ne = ne') (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ)

/-- The entire native table of original descriptor placements, including its default
outside the declared entries, is invariant under reindexing the cable rectangle. -/
theorem privatePair_cast_cables :
    privatePair N cell (edge.trans (finCongr he).toEmbedding) port dir old live gap =
      privatePair N cell edge port dir old live gap := by
  subst ne'
  rfl

/-- The team-major live placement table has the same addresses at every index. -/
theorem livePair_cast_cables :
    livePair N cell (edge.trans (finCongr he).toEmbedding) port dir old live gap =
      livePair N cell edge port dir old live gap := by
  subst ne'
  rfl

/-- The original ordered list of seven-word demand rows, including the widths
that index later claims, survives the cable rectangle cast. -/
theorem rows_cast_cables :
    rows N cell (edge.trans (finCongr he).toEmbedding) port dir old live gap =
      rows N cell edge port dir old live gap := by
  subst ne'
  rfl

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleHeaderCableTransport
section
/-! # Transport of the sorted report headers to the allocated cable rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open CellAddressCircuit VPVNP.VerifierNetwork

variable {σ : Type*} [Fintype σ] {s m m' n C d k w J : ℕ}
    {F : Fields s m n C d k w σ}

/-- Reindexing the sparse cable rows preserves the full frame of original
report headers, including every operand supplied to the stable sorter. -/
theorem geometryHeaders_castCables (he : m = m') (old : Fin J → Fin s) (desc : ℕ)
    (cfg : Frame σ (Config C w)) (shape : Fin J → Shape) :
    geometryHeaders (F.castRect rfl he) old desc cfg shape = geometryHeaders F old desc cfg shape := by
  subst m'
  rfl

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI
end
