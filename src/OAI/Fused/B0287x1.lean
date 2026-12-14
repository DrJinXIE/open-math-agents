-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0255x3
import OAI.Fused.B0267
import OAI.Fused.B0270x0

-- SOURCE OAI.Computability.BorderVNP.CellPacketSources
section
/-! # Public words and private one-copy site strings in a cell packet

The public shape lists local boxes by ordinal. The initial wiring, relative bit numbers
and row tables of an original site are encoded only in its delivered string. A private
length header delimits the payload within the common public reservation. Repetitions
refer to the ordinal through `Record.box` and do not duplicate the string.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Source

open BorderVNP.RoutingISA.CellPacket
open BorderVNP.RoutingISA.CellPacketEncode (packet)
open BorderVNP.CellMacro.Generator (records records_append)

private theorem frame_append (xs ys : List ℕ) : packet (xs ++ ys) = packet xs ++ packet ys := by
  simp only [packet, List.map_append, records_append]

/-- All relative wire numbers and tables in one original site, including the factor count. -/
def boxBody (fs : List Factor) : List Bool := packet (fieldList factor fs)

/-- A private site string begins with its true payload length in a fixed-width word.
Its tail is zero-filled to the public description width when read by `siteString`. -/
def siteData (width : ℕ) (fs : List Factor) : List Bool :=
  List.ofFn (fun i : Fin width => (boxBody fs).length.testBit i.val) ++ boxBody fs

/-- Original private string at the width reserved by the delivery directory. -/
def siteString {description : ℕ} (width : ℕ) (fs : List Factor) (b : Fin description) : Bool :=
  ((siteData width fs)[b.val]?).getD false

/-- Meaningful box bytes in the delivered reservation. A separate tally list may use
the rest of that reservation. -/
def Delivered {description : ℕ} (mem : ℕ → ℕ) (slot width : ℕ) (fs : List Factor) : Prop :=
  ∀ b : Fin description, b.val < (siteData width fs).length → mem (slot + b.val) = (siteString width fs b).toNat

/-- The native opaque chunk reads its header and unpadded body from the delivered site.
No public descriptor exposes the used length. -/
theorem box_stored {description : ℕ} (mem : ℕ → ℕ) (slot width : ℕ) (fs : List Factor)
    (sent : Delivered (description := description) mem slot width fs)
    (room : width + (boxBody fs).length ≤ description) (fits : (boxBody fs).length < 2^width) :
    (Chunk.box slot width (boxBody fs)).Stored mem := by
  refine ⟨fits, fun i => ?_, fun i => ?_⟩
  · have h := sent ⟨i.val,by have := i.isLt; omega⟩ (by simp [siteData]; have := i.isLt; omega)
    simpa [siteString,siteData,List.getElem?_append_left, i.isLt] using h
  · have h := sent ⟨width+i.val,by have := i.isLt; omega⟩ (by simp [siteData])
    simpa [siteString,siteData,List.getElem?_append_right, i.isLt,Nat.add_assoc] using h

/-- Public blocks include shape words, profile records and any fixed crossing boxes.
An original bottom box is named only by its private-delivery key. -/
inductive Part (Site : Type) where
  | publicWords (xs : List ℕ)
  | original (site : Site)

/-- Words specified by geometry, excluding the contents of original site boxes. -/
def Part.publicBuffer {Site : Type} : Part Site → List ℕ
  | .publicWords xs => xs
  | .original _ => []

/-- The expected encoded stream of a single part. -/
def Part.denote {Site : Type} (fs : Site → List Factor) : Part Site → List Bool
  | .publicWords xs => packet xs
  | .original j => boxBody (fs j)

/-- Native chunks in final stream order. Only public groups consume addresses from the
public word buffer. Every original box descriptor uses the common header width. -/
def chunks {Site : Type} (slot : Site → ℕ) (width : ℕ) (fs : Site → List Factor) :
    ℕ → List (Part Site) → List Chunk
  | _, [] => []
  | a, .publicWords xs :: ps => .words a xs :: chunks slot width fs (a + xs.length) ps
  | a, .original j :: ps => .box (slot j) width (boxBody (fs j)) :: chunks slot width fs a ps

/-- Changing arbitrary private wiring or table data does not alter any word of the
public descriptor array. -/
theorem descriptors_private {Site : Type} (slot : Site → ℕ) (width : ℕ)
    (fs gs : Site → List Factor) (parts : List (Part Site)) (base : ℕ) :
    descriptors (chunks slot width fs base parts) = descriptors (chunks slot width gs base parts) := by
  induction parts generalizing base with
  | nil => rfl
  | cons p ps ih => cases p <;> simp only [chunks, descriptors,List.flatMap_cons,Chunk.descriptor] at ih ⊢ <;> rw [ih]

/-- Each source meets the actual native reader's memory precondition. The required
inputs are a packed public word buffer and per-site delivery at its original slot. -/
theorem chunks_stored {Site : Type} {description : ℕ} (mem : ℕ → ℕ) (slot : Site → ℕ) (width : ℕ)
    (fs : Site → List Factor) (parts : List (Part Site)) (base : ℕ)
    (sent : ∀ j, Part.original j ∈ parts → Delivered (description := description) mem (slot j) width (fs j))
    (room : ∀ j, width + (boxBody (fs j)).length ≤ description)
    (fits : ∀ j, (boxBody (fs j)).length < 2^width)
    (pub : WordsAt mem base (parts.flatMap Part.publicBuffer)) :
    ∀ c ∈ chunks slot width fs base parts, c.Stored mem := by
  induction parts generalizing base with
  | nil => simp [chunks]
  | cons p ps ih =>
    intro c hc
    cases p with
    | publicWords xs =>
      change WordsAt mem base (xs ++ ps.flatMap Part.publicBuffer) at pub
      rcases List.mem_cons.mp hc with rfl | h
      · exact pub.left
      · exact ih _ (fun j hj => sent j (List.mem_cons_of_mem _ hj)) pub.right _ h
    | original j =>
      rcases List.mem_cons.mp hc with rfl | h
      · exact box_stored mem _ _ _ (sent j List.mem_cons_self) (room j) (fits j)
      · exact ih _ (fun k hk => sent k (List.mem_cons_of_mem _ hk)) pub _ h

private theorem chunks_bits {Site : Type} (slot : Site → ℕ) (width : ℕ)
    (fs : Site → List Factor) (parts : List (Part Site)) (base : ℕ) :
    (chunks slot width fs base parts).flatMap Chunk.bits = parts.flatMap (Part.denote fs) := by
  induction parts generalizing base with
  | nil => rfl
  | cons p ps ih => cases p <;> simp only [chunks,List.flatMap_cons,Chunk.bits,Part.denote,ih]

/-- A box ordinal denotes either a fixed public crossing box or an original site box. -/
abbrev Box (Site : Type) := List Factor ⊕ Site

/-- Resolve a box ordinal to its one-copy factors. -/
def factors {Site : Type} (fs : Site → List Factor) : Box Site → List Factor := Sum.elim id fs

/-- Public words for a fixed box, or one opaque slice for an original site. -/
def boxPart {Site : Type} : Box Site → Part Site
  | .inl fs => .publicWords (fieldList factor fs)
  | .inr j => .original j

/-- The cell's canonical ordered chunk schedule. Box IDs in `rows` refer to indices
in `boxes`, independently of the processor or source-slot numbering. -/
def plan {Site : Type} (privateWires : ℕ) (boxes : List (Box Site)) (rows : List Record)
    (reports : List (List ℕ)) : List (Part Site) :=
  .publicWords [privateWires,boxes.length] :: boxes.map boxPart ++
    [.publicWords (fieldList record rows ++ fieldList vector reports)]

private theorem box_parts {Site : Type} (fs : Site → List Factor) (boxes : List (Box Site)) :
    (boxes.map boxPart).flatMap (Part.denote fs) =
      packet ((boxes.map (factors fs)).flatMap (fieldList factor)) := by
  induction boxes with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [boxPart,factors,Part.denote,boxBody,frame_append,ih]

/-- The physical assembly yields exactly the bit input of `CellSparse.Packet`, including
private local relative indices, public repeat counts, and multiplicity-bit addresses. -/
theorem packet_bits {Site : Type} (slot : Site → ℕ) (width : ℕ)
    (fs : Site → List Factor) (privateWires : ℕ) (boxes : List (Box Site)) (rows : List Record)
    (reports : List (List ℕ)) (base : ℕ) :
    (chunks slot width fs base (plan privateWires boxes rows reports)).flatMap Chunk.bits =
      bits ⟨boxes.map (factors fs),rows,reports⟩ privateWires := by
  rw [chunks_bits]
  simp only [plan, List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
    Part.denote, box_parts, bits, words, List.cons_append, List.nil_append, List.length_map, fieldList]
  change packet [_,_] ++ (_ ++ _) = packet _
  simp only [← frame_append, List.cons_append, List.nil_append, List.append_assoc]

/-- Original private IDs in the schedule, in order. -/
def privateKeys {Site : Type} (parts : List (Part Site)) : List Site :=
  parts.filterMap fun | .original j => some j | .publicWords _ => none

/-- Each original site entry appears once per box ordinal regardless of how many rows
and copies refer to that ordinal. -/
theorem privateKeys_plan {Site : Type} (privateWires : ℕ) (boxes : List (Box Site))
    (rows : List Record) (reports : List (List ℕ)) :
    privateKeys (plan privateWires boxes rows reports) = boxes.filterMap Sum.getRight? := by
  simp only [privateKeys, plan, List.filterMap_cons, List.filterMap_append, List.filterMap_map,
    List.filterMap_nil, List.append_nil]
  congr 1
  funext b; cases b <;> rfl

/-- Public slot order assigns every original site of the cell one box ordinal. -/
def cellSites (entries : ℕ) (placed : ℕ → ℕ × ℕ) (cell : ℕ) : List (Fin entries) :=
  (List.finRange entries).filter fun j => decide ((placed j.val).1 = cell)

/-- The bottom bundles' site directory never requests a private site twice. -/
theorem privateKeys_once (entries : ℕ) (placed : ℕ → ℕ × ℕ) (cell privateWires : ℕ)
    (paid : List (List Factor)) (rows : List Record) (reports : List (List ℕ)) :
    (privateKeys (plan privateWires (paid.map Sum.inl ++ (cellSites entries placed cell).map Sum.inr)
      rows reports)).Nodup := by
  rw [privateKeys_plan]
  simp [List.filterMap_map, Function.comp_def, Sum.getRight?,cellSites]
  exact (List.nodup_finRange entries).filter _

/-- Sparse reader work charged to each public word block and once per original site.
The box term uses the padded description cap, independent of all repeat counts. -/
theorem chunks_work_le {Site : Type} (slot : Site → ℕ) (width description w : ℕ)
    (fs : Site → List Factor) (parts : List (Part Site)) (base : ℕ)
    (room : ∀ j, width + (boxBody (fs j)).length ≤ description) :
    ((chunks slot width fs base parts).map (Chunk.work w)).sum ≤
      (parts.map (fun | .publicWords xs => 60*(xs.length+1)*(w+1)
                      | .original _ => 60*(description+1))).sum := by
  induction parts generalizing base with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | publicWords xs => exact Nat.add_le_add_left (ih _) _
    | original j => exact Nat.add_le_add (Nat.mul_le_mul_left 60 (Nat.succ_le_succ (room j))) (ih _)

/-- A public cap on the original bodies gives a single common header and padded
description width, chosen independently of the private wiring. -/
theorem siteData_room (fs : List Factor) (cap : ℕ) (bounded : (boxBody fs).length ≤ cap) :
    (siteData cap.size fs).length ≤ cap.size + cap ∧ (boxBody fs).length < 2^cap.size := by
  exact ⟨by simpa [siteData] using bounded,bounded.trans_lt (Nat.lt_size_self cap)⟩

end CellSparse.Packet.Source

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySiteWords
section
/-! # Public site and cell words in their stable geometry order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (Box Part boxPart plan)

variable {C : ℕ} {S Orig : Type}

/-- Annotate each public word by its cell owner before stable geometry sorting. -/
def tag (c : Fin C) (xs : List ℕ) : List (Fin C × ℕ) := xs.map (Prod.mk c)

/-- Extract one cell's public words, preserving raw ordinal order. -/
def select (c : Fin C) (rows : List (Fin C × ℕ)) : List ℕ :=
  rows.filterMap fun r => if r.1 = c then some r.2 else none

@[simp] theorem select_append (c : Fin C) (xs ys : List (Fin C × ℕ)) :
    select c (xs++ys) = select c xs ++ select c ys := List.filterMap_append

@[simp] theorem select_tag (c a : Fin C) (xs : List ℕ) :
    select c (tag a xs) = if a=c then xs else [] := by
  induction xs with
  | nil => simp [select,tag]
  | cons x xs ih =>
    by_cases h : a=c <;> simp [select,tag,h] at ih ⊢

/-- One list of consecutive geometry words per site, assigned to its selected cell. -/
def siteRows (owner : S → Fin C) (emit : S → List ℕ) (sites : List S) : List (Fin C × ℕ) :=
  sites.flatMap fun s => tag (owner s) (emit s)

/-- Keep exactly the sites of this cell in their original order. -/
def owned (c : Fin C) (owner : S → Fin C) (sites : List S) := sites.filter fun s => decide (owner s = c)

/-- Filtering the native geometry source restricts the underlying site list. -/
theorem select_sites (c : Fin C) (owner : S → Fin C) (emit : S → List ℕ) (sites : List S) :
    select c (siteRows owner emit sites) = (owned c owner sites).flatMap emit := by
  induction sites with
  | nil => rfl
  | cons s sites ih =>
    change select c (tag (owner s) (emit s) ++ siteRows owner emit sites) = _
    rw [select_append,select_tag,ih]
    by_cases hs : owner s = c <;> simp [owned,hs]

/-- One public field sequence per geometric cell. -/
def cellRows (emit : Fin C → List ℕ) := siteRows id emit (List.finRange C)

private theorem filter_one (c : Fin C) (xs : List (Fin C)) (nodup : xs.Nodup) :
    owned c id xs = if c ∈ xs then [c] else [] := by
  induction xs with
  | nil => simp [owned]
  | cons a xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nodup
    have tail := ih rest
    simp only [owned,id_eq] at tail ⊢
    by_cases same : a=c
    · subst a; simp [tail,fresh]
    · simp [same,Ne.symm same,tail]

/-- The public section for a named cell occurs exactly once. -/
theorem select_cells (c : Fin C) (emit : Fin C → List ℕ) :
    select c (cellRows emit) = emit c := by
  rw [cellRows,select_sites,filter_one _ _ (List.nodup_finRange C)]
  simp

/-- A public known box contributes its factor count and compact factors. Opaque
original boxes contribute a private delivery descriptor and zero public words. -/
def boxWords (boxes : List (Box Orig)) : List ℕ :=
  (boxes.map boxPart).flatMap CellSparse.Packet.Source.Part.publicBuffer

private theorem boxWords_append (xs ys : List (Box Orig)) :
    boxWords (xs++ys) = boxWords xs ++ boxWords ys := by simp [boxWords]

private theorem boxWords_flatMap (box : S → List (Box Orig)) (xs : List S) :
    boxWords (xs.flatMap box) = xs.flatMap fun s => boxWords (box s) := by
  induction xs with
  | nil => rfl
  | cons s xs ih => simp only [List.flatMap_cons,boxWords_append,ih]

/-- The stable public streams are emitted by cell headers, original-site boxes,
cell row counts, original-site records and cell reports, in this order. -/
structure Directory (S Orig : Type) (C : ℕ) where
  /-- Original sites in the geometry source order. -/
  sites : List S
  /-- Current cell of each original site. -/
  owner : S → Fin C
  /-- Known public boxes and delivered opaque boxes at the site. -/
  boxes : S → List (Box Orig)
  /-- Compact public row records emitted by the site. -/
  rows : S → List Record
  /-- Private assignment bank length of each cell. -/
  privateWires : Fin C → ℕ
  /-- Multiplicity address vectors reported by each cell. -/
  reports : Fin C → List (List ℕ)

/-- Merged box ordinal list for the selected cell. -/
def Directory.cellBoxes (D : Directory S Orig C) (c : Fin C) :=
  (owned c D.owner D.sites).flatMap D.boxes

/-- Merged row list, in exactly the original geometry site order. -/
def Directory.cellRecords (D : Directory S Orig C) (c : Fin C) :=
  (owned c D.owner D.sites).flatMap D.rows

/-- Two scalar header words per cell. -/
def Directory.headers (D : Directory S Orig C) :=
  cellRows fun c => [D.privateWires c,(D.cellBoxes c).length]

/-- Public portion of the original box records. -/
def Directory.boxRows (D : Directory S Orig C) :=
  siteRows D.owner (fun s => boxWords (D.boxes s)) D.sites

/-- The leading count for each merged cell record list. -/
def Directory.counts (D : Directory S Orig C) :=
  cellRows fun c => [(D.cellRecords c).length]

/-- Actual per-site sparse row words, with no repeated merged-list count. -/
def Directory.recordRows (D : Directory S Orig C) :=
  siteRows D.owner (fun s => (D.rows s).flatMap record) D.sites

/-- Cell report count followed by the public report address vectors. -/
def Directory.reportRows (D : Directory S Orig C) :=
  cellRows fun c => fieldList vector (D.reports c)

/-- Public geometry word payload in fixed raw ordinal order. -/
def Directory.words (D : Directory S Orig C) :=
  D.headers ++ D.boxRows ++ D.counts ++ D.recordRows ++ D.reportRows

/-- Stable sorting by cell extracts exactly the natural-word input of the canonical
sparse packet, including its merged lengths, without any private site table. -/
theorem Directory.select_words (D : Directory S Orig C) (c : Fin C) :
    select c D.words = (plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c)
      (D.reports c)).flatMap CellSparse.Packet.Source.Part.publicBuffer := by
  simp only [Directory.words,Directory.headers,Directory.boxRows,Directory.counts,Directory.recordRows,
    Directory.reportRows,select_append,select_cells,select_sites,plan,List.flatMap_cons,List.flatMap_append,
    List.flatMap_nil,List.append_nil,CellSparse.Packet.Source.Part.publicBuffer]
  change [_,_] ++ _ ++ [_] ++ _ ++ _ = [_,_] ++ (boxWords _ ++ _)
  rw [Directory.cellBoxes,boxWords_flatMap]
  simp [Directory.cellRecords,List.flatMap_assoc,fieldList]

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketSourceSize
section
/-! # Word, bit and instruction budgets for a mixed public and private packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Source

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket

/-- Each scheduled part emits one chunk descriptor, regardless of its source length. -/
theorem chunks_length {Site : Type} (slot : Site → ℕ) (H : ℕ) (fs : Site → List Factor)
    (parts : List (Part Site)) (base : ℕ) :
    (chunks slot H fs base parts).length = parts.length := by
  induction parts generalizing base with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [chunks, ih]

/-- Public words are charged at their physical width. Every private body is charged
once to the width of the padded site description. -/
theorem chunks_bits_length_le {Site : Type} {w : ℕ} (m : Memory w) (slot : Site → ℕ)
    (H description : ℕ) (fs : Site → List Factor) (parts : List (Part Site)) (base : ℕ)
    (room : ∀ j, H + (boxBody (fs j)).length ≤ description)
    (pub : WordsAt (readings m) base (parts.flatMap Part.publicBuffer)) :
    ((chunks slot H fs base parts).flatMap Chunk.bits).length ≤
      (2*w+2)*(parts.flatMap Part.publicBuffer).length + description*(privateKeys parts).length := by
  induction parts generalizing base with
  | nil => simp [chunks, privateKeys]
  | cons p ps ih =>
    cases p with
    | publicWords xs =>
      change WordsAt (readings m) base (xs ++ ps.flatMap Part.publicBuffer) at pub
      have bounded (x : ℕ) (hx : x ∈ xs) : x < 2^w := by
        obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
        have h := pub.left ⟨i,hi⟩
        exact h.symm.trans_lt (m (base+i)).isLt
      have head := CellPacketEncode.packet_length_le xs bounded
      have tail := ih _ pub.right
      change (CellPacketEncode.packet xs ++
        (chunks slot H fs (base+xs.length) ps).flatMap Chunk.bits).length ≤
        (2*w+2)*(xs ++ ps.flatMap Part.publicBuffer).length + description*(privateKeys ps).length
      rw [List.length_append,List.length_append,Nat.mul_add,Nat.add_assoc]
      exact Nat.add_le_add (by simpa only [Nat.mul_comm] using head) tail
    | original j =>
      have tail := ih base pub
      change (boxBody (fs j) ++ (chunks slot H fs base ps).flatMap Chunk.bits).length ≤
        (2*w+2)*(ps.flatMap Part.publicBuffer).length + description*((privateKeys ps).length+1)
      rw [List.length_append,Nat.mul_add,Nat.mul_one]
      have head := room j
      omega

/-- Total reader work from the public word mass, the number of chunks and the
number of separately delivered private descriptions. -/
theorem chunks_work_total_le {Site : Type} (slot : Site → ℕ) (H description w : ℕ)
    (fs : Site → List Factor) (parts : List (Part Site)) (base : ℕ)
    (room : ∀ j, H + (boxBody (fs j)).length ≤ description) :
    ((chunks slot H fs base parts).map (Chunk.work w)).sum ≤
      60*((w+1)*((parts.flatMap Part.publicBuffer).length+parts.length) +
        (description+1)*(privateKeys parts).length) := by
  apply (chunks_work_le slot H description w fs parts base room).trans
  induction parts with
  | nil => simp [privateKeys]
  | cons p ps ih =>
    cases p with
    | publicWords xs =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,Part.publicBuffer,List.length_append,
        List.length_cons]
      change 60*(xs.length+1)*(w+1) + _ ≤
        60*((w+1)*(xs.length + (ps.flatMap Part.publicBuffer).length+(ps.length+1)) +
          (description+1)*(privateKeys ps).length)
      nlinarith only [ih]
    | original j =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,Part.publicBuffer,List.nil_append,
        List.length_cons]
      change 60*(description+1) + _ ≤
        60*((w+1)*((ps.flatMap Part.publicBuffer).length+(ps.length+1)) +
          (description+1)*((privateKeys ps).length+1))
      nlinarith only [ih,Nat.zero_le w]

end CellSparse.Packet.Source

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySiteOffsets
section
/-! # Stable source ordinals for the public parts of a sparse cell packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (Box boxPart)

variable {C : ℕ} {S Orig : Type}

/-- A source ordinal accompanied by its cell tag and count of preceding local words.
The inverse stable sorting permutation sends this ordinal to the corresponding offset
in the cell's compact word interval. -/
structure Position (raw : List (Fin C × ℕ)) (c : Fin C) (prior : ℕ) where
  /-- Global ordinal in the unsorted public stream. -/
  ordinal : Fin raw.length
  /-- The row is routed to the stated cell. -/
  owner : raw[ordinal.val].1 = c
  /-- Earlier words of this cell count its local offset. -/
  rank : (select c (raw.take ordinal.val)).length = prior

/-- A public chunk, with the first and last word of its local interval selected
by their original source ordinals. -/
structure Span (raw : List (Fin C × ℕ)) (c : Fin C) (prior size : ℕ) where
  /-- First word at local offset `prior`. -/
  first : Position raw c prior
  /-- Last word at local offset `prior+size-1`. -/
  last : Position raw c (prior+size-1)

/-- Index one word of a contiguous raw group. Its local index adds the count of
earlier words with the same cell tag. -/
def position {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post)
    (i : Fin xs.length) : Position raw c ((select c pre).length+i.val) := by
  subst raw
  have ht : (tag c xs).length = xs.length := by simp [tag]
  let k : Fin (pre++tag c xs++post).length := ⟨pre.length+i.val,by simp only [List.length_append,ht]; have := i.isLt; omega⟩
  refine ⟨k,?_,?_⟩
  · have bound : pre.length+i.val < (pre++tag c xs).length := by
      simp only [List.length_append,ht]; have := i.isLt; omega
    change (((pre++tag c xs)++post)[pre.length+i.val]'(by simp only [List.length_append,ht]; have := i.isLt; omega)).1 = c
    simp only [List.getElem_append_left bound,List.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    simp [tag]
  · have upper : pre.length+i.val ≤ (pre++tag c xs).length := by simp only [List.length_append,ht]; have := i.isLt; omega
    have eq : (pre++tag c xs++post).take (pre.length+i.val) = pre++tag c (xs.take i.val) := by
      rw [List.take_append_of_le_length upper,List.take_append]
      simp [tag]
    change (select c ((pre++tag c xs++post).take (pre.length+i.val))).length = _
    rw [eq,select_append,select_tag]
    simp

/-- The two stable source ordinals for any nonempty contiguous public group. -/
def span {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post)
    (nonempty : 0 < xs.length) : Span raw c (select c pre).length xs.length := by
  refine ⟨?_,?_⟩
  · simpa only [Nat.add_zero] using position c pre xs post split ⟨0,nonempty⟩
  · have eq : (select c pre).length+(xs.length-1) = (select c pre).length+xs.length-1 := by omega
    simpa only [eq] using position c pre xs post split ⟨xs.length-1,by omega⟩

/-- All site blocks preceding and following a selected original source index. -/
theorem siteRows_split (owner : S → Fin C) (emit : S → List ℕ) (ss : List S) (i : Fin ss.length) :
    siteRows owner emit ss = siteRows owner emit (ss.take i.val) ++
      tag (owner ss[i.val]) (emit ss[i.val]) ++ siteRows owner emit (ss.drop (i.val+1)) := by
  have h := congrArg (siteRows owner emit) (List.take_append_drop i.val ss)
  rw [List.drop_eq_getElem_cons i.isLt] at h
  simpa only [siteRows,List.flatMap_append,List.flatMap_cons,List.append_assoc] using h.symm

private theorem finRange_split (emit : Fin C → List ℕ) (c : Fin C) :
    cellRows emit = siteRows id emit ((List.finRange C).take c.val) ++ tag c (emit c) ++
      siteRows id emit ((List.finRange C).drop (c.val+1)) := by
  simpa [cellRows] using siteRows_split id emit (List.finRange C) ⟨c.val,by simp⟩

/-- Earlier scalar sections of other cells have zero contribution to this cell. -/
theorem cell_prefix_empty (emit : Fin C → List ℕ) (c : Fin C) :
    select c (siteRows id emit ((List.finRange C).take c.val)) = [] := by
  rw [select_sites]
  have eq : owned c id ((List.finRange C).take c.val) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp only [id_eq,decide_eq_true_eq]
    obtain ⟨j,hj,he⟩ := List.getElem_of_mem hx
    have less : j < c.val := by simpa [List.length_take,Nat.min_eq_left c.isLt.le] using hj
    have val : x.val = j := by rw [←he]; simp
    exact fun same => less.ne (val.symm.trans (congrArg Fin.val same))
  rw [eq]; rfl

/-- Positions of the two initial words, independent of all original box lengths. -/
def Directory.headerSpan (D : Directory S Orig C) (c : Fin C) : Span D.words c 0 2 := by
  let emit := fun a : Fin C => [D.privateWires a,(D.cellBoxes a).length]
  let pre := siteRows id emit ((List.finRange C).take c.val)
  let post := siteRows id emit ((List.finRange C).drop (c.val+1)) ++ D.boxRows ++ D.counts ++ D.recordRows ++ D.reportRows
  have split : D.words = pre++tag c (emit c)++post := by
    simp only [Directory.words,Directory.headers,finRange_split emit c,pre,post,emit,List.append_assoc]
  have empty : (select c pre).length = 0 := by rw [cell_prefix_empty]; rfl
  exact empty ▸ span c pre (emit c) post split (by simp [emit])

/-- The source ordinal of a known box is obtained by summing only the public words
of earlier source sites and earlier boxes of this site. Original opaque boxes emit zero
public words and are addressed directly at their delivery slot. -/
def Directory.boxSpan (D : Directory S Orig C) (i : Fin D.sites.length)
    (j : Fin (D.boxes D.sites[i.val]).length) (fs : List Factor)
    (publicBox : (D.boxes D.sites[i.val])[j.val] = Sum.inl fs) :
    let c := D.owner D.sites[i.val]
    let pre := D.headers ++ siteRows D.owner (fun s => boxWords (D.boxes s)) (D.sites.take i.val) ++
      tag c (boxWords ((D.boxes D.sites[i.val]).take j.val))
    Span D.words c (select c pre).length (fieldList factor fs).length := by
  intro c pre
  let boxes := D.boxes D.sites[i.val]
  let xs := fieldList factor fs
  let post := tag c (boxWords (boxes.drop (j.val+1))) ++
    siteRows D.owner (fun s => boxWords (D.boxes s)) (D.sites.drop (i.val+1)) ++ D.counts ++ D.recordRows ++ D.reportRows
  have bs : boxWords boxes = boxWords (boxes.take j.val) ++ xs ++ boxWords (boxes.drop (j.val+1)) := by
    conv_lhs => rw [←List.take_append_drop j.val boxes,List.drop_eq_getElem_cons j.isLt]
    rw [show boxes[j.val] = Sum.inl fs from publicBox]
    simp [boxWords,boxPart,CellSparse.Packet.Source.Part.publicBuffer,xs,boxes,List.append_assoc]
  have split : D.words = pre++tag c xs++post := by
    rw [Directory.words,Directory.boxRows,siteRows_split _ _ _ i,bs]
    simp [pre,post,tag,c,boxes,List.append_assoc]
  exact span c pre xs post split (by simp [xs,fieldList])

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI
end
