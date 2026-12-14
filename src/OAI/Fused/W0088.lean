-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0069
import OAI.Fused.B0312
import OAI.Fused.B0384a
import OAI.Computability.BorderVNP.CellPacketGeometryDescriptorInverse
import OAI.Fused.W0071
import OAI.Fused.W0062
import OAI.Computability.BorderVNP.PackedSelectedEpochOffset
import OAI.Computability.BorderVNP.PackedSelectedTreeWork
import OAI.Fused.B0330x0
import OAI.Fused.W0059
import OAI.Fused.B0321x1

-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryOutput
section
/-! # The physical output of the retained emitter gives the exact sorted network directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Crossing Shortening Packing Packing.Inherited FrozenTape VPVNP.VerifierNetwork ParseBatchSort
open CellSparse Packet LiveWords SiteWords Packing.BankPacket
open private branchDirectory runtimeArgs runtimeFields from OAI.Fused.W0069

/-- The two checked static marker capacities together with a real physical
forward permutation and its complete per-cell RAM image. -/
def Published {A O E : Type} {c : ℕ} (G : SiteWords.Directory A O c) (p d dest H : ℕ)
    (pointer : O → E) (arg : E → ℕ) (mem : ℕ → ℕ) : Prop :=
  ∃ hf : c+G.words.length+c≤2^p, ∃ hs : c+(CellPacketGeometry.Schema.coords (G.referenceRows pointer).length).length+c≤2^d,
  ∃ π : Equiv.Perm (Fin (2^p)), CellPacketGeometry.Schema.Buffers G hf hs dest H
    (fun i => ((G.referenceRows pointer).get i).2) (fun i => ((G.referenceRows pointer).get i).1) arg mem π

private theorem published {A O E : Type} {c : ℕ} {G : SiteWords.Directory A O c} {p d dest H : ℕ}
    (pointer : O → E) {arg : E → ℕ} {mem : ℕ → ℕ} {hf : c+G.words.length+c≤2^p}
    {hs : c+(CellPacketGeometry.Schema.coords (G.referenceRows pointer).length).length+c≤2^d} {π : Equiv.Perm (Fin (2^p))}
    (h : CellPacketGeometry.Schema.Buffers G hf hs dest H
      (fun i => ((G.referenceRows pointer).get i).2) (fun i => ((G.referenceRows pointer).get i).1) arg mem π) :
    Published G p d dest H pointer arg mem := ⟨hf,hs,π,h⟩

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]
variable (F : Feeds σ R B U V E a d t k w) (S : Schema R B) (L : Schema U V)
variable (boxes : Fin a → List (Source.Box Orig)) (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
variable (x : σ → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin n) (ports : P ↪ Fin p) (state : N.Site → Site)
local notation3 "T₀" => template S L boxes sh lh priv rep
local notation3 "args₀" => F.arguments x
local notation3 "hist₀" => F.history.eval x
local notation3 "bind₀" => F.binding.eval x
local notation3 "G₀" => directory S L boxes sh lh priv rep args₀ hist₀ bind₀ cells off box
local notation3 "fields₀" => fun (i : Fin (roster a S L).length) => scalarArgs (cap := cap) S L hist₀ bind₀ off box ((roster a S L).get i)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (keysFit : C+1<2^k)
variable (hs : ∀ r, S.width r≤w) (hl : ∀ u, L.width u≤w)
variable (baseOwner : Fin (roster a S L).length → Fin (C+1))
variable (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
variable (pad : (roster a S L).length < 2^q) (dest H : ℕ)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- One true joint geometry output supplies both ordered RAM buffers of every
cell. Source arithmetic and range validity are derived from physical field,
factor and network-record bounds; no per-slot sorted-data hypotheses enter. -/
theorem Feeds.buffers (fs : Orig → List Factor)
    (historical : S.Image hist₀ (sid.trans Fin.valEmbedding) state)
    (last : L.Section bind₀ (sid.trans Fin.valEmbedding) (FinalCell.binding N cell sid edges ports state))
    (resolved : ∀ i, (boxes i).map (Source.factors fs)=FinalCell.slots sid (fun v => (state v).boxes) i)
    (bitBase : ∀ v, off (sid v) = CellAddresses.siteBase N cell (cell v) sid (fun u => (state u).size) ⟨v,rfl⟩)
    (boxBase : ∀ v, box (sid v) = FinalCell.firstBox sid (fun i => (cells i).val) state v)
    (tc : ∀ i, value (fun j => F.table.eval x (i,.inl j))=(cells i).val)
    (ts : ∀ i b, value (fun j => F.table.eval x (i,.inr (b,j)))=(if b then box else off) i)
    (wide : 2^(T₀).recordDepth ≤ 2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+L.rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w)
    (reportRows : ∀ c, (rep c).length<2^w) (vectors : ∀ c r, r∈rep c → r.length<2^w)
    (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (cells i).val) N cell sid edges ports state
      c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : dest+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : H<2^w)
    (mem : ℕ → ℕ) (read : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth),
      mem (dest+i.val)=value (fun j => (F.ordered S L boxes sh lh priv rep hd ht room
        (Nat.lt_trans (Nat.lt_succ_self C) keysFit) hs hl baseOwner pointer pad dest H).eval x (.inl (i,j)))) :
    Published (G₀) (T₀).publicDepth (T₀).chunkDepth dest H pointer ((T₀).arguments args₀ fields₀) mem := by
  let croom : C<2^k := Nat.lt_trans (Nat.lt_succ_self C) keysFit
  let up := source (cap := cap) S L (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w)
    hd ht room croom hs hl
  let keys := anchors S L (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w) hd ht room
  let owner := cellOf S L hist₀ bind₀ cells
  let anch := anchor (a := a) S L hist₀ bind₀
  let input := F.frame.eval x
  obtain ⟨ha,hc,ea,ef⟩ := F.bus S L x cells off box sid state _ historical last hd ht room croom hs hl tc ts
  change runtimeArgs up input = args₀ at ea
  change runtimeFields up input = fields₀ at ef
  have linked : ∀ i, owner (anch i)=owner i := anchored S L hist₀ bind₀ cells
  have dEq : branchDirectory (T₀) up input owner anch = G₀ := by
    change ((T₀).directory owner _ _).regroup anch = _
    rw [ea,ef]
    rfl
  have cnt := cell_counts_fit S L boxes sh lh priv rep args₀ hist₀ bind₀ cells off box boxRoom rowRoom
  have fit z := rowPin_fits_final S L boxes sh lh priv rep args₀ hist₀ bind₀ cells off box N cell sid edges ports state fs
    historical last resolved bitBase boxBase hs hl capRoom three limit limitRoom bounds z
  have rfit (z : (T₀).RowPin) : ((tape ((T₀).format z.1))[z.2.val]).Fits w (runtimeFields up input z.1) :=
    by rw [ef]; exact fit z
  have literals := History.literal_fits S L boxes sh lh priv rep known reportRows vectors
  have outputs (i) : mem (dest+i.val) = value (fun j => ((T₀).orderedFrame up keys baseOwner pointer pad dest H).eval input (.inl (i,j))) :=
    (read i).trans (congrArg value (funext fun j => F.ordered_eval S L boxes sh lh priv rep hd ht room croom hs hl
      baseOwner pointer pad dest H x (.inl (i,j))))
  obtain ⟨π,out⟩ := (T₀).ordered_buffers up keys baseOwner pointer pad dest H input owner anch linked wide keysFit
    ha hc (fun c => dEq.symm ▸ (cnt c).1) (fun c => dEq.symm ▸ (cnt c).2) rfit literals
    sourceRoom descRoom header (by omega) mem outputs
  have image : Published (branchDirectory (T₀) up input owner anch) (T₀).publicDepth (T₀).chunkDepth dest H pointer
      ((T₀).arguments (runtimeArgs up input) (runtimeFields up input)) mem := published pointer out
  rw [dEq,ea,ef] at image
  exact image

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryPublishedCell
section
/-! # The native supplemental reader's inputs in every physically published sparse cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords RoutingISA.CellPacket
open VPVNP.BurstRAM RoutingISA

variable {a C p d dest H : ℕ} {O E : Type}
variable {G : SiteWords.Directory (Fin a) O C} {ptr : O → E} {arg : E → ℕ} {mem : ℕ → ℕ}

/-- Concrete prepass inputs. The merged descriptors occupy the prefix of the
cell range, followed by its four reserved triples. -/
structure CellMemory (P : Placed O) (geom exclusive : ℕ) (mem : ℕ → ℕ) : Prop where
  prefixDescriptors : WordsAt mem P.descriptorBase (descriptors (Supplement.prefixChunks P))
  prefixWords : WordsAt mem P.publicBase ((Supplement.prefixParts P).flatMap Part.publicBuffer)
  geometry : WordsAt mem geom (fieldList record P.rows++fieldList vector P.reports)
  count : mem geom = P.rows.length
  tail : WordsAt mem (P.descriptorBase+(descriptors (Supplement.prefixChunks P)).length)
    ([0,geom,1+(P.rows.flatMap record).length+(fieldList vector P.reports).length] ++ List.replicate 9 0)
  endAddress : exclusive = P.descriptorBase+(descriptors (Supplement.prefixChunks P)).length+12

private theorem chunkCount (slot : O → ℕ) (fs : O → List Factor) (xs : List (Source.Part O)) (base : ℕ) :
    (chunks slot H fs base xs).length=xs.length := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [chunks,ih]

/-- All cells share the same reconstructed source/descriptor buffers. Their
absolute addresses are the ranks loaded from the two real native marker columns. -/
theorem Published.cells (h : Published G p d dest H ptr arg mem) (slot : O → ℕ) (fs : O → List Factor)
    (address : ∀ i, arg (ptr i)=slot i) :
    ∃ hf : C+G.words.length+C≤2^p, ∃ hs : C+(Schema.coords (G.referenceRows ptr).length).length+C≤2^d,
    ∀ c : Fin C, ∀ ext scratch burst external,
      let words := sectionRange mem dest (Markers.start hf c) (Markers.stop hf c)
      let table := sectionRange mem (descriptorBank dest p) (Markers.start hs c) (Markers.stop hs c)
      let placed := G.placed c H slot fs words.1 table.1 ext scratch burst external
      let geom := words.1+((Supplement.prefixParts placed).flatMap Part.publicBuffer).length
      CellMemory placed geom (descriptorBank dest p+mem (descriptorBank dest p+(2^d+(Markers.stop hs c).val))) mem := by
  obtain ⟨hf,hs,π,buf⟩ := h
  refine ⟨hf,hs,fun c ext scratch burst external => ?_⟩
  intro words table placed geom
  have r := buf.reserved_split address fs c
  have packed := r.1
  rw [List.append_assoc] at packed
  have prefixRows := packed.left
  have tail := packed.right
  have source := (buf.publicWords c).2
  have parts : plan (G.privateWires c) (G.cellBoxes c) (G.cellRecords c) (G.reports c) =
      Schema.prefixParts G c ++ [.publicWords (fieldList record (G.cellRecords c)++fieldList vector (G.reports c))] := rfl
  rw [parts] at source
  simp only [List.flatMap_append,List.flatMap_singleton,Part.publicBuffer] at source
  refine ⟨prefixRows,source.left,source.right,r.2.1,tail,?_⟩
  have stop := (buf.descriptor_end c).2
  have len := (buf.reserved address fs c).1
  rw [parts,List.length_append,List.length_singleton] at len
  have prefixLen : (descriptors (Supplement.prefixChunks placed)).length=3*(Schema.prefixParts G c).length := by
    rw [descriptors_length,Supplement.prefixChunks,chunkCount]
    rfl
  change table.1+table.2 = _ at stop
  change table.2 = _ at len
  change _ = table.1+(descriptors (Supplement.prefixChunks placed)).length+12
  rw [←stop,prefixLen]; omega

/-- A bounded read of the retained geometry survives the subsequent input and
task initialization stores whenever those addresses have been preserved. -/
private theorem keep_words {m n : ℕ → ℕ} {a : ℕ} {xs : List ℕ} (h : WordsAt m a xs)
    (kept : ∀ i : Fin xs.length, n (a+i.val)=m (a+i.val)) : WordsAt n a xs :=
  fun i => (kept i).trans (h i)

/-- The whole reserved descriptor range, including its final twelve words,
survives the task-row writer. The caller's interval condition also protects
the prefix passed to the sparse private reader. -/
theorem CellMemory.tail_scalars {O : Type} {P : Placed O} {geom exclusive : ℕ} {m : ℕ → ℕ}
    (h : CellMemory P geom exclusive m) (next : ℕ → ℕ)
    (kept : ∀ a, P.descriptorBase ≤ a → a < exclusive → next a=m a) :
    let t := P.descriptorBase+(descriptors (Supplement.prefixChunks P)).length
    next (t+1)=geom ∧ next (t+2)=1+(P.rows.flatMap record).length+(fieldList vector P.reports).length := by
  intro t
  have endEq : exclusive=t+12 := h.endAddress
  have first := h.tail ⟨1,by simp⟩
  have second := h.tail ⟨2,by simp⟩
  have start : P.descriptorBase ≤ t := Nat.le_add_right ..
  exact ⟨(kept (t+1) (by omega) (by omega)).trans first,(kept (t+2) (by omega) (by omega)).trans second⟩

/-- Actual delivered one-copy bodies supply the private chunks of the native
reader after the transmission phase. The geometry preservation assumptions
concern only its two public subintervals and the original descriptor prefix. -/
theorem CellMemory.metadata {O : Type} {exclusive description : ℕ} {origin : ℕ → ℕ}
    (owned : Supplement.Batch.Owned O) (h : CellMemory owned.placed owned.geometry exclusive origin)
    {w : ℕ} (m : Memory w)
    (descKept : ∀ i : Fin (descriptors (Supplement.prefixChunks owned.placed)).length,
      readings m (owned.placed.descriptorBase+i.val)=origin (owned.placed.descriptorBase+i.val))
    (pubKept : ∀ i : Fin ((Supplement.prefixParts owned.placed).flatMap Part.publicBuffer).length,
      readings m (owned.placed.publicBase+i.val)=origin (owned.placed.publicBase+i.val))
    (geomKept : ∀ i : Fin (fieldList record owned.placed.rows++fieldList vector owned.placed.reports).length,
      readings m (owned.geometry+i.val)=origin (owned.geometry+i.val))
    (delivered : ∀ j, Part.original j∈Supplement.prefixParts owned.placed →
      Delivered (description := description) (readings m) (owned.placed.slot j) owned.placed.headerWidth (owned.placed.factors j))
    (room : ∀ j, owned.placed.headerWidth+(boxBody (owned.placed.factors j)).length ≤ description)
    (fits : ∀ j, (boxBody (owned.placed.factors j)).length<2^owned.placed.headerWidth)
    (newRows : WordsAt (readings m) owned.layout.supplement (owned.extra.flatMap record)) :
    Supplement.Batch.Original owned.metadata owned.layout owned.geometry owned.extra m := by
  apply Supplement.Batch.metadataOriginal
  · exact keep_words h.prefixDescriptors descKept
  · exact chunks_stored _ _ _ _ _ _ delivered room fits (keep_words h.prefixWords pubKept)
  · exact keep_words h.geometry geomKept
  · exact newRows

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryNativePlaces
section
/-! # Typed cell placements at the two marker ranges of the actual terminal emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords VPVNP.BurstRAM RoutingISA CellPacket

variable {a C p d dest H : ℕ} {O E : Type} (G : SiteWords.Directory (Fin a) O C) (ptr : O → E)
variable (hf : C+G.words.length+C≤2^p) (hs : C+(Schema.coords (G.referenceRows ptr).length).length+C≤2^d)
variable (mem : ℕ → ℕ) (slot : O → ℕ) (fs : O → List Factor)
variable (ext scratch burst : Fin C → ℕ) (external : Fin C → List Bool)

/-- The placement constructed from the true public and descriptor ranges of
the same terminal output. External and scratch arenas come from the native task table. -/
def atRanges (c : Fin C) : Placed O :=
  let pub := sectionRange mem dest (Markers.start hf c) (Markers.stop hf c)
  let tab := sectionRange mem (descriptorBank dest p) (Markers.start hs c) (Markers.stop hs c)
  G.placed c H slot fs pub.1 tab.1 (ext c) (scratch c) (burst c) (external c)

theorem atRanges_shape : TypedBatch.SourceShape
    (atRanges (dest := dest) (H := H) G ptr hf hs mem slot fs ext scratch burst external) G :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

/-- The same concrete placements provide the complete prepass metadata inputs
and source-shape fields used by dispatch and the signed cell observation. -/
theorem Published.places {arg : E → ℕ} (published : Published G p d dest H ptr arg mem)
    (address : ∀ j, arg (ptr j)=slot j) :
    ∃ hf : C+G.words.length+C≤2^p, ∃ hs : C+(Schema.coords (G.referenceRows ptr).length).length+C≤2^d,
      let places := atRanges (dest := dest) (H := H) G ptr hf hs mem slot fs ext scratch burst external
      TypedBatch.SourceShape places G ∧
      ∀ c, CellMemory (places c) ((places c).publicBase+((Supplement.prefixParts (places c)).flatMap Part.publicBuffer).length)
        (descriptorBank dest p+mem (descriptorBank dest p+(2^d+(Markers.stop hs c).val))) mem := by
  obtain ⟨f,s,cell⟩ := published.cells slot fs address
  exact ⟨f,s,atRanges_shape G ptr f s mem slot fs ext scratch burst external,
    fun c => cell c (ext c) (scratch c) (burst c) (external c)⟩

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryPhysicalRanks
section
/-! # Exclusive ends of physical descriptor sections in the native history packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited.FrozenTape VPVNP.VerifierNetwork ParseBatchSort CellSparse Packet LiveWords

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]
variable (F : Feeds σ R B U V E a d t k w) (S : Schema R B) (L : Schema U V)
    (boxes : Fin a → List (Source.Box Orig)) (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
    (hd : d≤q) (ht : t≤q) (room : a<2^q) (key : C<2^k)
    (hs : ∀ r, S.width r≤w) (hl : ∀ u, L.width u≤w)
    (baseOwner : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
    (pad : (roster a S L).length<2^q) (dest H : ℕ) (x : σ → Bool) (mem : ℕ → ℕ)
local notation3 (prettyPrint := false) "T₀" => template S L boxes sh lh priv rep
local notation3 (prettyPrint := false) "emit" => F.ordered S L boxes sh lh priv rep hd ht room key hs hl baseOwner pointer pad dest H

set_option maxHeartbeats 800000 in
/-- Every rank word of the *second* physical sort identifies a real
descriptor position. In particular the last, exclusive rank of a real
cell's operand sequence is strictly below the next reserved native array. -/
theorem Feeds.descriptor_room (wide : 2^(T₀).chunkDepth≤2^w) (upper : ℕ)
    (gap : descriptorBank dest (T₀).publicDepth+2^(T₀).chunkDepth ≤ upper)
    (read : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth), mem (dest+i.val) =
      value (fun j => (emit).eval x (.inl (i,j)))) :
    ∀ i : Fin (2^(T₀).chunkDepth), let base := descriptorBank dest (T₀).publicDepth
      mem (base+(2^(T₀).chunkDepth+i.val)) < 2^(T₀).chunkDepth ∧
      base+mem (base+(2^(T₀).chunkDepth+i.val)) < upper := by
  let up := source (cap := cap) S L (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w)
    hd ht room key hs hl
  let anchors₀ := anchors S L (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w) hd ht room
  have output (i : Fin (Total (T₀).publicDepth (T₀).chunkDepth)) : mem (dest+i.val)=value (fun j =>
      ((T₀).orderedFrame up anchors₀ baseOwner pointer pad dest H).eval (F.frame.eval x) (.inl (i,j))) :=
    (read i).trans (congrArg value (funext fun j => F.ordered_eval S L boxes sh lh priv rep hd ht room key hs hl
      baseOwner pointer pad dest H x (.inl (i,j))))
  obtain ⟨π,rank⟩ := descriptorInverse_of_output _ _ (F.frame.eval x) dest mem wide output
  intro i base
  have got : mem (base+(2^(T₀).chunkDepth+i.val)) < 2^(T₀).chunkDepth := by
    rw [← Nat.add_assoc]
    exact (rank i).trans_lt (π.symm i).isLt
  exact ⟨got,(Nat.add_lt_add_left got base).trans_le gap⟩

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEnrichedPathFrames
section
/-! # Selecting the actual frame family of a prepared shortening path

The finite source path fixes its denominators, decoding cutoffs and a common
cost coefficient and exponent. Once the scheduled public rectangles and word
width satisfy their arithmetic ranges, each stage has one named frame. The
frame is selected before any child assignment or histogram word is given.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Hecke Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicDenseReceipt Shortening.PublicParallel
open Shortening.PreparedBins Shortening.StaticRows BankCircuit NamedKernel
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m b : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {h H ν : ℝ} (p : SourcePath b e h H ν)

/-- The seed directory at a scheduled node contains all absolute tile and
relative bin pairs. -/
noncomputable def stageSeeds (last high : ℕ) (i : Fin b) : ℕ :=
  Fintype.card (Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)))

/-- The public depth and integer range conditions of one scheduled physical
node, including the exact next rectangle allocated for its full seed list. -/
structure NodeRange (last high k : ℕ) (V E : ℕ → ℕ) (W : Fin b → ℕ) (w : ℕ)
    (i : Fin b) (den cut : ℕ) : Prop where
  /-- The positive auxiliary depth used by the prepared motion. -/
  depth : ∃ d, 1 ≤ d ∧ p.asPath.depth last high (i.val+1)+1 = d+2*(p.pattern i).word
  /-- The input pack meets the geometric floor of its preparation. -/
  floor : (p.pattern i).floor ≤ p.asPath.depth last high (i.val+1)
  /-- The deep input address meets the decoder cutoff. -/
  cutoff : cut ≤ p.asPath.depth last high i.val+1
  /-- Site identifiers of the saved successor. -/
  sites : V (i.val+1) = siteCapacity e (k*V i.val) (p.stageSeeds last high i)
  /-- Cable identifiers of the saved successor. -/
  cables : E (i.val+1) = edgeCapacity e (k*E i.val) (p.stageSeeds last high i)
  /-- The finite candidate denominator, input width and selector score fit. -/
  counts : den < 2^w ∧ k*W i < 2^w ∧
    packRunWidth (Fintype.card (Cube D → Deck (p.asPath.depth last high (i.val+1)+1))) den k (W i) ≤ w
  /-- Both public rectangles, the seed list and the multiplied cable population fit. -/
  pointers : k*V i.val ≤ 2^w ∧ p.stageSeeds last high i ≤ 2^w ∧ V (i.val+1) ≤ 2^w ∧ E (i.val+1) ≤ 2^w ∧
    Nat.clog 2 (DirectoryCircuit.widthMultiplier e*(k*W i)+1) ≤ w

/-- The envelope used for one complete node, including the child validity
conjunction and all guessed histogram words. -/
noncomputable def nodeRows (last high k : ℕ) (V E : ℕ → ℕ) (i : Fin b) : ℕ :=
  k*V i.val + 2*(k*E i.val) +
    k*(Fintype.card (Cube D → Deck (p.asPath.depth last high (i.val+1)+1))+1) + p.stageSeeds last high i+1

/-- Compile every stage of a finite source path once on its named public pins.
All compiler thresholds precede the varying cover level and the actual table
capacities. Each compiled frame has both the measured source semantics and
the common polylogarithmic gate-and-word envelope. -/
theorem pathNode_frames (hm : 0 < m) :
    ∃ (den cut : Fin b → ℕ) (A z : ℕ), (∀ i, 0 < den i) ∧
      ∀ {P : Type} {bits : P → ℕ} (last high k : ℕ) (hk : 0 < k)
        (V E : ℕ → ℕ) (W : Fin b → ℕ) (w : ℕ),
        (∀ i, p.NodeRange last high k V E W w i (den i) (cut i)) →
        ∃ nodes : ∀ i : Fin b, p.Node last high V E w k i,
          (∀ i, SourceTemplate.NodeRun.{u,v} (P := Port k P i.val) (bits := width bits k i.val)
            (p.pattern i) (p.stepDepth last high i) hk (p.catalog (i.val+1)) (W i) (nodes i)) ∧
          ∀ i T, k*V i.val ≤ T → k*E i.val ≤ T → w ≤ Nat.clog 2 (T+1) →
            let vol := Fintype.card (Cube D → Deck (p.asPath.depth last high (i.val+1)+1))
            (nodes i).size + (2*k+4) + Fintype.card (Words (Seed (p.pattern i).bins
              (p.asPath.depth last high (i.val+1))) e.count w) ≤
              p.nodeRows last high k V E i * A * (Nat.clog 2 (T+vol+2)+1)^z := by
  choose den cut C e' hden make using fun i : Fin b => SourceTemplate.scheduledNode_envelope.{u,v} (p.pattern i) hm
  let A := Finset.univ.sup C
  let z := Finset.univ.sup e'
  refine ⟨den,cut,A,z,hden,?_⟩
  intro P bits last high k hk V E W w ranges
  let level := p.asPath.depth last high
  have one (i : Fin b) : ∃ f : p.Node last high V E w k i,
      SourceTemplate.NodeRun.{u,v} (P := Port k P i.val) (bits := width bits k i.val)
        (p.pattern i) (p.stepDepth last high i) hk (p.catalog (i.val+1)) (W i) f ∧
      ∀ T, k*V i.val ≤ T → k*E i.val ≤ T → w ≤ Nat.clog 2 (T+1) →
        let vol := Fintype.card (Cube D → Deck (level (i.val+1)+1))
        f.size+(2*k+4)+Fintype.card (Words (Seed (p.pattern i).bins (level (i.val+1))) e.count w) ≤
          p.nodeRows last high k V E i*A*(Nat.clog 2 (T+vol+2)+1)^z := by
    have r := ranges i
    obtain ⟨d,hd,hl⟩ := r.depth
    let seed := (seedLevel (A := (p.pattern i).bins.Bin) hl).symm.trans
      (Fintype.equivFin (Seed (p.pattern i).bins (level (i.val+1))))
    obtain ⟨dencap,total,score⟩ := r.counts
    obtain ⟨sites,seedcap,outSites,outEdges,charge⟩ := r.pointers
    obtain ⟨f,hcost,hsem⟩ := make i (P := Port k P i.val) (bits := width bits k i.val)
      (level i.val) (level (i.val+1)) d k (p.stepDepth last high i) r.floor hd hl hk r.cutoff
      (V i.val) (E i.val) (V (i.val+1)) (E (i.val+1)) (p.stageSeeds last high i) (W i) w
      (p.catalog (i.val+1)) (p.next i) r.sites r.cables seed dencap total score sites seedcap outSites outEdges charge
    refine ⟨f,hsem,?_⟩
    intro T hV hE hw vol
    have hc : C i ≤ A := Finset.le_sup (Finset.mem_univ i)
    have he : e' i ≤ z := Finset.le_sup (Finset.mem_univ i)
    apply (hcost T hV hE hw).trans
    exact Nat.mul_le_mul (Nat.mul_le_mul_left (p.nodeRows last high k V E i) hc)
      (Nat.pow_le_pow_right (Nat.succ_pos _) he)
  choose nodes semantics costs using one
  exact ⟨nodes,semantics,costs⟩

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSelectedEpochNodeFrames
section
/-! # Realizing all physical combining frames in an executed epoch

At the actual starting depth, the public range theorem supplies every positive
decoder depth, selector width and allocated rectangle. Thus one compiled
family operates on the epoch's assigned named states with the common
processor word width. Its gate, flag and histogram cost is measured on the
actual joined rectangle at each stage.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.Frame Epoch Shortening Shortening.Adaptive Shortening.PublicDenseReceipt
open Packing PublicCapacity Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The template's seed count is exactly the size of the scheduled directory,
including the relative bin tag. -/
theorem stageSeeds_offset {start T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T)
    (i : Fin S.rounds) :
    S.source.stageSeeds S.last (S.high (EnrichedOuter.offset S start t)) i = seedCount S start t i := by
  have hl := level_offset S deep ht (i.val+1)
  simp only [SourcePath.stageSeeds,Seed,Fintype.card_prod,seedCount,dite_eq_left i.isLt]
  change Fintype.card (Cube D → Deck (S.level (EnrichedOuter.offset S start t) (i.val+1)+1)) * _ = _
  rw [hl]

/-- The checked range at the processor's actual public word width discharges
every numerical premise of the scheduled named-node compiler. -/
theorem Ranges.nodeRange {r n start T t : ℕ} {i : Fin S.rounds} {den cut : ℕ}
    (ranges : Ranges S r n start t i den cut) (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) :
    S.source.NodeRange S.last (S.high (EnrichedOuter.offset S start t)) S.fanIn
      (fun j => (before S start t j).sites) (fun j => (before S start t j).edges)
      (fun _ => (2*n*r)^2) (60*logWidth r n) i den cut := by
  let d := EnrichedOuter.offset S start t
  have level (j : ℕ) : S.source.asPath.depth S.last (S.high d) j = stageLevel S start t j :=
    level_offset S deep ht j
  have seed := stageSeeds_offset S deep ht i
  obtain ⟨a,ha,hlev,hfloor,hcut⟩ := ranges.depth
  obtain ⟨hd,hw,hscore,hs,_he,hsd,hv',he',hc,_pad,_log⟩ := ranges.words
  refine ⟨⟨a,ha,(congrArg (·+1) (level _)).trans hlev⟩, (level _) ▸ hfloor, (level _) ▸ hcut, ?_, ?_, ?_, ?_⟩
  · rw [seed,before_next]
    rfl
  · rw [seed,before_next]
    rfl
  · refine ⟨hd,hw,?_⟩
    rw [level]
    exact hscore
  · rw [seed]
    exact ⟨hs,hsd,hv',he',hc⟩

/-- For every sufficiently large length, all executed epochs admit their
actual named frame families, uniformly in the processor count and port type.
The full measured source receipt and the joined-rectangle work bound hold
for the same frames. -/
theorem eventually_epoch_nodes (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x) :
    ∃ C p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := CoverScale.initialDepth (Cube D) r n
      ∀ t < epochs scales.τ n, ∀ {P : Type} {bits : P → ℕ},
        let high := S.high (EnrichedOuter.offset S start t)
        let V := fun j => (before S start t j).sites
        let E := fun j => (before S start t j).edges
        let w := 60*logWidth r n
        ∃ nodes : ∀ i : Fin S.rounds, S.source.Node S.last high V E w S.fanIn i,
          (∀ i, SourceTemplate.NodeRun.{u,v} (P := Port S.fanIn P i.val) (bits := width bits S.fanIn i.val)
            (S.source.pattern i) (S.source.stepDepth S.last high i) S.positiveFanIn
            (S.source.catalog (i.val+1)) ((2*n*r)^2) (nodes i)) ∧
          ∀ i, (nodes i).size+(2*S.fanIn+4)+Fintype.card (Words
            (Seed (S.source.pattern i).bins (S.source.asPath.depth S.last high (i.val+1))) e.count w) ≤
            rowWork C (CoverScale.sites (Cube D) start) (logWidth r n) p
              ((before S start t i).parallel S.fanIn) := by
  obtain ⟨den,cut,A,p,_hden,make⟩ := SourcePath.pathNode_frames.{u,v} S.source hm
  refine ⟨receiptFactor S.fanIn (bins S) A p,p,?_⟩
  filter_upwards [eventually_ranges S scales den cut,eventually_offsets S scales] with n range offsets
  intro r hr start t ht P bits high V E w
  have deep := (offsets r hr).1
  have hi (i : Fin S.rounds) : Ranges S r n start t i (den i) (cut i) := (range r hr).2 t ht i
  have hnode (i : Fin S.rounds) := Ranges.nodeRange S (hi i) deep ht
  obtain ⟨nodes,semantics,work⟩ := make (P := P) (bits := bits) S.last high S.fanIn S.positiveFanIn
    V E (fun _ => (2*n*r)^2) w hnode
  refine ⟨nodes,semantics,?_⟩
  intro i
  obtain ⟨_hd,_hw,_hscore,hs,he,_hseed,_hv',_he',_hc,hpad,_hlog⟩ := (hi i).words
  have hcost := work i (2^w) hs he hpad
  apply receipt_rowWork S (hi i) A p _
  have hlevel : S.source.asPath.depth S.last high (i.val+1) = stageLevel S start t (i.val+1) :=
    level_offset S deep ht _
  have hseed : S.source.stageSeeds S.last high i = seedCount S start t i := stageSeeds_offset S deep ht i
  simpa only [SourcePath.nodeRows,hlevel,hseed,CoverScale.sites,V,E,w] using hcost

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkNodeRectangle
section
/-! # Size and address width of one selected private-width scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Packing Shortening PublicCapacity TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The site and cable arrays, supplied port arguments, and birth histogram slots charged
by one selected width computation. -/
noncomputable def widthScanRows (start t j ports : ℕ) : ℕ :=
  let next := before S start t (j+1)
  1 + CellAddressCircuit.count next.sites next.edges ports next.sites + seedCount S start t j

/-- The fixed sewing template determines the overhead per row of the joined input. -/
noncomputable def widthScanFactor := 4*sewFactor e (bins S)+bins S+2

/-- At a grouped public input with at most one port slot per site, the successor histogram
and stable width scan occupy a constant multiple of the joined rectangle. -/
theorem widthScanRows_volume {start t j ports V : ℕ}
    (seeds : seedCount S start t j ≤ V*bins S)
    (hp : ports ≤ ((before S start t j).parallel S.fanIn).sites) :
    widthScanRows S start t j ports ≤ widthScanFactor S*((before S start t j).parallel S.fanIn).volume V := by
  let sub := (before S start t j).parallel S.fanIn
  let next := before S start t (j+1)
  have sew : next.volume V ≤ sewFactor e (bins S)*sub.volume V := by
    rw [show next = sub.sew e (seedCount S start t j) from before_next S start t j]
    exact sub.sew_volume e _ _ _ seeds
  have hv : V ≤ sub.volume V := by unfold Shape.volume; omega
  have hs := seeds.trans (Nat.mul_le_mul_right (bins S) hv)
  change ports ≤ sub.sites at hp
  have hp' : ports ≤ sub.volume V := hp.trans (by unfold Shape.volume; omega)
  have one : 1 ≤ sub.volume V := by unfold Shape.volume; omega
  change 1+CellAddressCircuit.count next.sites next.edges ports next.sites+seedCount S start t j ≤ widthScanFactor S * sub.volume V
  rw [CellAddressCircuit.count,widthScanFactor,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,mul_comm (bins S) _]
  change next.sites+next.edges+V+1 ≤ _ at sew
  omega

/-- The full scan, including its seed input, is sortable with 64 processor address logs.
This follows from the actual padded site, cable and guess ranges at this stage. -/
theorem widthScanRows_log {r n start t ports den cut : ℕ} {i : Fin S.rounds}
    (range : Ranges S r n start t i den cut) (hl : 1 ≤ logWidth r n)
    (hp : ports ≤ ((before S start t i).parallel S.fanIn).sites) :
    Nat.clog 2 (widthScanRows S start t i ports) ≤ 64*logWidth r n := by
  let L := logWidth r n
  let w := 60*L
  obtain ⟨_,_,_,site,_,seed,site',edge',_⟩ := range.words
  have port : ports ≤ 2^w := hp.trans site
  have h : widthScanRows S start t i ports ≤ 16*2^w := by
    dsimp only [widthScanRows,CellAddressCircuit.count]
    have h1 : 1 ≤ 2^w := Nat.one_le_pow _ _ (by decide)
    change _ ≤ 2^w at site' edge' seed
    omega
  have hpow : 16*2^w = 2^(4+w) := by rw [pow_add]; rfl
  have word := Nat.clog_le_of_le_pow (h.trans_eq hpow)
  exact word.trans (by dsimp only [w,L]; omega)

/-- Word operations linear in this scan and cubic in its address length fit the
paper's row-cost convention with a coefficient fixed across all lengths and processors. -/
theorem widthScanRows_cubic {r n start t j ports V : ℕ} (A : ℕ) (hl : 1 ≤ logWidth r n)
    (hs : seedCount S start t j ≤ V*bins S) (hp : ports ≤ ((before S start t j).parallel S.fanIn).sites) :
    A*(widthScanRows S start t j ports)*(64*logWidth r n+1)^3 ≤
      rowWork (A*widthScanFactor S*65^3) V (logWidth r n) 3 ((before S start t j).parallel S.fanIn) := by
  let L := logWidth r n
  have hw : 64*L+1 ≤ 65*L := by dsimp only [L]; omega
  calc
    _ ≤ A*(widthScanFactor S*((before S start t j).parallel S.fanIn).volume V)*(65*L)^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left A (widthScanRows_volume S hs hp)) (Nat.pow_le_pow_left hw _)
    _ = _ := by dsimp only [rowWork,L]; ring

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenEdgeRectangle
section
/-! # Cable capacity of the actual selected seeded public stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Shortening Shortening.StaticRows Packing EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
variable {start T : ℕ} (deep : S.floor+1+S.drop*T ≤ start) {t : ℕ} (ht : t<T)

include deep ht in
/-- The saved cable rectangle contains exactly the statically allocated retained and seed slots. -/
theorem tapeEdgeRectangle (i : Fin S.rounds) :
    (before S start t (i.val+1)).edges = edgeCapacity e (S.fanIn*(before S start t i.val).edges)
      (Fintype.card (PublicDenseReceipt.Seed (S.source.pattern i).bins
        (S.source.asPath.depth S.last (S.high (offset S start t)) (i.val+1)))) := by
  change _ = edgeCapacity e _ (S.source.stageSeeds S.last (S.high (offset S start t)) i)
  rw [stageSeeds_offset S deep ht i,before_next]
  rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSelectedHistoryWork
section
/-! # Verified gates and guessed bits of all selected combining stages

The same Boolean frames carry the measured source receipts, check their
physical histogram words and meet the per-rectangle budget. Each of their
occurrences in the entire rooted history is charged at its actual level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening Shortening.Adaptive Packing Diagonal Filter TeamScales
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Actual source node family at one level of the outer copy tree. -/
noncomputable abbrev Nodes (start t w : ℕ) :=
  let high := S.high (EnrichedOuter.offset S start t)
  ∀ i : Fin S.rounds, S.source.Node S.last high (fun j => (before S start t j).sites)
    (fun j => (before S start t j).edges) w S.fanIn i

/-- Cost of a physical combining kernel using the very pins read by the
normalized execution, including all child conjunctions and guessed bits. -/
noncomputable def kernelWork {start t w : ℕ} (nodes : Nodes S start t w) (i : Fin S.rounds) :=
  let high := S.high (EnrichedOuter.offset S start t)
  let steps := S.source.namedKernels S.last high (fun j => (before S start t j).sites)
    (fun j => (before S start t j).edges) w nodes
  (steps i.val i.isLt).size + (2*S.fanIn+4) + Fintype.card (EnrichedOuter.Count S start t (fun _ => w) i.val)

/-- Express the charged gates and input bits on the source path's native pins. -/
theorem kernelWork_native {start t w : ℕ} (nodes : Nodes S start t w) (i : Fin S.rounds) :
    kernelWork S nodes i = (nodes i).size + (2*S.fanIn+4) + Fintype.card (PublicDenseReceipt.Words
      (PublicDenseReceipt.Seed (S.source.pattern i).bins (S.level (EnrichedOuter.offset S start t) (i.val+1))) e.count w) := by
  dsimp only [kernelWork]
  rw [SourcePath.namedKernels_size]
  congr 1
  exact (Fintype.card_congr (Physical.pinEquiv (I := Cube D) (e := e)
    (B := fun i => (S.source.pattern i).bins.Bin) (depth := S.level (EnrichedOuter.offset S start t)) (fun _ => w) i)).symm

/-- The source-correct family is compiled at every actual epoch and kept
unchanged when its gate, guard and guess costs are charged. Uniformly in
processor count, its complete tree of combining nodes uses strictly fewer
than r times n to the power 0.915 operations and guess pins. -/
theorem eventually_selected_receipt_work (hm : 0 < m) {a x : ℕ} (s : EpochScales S a x) :
    ∃ C p : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs s.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let w := 60*logWidth r n
      ∀ (P : Fin T → Type) (bits : ∀ t, P t → ℕ),
        ∃ nodes : ∀ t : Fin T, Nodes S start t w,
          (∀ (t : Fin T) (i : Fin S.rounds),
            let high := S.high (EnrichedOuter.offset S start t)
            SourceTemplate.NodeRun.{u,v} (P := Port S.fanIn (P t) i.val) (bits := width (bits t) S.fanIn i.val)
              (S.source.pattern i) (S.source.stepDepth S.last high i) S.positiveFanIn (S.source.catalog (i.val+1))
              ((2*n*r)^2) (nodes t i)) ∧
          (∀ t i, kernelWork S (nodes t) i ≤ rowWork C (CoverScale.sites (Cube D) start)
            (logWidth r n) p ((before S start t i).parallel S.fanIn)) ∧
          (treeWork S.fanIn S.rounds T (fun t i => kernelWork S (nodes t) i):ℝ) < r*(n:ℝ)^(915/1000:ℝ) := by
  obtain ⟨C,p,compile⟩ := eventually_epoch_nodes.{u,v} S hm s
  obtain ⟨ω,hω,budget⟩ := eventually_treeWork S s C p
  refine ⟨C,p,ω,hω,?_⟩
  filter_upwards [compile,budget,eventually_ranges S s (fun _ => 0) (fun _ => 0)] with n frames charge ranges
  intro r hr hrmax T start w P bits
  choose nodes sem cost using fun t : Fin T => frames r hr t t.isLt (P := P t) (bits := bits t)
  have measured (t : Fin T) (i : Fin S.rounds) : kernelWork S (nodes t) i ≤ rowWork C
      (CoverScale.sites (Cube D) start) (logWidth r n) p ((before S start t i).parallel S.fanIn) :=
    (kernelWork_native S (nodes t) i).le.trans (cost t i)
  exact ⟨nodes,sem,measured,charge r hr hrmax (ranges r hr).1 _ measured⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedSchedule
section
/-! # Concrete source receipt frames inside the simultaneous stretch schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing PackedHistoryCircuit.Normalized Packing TeamScales Epoch Cover
open PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical

universe u v w

variable {D m : ℕ} [NeZero D] {F : Type u} [Field F] {e : PaidIdentity F D m}

/-- The actual public word and row families at every chosen history level,
their verified node evaluations and the total number of gates and guess pins. -/
def selectedReceiptAt (S : SiteSchedule e) {a extra : ℕ} (s : EpochScales S a extra)
    (C p n r : ℕ) : Prop :=
  let T := epochs s.τ n
  let start := CoverScale.initialDepth (Cube D) r n
  let width := 60*logWidth r n
  ∀ (P : Fin T → Type) (bits : ∀ t, P t → ℕ),
    ∃ nodes : ∀ t : Fin T, Nodes S start t width,
      (∀ (t : Fin T) (i : Fin S.rounds),
        let high := S.high (EnrichedOuter.offset S start t)
        SourceTemplate.NodeRun.{u,v} (P := Shortening.Adaptive.Port S.fanIn (P t) i.val)
          (bits := Shortening.Adaptive.width (bits t) S.fanIn i.val)
          (S.source.pattern i) (S.source.stepDepth S.last high i) S.positiveFanIn (S.source.catalog (i.val+1))
          ((2*n*r)^2) (nodes t i)) ∧
      (∀ t i, kernelWork S (nodes t) i ≤ PackedHistoryCircuit.rowWork C (CoverScale.sites (Cube D) start)
        (logWidth r n) p ((before S start t i).parallel S.fanIn)) ∧
      (treeWork S.fanIn S.rounds T (fun t i => kernelWork S (nodes t) i):ℝ) < r*(n:ℝ)^(915/1000:ℝ)

/-- Choose the entire schedule after accounting for the proved cost of the
physical receipt frames. At each length the same batch supports those frames,
the exact private signed cell driver and the rounded parse and epoch offsets. -/
theorem exists_selected_physical_schedule (K : Type*) [Field K] (e : PaidIdentity F D m)
    (hm : 0 < m) (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule e, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{v} z) ∧
    ∀ extra : ℕ, ∃ s : EpochScales S (cube.pred+1) extra, ∃ C p : ℕ,
    ∀ E d Q A T B j H R k : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{w} s (E+1) (max d p) Q A B j, b.ω ≤ limit ∧
      AdmissibleRange b.ω (selectedReceiptAt.{u,v} S s C p) ∧
      AdmissibleRange b.ω (PrivateCellBudgetAt A T B j H R k) ∧
      ∀ cut : ℕ, ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
        LengthBudget b cut n ∧ selectedReceiptAt.{u,v} S s C p n r ∧ PrivateCellBudgetAt A T B j H R k n r := by
  obtain ⟨cube,hc,S,run,chooseScales⟩ := exists_physical_schedule.{w,v} K e hm minimum
  refine ⟨cube,hc,S,run,?_⟩
  intro extra
  obtain ⟨s,chooseBatch⟩ := chooseScales extra
  obtain ⟨C,p,v,hv,frames⟩ := eventually_selected_receipt_work.{u,v} S hm s
  have charged : AdmissibleRange v (selectedReceiptAt.{u,v} S s C p) := frames
  refine ⟨s,C,p,?_⟩
  intro E d Q A T B j H R k limit hlimit
  obtain ⟨b,cap,cell,sizes⟩ := chooseBatch E (max d p) Q A T B j H R k (min limit v) (lt_min hlimit hv)
  have nodes := charged.shrink (cap.trans (min_le_right ..))
  refine ⟨b,cap.trans (min_le_left ..),nodes,cell,?_⟩
  intro cut
  filter_upwards [sizes cut,nodes.stretched b.rho_omega.le] with n physical receipt
  exact ⟨physical.1,receipt,physical.2⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedSparseSchedule
section
/-! # Common stretched schedule for the physical sparse packet and signed cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales CellSparse RoutingISA CompactMachine Crossing PackedHistoryCircuit.Normalized

universe u v w

/-- The real compressed private packet, its restore-and-validate clock and its
signed value for all source directories at a fixed stretched length. -/
def SparseCellBudgetAt (A T B j H R k n r : ℕ) : Prop :=
  ∀ M E w p U : ℕ, M ≤ TeamScales.width n (1/5) → E ≤ TeamScales.width n (1/4) → 0 < w → w ≤ n →
    ∀ (D : Directory) (f : SparseExterior.Field), f.width+f.tail.length ≤ E →
    SparseExterior.Ordered f.width 0 f.spans → (∀ s ∈ f.spans, 0<s.bits.length) →
    D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
    D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
    Packet.storedMass D ≤ A*(M+1)^2 → Packet.RawFields D p U → U.size+1 ≤ B*(logWidth r n+1)^j →
    (∀ row ∈ D.records, (Packet.record row).length ≤ H) → (∀ fs ∈ D.boxes, ∀ z ∈ fs, z.TableBound T) →
    (∀ bs ∈ D.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) → D.ProfileWidths →
    (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ TeamScales.width n (1/2) ∧ SparseExterior.clock w D p f ≤ n^25 ∧
      ∑ o ∈ choices SparseExterior.driver n (CompactFrame.pack w (Packet.input D p f.bytes)), o.2.value =
        (CellInput.mk D p f.values).weight

/-- On a fixed length and processor count, the calibrated native call bounds
also give the exact signed value of the restored logical cell. -/
theorem sparseCellBudget_of_privateCalls {A T B j H R k n r : ℕ}
    (paid : SparseExterior.PrivateCallsAt A T B j H R k n r) : SparseCellBudgetAt A T B j H R k n r := by
  intro M E w p U hM hE hw hwn D f hext ord pos static compact rec counts store raw digits format tabs refs hprof
  have bound := paid M E w p U hM hE hw hwn D f hext ord pos static compact rec counts store raw digits format tabs refs
  exact ⟨bound.1,bound.2,SparseExterior.cell_value D p f hw hprof bound.2⟩

/-- A single stretching exponent works for all scalar widths, physical exterior
data and directory values satisfying the certified local geometry. -/
theorem sparse_admissible (A T B j H R k : ℕ) : ∃ ω : ℝ, 0 < ω ∧ AdmissibleRange ω (SparseCellBudgetAt A T B j H R k) := by
  obtain ⟨ω,hω,valid⟩ := SparseExterior.eventually_private_cell A T B j H R k
  refine ⟨ω,hω,?_⟩
  filter_upwards [valid] with n hn
  intro r hr stretch
  apply sparseCellBudget_of_privateCalls
  intro M E w p U
  exact hn r M E w p U hr stretch

variable {D m : ℕ} [NeZero D] {F : Type u} [Field F]

/-- The selected history receipt and the actual zero-restoring private driver
share the same prime-field cube, epochs, stretch and length threshold. -/
theorem exists_selected_sparse_schedule (K : Type*) [Field K] (e : PaidIdentity F D m)
    (hm : 0 < m) (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule e, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{v} z) ∧
    ∀ extra : ℕ, ∃ s : EpochScales S (cube.pred+1) extra, ∃ C p : ℕ,
    ∀ E d Q A T B j H R k : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{w} s (E+1) (max d p) Q A B j, b.ω ≤ limit ∧
      AdmissibleRange b.ω (selectedReceiptAt.{u,v} S s C p) ∧ AdmissibleRange b.ω (SparseCellBudgetAt A T B j H R k) ∧
      ∀ cut : ℕ, ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
        LengthBudget b cut n ∧ selectedReceiptAt.{u,v} S s C p n r ∧ SparseCellBudgetAt A T B j H R k n r := by
  obtain ⟨cube,hc,S,run,scales⟩ := exists_selected_physical_schedule.{u,v,w} K e hm minimum
  refine ⟨cube,hc,S,run,?_⟩
  intro extra
  obtain ⟨s,C,p,choose⟩ := scales extra
  refine ⟨s,C,p,?_⟩
  intro E d Q A T B j H R k limit hl
  obtain ⟨ω,hω,cell⟩ := sparse_admissible A T B j H R k
  obtain ⟨b,hb,frames,_,lengths⟩ := choose E d Q A T B j H R k (min limit ω) (lt_min hl hω)
  have valid := cell.shrink (hb.trans (min_le_right ..))
  refine ⟨b,hb.trans (min_le_left ..),frames,valid,?_⟩
  intro cut
  filter_upwards [lengths cut,valid.stretched b.rho_omega.le] with n hn localBudget
  exact ⟨hn.1,hn.2.1,localBudget⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end
