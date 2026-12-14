-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0315x3
import OAI.Fused.B0194x2
import OAI.Fused.B0274
import OAI.Fused.B0291bb
import OAI.Fused.B0314ba
import OAI.Fused.B0290
import OAI.Fused.B0225x0
import OAI.Computability.BorderVNP.PackedBankPhysical
import OAI.Fused.B0177
import OAI.Fused.B0176
import OAI.Fused.B0017

-- SOURCE OAI.Computability.BorderVNP.ShortenPublicEndpoint
section
/-!
# Batched lookup of the two old sites of each cable

In a shortening epoch the public cable row contains its width and the two
site addresses. The public site row stores its local position, tile address,
and pointer to its private table. A single sort-and-scan circuit reads both
endpoint records for all cables, using the stable row numbers as table keys.
The cost counts public record bits and is independent of cable widths and
private table lengths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Fields of a public site record: the local-position tag, the coordinates
of its deck address, and its public table pointer. -/
abbrev SiteBit (tagBits coordinates addressBits pointerBits : ℕ) :=
  Fin tagBits ⊕ ((Fin coordinates × Fin addressBits) ⊕ Fin pointerBits)

/-- Public site payloads and cable rows in stable name order. Each cable
holds a width, source address (true), and destination address (false). -/
abbrev Inputs (FieldBit : Type*) (sites cables k w : ℕ) :=
  (Fin sites × FieldBit) ⊕ (Fin cables × (Fin w ⊕ (Bool × Fin k)))

/-- Joined endpoint records, retaining the original public arrays. -/
abbrev Outputs (FieldBit : Type*) (sites cables k w : ℕ) :=
  Inputs FieldBit sites cables k w ⊕ ((Fin cables × Bool) × FieldBit)

variable {FieldBit : Type*} {sites cables k w : ℕ}

/-- Decoded big-endian address at one end of a public cable row. -/
def address (x : Inputs FieldBit sites cables k w → Bool) (row : Fin cables) (source : Bool) : ℕ :=
  value (fun j => x (.inr (row, .inr (source,j))))

private noncomputable def table [Fintype FieldBit] (row : Fin sites) (j : Fin (Fintype.card FieldBit)) :
    Expr (Inputs FieldBit sites cables k w) :=
  .input (.inl (row,(Fintype.equivFin FieldBit).symm j))

private def request (q : Fin cables × Bool) (j : Fin k) : Expr (Inputs FieldBit sites cables k w) :=
  .input (.inr (q.1, .inr (q.2,j)))

/-- Join the dynamic source and target addresses of all cables against
the site array in one shared Boolean network. -/
noncomputable def join (FieldBit : Type*) [Fintype FieldBit] {sites cables k : ℕ} (w : ℕ)
    (fit : sites ≤ 2^k) :
    Frame (Inputs FieldBit sites cables k w) (Outputs FieldBit sites cables k w) :=
  ((PackedLookup.lookup (layout (Fin sites) (Fin cables × Bool)) (Fin.castLEEmb fit)
    table request).select (fun qj : (Fin cables × Bool) × FieldBit =>
      (qj.1,Fintype.equivFin FieldBit qj.2))).withInput

/-- Every public input row is still accessible after the join. -/
theorem join_input [Fintype FieldBit] (fit : sites ≤ 2^k)
    (x : Inputs FieldBit sites cables k w → Bool) (j : Inputs FieldBit sites cables k w) :
    (join FieldBit w fit).eval x (.inl j) = x j := Frame.withInput_eval_inl _ _ _

/-- Every bit of a valid source or target record agrees with the addressed
site's public data, even for repeated endpoint requests. -/
theorem join_bits [Fintype FieldBit] (fit : sites ≤ 2^k)
    (x : Inputs FieldBit sites cables k w → Bool) (row : Fin cables) (source : Bool)
    (site : Fin sites) (valid : address x row source = site.val) (j : FieldBit) :
    (join FieldBit w fit).eval x (.inr ((row,source),j)) = x (.inl (site,j)) := by
  rw [join, Frame.withInput_eval_inr, Frame.select_eval]
  have result := PackedLookup.lookup_bits (layout (Fin sites) (Fin cables × Bool))
    (Fin.castLEEmb fit) table request x (row,source) site valid (Fintype.equivFin FieldBit j)
  simpa only [table, Equiv.symm_apply_apply, StatementCircuit.Expr.eval] using result

/-- Gate bound with one physical lane per site or endpoint request up to
binary padding, and cubic overhead in address, row, and ordinal lengths. -/
theorem join_size (FieldBit : Type*) [Fintype FieldBit] {sites cables k : ℕ} (w : ℕ)
    (fit : sites ≤ 2^k) :
    (join (cables := cables) FieldBit w fit).size ≤
      300 * (sites + 2*cables + 1) *
        (Nat.clog 2 (sites + 2*cables) + k + Fintype.card FieldBit + 1)^3 := by
  let Q := Fin cables × Bool
  let b := PackedDeckScore.batchBits (Fin sites) Q
  have hb : b = Nat.clog 2 (sites+2*cables) := by
    simp [b, Q, PackedDeckScore.batchBits, Nat.mul_comm]
  have pad : 2^b ≤ 2*(sites+2*cables+1) := by
    by_cases hp : 0 < sites+2*cables
    · have := PackedHistogram.layout_size (Fin sites) Q (by simpa [Q, Nat.mul_comm] using hp)
      rw [hb]
      simp only [Q, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.mul_comm cables] at this
      omega
    · have hz : sites+2*cables = 0 := Nat.eq_zero_of_not_pos hp
      simp [hb, hz]
  have base : (join (cables := cables) FieldBit w fit).size ≤
      PackedDeckScore.queryCost b k (Fintype.card FieldBit) := by
    rw [join, Frame.withInput_size, Frame.select_size]
    simpa only [PackedLookup.lookup, PackedDeckScore.queryCost, b, PackedDeckScore.batchBits, Nat.mul_one] using
      queries_size (layout (Fin sites) Q) (fun i => PackedHistogram.fixed (Fin.castLEEmb fit i))
        (table (FieldBit := FieldBit) (cables := cables) (k := k) (w := w)) request 1 le_rfl
        (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  calc
    _ ≤ 2^b * (150*(b+k+Fintype.card FieldBit+1)^3) := base.trans (PackedDeckScore.queryCost_le ..)
    _ ≤ (2*(sites+2*cables+1)) * (150*(b+k+Fintype.card FieldBit+1)^3) := Nat.mul_le_mul_right _ pad
    _ = _ := by rw [hb]; ring

end Shortening.PublicEndpoints

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicEndpointSemantics
section
/-!
# Endpoint reads in the public rows of a sewn pack

The query index is the stable public cable number. The padded network stores the
corresponding edge at the inverse of the allocator's naming permutation. Both
endpoints of an unused row therefore read its reserved site, and its width is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open Crossing Packing.Names ParseBatchSort
open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {S E k w : ℕ} (site : N.Site ↪ Fin S) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
variable {B : Type*}

/-- Padded layout endpoint addressed by a public row and a source/destination bit. -/
noncomputable def storedSite (i : Fin E) (source : Bool) : Fin S :=
  let L := Packing.Names.layout N rows dummy
  site (if source then L.src (rowSlot i) else L.dst (rowSlot i))

/-- Cable width read at a stable public name, including padding. -/
noncomputable def storedWidth (i : Fin E) : ℕ :=
  (Packing.Names.layout N rows dummy).width (rowSlot i)

/-- The actual live addresses and widths agree with the named padded network. -/
structure Represents (x : Inputs B S E k w → Bool) : Prop where
  /-- Both dynamic address words name the corresponding endpoints. -/
  addresses : ∀ i side, address x i side = (storedSite N site rows dummy i side).val
  /-- Width is read from its independent surviving cable column. -/
  widths : ∀ i, value (fun j => x (.inr (i,.inl j))) = storedWidth N rows dummy i

private theorem storedSite_occupied (e : N.Edge) (side : Bool) :
    storedSite N site rows dummy (rows e) side = site (if side then N.src e else N.dst e) := by
  cases side
  · exact congrArg site (dst_slot N rows dummy e)
  · exact congrArg site (src_slot N rows dummy e)

private theorem storedSite_unused (i : Fin E) (hi : i ∉ Set.range rows) (side : Bool) :
    storedSite N site rows dummy i side = site (dummy (rowSlot i)) := by
  cases side
  · exact congrArg site (unused_row N rows dummy i hi).2.1
  · exact congrArg site (unused_row N rows dummy i hi).1

/-- Row-wise field values suffice to present a complete padded cable table. This criterion
also applies to live circuit outputs that were produced by a previous shortening round. -/
theorem represents_of_rows {x : Inputs B S E k w → Bool}
    (occupied : ∀ e : N.Edge,
      (∀ side : Bool, address x (rows e) side = (site (if side then N.src e else N.dst e)).val) ∧
        value (fun j => x (.inr (rows e,.inl j))) = N.width e)
    (unused : ∀ i : Fin E, i ∉ Set.range rows →
      (∀ side, address x i side = (site (dummy (rowSlot i))).val) ∧
        value (fun j => x (.inr (i,.inl j))) = 0) :
    Represents N site rows dummy x := by
  constructor
  · intro i side
    by_cases hi : i ∈ Set.range rows
    · obtain ⟨e,rfl⟩ := hi
      exact ((occupied e).1 side).trans (congrArg Fin.val (storedSite_occupied N site rows dummy e side)).symm
    · exact ((unused i hi).1 side).trans (congrArg Fin.val (storedSite_unused N site rows dummy i hi side)).symm
  · intro i
    by_cases hi : i ∈ Set.range rows
    · obtain ⟨e,rfl⟩ := hi
      exact (occupied e).2.trans (width_slot N rows dummy e).symm
    · exact (unused i hi).2.trans (unused_row N rows dummy i hi).2.2.symm

/-- Canonical serialization of site data, stable endpoint IDs, and cable widths. -/
noncomputable def layoutInput (k w : ℕ) (data : Fin S → B → Bool) : Inputs B S E k w → Bool
  | .inl (s,b) => data s b
  | .inr (i,.inl j) => (storedWidth N rows dummy i).testBit (w-1-j.val)
  | .inr (i,.inr (side,j)) => (storedSite N site rows dummy i side).val.testBit (k-1-j.val)

/-- It suffices to bound the widths of occupied rows when serializing the padded network. -/
theorem represents_layoutInput (data : Fin S → B → Bool) (fit : S ≤ 2^k)
    (hwidth : ∀ e, N.width e < 2^w) :
    Represents N site rows dummy (layoutInput N site rows dummy k w data) := by
  constructor
  · intro i side
    exact (ParseRecords.bigValue_testBit k _).trans (Nat.mod_eq_of_lt ((storedSite N site rows dummy i side).isLt.trans_le fit))
  · intro i
    refine (ParseRecords.bigValue_testBit w _).trans (Nat.mod_eq_of_lt ?_)
    by_cases hi : i ∈ Set.range rows
    · obtain ⟨e,rfl⟩ := hi
      change (Packing.Names.layout N rows dummy).width (slot N rows e) < 2^w
      rw [width_slot]
      exact hwidth e
    · rw [storedWidth, (unused_row N rows dummy i hi).2.2]
      exact Nat.two_pow_pos _

variable [Fintype B]

/-- Both joined endpoint payloads and the forwarded width of one public cable. -/
def JoinedRow (fit : S ≤ 2^k) (x : Inputs B S E k w → Bool) (i : Fin E)
    (src dst : Fin S) (width : ℕ) : Prop :=
  let y := (join B w fit).eval x
  (∀ b, y (.inr ((i,true),b)) = x (.inl (src,b))) ∧
    (∀ b, y (.inr ((i,false),b)) = x (.inl (dst,b))) ∧
    value (fun j => y (.inl (.inr (i,.inl j)))) = width

variable {x : Inputs B S E k w → Bool}

/-- Bitwise reads in any legal public row, at its two actual padded endpoints. -/
theorem join_row (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (i : Fin E) :
    JoinedRow fit x i (storedSite N site rows dummy i true) (storedSite N site rows dummy i false)
      (storedWidth N rows dummy i) := by
  refine ⟨fun b => join_bits fit x i true _ (h.addresses i true) b,
    fun b => join_bits fit x i false _ (h.addresses i false) b, ?_⟩
  simpa only [join_input] using h.widths i

/-- At the assigned public number both endpoints and the width are those of the original edge. -/
theorem join_occupied (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (e : N.Edge) :
    JoinedRow fit x (rows e) (site (N.src e)) (site (N.dst e)) (N.width e) := by
  have result := join_row N site rows dummy fit h (rows e)
  rw [storedSite_occupied, storedSite_occupied] at result
  exact (width_slot N rows dummy e) ▸ result

/-- Substitute identified source, destination and width columns into the joined row. -/
theorem join_occupied_fields (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (e : N.Edge)
    {src dst : N.Site} {width : ℕ} (hs : N.src e = src) (hd : N.dst e = dst) (hw : N.width e = width) :
    JoinedRow fit x (rows e) (site src) (site dst) width := by
  subst src dst width
  exact join_occupied N site rows dummy fit h e

/-- An unoccupied row reads its own reserved site at both ends and forwards width zero. -/
theorem join_unused (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (i : Fin E)
    (hi : i ∉ Set.range rows) :
    JoinedRow fit x i (site (dummy (rowSlot i))) (site (dummy (rowSlot i))) 0 := by
  have result := join_row N site rows dummy fit h i
  rw [storedSite_unused N site rows dummy i hi, storedSite_unused N site rows dummy i hi] at result
  exact (unused_row N rows dummy i hi).2.2 ▸ result

end Shortening.PublicEndpoints

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep PublicEndpoints
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {nSites nEdges nSeeds k w : ℕ} {B : Type*} [Fintype B]
variable (oldSite : p.layout.Site ↪ Fin nSites) (oldEdge : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)

variable (fit : siteCapacity e nSites nSeeds ≤ 2^k)
variable {x : Inputs B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) k w → Bool}
variable (h : Represents (output e p bin perm positive first q).layout
  (siteRows e p oldSite seed) (edgeRows e p bin perm oldEdge seed) dummy x)

include h

/-- A retained interval joins to the sites of its old cable and forwards the interval's own width. -/
theorem join_retained
    (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}) :
    JoinedRow fit x (edgeRows e p bin perm oldEdge seed (.inr (.inl c)))
      (siteRows e p oldSite seed (.inl (p.layout.src c.val.1))) (siteRows e p oldSite seed (.inl (p.layout.dst c.val.1)))
      ((layout p.layout bin perm m).width c.val) :=
  join_occupied (output e p bin perm positive first q).layout _ _ dummy fit h (.inr (.inl c))

/-- A bank cable joins to its template sites within its own seed's site rectangle. -/
theorem join_bank (a : A) (u : TemplateEdge e) :
    JoinedRow fit x (edgeRows e p bin perm oldEdge seed (.inr (.inr ⟨a,u⟩)))
      (siteRows e p oldSite seed (.inr ⟨a,templateSrc e u⟩)) (siteRows e p oldSite seed (.inr ⟨a,templateDst e u⟩))
      (templateWidth e (blocks p.layout bin perm m a) (q a).val u) := by
  have field := bank_fields e p bin perm positive first q a u
  exact join_occupied_fields (output e p bin perm positive first q).layout _ _ dummy fit h (.inr (.inr ⟨a,u⟩))
    field.1 field.2.1 field.2.2

/-- A selected interval hook joins its old endpoint to the seed terminal with the correct direction
and crossing sign, while the forwarded width agrees with the descriptor's span. -/
theorem join_hook (binName : A → ℕ) (a : A) (d : Fin D)
    (c : {c : p.layout.Edge // bin c = some (perm d a)}) (source : Bool) :
    JoinedRow fit x (edgeRows e p bin perm oldEdge seed (seedHook e p bin perm a d c source))
      (siteRows e p oldSite seed (.inl (if source then p.layout.src c.val else p.layout.dst c.val)))
      (siteRows e p oldSite seed (.inr ⟨a,.inr (.inl (d, if source then positive c.val else !(positive c.val)))⟩))
      ((descriptor p.layout bin perm m binName c (some (d,true))).span) := by
  have field := hook_fields e p bin perm positive first q binName a d c source
  exact join_occupied_fields (output e p bin perm positive first q).layout _ _ dummy fit h (seedHook e p bin perm a d c source)
    field.1 field.2.1 field.2.2

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicEndpointDense
section
/-!
# Reading the sparse endpoint table in the densely numbered physical layout

Each physical cable queries the stable number of its original edge. Its dense
rank governs allocator order while the lookup table keeps the sparse public rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open Crossing Packing.Names ParseBatchSort

variable {D S E k w : ℕ} {P B : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (site : N.Site ↪ Fin S) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)

/-- Public sparse ID of each cable in the dense physical presentation. -/
noncomputable def densePublicRows : (denseLayout N rows).Edge ↪ Fin E :=
  (denseSlot N rows).symm.toEmbedding.trans rows

/-- Going through the dense layout preserves the original sparse query number. -/
theorem densePublicRows_slot (e : N.Edge) : densePublicRows N rows (denseSlot N rows e) = rows e :=
  congrArg rows ((denseSlot N rows).symm_apply_apply e)

/-- The occupied sparse public rows are exactly the same set after the dense relabeling. -/
theorem densePublicRows_range : Set.range (densePublicRows N rows) = Set.range rows := by
  ext i
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨(denseSlot N rows).symm v,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨denseSlot N rows v,densePublicRows_slot N rows v⟩

/-- The same physical input bits represent the dense layout with sparse queries, including
the inactive loops reserved at the same sites. This is the presentation used with
`Packing.Names.localRecords_denseLayout`. -/
theorem represents_denseLayout {x : Inputs B S E k w → Bool} (h : Represents N site rows dummy x) :
    Represents (denseLayout N rows) site (densePublicRows N rows) dummy x := by
  apply represents_of_rows
  · intro v
    obtain ⟨e,rfl⟩ := (denseSlot N rows).surjective v
    rw [densePublicRows_slot]
    have src : (denseLayout N rows).src (denseSlot N rows e) = N.src e := src_slot N _ _ e
    have dst : (denseLayout N rows).dst (denseSlot N rows e) = N.dst e := dst_slot N _ _ e
    have width : (denseLayout N rows).width (denseSlot N rows e) = N.width e := width_slot N _ _ e
    rw [src,dst,width]
    constructor
    · intro side
      cases side
      · exact (h.addresses (rows e) false).trans (congrArg (fun s => (site s).val) (dst_slot N rows dummy e))
      · exact (h.addresses (rows e) true).trans (congrArg (fun s => (site s).val) (src_slot N rows dummy e))
    · exact (h.widths (rows e)).trans (width_slot N rows dummy e)
  · intro i hi
    rw [densePublicRows_range] at hi
    have hole := unused_row N rows dummy i hi
    constructor
    · intro side
      cases side
      · exact (h.addresses i false).trans (congrArg (fun s => (site s).val) hole.2.1)
      · exact (h.addresses i true).trans (congrArg (fun s => (site s).val) hole.1)
    · exact (h.widths i).trans hole.2.2

end Shortening.PublicEndpoints

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSegmentJoin
section
/-!
# Sparse reconstruction of charged cable rows from stable site pointers

All cable endpoints are joined to the site table in one sort-and-scan. Each
row then reads a geometric type and its enabled bit. The output forwards the
original site and width fields and both joined endpoints, so the downstream
pack-motion and histogram circuits share the same public join.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Crossing Cover Epoch Catalog PackMotions PreparedBins
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BigOperators

/-- Stable public cable charge flags together with the original site/cable arrays. -/
abbrev Raw (Data : Type*) (V E k w : ℕ) := Fin E ⊕ PublicEndpoints.Inputs Data V E k w

/-- Joined site fields and the original stable charge flags. -/
abbrev Expanded (Data : Type*) (V E k w : ℕ) := Fin E ⊕ PublicEndpoints.Outputs Data V E k w

/-- Output wires for all actual or reserved rows, with the complete expanded input. -/
abbrev Classified (Data T : Type*) (V E k w : ℕ) :=
  Expanded Data V E k w ⊕ Fin E × (Unit ⊕ T)

variable {Data X T : Type*} [Fintype Data] [Fintype X] [Fintype T] {V E k w : ℕ}

/-- One shared endpoint lookup, with the charge flags forwarded to every local row. -/
noncomputable def expand (Data : Type*) [Fintype Data] {V E k : ℕ} (w : ℕ) (fit : V ≤ 2^k) :
    Frame (Raw Data V E k w) (Expanded Data V E k w) :=
  parallelFrame (Frame.initial Sum.inl) ((PublicEndpoints.join Data w fit).subst (Frame.initial Sum.inr))

/-- Projection from the batched public join to the ordered pair of endpoint records.
Other site fields, including private table pointers, remain in the expanded output. -/
def pairAt (field : X → Data) (i : Fin E) (z : Bool × X) : Expanded Data V E k w :=
  .inr (.inr ((i,z.1),field z.2))

/-- An endpoint-derived type and activity bit at every padded cable row. -/
theorem batch_frames (field : X → Data) (f : Frame (Bool × X) T) (fit : V ≤ 2^k) :
    ∃ g : Frame (Raw Data V E k w) (Classified Data T V E k w),
      g.size ≤ 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+Fintype.card Data+1)^3 +
        (1+E*(f.size+2*Fintype.card T+3)) ∧
      ∀ x, let y := (expand Data w fit).eval x
        (∀ j, g.eval x (.inl j) = y j) ∧ ∀ i j, g.eval x (.inr (i,j)) =
          (markRow f).eval (Sum.elim (fun _ => x (.inl i)) (y ∘ pairAt field i)) j := by
  let grab (i : Fin E) : Unit ⊕ Bool × X → Expanded Data V E k w :=
    Sum.elim (fun _ => .inl i) (pairAt field i)
  let row (i : Fin E) := (markRow f).subst (Frame.initial (grab i))
  obtain ⟨bank,hb,he⟩ := exists_parallelFrames row
  let all := (bank.select fun ij : Fin E × (Unit ⊕ T) => ⟨ij.1,ij.2⟩).withInput
  refine ⟨all.subst (expand Data w fit),?_,?_⟩
  · have hbank : bank.size ≤ 1 + E*(markRow f).size := by simpa [row] using hb
    have hjoin := PublicEndpoints.join_size (cables := E) Data w fit
    simp only [all, Frame.subst_size,Frame.withInput_size,Frame.select_size,expand,parallelFrame_size,
      Frame.initial_size,zero_add]
    exact Nat.add_le_add hjoin (hbank.trans (Nat.add_le_add_left (Nat.mul_le_mul_left E (markRow_size f)) 1))
  · intro x y
    refine ⟨fun j => ?_,fun i j => ?_⟩
    · simp [all,y,Frame.subst_eval,Frame.withInput_eval_inl]
    · have hr : (Frame.initial (grab i)).eval y = Sum.elim (fun _ => x (.inl i)) (y ∘ pairAt field i) := by
        funext z
        cases z <;> simp [grab,y,expand]
      simp only [Frame.subst_eval,all,Frame.withInput_eval_inr,Frame.select_eval,he,row,hr,y]

/-- Site-field and width values of the shared expansion. -/
theorem expand_join (fit : V ≤ 2^k) (x : Raw Data V E k w → Bool)
    (j : PublicEndpoints.Outputs Data V E k w) :
    (expand Data w fit).eval x (.inr j) = (PublicEndpoints.join Data w fit).eval (x ∘ Sum.inr) j := by
  have hx : (Frame.initial (Sum.inr : PublicEndpoints.Inputs Data V E k w → Raw Data V E k w)).eval x =
      x ∘ Sum.inr := funext fun _ => by simp
  simp [expand,Frame.subst_eval,hx]

variable {D d : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (site : N.Site ↪ Fin V) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
variable (pos : N.Site → SurfaceHost (Cube D) (d+1)) (valid : ∀ v, relative d (pos v) ∈ S)
variable (field : FieldBit (↥S) (Cube D) (d+1) → Data)
variable (x : Raw Data V E k w → Bool) (fit : V ≤ 2^k)
variable (names : PublicEndpoints.Represents N site rows dummy (x ∘ Sum.inr))
variable (payload : ∀ v j, x (.inr (.inl (site v,field j))) = siteBits (pos v) (valid v) j)

set_option maxHeartbeats 1000000

include names payload

/-- For a live cable, both looked-up endpoint records are exactly the canonical
geometry of its ordered ends, including their tie-resolved tile addresses. -/
theorem expanded_occupied (e : N.Edge) : (expand Data w fit).eval x ∘ pairAt field (rows e) =
    endpointBits (pos (N.src e)) (pos (N.dst e)) (valid _) (valid _) := by
  have hj := PublicEndpoints.join_occupied N site rows dummy fit names e
  funext z
  rcases z with ⟨side,j⟩
  cases side
  · change (expand Data w fit).eval x (.inr (.inr ((_,false),field j))) = siteBits _ _ j
    rw [expand_join, hj.2.1 (field j)]
    exact payload _ j
  · change (expand Data w fit).eval x (.inr (.inr ((_,true),field j))) = siteBits _ _ j
    rw [expand_join, hj.1 (field j)]
    exact payload _ j

/-- An unused cable has two reads of the same reserved site, independently
of the stored charge bit. The type reader therefore emits no segment there. -/
theorem expanded_unused (i : Fin E) (hi : i ∉ Set.range rows) :
    let v := dummy (Packing.Names.rowSlot i)
    (expand Data w fit).eval x ∘ pairAt field i = endpointBits (pos v) (pos v) (valid v) (valid v) := by
  have hj := PublicEndpoints.join_unused N site rows dummy fit names i hi
  funext z
  rcases z with ⟨side,j⟩
  cases side
  · change (expand Data w fit).eval x (.inr (.inr ((_,false),field j))) = siteBits _ _ j
    rw [expand_join, hj.2.1 (field j)]
    exact payload _ j
  · change (expand Data w fit).eval x (.inr (.inr ((_,true),field j))) = siteBits _ _ j
    rw [expand_join, hj.1 (field j)]
    exact payload _ j

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenStaticTerminalCircuit
section
/-!
# Writing terminal-site names from the inverse seed permutation

For each candidate hook the axis is known from the static layout. A shared
Boolean circuit supplies the seed number. Two fixed-scale additions compute
the positive and negative terminal rows; the orientation selector can choose
either one without duplicating the circuit producing the seed numbers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticTerminalCircuit

open Packing Packing.Word ParseBatchSort VPVNP.VerifierNetwork StaticRows
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m)

/-- The physical template row of one of the two signed terminals on the given axis. -/
noncomputable def terminalCode (d : Fin D) (side : Bool) : Fin (Fintype.card (TemplateSite e)) :=
  Fintype.equivFin (TemplateSite e) (.inr (.inl (d,side)))

/-- The reserved rectangle's address at a dynamic seed number. -/
noncomputable def address (oldSites : ℕ) (d : Fin D) (side : Bool) (seed : ℕ) : ℕ :=
  oldSites + ((terminalCode e d side).val + Fintype.card (TemplateSite e) * seed)

/-- This arithmetic address is the actual terminal site in the sewn network's
static row embedding. -/
theorem address_eq_siteRow {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} {oldSites seeds : ℕ} (old : p.layout.Site ↪ Fin oldSites)
    (seed : A ↪ Fin seeds) (a : A) (d : Fin D) (side : Bool) :
    address e oldSites d side (seed a).val =
      (siteRows e p old seed (.inr ⟨a,.inr (.inl (d,side))⟩)).val := rfl

/-- All addresses fit a single word whenever the static site rectangle fits. -/
theorem address_fits (oldSites seeds w : ℕ) (d : Fin D) (side : Bool) {seed : ℕ}
    (hs : seed < seeds) (hcapacity : siteCapacity e oldSites seeds ≤ 2^w) :
    address e oldSites d side seed < 2^w := by
  apply lt_of_lt_of_le _ hcapacity
  unfold address siteCapacity
  apply Nat.add_lt_add_left
  calc
    (terminalCode e d side).val + Fintype.card (TemplateSite e) * seed
        < Fintype.card (TemplateSite e) + Fintype.card (TemplateSite e) * seed :=
      Nat.add_lt_add_right (terminalCode e d side).isLt _
    _ = Fintype.card (TemplateSite e) * (seed+1) := by ring
    _ ≤ seeds * Fintype.card (TemplateSite e) := by
      rw [Nat.mul_comm seeds]
      exact Nat.mul_le_mul_left _ hs

private noncomputable def expression (oldSites : ℕ) (d : Fin D) (side : Bool) : WidthExpr Unit :=
  .binary .add (.const (oldSites + (terminalCode e d side).val))
    (PoolCircuit.scaleExpr () (Fintype.card (TemplateSite e)))

/-- Number of word-expression nodes per signed terminal; it depends only on the fixed template. -/
def nodeBudget : ℕ := (PoolCircuit.scaleExpr () (Fintype.card (TemplateSite e))).nodes + 2

private theorem expression_value (oldSites : ℕ) (d : Fin D) (side : Bool) (x : Unit → ℕ) :
    (expression e oldSites d side).eval x = address e oldSites d side (x ()) := by
  simp only [expression, WidthExpr.eval, Op.apply, PoolCircuit.scale_eval, address, Nat.add_assoc]

private theorem expression_fits (oldSites w : ℕ) (d : Fin D) (side : Bool) (x : Unit → ℕ)
    (hx : x () < 2^w) (haddr : address e oldSites d side (x ()) < 2^w) :
    (expression e oldSites d side).Fits w x := by
  unfold address at haddr
  refine ⟨by change oldSites + _ < _; omega, PoolCircuit.scale_fits _ _ _ _ hx (by omega), ?_⟩
  simpa only [Op.apply, WidthExpr.eval, PoolCircuit.scale_eval, Nat.add_assoc] using haddr

private theorem expression_nodes (oldSites : ℕ) (d : Fin D) (side : Bool) :
    (expression e oldSites d side).nodes = nodeBudget e := by
  change 1 + (PoolCircuit.scaleExpr () (Fintype.card (TemplateSite e))).nodes + 1 =
    (PoolCircuit.scaleExpr () (Fintype.card (TemplateSite e))).nodes + 2
  omega

/-- Compute both signed endpoint addresses for every candidate in parallel.
All candidates share the source frame, so its gates are charged once. -/
theorem exists_terminalFrame {U σ : Type*} [Fintype U] [Fintype σ] (oldSites : ℕ)
    (axis : U → Fin D) (w : ℕ) (source : Frame σ (U × Fin w)) :
    ∃ f : Frame σ (U × Bool × Fin w),
      f.size ≤ source.size + 1 + Fintype.card U * (2 * nodeBudget e * (100*(w+1)^2)) ∧
      ∀ (x : σ → Bool) (u : U) (side : Bool),
        let seed := value (fun j => source.eval x (u,j))
        address e oldSites (axis u) side seed < 2^w →
        value (fun j => f.eval x (u,side,j)) = address e oldSites (axis u) side seed := by
  let single (v : U × Bool) :=
    ((expression e oldSites (axis v.1) v.2).frame w).subst
      (Frame.initial (fun z : Unit × Fin w => (v.1,z.2)))
  obtain ⟨joint,hsize,heval⟩ := Crossing.exists_parallelFrames single
  let out (z : U × Bool × Fin w) : Σ _ : U × Bool, Fin w := ⟨(z.1,z.2.1),z.2.2⟩
  refine ⟨(joint.select out).subst source, ?_, ?_⟩
  · have hs (v : U × Bool) : (single v).size ≤ nodeBudget e * (100*(w+1)^2) := by
      simp only [single, Frame.subst_size, Frame.initial_size, zero_add]
      simpa only [expression_nodes] using (expression e oldSites (axis v.1) v.2).frame_size w
    have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hs v)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      nsmul_eq_mul] at h
    change (∑ v : U × Bool, (single v).size) ≤ (Fintype.card U * 2) *
      (nodeBudget e * (100*(w+1)^2)) at h
    have hsum : joint.size ≤ 1 + Fintype.card U * (2 * nodeBudget e * (100*(w+1)^2)) := by
      apply hsize.trans
      exact Nat.add_le_add_left (by simpa only [Nat.mul_assoc] using h) 1
    simp only [Frame.subst_size, Frame.select_size]
    omega
  · intro x u side seed h
    let z (i : Unit × Fin w) := source.eval x (u,i.2)
    let fields (i : Unit) := value (fun j => z (i,j))
    have hv : (fun j => ((joint.select out).subst source).eval x (u,side,j)) =
        ((expression e oldSites (axis u) side).frame w).eval z := by
      funext j
      simp [Frame.subst_eval, out, heval, single, z]
      congr 1
      funext i
      simp
    rw [hv]
    exact ((expression e oldSites (axis u) side).frame_value w z
      (expression_fits e oldSites w (axis u) side fields (value_lt _) h)).trans
      (expression_value e oldSites (axis u) side fields)

end Shortening.StaticTerminalCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenStaticRowEmit
section
/-!
# Full old-cable row circuit after bin-directory lookup

The directory provides the seed number, old endpoint names, split width and
padding-site name. Both terminal-site addresses are computed by fixed-template
arithmetic before the row enable and orientation mux. The source gates are
charged only once across the entire table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals StaticTerminalCircuit VPVNP.VerifierNetwork ParseBatchSort

/-- Directory words needed after the sorted split widths and inverse seed IDs are available. -/
inductive DirectoryWord | oldSrc | oldDst | span | seed | pad deriving DecidableEq
instance : Fintype DirectoryWord := ⟨{.oldSrc,.oldDst,.span,.seed,.pad}, by intro f; cases f <;> simp⟩

/-- Input block before computing the terminal-site identifiers. -/
abbrev DirectoryInput (w : ℕ) := Flag ⊕ (DirectoryWord × Fin w)

/-- All candidate rows in the three old-band rectangles, independent of the histogram. -/
abbrev Row (oldEdges D : ℕ) := Fin oldEdges × Band D × Fin 3

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The six row words after computing the two signed terminal names from the inverse seed ID. -/
noncomputable def expandWords (oldSites : ℕ) (axis : Fin D) (raw : DirectoryWord → ℕ) : Word → ℕ
  | .oldSrc => raw .oldSrc | .oldDst => raw .oldDst | .span => raw .span | .pad => raw .pad
  | .terminalPos => address e oldSites axis true (raw .seed)
  | .terminalNeg => address e oldSites axis false (raw .seed)

private def expandPin {R : Type*} {w : ℕ} :
    R × Input w → (R × DirectoryInput w) ⊕ (R × Bool × Fin w)
  | (r,.inl f) => .inl (r,.inl f)
  | (r,.inr (.oldSrc,j)) => .inl (r,.inr (.oldSrc,j))
  | (r,.inr (.oldDst,j)) => .inl (r,.inr (.oldDst,j))
  | (r,.inr (.span,j)) => .inl (r,.inr (.span,j))
  | (r,.inr (.pad,j)) => .inl (r,.inr (.pad,j))
  | (r,.inr (.terminalPos,j)) => .inr (r,true,j)
  | (r,.inr (.terminalNeg,j)) => .inr (r,false,j)

/-- Boolean circuit for every reserved hook and retained cable row. The cost is linear in the
number of old descriptors at fixed dimension and paid identity, and quadratic in word bits. -/
theorem exists_oldBandFrame {σ : Type*} [Fintype σ] (oldSites oldEdges w : ℕ)
    (source : Frame σ (Row oldEdges D × DirectoryInput w)) :
    ∃ f : Frame σ (Row oldEdges D × Output w),
      f.size ≤ source.size + 1 + oldEdges * (2*D+1) * 3 *
        (2 * nodeBudget e * (100*(w+1)^2) + 64*(1+3*w)) ∧
      ∀ (x : σ → Bool) (r : Row oldEdges D),
        let flags := fun t => source.eval x (r,.inl t)
        let raw := fun t => value (fun j => source.eval x (r,.inr (t,j)))
        (enabled r.2.2 (isPrefix r.2.1) flags = true → r.2.2.val < 2 →
          ∀ side, address e oldSites (direction r.2.1) side (raw .seed) < 2^w) →
        f.eval x (r,.inl ()) = enabled r.2.2 (isPrefix r.2.1) flags ∧
        ∀ c, value (fun j => f.eval x (r,.inr (c,j))) =
          columnValue r.2.2 (isPrefix r.2.1) flags (expandWords e oldSites (direction r.2.1) raw) c := by
  let R := Row oldEdges D
  let seeds : Frame (R × DirectoryInput w) (R × Fin w) := Frame.initial fun z => (z.1,.inr (.seed,z.2))
  obtain ⟨term,hterm,termValue⟩ := exists_terminalFrame e oldSites (fun r : R => direction r.2.1) w seeds
  let complete := term.withInput.select expandPin
  let kind := fun r : R => r.2.2
  let matched := fun r : R => isPrefix r.2.1
  let localRows := frame kind matched complete
  refine ⟨localRows.subst source,?_,?_⟩
  · have hc : Fintype.card R = oldEdges*(2*D+1)*3 := by
      simp [R,Row,Band,Nat.mul_assoc,Nat.mul_comm]
    have hcpl : complete.size = term.size := by simp [complete]
    have hs := frame_size kind matched complete
    have hseed : seeds.size = 0 := Frame.initial_size _
    rw [hseed,zero_add] at hterm
    rw [hcpl] at hs
    rw [Frame.subst_size]
    change source.size + (frame kind matched complete).size ≤ _
    rw [hc] at hs hterm
    calc
      _ ≤ source.size + ((1 + oldEdges*(2*D+1)*3*(2*nodeBudget e*(100*(w+1)^2))) +
        oldEdges*(2*D+1)*3*(64*(1+3*w))) := Nat.add_le_add_left (hs.trans (Nat.add_le_add_right hterm _)) _
      _ = _ := by ring
  · intro x r flags raw hfit
    let y := source.eval x
    let z := fun i => complete.eval y (r,i)
    have hf : (z ∘ Sum.inl) = flags := by
      funext t
      simp [z,complete,expandPin,Frame.select_eval,Frame.withInput_eval_inl,flags,y]
    let actual := fun t : Word => value (fun j => z (.inr (t,j)))
    let ideal := expandWords e oldSites (direction r.2.1) raw
    have hcopy (t : Word) (hpos : t ≠ .terminalPos) (hneg : t ≠ .terminalNeg) : actual t = ideal t := by
      cases t <;> first | contradiction | (simp only [actual,ideal,z,complete,expandPin,expandWords,
        Frame.select_eval,Frame.withInput_eval_inl]; rfl)
    have he := frame_eval kind matched complete y r
    change localRows.eval y (r,.inl ()) = enabled (kind r) (matched r) (z ∘ Sum.inl) ∧
      ∀ c, value (fun j => localRows.eval y (r,.inr (c,j))) =
        columnValue (kind r) (matched r) (z ∘ Sum.inl) actual c at he
    rw [hf] at he
    simp only [Frame.subst_eval]
    refine ⟨he.1,fun c => (he.2 c).trans ?_⟩
    change columnValue r.2.2 (isPrefix r.2.1) flags actual c = columnValue r.2.2 (isPrefix r.2.1) flags ideal c
    cases hp : enabled r.2.2 (isPrefix r.2.1) flags
    · cases c <;> simp [columnValue,hp,hcopy .pad (by decide) (by decide)]
    · by_cases hk : r.2.2.val = 2
      · cases c <;> simp [columnValue,hp,activeWord,hk,hcopy .span (by decide) (by decide),
          hcopy .oldSrc (by decide) (by decide),hcopy .oldDst (by decide) (by decide)]
      · have haddr (side : Bool) : value (fun j => term.eval y (r,side,j)) =
            address e oldSites (direction r.2.1) side (raw .seed) := by
          have hs : value (fun j => seeds.eval y (r,j)) = raw .seed := by simp [seeds,raw,y]
          exact (termValue y r side (by rw [hs]; exact hfit hp (by omega) side)).trans
            (congrArg (address e oldSites (direction r.2.1) side) hs)
        have hall : actual = ideal := by
          funext t
          cases t <;> first | exact hcopy _ (by decide) (by decide) |
            (simp only [actual,ideal,z,complete,expandPin,expandWords,Frame.select_eval,Frame.withInput_eval_inr];
             exact haddr _)
        rw [hall]

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicEndpointIndex
section
/-! # Fixed pin order for the three old-band rectangles and the paid seed bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing SeedIntervals StaticRows

/-- All band codes occur in the rectangle, including the tail at code zero. -/
noncomputable def bandEquiv (D : ℕ) : Band D ≃ Fin (2*D+1) :=
  Equiv.ofBijective (bandRow D) <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨(bandRow D).injective, by simp [Band,Nat.mul_comm,Nat.add_comm]⟩

private def oldRect (n D : ℕ) : Serializer.Row n D ≃ (Fin 3 × (Fin n × Band D)) where
  toFun r := (r.2.2,r.1,r.2.1)
  invFun r := (r.2.1,r.2.2,r.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] {nSeeds : ℕ}

/-- The cable pin permutation is fixed by the rectangle capacities and the seed numbering.
It is independent of the old occupancy, the current geometry, and the histogram branch. -/
noncomputable def candidateEquiv (n : ℕ) (seed : A ≃ Fin nSeeds) :
    Serializer.Row n D ⊕ (A × TemplateEdge e) ≃ Fin (edgeCapacity e n nSeeds) :=
  let old := (oldRect n D).trans (((Equiv.refl (Fin 3)).prodCongr
    (((Equiv.refl (Fin n)).prodCongr (bandEquiv D)).trans finProdFinEquiv)).trans finProdFinEquiv)
  let bank := (seed.prodCongr (Fintype.equivFin (TemplateEdge e))).trans finProdFinEquiv
  ((old.sumCongr bank).trans finSumFinEquiv).trans (finCongr (by unfold edgeCapacity; ring))

omit [Fintype A] in
/-- Every old-band input pin is the corresponding static candidate, including its holes. -/
theorem candidateEquiv_old (n : ℕ) (seed : A ≃ Fin nSeeds) (r : Serializer.Row n D) :
    candidateEquiv e n seed (.inl r) = bandCandidate e nSeeds r.2.2 r.1 r.2.1 := by
  apply Fin.ext
  rw [bandCandidate_val]
  change (bandRow D r.2.1).val + (2*D+1)*r.1.val + (n*(2*D+1))*r.2.2.val = _
  ring

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

/-- Every paid-bank input pin occupies the corresponding physical cable row. -/
theorem candidateEquiv_bank {n : ℕ} (old : p.layout.Edge ↪ Fin n) (seed : A ≃ Fin nSeeds)
    (a : A) (u : TemplateEdge e) :
    candidateEquiv e n seed (.inr (a,u)) = edgeRows e p bin perm old seed.toEmbedding (.inr (.inr ⟨a,u⟩)) := by
  apply Fin.ext
  rw [bankRow]
  change 3*(n*(2*D+1)) + ((Fintype.equivFin (TemplateEdge e) u).val + Fintype.card (TemplateEdge e)*(seed a).val) = _
  simp only [Equiv.toEmbedding_apply]
  ring

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicEndpointMerge
section
/-! # Merging the old-band and seed-bank cable circuits in stable row order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] {B σ : Type*} [Fintype B] [Fintype σ]
variable {n nSeeds s w : ℕ} (seed : A ≃ Fin nSeeds)

/-- A next-stage input table together with the occupancy bit of every cable candidate. -/
abbrev Next (B : Type*) (s n w : ℕ) := Inputs B s n w w ⊕ Fin n

private abbrev Wires (B A : Type*) (s n w : ℕ) :=
  (Fin s × B) ⊕ (Serializer.Row n D × Serializer.Output w) ⊕
    (A × TemplateEdge e × Packing.BankCircuit.Column × Fin w) ⊕ Unit

/-- Bank serializer column read by the corresponding field of the complete cable table. -/
def bankColumn : Serializer.Column → Packing.BankCircuit.Column
  | .src => .source | .dst => .destination | .width => .width

private def columnPin (r : Serializer.Row n D ⊕ (A × TemplateEdge e)) (col : Serializer.Column) (j : Fin w) :
    Wires e B A s n w :=
  r.elim (fun t => .inr (.inl (t,.inr (col,j)))) (fun t => .inr (.inr (.inl (t.1,t.2,bankColumn col,j))))

private noncomputable def pin : Next B s (edgeCapacity e n nSeeds) w → Wires e B A s n w
  | .inl (.inl t) => .inl t
  | .inl (.inr (i,.inl j)) => columnPin e ((candidateEquiv e n seed).symm i) .width j
  | .inl (.inr (i,.inr (true,j))) => columnPin e ((candidateEquiv e n seed).symm i) .src j
  | .inl (.inr (i,.inr (false,j))) => columnPin e ((candidateEquiv e n seed).symm i) .dst j
  | .inr i => ((candidateEquiv e n seed).symm i).elim (fun r => .inr (.inl (r,.inl ()))) (fun _ => .inr (.inr (.inr ())))

variable (sites : Frame σ (Fin s × B))
variable (old : Frame σ (Serializer.Row n D × Serializer.Output w))
variable (bank : Frame σ (A × TemplateEdge e × Packing.BankCircuit.Column × Fin w))

private noncomputable def present (σ : Type*) [Fintype σ] : Frame σ Unit :=
  (Frame.initial (Empty.elim : Empty → σ)).step fun _ => .const true

/-- Emit the site table, padded source and target IDs, widths, and occupancy as one Boolean frame.
All fully populated seed rectangles share a single constant occupancy gate. -/
noncomputable def merge : Frame σ (Next B s (edgeCapacity e n nSeeds) w) :=
  (parallelFrame sites (parallelFrame old (parallelFrame bank (present σ)))).select (pin e seed)

/-- Fixed permutation and field wiring charge at most one gate beyond the producing frames. -/
theorem merge_size : (merge e seed sites old bank).size ≤ sites.size + old.size + bank.size + 1 := by
  have hp : (present σ).size ≤ 1 := by
    simpa [present] using Frame.step_size_le (Frame.initial (Empty.elim : Empty → σ))
      (fun _ : Unit => .const true) 1 (fun _ => le_rfl)
  simp only [merge,Frame.select_size,parallelFrame_size]
  omega

variable (x : σ → Bool)

/-- Site payloads are forwarded without changes to their public names or bits. -/
theorem merge_site (i : Fin s) (j : B) :
    (merge e seed sites old bank).eval x (.inl (.inl (i,j))) = sites.eval x (i,j) := by
  simp [merge,pin]

/-- An old band's occupancy remains the computed enable bit, even for a zero-width live hook. -/
theorem merge_present_old (r : Serializer.Row n D) :
    (merge e seed sites old bank).eval x (.inr (candidateEquiv e n seed (.inl r))) = old.eval x (r,.inl ()) := by
  simp [merge,pin]

/-- Every cable in the fixed seed template is present on every accepted histogram branch. -/
theorem merge_present_bank (a : A) (u : TemplateEdge e) :
    (merge e seed sites old bank).eval x (.inr (candidateEquiv e n seed (.inr (a,u)))) = true := by
  simp [merge,pin,present,StatementCircuit.Expr.eval]

/-- Pin of a width or endpoint ID in a complete public table. -/
def fieldPin {B : Type*} {s n w : ℕ} (i : Fin n) (col : Serializer.Column) (j : Fin w) : Inputs B s n w w :=
  match col with
  | .width => .inr (i,.inl j)
  | .src => .inr (i,.inr (true,j))
  | .dst => .inr (i,.inr (false,j))

/-- The three numeric fields in an old-band row are the outputs of that band serializer. -/
theorem merge_field_old (r : Serializer.Row n D) (col : Serializer.Column) :
    value (fun j => (merge e seed sites old bank).eval x (.inl (fieldPin (candidateEquiv e n seed (.inl r)) col j))) =
      value (fun j => old.eval x (r,.inr (col,j))) := by
  apply congrArg value
  funext j
  cases col <;> simp [merge,pin,fieldPin,columnPin]

/-- The source, target and width words in a seed row are the actual compiled bank fields. -/
theorem merge_field_bank (a : A) (u : TemplateEdge e) (col : Serializer.Column) :
    value (fun j => (merge e seed sites old bank).eval x (.inl (fieldPin (candidateEquiv e n seed (.inr (a,u))) col j))) =
      value (fun j => bank.eval x (a,u,bankColumn col,j)) := by
  apply congrArg value
  funext j
  cases col <;> simp [merge,pin,fieldPin,columnPin]

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenStaticOldRows
section
/-!
# End-to-end shared Boolean circuit for the three old-cable rectangles

Given the computed interval spans, inverse seed IDs and old public row
columns, this one circuit emits every old-cable row of every sewn histogram
branch, including all virtual padding loops. Unused seed words may have any
value: the terminal-address capacity test is needed only at an occupied hook.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals CombiningStep StaticTerminalCircuit VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

variable {D m nEdges nSites nSeeds : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)

/-- Physical span supplied by the cut stage on charged and frozen old cables. -/
noncomputable def emittedSpan (c : p.layout.Edge) (b : Band D) : ℕ :=
  match h : bin c with
  | none => (frozenDescriptor p.layout 0 c b).span
  | some a => (descriptor p.layout bin perm m (fun a => (seed a).val) (⟨c,h⟩ : {c // bin c = some a}) b).span

omit [Field K] [Fintype A] in
/-- Both descriptor cases supply the exact width of the corresponding old band. -/
theorem emittedSpan_eq (c : p.layout.Edge) (b : Band D) :
    emittedSpan (m := m) p bin perm seed c b = (SeedIntervals.layout p.layout bin perm m).width (c,b) := by
  unfold emittedSpan
  split
  · rename_i h
    exact (frozen_width p.layout bin perm m 0 c h b).symm
  · rename_i a h
    exact (descriptor_width p.layout bin perm m (fun a => (seed a).val) (⟨c,h⟩ : {c // bin c = some a}) b).symm

/-- Source-stage correspondence for one candidate row. The seed operand is constrained only
for matched-prefix rows with an actual bin. The span is the preceding cut circuit's result. -/
structure DirectoryRepresents (r : Row nEdges D) (flag : Flag → Bool) (v : DirectoryWord → ℕ) : Prop where
  /-- Old record occupancy in the public rectangle. -/
  occupied : flag .occupied = true ↔ r.1 ∈ Set.range old
  /-- Each occupied old row carries its actual charge and orientation bits. -/
  flags : ∀ c, old c = r.1 → flag .charged = (bin c).isSome ∧ flag .positive = positive c
  /-- Old endpoint site names and retained bit count supplied to the mux. -/
  fields : ∀ c, old c = r.1 → v .oldSrc = (oldSite (p.layout.src c)).val ∧
    v .oldDst = (oldSite (p.layout.dst c)).val ∧ v .span = emittedSpan (m := m) p bin perm seed c r.2.1
  /-- Destination site for unused virtual rows. -/
  padding : v .pad =
    (siteRows e p oldSite seed (dummy (Packing.Names.rowSlot (bandCandidate e nSeeds r.2.2 r.1 r.2.1)))).val
  /-- Inverting the public bin permutation recovers the seed number for either hook. -/
  seedNumber : ∀ c, old c = r.1 → ∀ d, r.2.1 = some (d,true) → ∀ a, bin c = some a →
    v .seed = (seed ((perm d).symm a)).val

variable {e p bin perm positive oldSite old seed dummy} {r : Row nEdges D} {flag : Flag → Bool}
variable {v : DirectoryWord → ℕ}

omit [Fintype A] in
/-- The arithmetic computation of both terminal identifiers supplies the exact mux input
columns required for the physically sewn row. -/
theorem DirectoryRepresents.expanded
    (h : DirectoryRepresents e p bin perm positive oldSite old seed dummy r flag v) :
    Represents e p bin perm positive oldSite old seed dummy r.2.2 r.1 r.2.1 flag
      (expandWords e nSites (direction r.2.1) v) where
  occupied := h.occupied
  charged c hc := (h.flags c hc).1
  orientation c hc := (h.flags c hc).2
  src c hc := (h.fields c hc).1
  dst c hc := (h.fields c hc).2.1
  span c hc := (h.fields c hc).2.2.trans (emittedSpan_eq _ _ _ _ _ _)
  pad := h.padding
  terminal := by
    intro c hc d hb a ha side
    have hid := h.seedNumber c hc d hb a ha
    cases side <;> simp only [expandWords,hb,direction,Option.elim_some,hid] <;> rfl

/-- Every used inverse-seed address fits in the allocated global site-ID field, regardless
of the contents of the unused seed operands of absent or retained candidates. -/
theorem DirectoryRepresents.usedAddressFits
    (h : DirectoryRepresents e p bin perm positive oldSite old seed dummy r flag v) {w : ℕ}
    (hc : siteCapacity e nSites nSeeds ≤ 2^w)
    (hused : enabled r.2.2 (isPrefix r.2.1) flag = true) (hkind : r.2.2.val < 2) (side : Bool) :
    address e nSites (direction r.2.1) side (v .seed) < 2^w := by
  obtain ⟨c,hr,hs⟩ := (bandCandidate_mem_iff e p bin perm old seed _ _ _).mp (h.expanded.enabled_iff.mp hused)
  obtain ⟨ht,d,hb⟩ := (selected_iff p bin perm _ _).mp (hs.mpr hkind)
  cases ha : bin c with
  | none => simp [ha] at ht
  | some a =>
    rw [h.seedNumber c hr d hb a ha]
    exact address_fits e nSites nSeeds w _ _ (seed ((perm d).symm a)).isLt hc

/-- A single shared Boolean circuit returns exact occupancy, source, destination and width
for every reserved hook/retained slot on every histogram branch. -/
theorem exists_physical_oldRows {σ : Type*} [Fintype σ] (e : PaidIdentity K D m) (nSites nEdges w : ℕ)
    (source : Frame σ (Row nEdges D × DirectoryInput w)) :
    ∃ f : Frame σ (Row nEdges D × Output w),
      f.size ≤ source.size + 1 + nEdges * (2*D+1) * 3 *
        (2 * nodeBudget e * (100*(w+1)^2) + 64*(1+3*w)) ∧
      ∀ {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A] {nSeeds : ℕ}
        (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
        (positive : p.layout.Edge → Bool) (oldSite : p.layout.Site ↪ Fin nSites)
        (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
        (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
        (x : σ → Bool) (r : Row nEdges D),
        siteCapacity e nSites nSeeds ≤ 2^w →
        DirectoryRepresents e p bin perm positive oldSite old seed dummy r
          (fun t => source.eval x (r,.inl t))
          (fun t => value (fun j => source.eval x (r,.inr (t,j)))) →
        ∀ (first : Fin D × Bool) (q : Counts e p bin perm),
          (f.eval x (r,.inl ()) = true ↔ bandCandidate e nSeeds r.2.2 r.1 r.2.1 ∈
            Set.range (outputRows e p bin perm positive first q old seed)) ∧
          ∀ c, value (fun j => f.eval x (r,.inr (c,j))) =
            paddedField e p bin perm positive oldSite old seed dummy r.2.2 r.1 r.2.1 first q c := by
  obtain ⟨f,hsize,hf⟩ := exists_oldBandFrame e nSites nEdges w source
  refine ⟨f,hsize,?_⟩
  intro P bits A _ nSeeds p bin perm positive oldSite old seed dummy x r hc hr first q
  have he := hf x r (hr.usedAddressFits hc)
  have hs := hr.expanded.correct first q
  exact ⟨he.1 ▸ hs.1,fun c => (he.2 c).trans (hs.2 c)⟩

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicEndpointSuccessor
section
/-!
# Public cable and site table for the next shortening epoch

One circuit consumes the preceding cut descriptors, site payloads and histogram
counts. Its rows describe the actual sewn layout, including the unused slots, on
every branch. A single copy of the frame producing these inputs suffices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing SeedIntervals CombiningStep StaticRows ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable {nSites nEdges nSeeds w : ℕ} (oldSite : p.layout.Site ↪ Fin nSites)
variable (old : p.layout.Edge ↪ Fin nEdges) (seed : A ≃ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
variable (first : Fin D × Bool) (q : Counts e p bin perm) {B : Type*}

/-- Input to the successor serializer after interval cuts and the shared histogram computation. -/
abbrev Source (B A : Type*) (nSites nEdges nSeeds w : ℕ) :=
  (Fin (siteCapacity e nSites nSeeds) × B) ⊕ (Serializer.Row nEdges D × Serializer.DirectoryInput w) ⊕
    (A × Option (Fin e.count) × Fin w)

/-- The data consumed by the cable and bank serializers are the actual current-round outputs. -/
structure SourceData (x : Source e B A nSites nEdges nSeeds w → Bool) : Prop where
  /-- Cut, inverse-seed and old cable records at every physical candidate, including padding. -/
  directory : ∀ r, Serializer.DirectoryRepresents e p bin perm positive oldSite old seed.toEmbedding dummy r
    (fun t => x (.inr (.inl (r,.inl t))))
    (fun t => value (fun j => x (.inr (.inl (r,.inr (t,j)))) ))
  /-- Matched block count and multiplicities of every term in the branch histogram. -/
  histogram : ∀ a (i : Option (Fin e.count)), value (fun j => x (.inr (.inr (a,i,j)))) =
    i.elim (blocks p.layout bin perm m a) (q a).val
  /-- All emitted bank cable widths fit in the width field. -/
  bankWidths : ∀ a u, Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u .width < 2^w

/-- Complete correspondence between the compiled successor table and the sewn pack. -/
structure Result (x : Source e B A nSites nEdges nSeeds w → Bool)
    (y : Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w → Bool) : Prop where
  /-- Old and new site records have their prescribed public data. -/
  sites : ∀ z, y (.inl (.inl z)) = x (.inl z)
  /-- Endpoint words and widths are correct at every cable number, including holes. -/
  rows : PublicEndpoints.Represents (output e p bin perm positive first q).layout (siteRows e p oldSite seed.toEmbedding)
    (outputRows e p bin perm positive first q old seed.toEmbedding) dummy (y ∘ Sum.inl)
  /-- The enable bit agrees with physical cable presence independently of its width. -/
  occupied : ∀ i, y (.inr i) = true ↔ i ∈ Set.range (outputRows e p bin perm positive first q old seed.toEmbedding)

private theorem bank_padded (a : A) (u : TemplateEdge e) (col : Serializer.Column) :
    Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u (bankColumn col) =
      Serializer.fieldAt (Packing.Names.layout (output e p bin perm positive first q).layout
        (outputRows e p bin perm positive first q old seed.toEmbedding) dummy)
        (siteRows e p oldSite seed.toEmbedding) (Packing.Names.rowSlot (candidateEquiv e nEdges seed (.inr (a,u)))) col := by
  rw [candidateEquiv_bank e p bin perm old seed]
  let L := (output e p bin perm positive first q).layout
  let names := outputRows e p bin perm positive first q old seed.toEmbedding
  let z : L.Edge := .inr (.inr ⟨a,u⟩)
  cases col
  · exact congrArg (fun v => (siteRows e p oldSite seed.toEmbedding v).val) (Packing.Names.src_slot L names dummy z).symm
  · exact congrArg (fun v => (siteRows e p oldSite seed.toEmbedding v).val) (Packing.Names.dst_slot L names dummy z).symm
  · exact (Packing.Names.width_slot L names dummy z).symm

/-- Gate budget of the combined serializer, after sharing its incoming table. -/
def cost (nEdges nSeeds w : ℕ) : ℕ :=
  3 + nEdges*(2*D+1)*3 * (2*StaticTerminalCircuit.nodeBudget e * (100*(w+1)^2) + 64*(1+3*w)) +
    nSeeds * (4 * (∑ u : TemplateEdge e, Packing.BankCircuit.nodeBudget e u) * (100*(w+1)^2))

set_option maxHeartbeats 2000000 in
/-- A fixed Boolean frame produces the next table for every choice of the old pack, bins and
histogram, at a cost linear in the number of candidate rows and quadratic in word length. -/
theorem exists_frame (B : Type*) [Fintype B] (nSites nEdges w : ℕ) (seed : A ≃ Fin nSeeds)
    (siteFits : siteCapacity e nSites nSeeds ≤ 2^w) (edgeFits : edgeCapacity e nEdges nSeeds ≤ 2^w) :
    ∃ f : Frame (Source e B A nSites nEdges nSeeds w)
        (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w),
      f.size ≤ cost e nEdges nSeeds w ∧
      ∀ {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
        (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
        (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges)
        (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
        (first : Fin D × Bool) (q : Counts e p bin perm) (x : Source e B A nSites nEdges nSeeds w → Bool),
        SourceData e p bin perm positive oldSite old seed dummy first q x →
          Result e p bin perm positive oldSite old seed dummy first q x (f.eval x) := by
  let S := Source e B A nSites nEdges nSeeds w
  let sites : Frame S (Fin (siteCapacity e nSites nSeeds) × B) := Frame.initial Sum.inl
  let dir : Frame S (Serializer.Row nEdges D × Serializer.DirectoryInput w) := Frame.initial (Sum.inr ∘ Sum.inl)
  let hist : Frame S (A × Option (Fin e.count) × Fin w) := Frame.initial (Sum.inr ∘ Sum.inr)
  obtain ⟨fo,hfo,eo⟩ := Serializer.exists_physical_oldRows e nSites nEdges w dir
  obtain ⟨fb,hfb,eb⟩ := Packing.BankCircuit.exists_bankFrame e (fun a => (seed a).val) nSites nEdges w hist
  let f := merge e seed sites fo fb
  refine ⟨f,?_,?_⟩
  · have hsize := merge_size e seed sites fo fb
    have ha : Fintype.card A = nSeeds := (Fintype.card_congr seed).trans (Fintype.card_fin _)
    rw [ha] at hfb
    simp only [sites,dir,hist,Frame.initial_size,zero_add] at hsize hfo hfb
    dsimp only [f,cost,sites]
    omega
  intro P bits p bin perm positive oldSite old dummy first q x h
  let L := (output e p bin perm positive first q).layout
  let names := outputRows e p bin perm positive first q old seed.toEmbedding
  let verts := siteRows e p oldSite seed.toEmbedding
  let padded := Packing.Names.layout L names dummy
  have oldVals (r : Serializer.Row nEdges D) := eo p bin perm positive oldSite old seed.toEmbedding dummy x r
    siteFits (by simpa [dir,Function.comp_def] using h.directory r) first q
  have bankVals (a : A) (u : TemplateEdge e) (c : Packing.BankCircuit.Column) :
      value (fun j => fb.eval x (a,u,c,j)) =
        Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u c := by
    let raw (i : Option (Fin e.count)) := value (fun j => hist.eval x (a,i,j))
    have he : raw = fun i => i.elim (blocks p.layout bin perm m a) (q a).val := by
      funext i
      simpa [raw,hist] using h.histogram a i
    have hr : Packing.BankCircuit.read e (fun s => (seed s).val) nSites nEdges a u raw c =
        Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u c := by
      rw [he]
      exact Packing.BankCircuit.read_physical e p bin perm positive first q oldSite old seed.toEmbedding a u c
    have room : Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u c < 2^w := by
      cases c
      · exact (names _).isLt.trans_le edgeFits
      · exact (verts _).isLt.trans_le siteFits
      · exact (verts _).isLt.trans_le siteFits
      · exact h.bankWidths a u
    exact (eb x a u c (hr.trans_lt room)).trans hr
  have fields (i : Fin (edgeCapacity e nEdges nSeeds)) (col : Serializer.Column) :
      value (fun j => f.eval x (.inl (fieldPin i col j))) =
        Serializer.fieldAt padded verts (Packing.Names.rowSlot i) col := by
    obtain ⟨r,rfl⟩ := (candidateEquiv e nEdges seed).surjective i
    rcases r with r | ⟨a,u⟩
    · rw [show f = merge e seed sites fo fb from rfl,merge_field_old,candidateEquiv_old]
      exact (oldVals r).2 col
    · exact (merge_field_bank e seed sites fo fb x a u col).trans
        ((bankVals a u _).trans (bank_padded e p bin perm positive oldSite old seed dummy first q a u col))
  refine ⟨fun z => (merge_site e seed sites fo fb x z.1 z.2).trans (Frame.initial_eval _ _ _),
    ⟨?_,fun i => fields i .width⟩,?_⟩
  · intro i side
    cases side
    · exact fields i .dst
    · exact fields i .src
  · intro i
    obtain ⟨r,rfl⟩ := (candidateEquiv e nEdges seed).surjective i
    rcases r with r | ⟨a,u⟩
    · rw [show f = merge e seed sites fo fb from rfl,merge_present_old,candidateEquiv_old]
      exact (oldVals r).1
    · exact iff_of_true (merge_present_bank e seed sites fo fb x a u)
        ⟨.inr (.inr ⟨a,u⟩), (candidateEquiv_bank e p bin perm old seed a u).symm⟩

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicEndpointCharge
section
/-!
# Successor charge flags on the physical sewn network

Hooks and bank cables are charged. Each retained interval inherits its old
cable's charge, so a present frozen cable can keep its width and both sites
while being excluded from the next shortening population.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows SeedIntervals CombiningStep VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] (B : Type*) [Fintype B]
variable (nSites nEdges w : ℕ) {nSeeds : ℕ} (seed : A ≃ Fin nSeeds)

private abbrev Pins := Source e B A nSites nEdges nSeeds w ⊕
  Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w

/-- Append one successor charge bit to every row while retaining its separate occupancy. -/
abbrev Charged (B : Type*) (sites edges w : ℕ) := Next B sites edges w ⊕ Fin edges

private def inherited : Serializer.Row nEdges D ⊕ (A × TemplateEdge e) → Expr (Pins (A := A) (nSeeds := nSeeds) e B nSites nEdges w)
  | .inr _ => .const true
  | .inl r => if r.2.2.val = 2 then .input (.inl (.inr (.inl (r,.inl .charged)))) else .const true

private noncomputable def chargeBit (i : Fin (edgeCapacity e nEdges nSeeds)) : Expr (Pins (A := A) (nSeeds := nSeeds) e B nSites nEdges w) :=
  (.input (.inr (.inr i)) : Expr (Pins (A := A) (nSeeds := nSeeds) e B nSites nEdges w)).and
    (inherited e B nSites nEdges w ((candidateEquiv e nEdges seed).symm i))

variable (f : Frame (Source e B A nSites nEdges nSeeds w) (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w))

/-- Charge computation using shared presence bits from the completed successor serializer. -/
noncomputable def withCharges : Frame (Source e B A nSites nEdges nSeeds w)
    (Charged B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w) :=
  let reads := (Frame.initial id).step (chargeBit e B nSites nEdges w seed)
  (reads.withInput.select (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)).subst f.withInput

omit [NeZero D] in
/-- Each reserved cable row incurs at most three gates for the successor charge. -/
theorem withCharges_size : (withCharges e B nSites nEdges w seed f).size ≤ f.size + 3 * edgeCapacity e nEdges nSeeds := by
  have single (i : Fin (edgeCapacity e nEdges nSeeds)) : (chargeBit e B nSites nEdges w seed i).size ≤ 3 := by
    unfold chargeBit inherited
    cases (candidateEquiv e nEdges seed).symm i with
    | inr _ => exact le_rfl
    | inl r => by_cases hr : r.2.2.val = 2 <;> simp [hr,StatementCircuit.Expr.size]
  have hs := Frame.step_size_le (Frame.initial id) _ 3 single
  simp only [Frame.initial_size,Fintype.card_fin,zero_add] at hs
  simpa only [withCharges,Frame.subst_size,Frame.select_size,Frame.withInput_size,Nat.mul_comm 3] using Nat.add_le_add_left hs f.size

variable (x : Source e B A nSites nEdges nSeeds w → Bool)

omit [NeZero D] in
/-- Site and cable bits, including occupancy, agree with the previous frame. -/
theorem withCharges_table (j : Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w) :
    (withCharges e B nSites nEdges w seed f).eval x (.inl j) = f.eval x j := by
  simp [withCharges]

omit [NeZero D] in
private theorem withCharges_read (i : Fin (edgeCapacity e nEdges nSeeds)) :
    (withCharges e B nSites nEdges w seed f).eval x (.inr i) = (f.eval x (.inr i) &&
      (((candidateEquiv e nEdges seed).symm i).elim
        (fun r => if r.2.2.val = 2 then x (.inr (.inl (r,.inl .charged))) else true)
        (fun _ => true))) := by
  simp only [withCharges,Frame.subst_eval,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,
    Frame.step_eval,chargeBit,StatementCircuit.Expr.eval,Frame.initial_eval,id_eq]
  cases (candidateEquiv e nEdges seed).symm i with
  | inr _ => rfl
  | inl r => by_cases h : r.2.2.val = 2 <;> simp [inherited,h,StatementCircuit.Expr.eval]

variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (src : SourceData e p bin perm positive oldSite old seed dummy first q x)
variable (out : Result e p bin perm positive oldSite old seed dummy first q x (f.eval x))

include src out in
/-- Every physical cable's stored charge is the exact geometric post-mask of the sewn pack. -/
theorem withCharges_edge (z : EdgeShape e p bin perm) :
    (withCharges e B nSites nEdges w seed f).eval x (.inr (edgeRows e p bin perm old seed.toEmbedding z)) =
      postMask p bin perm e positive q z := by
  have present : f.eval x (.inr (edgeRows e p bin perm old seed.toEmbedding z)) = true := (out.occupied _).mpr ⟨z,rfl⟩
  rw [withCharges_read,present,Bool.true_and]
  rcases z with (u | u) | c | ⟨a,v⟩
  · let r : Serializer.Row nEdges D := (old u.val.1,u.val.2,0)
    have hz : edgeRows e p bin perm old seed.toEmbedding (.inl (.inl u)) = candidateEquiv e nEdges seed (.inl r) :=
      (hook_candidate e p bin perm old seed.toEmbedding u).1.trans (candidateEquiv_old e nEdges seed r).symm
    rw [hz,Equiv.symm_apply_apply]
    rfl
  · let r : Serializer.Row nEdges D := (old u.val.1,u.val.2,1)
    have hz : edgeRows e p bin perm old seed.toEmbedding (.inl (.inr u)) = candidateEquiv e nEdges seed (.inl r) :=
      (hook_candidate e p bin perm old seed.toEmbedding u).2.trans (candidateEquiv_old e nEdges seed r).symm
    rw [hz,Equiv.symm_apply_apply]
    rfl
  · let r : Serializer.Row nEdges D := (old c.val.1,c.val.2,2)
    have hz : edgeRows e p bin perm old seed.toEmbedding (.inr (.inl c)) = candidateEquiv e nEdges seed (.inl r) :=
      (retained_candidate e p bin perm old seed.toEmbedding c).trans (candidateEquiv_old e nEdges seed r).symm
    rw [hz,Equiv.symm_apply_apply]
    exact ((src.directory r).flags c.val.1 rfl).1
  · rw [← candidateEquiv_bank e p bin perm old seed a v,Equiv.symm_apply_apply]
    rfl

include out in
/-- Every reserved hole is inactive, independently of its stale inherited charge word. -/
theorem withCharges_hole (i : Fin (edgeCapacity e nEdges nSeeds)) (hi : i ∉ Set.range (edgeRows e p bin perm old seed.toEmbedding)) :
    (withCharges e B nSites nEdges w seed f).eval x (.inr i) = false := by
  have hn : f.eval x (.inr i) = false := Bool.not_eq_true _ |>.mp ((out.occupied i).not.mpr hi)
  rw [withCharges_read,hn,Bool.false_and]

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicEndpointSegmentInput
section
/-! # Wiring a complete successor table into the next segment classifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows CombiningStep VPVNP.VerifierNetwork

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] (B : Type*) [Fintype B]
variable (nSites nEdges w : ℕ) {nSeeds : ℕ} (seed : A ≃ Fin nSeeds)
variable (f : Frame (Source e B A nSites nEdges nSeeds w) (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w))

/-- Select the designated charge and the complete public cable/site table in the exact
input order used by the next epoch's geometric classifier. -/
noncomputable def segmentInput : Frame (Source e B A nSites nEdges nSeeds w)
    (PublicSegments.Raw B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w w) :=
  (withCharges e B nSites nEdges w seed f).select (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl))

/-- The reader costs at most three additional gates per public cable candidate. -/
theorem segmentInput_size : (segmentInput e B nSites nEdges w seed f).size ≤ f.size + 3*edgeCapacity e nEdges nSeeds := by
  rw [segmentInput,Frame.select_size]
  exact withCharges_size e B nSites nEdges w seed f

variable (x : Source e B A nSites nEdges nSeeds w → Bool)

/-- Both the full site payload and the sparse cable fields pass through the selection. -/
theorem segmentInput_table (i : Inputs B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w w) :
    (segmentInput e B nSites nEdges w seed f).eval x (.inr i) = f.eval x (.inl i) :=
  (Frame.select_eval ..).trans (withCharges_table e B nSites nEdges w seed f x (.inl i))

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (src : SourceData e p bin perm positive oldSite old seed dummy first q x)
variable (out : Result e p bin perm positive oldSite old seed dummy first q x (f.eval x))

include out in
/-- The actual successor pointers and widths satisfy the next endpoint join's representation predicate. -/
theorem segmentInput_rows :
    PublicEndpoints.Represents (output e p bin perm positive first q).layout (siteRows e p oldSite seed.toEmbedding)
      (outputRows e p bin perm positive first q old seed.toEmbedding) dummy
      ((segmentInput e B nSites nEdges w seed f).eval x ∘ Sum.inr) := by
  have fields : (segmentInput e B nSites nEdges w seed f).eval x ∘ Sum.inr = f.eval x ∘ Sum.inl :=
    funext (segmentInput_table e B nSites nEdges w seed f x)
  rw [fields]
  exact out.rows

include out in
/-- A public successor site carries exactly the payload supplied by the preceding site circuit. -/
theorem segmentInput_site (s : Fin (siteCapacity e nSites nSeeds)) (j : B) :
    (segmentInput e B nSites nEdges w seed f).eval x (.inr (.inl (s,j))) = x (.inl (s,j)) :=
  (segmentInput_table e B nSites nEdges w seed f x _).trans (out.sites _)

include src out in
/-- The geometric classifier receives the actual post-mask at every occupied cable name. -/
theorem segmentInput_charge (z : EdgeShape e p bin perm) :
    (segmentInput e B nSites nEdges w seed f).eval x (.inl (edgeRows e p bin perm old seed.toEmbedding z)) =
      postMask p bin perm e positive q z :=
  (Frame.select_eval ..).trans (withCharges_edge e B nSites nEdges w seed f x p bin perm positive oldSite old dummy first q src out z)

include out in
/-- Unused physical row numbers arrive at the geometric classifier with a false charge. -/
theorem segmentInput_hole (i : Fin (edgeCapacity e nEdges nSeeds)) (hi : i ∉ Set.range (edgeRows e p bin perm old seed.toEmbedding)) :
    (segmentInput e B nSites nEdges w seed f).eval x (.inl i) = false :=
  (Frame.select_eval ..).trans (withCharges_hole e B nSites nEdges w seed f x p bin perm positive oldSite old dummy first q out i hi)

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancy
section
/-! # Physical occupancy alongside the successor segment table

A live interval can have width zero and a retained cable can have its charge cleared.
The old-cable directory therefore needs the successor serializer's separate occupancy bit.
The same charge computation supplies both this directory and the geometric classifier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows CombiningStep VPVNP.VerifierNetwork

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] (B : Type*) [Fintype B]
variable (nSites nEdges w : ℕ) {nSeeds : ℕ} (seed : A ≃ Fin nSeeds)
variable (f : Frame (Source e B A nSites nEdges nSeeds w)
  (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w))

/-- The geometric segment table together with one independent presence bit per public cable. -/
noncomputable def occupiedSegmentInput : Frame (Source e B A nSites nEdges nSeeds w)
    (Fin (edgeCapacity e nEdges nSeeds) ⊕
      PublicSegments.Raw B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w w) :=
  (withCharges e B nSites nEdges w seed f).select
    (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)))

/-- Keeping the occupancy wires uses the same gates as producing the segment table alone. -/
theorem occupiedSegmentInput_size :
    (occupiedSegmentInput e B nSites nEdges w seed f).size =
      (segmentInput e B nSites nEdges w seed f).size := by
  simp only [occupiedSegmentInput,segmentInput,Frame.select_size]

variable (x : Source e B A nSites nEdges nSeeds w → Bool)

/-- Dropping the presence wires recovers the existing next-epoch reader on every input. -/
theorem occupiedSegmentInput_raw :
    (occupiedSegmentInput e B nSites nEdges w seed f).eval x ∘ Sum.inr =
      (segmentInput e B nSites nEdges w seed f).eval x := by
  funext j
  simp only [Function.comp_apply,occupiedSegmentInput,segmentInput,Frame.select_eval,Sum.elim_inr]

/-- The presence wire is the exact output of the successor serializer. -/
theorem occupiedSegmentInput_flag (i : Fin (edgeCapacity e nEdges nSeeds)) :
    (occupiedSegmentInput e B nSites nEdges w seed f).eval x (.inl i) = f.eval x (.inr i) :=
  (Frame.select_eval ..).trans (withCharges_table e B nSites nEdges w seed f x (.inr i))

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (oldSite : p.layout.Site ↪ Fin nSites)
variable (old : p.layout.Edge ↪ Fin nEdges)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
variable (first : Fin D × Bool) (q : Counts e p bin perm)

/-- Presence is equivalent to having a cable in the actual sewn layout, for all widths. -/
theorem occupiedSegmentInput_occupied
    (out : Result e p bin perm positive oldSite old seed dummy first q x (f.eval x))
    (i : Fin (edgeCapacity e nEdges nSeeds)) :
    (occupiedSegmentInput e B nSites nEdges w seed f).eval x (.inl i) = true ↔
      i ∈ Set.range (outputRows e p bin perm positive first q old seed.toEmbedding) := by
  rw [occupiedSegmentInput_flag]
  exact out.occupied i

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckMean
section
/-!
# Computing the cleared bin means for finite motion candidates

The previous numerator is carried in the mean bank. Each update appends one
weighted dot product over candidates and physical tiles. The extra lane for
the previous numerator permits the same circuit to add it without reading
earlier packs again.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

open PackedDeckCandidate PackedDeckScore ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

variable {B G : Type*} [Fintype B] [Fintype G] {m w : ℕ}

/-- Previous bin numerator plus this pack's exact contribution. -/
def nextNumerator (pnum : Fin m → ℕ) (x : Input B G m w → Bool) (b : B) : ℕ :=
  meanNumerator x b + weighted pnum (fun c => inputCounts x (some c)) b

/-- Per-bin cost, with a single lane for each pair of candidate and tile,
and one additional lane for the previous numerator. -/
def meanCost (G : Type*) [Fintype G] (m w C e : ℕ) : ℕ :=
  let I := Option (Fin m × G)
  Fintype.card I * (2*w) +
    (1 + Fintype.card I * (C*(w+1)^e) + queryCost (batchBits I Unit) 0 (sumBits I (2*w)))

/-- Sorting contributes a logarithmic-width polynomial per physical lane.
The estimate also covers the empty candidate list. -/
theorem meanCost_le (G : Type*) [Fintype G] (m w C e : ℕ) :
    let n := m * Fintype.card G + 1
    let b := Nat.clog 2 (n+1)
    meanCost G m w C e ≤ n*(2*w) + (1+n*(C*(w+1)^e)+2400*(n+1)*(b+w+1)^3) := by
  let I := Option (Fin m × G)
  let n := m * Fintype.card G + 1
  let b := Nat.clog 2 (n+1)
  have hn : Fintype.card I = n := by simp [I,n]
  have hb : batchBits I Unit = b := by simp [batchBits,hn,b]
  have hw : sumBits I (2*w) = 2*w+b := by simp [sumBits,hn,b]
  have hp : 2^b ≤ 2*(n+1) := by
    have hs := PackedHistogram.layout_size I Unit (by simp)
    simpa [b, hn] using hs.le
  have h₁ : b + 0 + (2*w+b) + 1 ≤ 2*(b+w+1) := by omega
  have hquery := (queryCost_le b 0 (2*w+b)).trans
    (Nat.mul_le_mul hp (Nat.mul_le_mul_left 150 (Nat.pow_le_pow_left h₁ 3)))
  have he : queryCost b 0 (2*w+b) ≤ 2400*(n+1)*(b+w+1)^3 := by
    exact hquery.trans_eq (by ring)
  change Fintype.card I*(2*w) + (1+Fintype.card I*(C*(w+1)^e)+
    queryCost (batchBits I Unit) 0 (sumBits I (2*w))) ≤ _
  rw [hn,hb,hw]
  exact Nat.add_le_add_left (Nat.add_le_add_left he _) _

/-- Compute all updated bin numerators simultaneously. The word width is
shared with the finite-candidate score and sufficient final range implies
exact output for each bin. -/
theorem numeratorFrames :
    ∃ C e : ℕ, ∀ (B G : Type*) [Fintype B] [Fintype G] (m w : ℕ) (_ : 0 < w)
      (pnum : Fin m → ℕ) (_ : ∀ c, pnum c < 2^w),
      ∃ f : Frame (Input B G m w) (B × Fin w), f.size ≤ 1 + Fintype.card B * meanCost G m w C e ∧
        ∀ (x : Input B G m w → Bool) (b : B),
          value (fun j => f.eval x (b,j)) = nextNumerator pnum x b % 2^w := by
  obtain ⟨C,e,makeDot⟩ := dotFrames
  refine ⟨C,e,?_⟩
  intro B G instB instG m w hw pnum hp
  let I := Option (Fin m × G)
  let weight : I → Fin (2^w)
    | none => ⟨1,one_lt_pow₀ (by decide) (by omega)⟩
    | some p => ⟨pnum p.1,hp p.1⟩
  let raw (b : B) : I → Fin w → Input B G m w
    | none, j => .inr (b,j)
    | some p, j => .inl (some p.1,b,p.2,j)
  let pin (b : B) (z : I × (Fin w ⊕ Fin w)) : Expr (Input B G m w) :=
    z.2.elim (fun j => .const ((numberWords w).symm (weight z.1) j)) (fun j => .input (raw b z.1 j))
  let pins (b : B) := (Frame.initial id).step (pin b)
  obtain ⟨dot,hs,heval⟩ := makeDot I w
  have hwidth : w ≤ sumBits I (2*w) := by dsimp [sumBits]; omega
  let one (b : B) := Word.trim hwidth (dot.subst (pins b))
  have hpin (b : B) : (pins b).size ≤ Fintype.card I*(2*w) := by
    have h := Frame.step_size_le (Frame.initial id) (pin b) 1 (fun p => by rcases p with ⟨i,j|j⟩ <;> rfl)
    simpa [pins,two_mul] using h
  have hsize (b : B) : (one b).size ≤ meanCost G m w C e := by
    simpa only [one,Word.trim,Frame.select_size,Frame.subst_size,meanCost] using Nat.add_le_add (hpin b) hs
  have hval (x : Input B G m w → Bool) (b : B) :
      value ((one b).eval x) = nextNumerator pnum x b % 2^w := by
    rw [show value ((one b).eval x) = value ((dot.subst (pins b)).eval x) % 2^w from Word.trim_value ..]
    have hd : (dot.subst (pins b)).eval x = dot.eval ((pins b).eval x) :=
      funext (Frame.subst_eval dot (pins b) x)
    rw [hd,heval]
    have hleft (i : I) : (fun j => (pins b).eval x (i,Sum.inl j)) = (numberWords w).symm (weight i) := by
      funext j; simp [pins,pin,StatementCircuit.Expr.eval]
    have hright (i : I) : (fun j => (pins b).eval x (i,Sum.inr j)) = x ∘ raw b i := by
      funext j; simp [pins,pin,StatementCircuit.Expr.eval]
    simp_rw [hleft,value_encode,hright]
    congr 1
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    simp only [weight,raw,one_mul,nextNumerator,weighted,Finset.mul_sum,inputCounts,meanNumerator,Function.comp_def]
  obtain ⟨all,ha,hal⟩ := Crossing.exists_parallelFrames (out := fun _ : B => Fin w) one
  let f := all.select fun p : B × Fin w => ⟨p.1,p.2⟩
  refine ⟨f,?_,?_⟩
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hsize b)
    simpa [f] using ha.trans (Nat.add_le_add_left h 1)
  · intro x b
    have hrow : (fun j => f.eval x (b,j)) = (one b).eval x := by funext j; simp [f,hal]
    rw [hrow,hval]

/-- Retain the physical count banks and replace the old numerator by the
updated one. The finite-candidate comparison accepts this output directly. -/
theorem updateFrames :
    ∃ C e : ℕ, ∀ (B G : Type*) [Fintype B] [Fintype G] (m w : ℕ) (_ : 0 < w)
      (pnum : Fin m → ℕ) (_ : ∀ c, pnum c < 2^w),
      ∃ f : Frame (Input B G m w) (Input B G m w), f.size ≤ 1 + Fintype.card B * meanCost G m w C e ∧
        (∀ x j, f.eval x (.inl j) = x (.inl j)) ∧
        ∀ x b, nextNumerator pnum x b < 2^w → meanNumerator (f.eval x) b = nextNumerator pnum x b := by
  obtain ⟨C,e,h⟩ := numeratorFrames
  refine ⟨C,e,?_⟩
  intro B G instB instG m w hw pnum hp
  obtain ⟨f,hs,hval⟩ := h B G m w hw pnum hp
  let out := f.withInput.select (Sum.elim (fun j => .inl (.inl j)) Sum.inr)
  refine ⟨out,by simpa [out] using hs,fun _ _ => by simp [out],?_⟩
  intro x b hb
  have he : (fun j => out.eval x (.inr (b,j))) = (fun j => f.eval x (b,j)) := by funext j; simp [out]
  rw [meanNumerator,he,hval,Nat.mod_eq_of_lt hb]

end PackedDeckMean

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckCandidateScore
section
/-! # Computing the entire score of each finite candidate before any digit is chosen -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open PackedDeckScore ParseBatchSort VPVNP.VerifierNetwork

variable {B G : Type*} [Fintype B] [Fintype G] {m w : ℕ}

/-- Scalar formula applied to the four computed moments in one bin. -/
def scalar (D n : ℕ) : Bool → Word.Formula (Fin 4)
  | false => .add (.mul (.num (D*n)) (.var 3)) (.mul (.mul (.num (2*D)) (.var 1)) (.var 2))
  | true => .mul (.mul (.num (2*n)) (.var 0)) (.var 2)

/-- Per-bin positive or negative score before reducing to the working width. -/
def charge (D : ℕ) (x : Input B G m w → Bool) (i : Fin m) (neg : Bool) (t : B) : ℕ :=
  (scalar D (Fintype.card G) neg).eval (moment x i t)

private theorem scalar_nodes (D n : ℕ) (neg : Bool) : (scalar D n neg).nodes ≤ 9 := by
  cases neg <;> simp [scalar, Word.Formula.nodes]

/-- Gates per bin and channel, including all moment computations. -/
def scalarCost (G : Type*) [Fintype G] (w C e M z : ℕ) :=
  momentCost G w C e + 9*(M*(w+1)^z+w*(16*w+22)+1)

/-- All scalar charge circuits use the same constants, independent of the group and candidate list. -/
theorem scalarFrames :
    ∃ C e M z : ℕ, ∀ (B : Type*) (G : Type*) [Fintype B] [Fintype G] (m w D : ℕ)
      (i : Fin m) (neg : Bool) (t : B),
      ∃ f : Frame (Input B G m w) (Fin w), f.size ≤ scalarCost G w C e M z ∧
        ∀ x, value (f.eval x) = charge D x i neg t % 2^w := by
  obtain ⟨C,e,hfields⟩ := exists_moments
  obtain ⟨M,z,hmul⟩ := StackFrame.multiplicationFrames
  refine ⟨C,e,M,z,?_⟩
  intro B G instB instG m w D i neg t
  obtain ⟨fields,hf,he⟩ := hfields B G m w i t
  obtain ⟨mul,hs,hm⟩ := hmul w
  let p := scalar D (Fintype.card G) neg
  refine ⟨(p.compile mul).subst fields, ?_, ?_⟩
  · rw [Frame.subst_size]
    apply Nat.add_le_add hf
    apply (p.compile_size mul).trans
    apply Nat.mul_le_mul (scalar_nodes ..)
    omega
  · intro x
    have hw : ((p.compile mul).subst fields).eval x = (p.compile mul).eval (fields.eval x) :=
      funext fun j => Frame.subst_eval _ _ _ _
    rw [hw, p.compile_value _ hm]
    have hfield : (fun l => value (fun j => fields.eval x (l,j))) = fun l => moment x i t l % 2^w :=
      funext (he x)
    rw [hfield, p.eval_mod]
    rfl

/-- Cost of aggregating one signed score channel over all relative bins. -/
def channelCost (B G : Type*) [Fintype B] [Fintype G] (w C e M z : ℕ) :=
  1 + Fintype.card B*scalarCost G w C e M z + queryCost (batchBits B Unit) 0 (sumBits B w)

/-- The accumulated wide channels give the two exact integer numerators. -/
theorem scoreFrames :
    ∃ C e M z : ℕ, ∀ (B : Type*) (G : Type*) [Fintype B] [Fintype G] (m w D : ℕ),
      ∃ f : Frame (Input B G m w) (ScorePin m (sumBits B w)),
        f.size ≤ 1 + m*2*channelCost B G w C e M z ∧
        ∀ x, (∀ i neg t, charge D x i neg t < 2^w) →
          ∀ i neg, channel (f.eval x) i neg =
            if neg then negative (meanNumerator x) (inputCounts x (some i))
            else positive D (inputCounts x none) (inputCounts x (some i)) := by
  obtain ⟨C,e,M,z,h⟩ := scalarFrames
  refine ⟨C,e,M,z,?_⟩
  intro B G instB instG m w D
  choose sf hsize he using h B G m w D
  have per (ij : Fin m × Bool) := Crossing.exists_parallelFrames (out := fun _ : B => Fin w) (sf ij.1 ij.2)
  choose terms ht hb using per
  let out (ij : Fin m × Bool) :=
    (sumFrame B w).subst ((terms ij).select (fun tj : B × Fin w => ⟨tj.1,tj.2⟩))
  obtain ⟨all,ha,hval⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin m × Bool => Fin (sumBits B w)) out
  let names (p : ScorePin m (sumBits B w)) : Σ _ : Fin m × Bool, Fin (sumBits B w) := ⟨(p.1,p.2.1),p.2.2⟩
  refine ⟨all.select names, ?_, ?_⟩
  · have hc (ij : Fin m × Bool) : (out ij).size ≤ channelCost B G w C e M z := by
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hsize ij.1 ij.2 t)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at hh
      simp only [out, Frame.subst_size, Frame.select_size, channelCost]
      exact Nat.add_le_add ((ht ij).trans (Nat.add_le_add_left hh 1)) (sumFrame_size ..)
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun ij _ => hc ij)
    simpa only [Frame.select_size, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_id] using ha.trans (Nat.add_le_add_left hh 1)
  · intro x fits i neg
    let y := ((terms (i,neg)).select (fun tj : B × Fin w => ⟨tj.1,tj.2⟩)).eval x
    have hs : channel ((all.select names).eval x) i neg = value ((sumFrame B w).eval y) := by
      apply congrArg value
      funext j
      simp only [Frame.select_eval, names, hval, out, Frame.subst_eval, y]
    have hy (t : B) : value (fun j => y (t,j)) = charge D x i neg t := by
      have hh := he i neg t x
      rw [Nat.mod_eq_of_lt (fits i neg t)] at hh
      simpa only [y, Frame.select_eval, hb] using hh
    rw [hs, sumFrame_value]
    simp only [hy]
    cases neg <;> rfl

/-- A full deterministic finite-candidate comparison chooses the first minimum of the exact
unconditioned rational increment, including the candidate-dependent squared norm. -/
theorem exists_choice :
    ∃ C e M z : ℕ, ∀ (B : Type*) (G : Type*) [Fintype B] [Fintype G] [Group G]
      (m w D : ℕ) (_ : 0 < D),
      ∃ f : Frame (Input B G m w) (Fin m),
        f.size ≤ 1 + m*2*channelCost B G w C e M z +
          m*m*(sumBits B w+1)*(16*(sumBits B w+1)+22) + m*((15*(sumBits B w+1)+3)*m+1) ∧
        ∀ x (base mean : B → ℚ), (∀ t, (D:ℚ)*(base t+mean t) = meanNumerator x t) →
          (∀ i neg t, charge D x i neg t < 2^w) →
          ∀ i, f.eval x i = true ↔ (List.finRange m).argmin
            (fun l => uniformScore (inputCounts x none) (inputCounts x (some l)) base mean) = some i := by
  obtain ⟨C,e,M,z,h⟩ := scoreFrames
  refine ⟨C,e,M,z,?_⟩
  intro B G instB instG groupG m w D hd
  obtain ⟨f,hf,he⟩ := h B G m w D
  refine ⟨(compare m (sumBits B w)).subst f, ?_, ?_⟩
  · rw [Frame.subst_size]
    simpa only [Nat.add_assoc] using Nat.add_le_add hf (compare_size m (sumBits B w))
  · intro x base mean ht fits i
    rw [Frame.subst_eval]
    apply compare_eval
    intro j l
    simp only [he x fits, ite_false, ite_true, Bool.false_eq_true]
    exact (score_le_iff D hd (meanNumerator x) (inputCounts x none) (inputCounts x (some j))
      (inputCounts x (some l)) base mean ht).symm

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI
end
