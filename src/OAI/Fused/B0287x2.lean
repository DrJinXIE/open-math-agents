-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0287x1
import OAI.Fused.B0270x6
import OAI.Fused.B0256
import OAI.Fused.B0242
import OAI.Fused.B0232
import OAI.Fused.B0249x1
import OAI.Fused.B0257x0

-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySiteTail
section
/-! # Public ordinals bounding the merged record and report fields of a cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open private finRange_split from OAI.Fused.B0287x1

variable {C : ℕ} {S Orig : Type}

/-- Local offset of the record count after the two header words and all public boxes. -/
def Directory.tailStart (D : Directory S Orig C) (c : Fin C) : ℕ :=
  (select c (D.headers++D.boxRows)).length

/-- Length of the final public chunk (merged sparse records and report vectors). -/
def Directory.tailSize (D : Directory S Orig C) (c : Fin C) : ℕ :=
  (fieldList record (D.cellRecords c) ++ fieldList vector (D.reports c)).length

/-- The first word of the final public chunk is the cell's row count, and the
last is the final word of its nonempty report section. These are global ordinals
in different sections, but all intervening words of other cells are skipped by
the stable geometry sort. -/
def Directory.tailSpan (D : Directory S Orig C) (c : Fin C) :
    Span D.words c (D.tailStart c) (D.tailSize c) := by
  let counts := fun a : Fin C => [(D.cellRecords a).length]
  let reports := fun a : Fin C => fieldList vector (D.reports a)
  let preCount := D.headers ++ D.boxRows ++ siteRows id counts ((List.finRange C).take c.val)
  let postCount := siteRows id counts ((List.finRange C).drop (c.val+1)) ++ D.recordRows ++ D.reportRows
  let preReport := D.headers ++ D.boxRows ++ D.counts ++ D.recordRows ++
    siteRows id reports ((List.finRange C).take c.val)
  let postReport := siteRows id reports ((List.finRange C).drop (c.val+1))
  have hc : D.words = preCount++tag c (counts c)++postCount := by
    simp only [Directory.words,Directory.counts,finRange_split counts c,preCount,postCount,counts,List.append_assoc]
  have hr : D.words = preReport++tag c (reports c)++postReport := by
    simp only [Directory.words,Directory.reportRows,finRange_split reports c,preReport,postReport,reports,List.append_assoc]
  have cspan := span c preCount (counts c) postCount hc (by simp [counts])
  have rspan := span c preReport (reports c) postReport hr (by simp [reports,fieldList])
  have before : (select c preCount).length = D.tailStart c := by
    simp [preCount,Directory.tailStart,cell_prefix_empty]
  have records : select c D.recordRows = (D.cellRecords c).flatMap record := by
    simp [Directory.recordRows,Directory.cellRecords,select_sites,List.flatMap_assoc]
  have last : (select c preReport).length+(reports c).length-1 = D.tailStart c+D.tailSize c-1 := by
    simp only [preReport,select_append,cell_prefix_empty,List.append_nil,Directory.counts,select_cells,
      records,reports,Directory.tailStart,Directory.tailSize,List.length_append,List.length_nil,fieldList,List.length_cons]
    omega
  exact ⟨before ▸ cspan.first,last ▸ rspan.last⟩

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSpecializedFlatReplay
section
/-! # Flat, field-specialized output on the chosen public histories

The last physical move is read on its unrenumbered output. Prior nodes may
store their edges in any prescribed order. The flat output ports and every
original power-word position use the same copy permutation as the reference
epoch. For public systems which include dense ordering in the transition
itself, the stored flat terminal is also available directly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Replay
open Crossing Shortening Adaptive Packing PlacedStep
open scoped BigOperators Classical

universe u

variable {k steps exp D : ℕ} {P Team Param Gadget E : Type}
  [Fintype Team] [Fintype Param] [Field E] {bits : P → ℕ} {A : ℕ → Type u}

/-- Finiteness of the flat replay input ports, independent of the scalar field. -/
local instance specializedFlatBatchFinite {n : ℕ} : Fintype (Port k Team n) := batchFinite k Team n

/-- Flatten the ports of a network independently of any scalar table. -/
abbrev flatLayout (n : ℕ) (M : Network D (Port k P n) (width bits k n)) :=
  (flattenPack n (⟨M, fun _ _ _ => ()⟩ : Pack D _ _ Unit)).layout

variable (S : System k steps A) (net : ∀ n, A n → Network D (Port k P n) (width bits k n))
  (move : PublicTransition S net Team Param Gadget exp)

/-- Flatten a prescribed public system's actual stored terminal layout, preserving
the exact row-major leaf label on every unary power word. -/
noncomputable def publicFlat (n : ℕ) (hn : n ≤ steps) (a : Fin (k ^ n) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (net 0 (a j)))
    (q : (S.histories n hn (leavesEquiv k _ n a)).Index) :
    Tracked (Fin (k ^ n) × Team) Param Gadget exp
      (flatLayout n (net n ((S.layer n).state ((S.histories n hn (leavesEquiv k _ n a)).term q)))) := by
  let s := publicReplay S net move n hn _ (flatInputs _ n a t) q
  exact ⟨s.flat.tags, s.flat.words.relabel (portEquiv k Team n).symm⟩

/-- The physical stored flat terminals of any exact public transition give the
full input product, even when the public choices and scalar evaluation live
over different fields. -/
theorem publicFlat_sum (values : Gadget → E) (exactMove : PublicTransition.Exact S net move values)
    (n : ℕ) (hn : n ≤ steps) (a : Fin (k ^ n) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (net 0 (a j)))
    (x : Ports (fun q : Fin (k ^ n) × P => bits q.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((publicFlat S net move n hn a t q).valued values).tensor x := by
  exact (flat_input_value (net 0) values n a t x).symm.trans
    (sum_publicReplay S net move values exactMove n hn _ (flatInputs _ n a t) (nestedPorts bits k n x))

variable {m : ℕ} [NeZero D] {I K : Type} [Fintype I] [Field K]
  {B : Fin steps → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
  {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F) (y : e.Entry → E)
  (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- Specialized private entries just before the storage permutation of the last
round, on the reference program's true geometric output layout. -/
noncomputable def specializedExecuted :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
      Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a →
      (q : (F.system.histories n hn a).Index) →
      Tracked (Port k Team n) Param Gadget exp (F.executed n ((F.system.histories n hn a).term q)).pack.layout
  | 0, _, _, t, _ => t
  | n+1, hn, a, t, q => by
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => state F n hj.le (a j) (q.1 j)
    exact Tracked.specializedOutput e y hy pos (F.step i c)
      (fun j => specializedReplay F save y hy pos n hj.le (a j) (t j) (q.1 j)) q.2

/-- The actually saved state and the actually executed final move have the same
conditioned tensor at every fixed profile, despite any cable renumbering. -/
theorem specializedExecuted_tensor (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (t : Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a)
    (q : (F.system.histories n hn a).Index) (values : Gadget → E) (x : Ports (width bits k n)) :
    ((specializedReplay F save y hy pos n hn a t q).valued values).tensor x =
      ((specializedExecuted F save y hy pos n hn a t q).valued values).tensor x := by
  cases n with
  | zero => rfl
  | succ n =>
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => state F n hj.le (a j) (q.1 j)
    exact Storage.tracked_tensor (save i c q.2) _ values x

/-- The specialized tagged terminal summand on the chosen physical histogram,
flattened with exactly the public epoch's row-major external port order. -/
noncomputable def specializedTerminal (a : Fin (k ^ steps) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout) (q : F.Hist a) :
    Tracked (Fin (k ^ steps) × Team) Param Gadget exp (flattenPack steps (F.terminal a q).pack).layout := by
  let s := specializedExecuted F save y hy pos steps le_rfl (leavesEquiv k _ steps a) (flatInputs _ steps a t) q
  exact ⟨s.flat.tags, s.flat.words.relabel (portEquiv k Team steps).symm⟩

/-- Summing the specialized flat tensors over exactly the reference-field
histories preserves the entire formal polynomial on each external input. -/
theorem specializedTerminal_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (a : Fin (k ^ steps) → A 0) (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout)
    (x : Ports (fun q : Fin (k ^ steps) × P => bits q.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : F.Hist a, ((specializedTerminal F save y hy pos a t q).valued values).tensor x := by
  let leaf := fun a => (view 0 a).pack.layout
  let tree := leavesEquiv k _ steps a
  let t' := flatInputs leaf steps a t
  refine (flat_input_value leaf values steps a t x).symm.trans ?_
  refine (sum_specializedReplay F save y hy pos values lookup steps le_rfl tree t' (nestedPorts bits k steps x)).trans ?_
  apply Finset.sum_congr rfl
  intro q _
  exact specializedExecuted_tensor F save y hy pos steps le_rfl tree t' q values (nestedPorts bits k steps x)

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewPhysical
section
/-! # Sewing the actual partner fields on a compressed physical pack

An original processor input keeps its initial block number through the
history, although the host of that block moves and its sparse name may
change. A paired interval uses the two resulting stored vertices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical

variable {R r w link g D : ℕ} {P : Type}
    {N M : Network D P (fun _ => 1)} {physical : PublicPort R r w link ≃ P}

/-- The initial block of a fine public processor slot, in team-local order. -/
def rawBlock (g : ℕ) (p : PublicPort R r w link) : Fin (R+1) × ℕ :=
  (p.1, (p.2.1.val*(2*w+R*link) + p.2.2.val)/g)

/-- The real final vertex occupied by each original input block. -/
structure BlockHosts (N : Network D P (fun _ => 1)) (physical : PublicPort R r w link ≃ P) (g : ℕ) where
  /-- Vertex where the original team and block are read. -/
  host : Fin (R+1) × ℕ → N.Site
  attach : ∀ p, N.attach (physical p) = host (rawBlock g p)

/-- The initial block association persists under an actual retained-site map. -/
def BlockHosts.retained (h : BlockHosts N physical g) (s : Retains N M) : BlockHosts M physical g :=
  ⟨s.site ∘ h.host,fun p => (s.attach _).trans (congrArg s.site (h.attach p))⟩

/-- Actual live cable intervals, obtained by cutting each processor's
partner field at the site-block boundaries at both ends. -/
abbrev Cables (R r w link g : ℕ) :=
  Pieces (fieldStart (R := R) (r := r) w (2*w+R*link) link) g link

/-- Number of ordered bit positions in the physical cable interval. -/
abbrev cableWidth (c : Cables R r w link g) := pieceWidth _ _ c

/-- The exterior bit named by each physical cable and offset. -/
noncomputable def cableBits (R r w link g : ℕ) :
    (Σ c : Cables R r w link g, Fin (cableWidth c)) ≃ Exterior R r link :=
  (pieceBits _ g).trans (Equiv.prodAssoc _ _ _)

/-- This physical cable bit names the unordered team pair, the original
processor, and the increasing offset within that partner field. -/
theorem cableBits_at (c : Cables R r w link g) (j : Fin (cableWidth c)) :
    cableBits R r w link g ⟨c,j⟩ = (c.1.1,c.1.2,pieceOffset _ _ c j) := rfl

/-- The actual pairing at the terminal host, with literals and pins still free. -/
noncomputable def BlockHosts.bundle (h : BlockHosts N physical g) :
    Bundle N (FreePort R r w) (Cables R r w link g) cableWidth where
  ports := ((Equiv.sumCongr (Equiv.refl _) ((Equiv.refl Bool).prodCongr (cableBits R r w link g))).trans
    (publicPortEquiv R r w link)).trans physical
  endpoint c side := h.host (fieldBlock w (2*w+R*link) link g c side)
  atEnd c side j := by
    change N.attach (physical (publicPortEquiv R r w link
      (.inr (side,c.1.1,c.1.2,pieceOffset _ _ c j)))) = _
    rw [h.attach, publicPortEquiv_exterior, fieldBlock_bit w (2*w+R*link) link g c side j]
    simp only [rawBlock, Nat.add_assoc]

/-- Assigning the physical interval words is exactly assigning one Boolean
to each original exterior wire in the diagonal. -/
noncomputable def exteriorAssignments (R r w link g : ℕ) :
    (Exterior R r link → Bool) ≃ Ports (cableWidth (R := R) (r := r) (w := w) (link := link) (g := g)) :=
  ((cableBits R r w link g).symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.piCurry fun _ _ => Bool)

/-- Each bit of the resulting interval word reads the same global wire
assignment as the two physical ends. -/
theorem exteriorAssignments_at (ext : Exterior R r link → Bool) (c : Cables R r w link g)
    (j : Fin (cableWidth c)) :
    exteriorAssignments R r w link g ext c j = ext (cableBits R r w link g ⟨c,j⟩) := rfl

variable {t d inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    {physical : PublicPort R r (G.program.length+t) link ≃ P} (h : BlockHosts N physical g)

/-- The joined inputs, with the physical free literal and pin values, are
the actual prewired processor words at every public slot. -/
theorem physical_inputs (pin : Fin d → Bool) (ext : Exterior R r link → Bool) :
    h.bundle.joined (fun p _ => freeBits G pin p) (exteriorAssignments R r _ link g ext) =
      fun p _ => Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2 := by
  funext p j
  obtain ⟨s,rfl⟩ := h.bundle.ports.surjective p
  rw [Bundle.joined, Equiv.symm_apply_apply]
  let z := (Equiv.sumCongr (Equiv.refl (FreePort R r (G.program.length+t)))
    ((Equiv.refl Bool).prodCongr (cableBits R r (G.program.length+t) link g))) s
  change Bundle.slotValue _ _ s j =
    Prewire.publicBits G (physical.symm (physical (publicPortEquiv R r _ link z))).1 pin ext
      (physical.symm (physical (publicPortEquiv R r _ link z))).2
  rw [physical.symm_apply_apply, publicBits_at G pin ext z]
  cases s <;> rfl

/-- The contraction of this genuine post-sew network on the supplied
literals and pin equals the sum over the original physical exterior
variables, over any coefficient semiring. -/
theorem physical_value {S : Type*} [CommSemiring S] (T : N.Tables S) (pin : Fin d → Bool) :
    h.bundle.layout.value (h.bundle.tables T) (fun p _ => freeBits G pin p) =
      ∑ ext : Exterior R r link → Bool, N.value T
        (fun p _ => Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2) := by
  rw [h.bundle.value]
  let eqv := exteriorAssignments R r (G.program.length+t) link g
  apply Fintype.sum_equiv eqv.symm
  intro y
  exact congrArg (N.value T) ((congrArg (h.bundle.joined _) (eqv.apply_symm_apply y).symm).trans
    (physical_inputs G h pin (eqv.symm y)))

/-- The same physical sum retains the unary owners and the formal
parameter and gadget factors that the cube evaluator consumes. -/
theorem physical_tracked {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [CommSemiring E]
    {b : ℕ} (t0 : Tracked Team Param Gadget b N) (values : Gadget → E) (pin : Fin d → Bool) :
    ((h.bundle.tracked t0).valued values).tensor (fun p _ => freeBits G pin p) =
      ∑ ext : Exterior R r link → Bool, (t0.valued values).tensor
        (fun p _ => Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2) :=
  physical_value G h (t0.valued values).table pin

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalTileLookup
section
/-! # Original fine input lane of a terminal team tile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

open scoped Classical

variable {R r w link g : ℕ}

/-- Fine inputs after sewing, with both ends of a cable distinguished. -/
abbrev Slot (R r w link g : ℕ) :=
  FreePort R r w ⊕ (Bool × Σ c : Cables R r w link g, Fin (cableWidth c))

/-- Decode the public port of a free bit or a physical cable bit. -/
noncomputable def port (R r w link g : ℕ) : Slot R r w link g ≃ PublicPort R r w link :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.refl Bool).prodCongr (cableBits R r w link g))).trans
    (publicPortEquiv R r w link)

/-- The slot at a lane of a tile, including the unoccupied suffix of the final tile. -/
noncomputable def lookup (u : Fin (R+1)) (tile : ℕ) (j : Fin g) : Option (Slot R r w link g) :=
  if h : tile*g+j.val < r*(2*w+R*link) then
    some ((port R r w link g).symm (u,finProdFinEquiv.symm ⟨tile*g+j.val,h⟩)) else none

/-- An occupied lane is identified uniquely by its original team and ordinal. -/
theorem lookup_some (u : Fin (R+1)) (tile : ℕ) (j : Fin g) (a : Slot R r w link g) :
    lookup u tile j = some a ↔ (port R r w link g a).1 = u ∧
      (teamOrdinal (port R r w link g a)).val = tile*g+j.val := by
  unfold lookup
  split
  next h =>
    rw [Option.some.injEq,Equiv.symm_apply_eq]
    constructor
    · intro H
      rw [← H]
      exact ⟨rfl,congrArg Fin.val (finProdFinEquiv.apply_symm_apply _)⟩
    · rintro ⟨hu,hj⟩
      exact Prod.ext hu.symm (finProdFinEquiv.symm_apply_eq.mpr (Fin.ext hj.symm))
  next h =>
    constructor
    · intro H; cases H
    · rintro ⟨_,hj⟩
      exact (h (hj ▸ (teamOrdinal (port R r w link g a)).isLt)).elim

/-- Unoccupied lanes are exactly those after the processor array. -/
theorem lookup_none (u : Fin (R+1)) (tile : ℕ) (j : Fin g) :
    lookup (r := r) (w := w) (link := link) u tile j = none ↔ r*(2*w+R*link) ≤ tile*g+j.val := by
  unfold lookup
  split <;> simp_all

/-- A retained free lane has the same physical tile and within-tile offset. -/
theorem lookup_free_lane {V : ℕ} (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (u : Fin (R+1)) (tile : Fin V) (j : Fin g) (f : FreePort R r w)
    (h : lookup (link := link) u tile.val j = some (.inl f)) :
    freeLane hg room f = ⟨(u,tile),j⟩ := by
  obtain ⟨hu,hj⟩ := (lookup_some ..).mp h
  change (publicPortEquiv R r w link (.inl f)).1 = u at hu
  change (teamOrdinal (publicPortEquiv R r w link (.inl f))).val = tile.val*g+j.val at hj
  let p := publicPortEquiv R r w link (.inl f)
  have div : (teamOrdinal p).val/g = tile.val := (Nat.div_eq_iff hg).mpr (by dsimp [p]; rw [hj]; have := j.isLt; omega)
  have rem : (teamOrdinal p).val%g = j.val := by
    have H := Nat.div_add_mod' (teamOrdinal p).val g
    rw [div] at H
    dsimp only [p] at H ⊢
    omega
  exact Sigma.ext (Prod.ext hu (Fin.ext div)) (heq_of_eq (Fin.ext rem))

/-- Absolute processor-array position of the first lane of this directed cable end. -/
def cableStart (s : Bool) (c : Cables R r w link g) :=
  c.1.2.val*(2*w+R*link)+w+(fieldRank c.1.1 s).val*link + (pieceBounds (fieldStart w (2*w+R*link) link) g c).1

/-- Cable bit ordinals form an affine interval in the original physical input. -/
theorem cable_ordinal (hg : 0 < g) (s : Bool) (c : Cables R r w link g) (j : Fin (cableWidth c)) :
    (teamOrdinal (port R r w link g (.inr (s,⟨c,j⟩)))).val = cableStart s c+j.val := by
  change (teamOrdinal (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j)))).val = _
  rw [publicPortEquiv_exterior,teamOrdinal_val]
  dsimp only
  rw [pieceOffset_eq_start_add _ _ hg c j]
  change c.1.2.val*(2*w+R*link)+(w+((fieldRank c.1.1 s).val*link+_)) =
    c.1.2.val*(2*w+R*link)+w+(fieldRank c.1.1 s).val*link+_+j.val
  omega

/-- The team at a sewn cable end is the same original team at each lane. -/
theorem cable_team (s : Bool) (c : Cables R r w link g) (j : Fin (cableWidth c)) :
    (port R r w link g (.inr (s,⟨c,j⟩))).1 = fieldTeam c.1.1 s := by
  change (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j))).1 = _
  rw [publicPortEquiv_exterior]

/-- A positive lookup belongs to the physical endpoint's tile. -/
theorem lookup_fieldBlock (u : Fin (R+1)) (tile : ℕ) (k : Fin g) (s : Bool) (c : Cables R r w link g)
    (j : Fin (cableWidth c)) (h : lookup u tile k = some (.inr (s,⟨c,j⟩))) :
    fieldBlock w (2*w+R*link) link g c s = (u,tile) := by
  have hg : 0 < g := Nat.zero_lt_of_lt k.isLt
  obtain ⟨hu,hj⟩ := (lookup_some ..).mp h
  rw [cable_team] at hu
  change (teamOrdinal (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j)))).val = _ at hj
  rw [publicPortEquiv_exterior,teamOrdinal_val] at hj
  rw [fieldBlock_bit w (2*w+R*link) link g c s j]
  apply Prod.ext hu
  apply (Nat.div_eq_iff hg).mpr
  dsimp only at hj ⊢
  have := k.isLt
  omega

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalTileFree
section
/-! # Convexity of the free literal and pin lanes within one initial block -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

variable {R r w link g : ℕ}
local notation "stride" => 2*w+R*link

private theorem free_outside (f : FreePort R r w) (p : Fin r) :
    (teamOrdinal (port R r w link g (.inl f))).val < p.val*stride+w ∨
    p.val*stride+w+R*link ≤ (teamOrdinal (port R r w link g (.inl f))).val := by
  obtain ⟨u,t,z⟩ := f
  have before (h : t < p) : (t.val+1)*stride ≤ p.val*stride :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
  have after (h : p < t) : (p.val+1)*stride ≤ t.val*stride :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
  rcases z with z | z
  · change (teamOrdinal (publicPortEquiv R r w link (.inl (u,t,.inl z)))).val < _ ∨ _ ≤ (teamOrdinal (publicPortEquiv R r w link (.inl (u,t,.inl z)))).val
    rw [publicPortEquiv_literal,teamOrdinal_val]
    dsimp only
    have hz := z.isLt
    rcases lt_trichotomy t p with h | rfl | h
    · have hb := before h; rw [Nat.succ_mul] at hb; omega
    · omega
    · have hb := after h; rw [Nat.succ_mul] at hb; omega
  · change (teamOrdinal (publicPortEquiv R r w link (.inl (u,t,.inr z)))).val < _ ∨ _ ≤ (teamOrdinal (publicPortEquiv R r w link (.inl (u,t,.inr z)))).val
    rw [publicPortEquiv_pin,teamOrdinal_val]
    dsimp only
    have hz := z.isLt
    rcases lt_trichotomy t p with h | rfl | h
    · have hb := before h; rw [Nat.succ_mul] at hb; omega
    · omega
    · have hb := after h; rw [Nat.succ_mul] at hb; omega

private theorem cable_inside (s : Bool) (c : Cables R r w link g) (j : Fin (cableWidth c)) :
    let a := (teamOrdinal (port R r w link g (.inr (s,⟨c,j⟩)))).val
    c.1.2.val*stride+w ≤ a ∧ a < c.1.2.val*stride+w+R*link := by
  change _ ≤ (teamOrdinal (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j)))).val ∧
    (teamOrdinal (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j)))).val < _
  rw [publicPortEquiv_exterior,teamOrdinal_val]
  have rank := Nat.mul_le_mul_right link (Nat.succ_le_of_lt (fieldRank c.1.1 s).isLt)
  rw [Nat.succ_mul] at rank
  have hj := (pieceOffset _ _ c j).isLt
  dsimp only
  omega

/-- Literal and pin ranges form at most one free run inside a tile no wider than a partner field.
The pin suffix of one processor and the literal prefix of the next use consecutive free lanes. -/
theorem free_between (small : g ≤ link) (u : Fin (R+1)) (tile : ℕ) {i j k : Fin g} (hi : i ≤ j) (hk : j ≤ k)
    (a b : FreePort R r w)
    (ha : lookup (link := link) u tile i = some (.inl a)) (hb : lookup (link := link) u tile k = some (.inl b)) :
    ∃ f : FreePort R r w, lookup (link := link) u tile j = some (.inl f) := by
  obtain ⟨_,eA⟩ := (lookup_some ..).mp ha
  obtain ⟨_,eB⟩ := (lookup_some ..).mp hb
  have hi' : i.val ≤ j.val := hi
  have hk' : j.val ≤ k.val := hk
  cases H : lookup (r := r) (w := w) (link := link) u tile j with
  | none =>
    have h := (lookup_none ..).mp H
    have hB := (teamOrdinal (port R r w link g (.inl b))).isLt
    omega
  | some f =>
    rcases f with f | ⟨s,c,t⟩
    · exact ⟨f,rfl⟩
    obtain ⟨_,eT⟩ := (lookup_some ..).mp H
    obtain ⟨t₁,t₂⟩ := cable_inside s c t
    obtain left | left := free_outside (link := link) (g := g) a c.1.2 <;>
      obtain right | right := free_outside (link := link) (g := g) b c.1.2
    all_goals
      have hR := (fieldRank c.1.1 s).isLt
      have cap := Nat.mul_le_mul_right link (show 1 ≤ R by omega)
      rw [Nat.one_mul] at cap
      have fit := k.isLt
      omega

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalTileRuns
section
/-! # A bounded list of physical source intervals for one retained team tile

Each directed cable end is a positive affine range. The literal and pin lanes
form one free range, and the tail beyond the processor array is a zero range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

open scoped Classical
variable {R r w link g : ℕ}

/-- Which source is used throughout one run in the original site word. -/
inductive Kind (R r w link g : ℕ)
  | zero
  | free
  | cable (side : Bool) (piece : Cables R r w link g)

/-- The genuine fine physical slot read at within-run offset `i`. Free slots use the old tile lane unchanged. -/
def Reads (u : Fin (R+1)) (tile : ℕ) (kind : Kind R r w link g) (i : ℕ) (k : Fin g) : Prop :=
  match kind with
  | .zero => lookup (r := r) (w := w) (link := link) u tile k = none
  | .free => ∃ f : FreePort R r w, lookup (link := link) u tile k = some (.inl f)
  | .cable side piece => ∃ j : Fin (cableWidth piece), j.val = i ∧
      lookup u tile k = some (.inr (side,⟨piece,j⟩))

/-- One affine or zero-clamped interval on a particular tile of the old input. -/
structure Run (R r w link g : ℕ) (u : Fin (R+1)) (tile : ℕ) where
  /-- First lane in the original grouped tile. -/
  first : ℕ
  /-- Number of consecutive original input lanes. -/
  width : ℕ
  /-- Physical source of this consecutive range. -/
  kind : Kind R r w link g
  /-- The exclusive end of the interval fits the original tile. -/
  fit : first+width ≤ g
  /-- Exact fine slot at every lane of the interval. -/
  read : ∀ i < width, ∀ k : Fin g, k.val = first+i → Reads u tile kind i k

local notation "stride" => 2*w+R*link
variable (u : Fin (R+1)) (tile : ℕ)

private theorem cable_block (hg : 0 < g) (s : Bool) (c : Cables R r w link g) (j : Fin (cableWidth c))
    (hc : fieldBlock w stride link g c s = (u,tile)) :
    fieldTeam c.1.1 s = u ∧ tile*g ≤ cableStart s c+j.val ∧ cableStart s c+j.val < tile*g+g := by
  rw [fieldBlock_bit w stride link g c s j] at hc
  obtain ⟨ht,hb⟩ := Prod.mk.inj hc
  obtain ⟨hl,hr⟩ := (Nat.div_eq_iff hg).mp hb
  have he := pieceOffset_eq_start_add _ _ hg c j
  rw [he] at hl hr
  dsimp only [cableStart]
  exact ⟨ht,by omega,by omega⟩

private noncomputable def cableRun (hg : 0 < g) (s : Bool) (c : Cables R r w link g)
    (hc : fieldBlock w stride link g c s = (u,tile)) : Run R r w link g u tile := by
  have pos : 0 < cableWidth c := pieceWidth_pos _ _ c
  let last : Fin (cableWidth c) := ⟨cableWidth c-1,by omega⟩
  have team := (cable_block u tile hg s c ⟨0,pos⟩ hc).1
  have first := (cable_block u tile hg s c ⟨0,pos⟩ hc).2.1
  have endFit := (cable_block u tile hg s c last hc).2.2
  simp only [Nat.add_zero] at first
  change cableStart s c+(cableWidth c-1) < tile*g+g at endFit
  refine ⟨cableStart s c-tile*g,cableWidth c,.cable s c,by omega,?_⟩
  intro i hi k hk
  refine ⟨⟨i,hi⟩,rfl,(lookup_some ..).mpr ⟨(cable_team s c _).trans team,?_⟩⟩
  rw [cable_ordinal hg]
  dsimp only
  omega

private noncomputable def freeSet : Finset (Fin g) :=
  Finset.univ.filter (fun j => ∃ f : FreePort R r w, lookup (link := link) u tile j = some (.inl f))

private theorem free_mem (j : Fin g) :
    j ∈ freeSet (r := r) (w := w) (link := link) u tile ↔
      ∃ f : FreePort R r w, lookup (link := link) u tile j = some (.inl f) := by simp [freeSet]

private noncomputable def freeRun (small : g ≤ link) : Run R r w link g u tile := by
  let S := freeSet (r := r) (w := w) (link := link) (g := g) u tile
  by_cases pos : S.Nonempty
  · let lo := S.min' pos
    let hi := S.max' pos
    have sorted : lo.val ≤ hi.val := S.min'_le_max' pos
    have bound := hi.isLt
    refine ⟨lo.val,hi.val+1-lo.val,.free,by omega,?_⟩
    intro i fit k eqn
    obtain ⟨a,ha⟩ := (free_mem u tile lo).mp (S.min'_mem pos)
    obtain ⟨b,hb⟩ := (free_mem u tile hi).mp (S.max'_mem pos)
    exact free_between small u tile (show lo.val ≤ k.val by omega) (show k.val ≤ hi.val by omega) a b ha hb
  · exact ⟨0,0,.free,by omega,fun i hi => (Nat.not_lt_zero i hi).elim⟩

private theorem freeRun_covers (small : g ≤ link) (k : Fin g) (f : FreePort R r w)
    (h : lookup (link := link) u tile k = some (.inl f)) :
    let q := freeRun (r := r) (w := w) u tile small
    ∃ i < q.width, k.val = q.first+i := by
  let S := freeSet (r := r) (w := w) (link := link) (g := g) u tile
  have hm : k ∈ S := (free_mem u tile _).mpr ⟨f,h⟩
  have pos : S.Nonempty := ⟨k,hm⟩
  have lo : (S.min' pos).val ≤ k.val := S.min'_le k hm
  have hi : k.val ≤ (S.max' pos).val := S.le_max' k hm
  dsimp only [S] at pos lo hi
  simp only [freeRun,dite_eq_left pos]
  exact ⟨k.val-(S.min' pos).val,by dsimp only [S]; omega,by dsimp only [S]; omega⟩

private def zeroRun : Run R r w link g u tile := by
  let a := min g (r*stride-tile*g)
  have fit : a ≤ g := min_le_left ..
  refine ⟨a,g-a,.zero,by omega,?_⟩
  intro i hi k hk
  apply (lookup_none ..).mpr
  dsimp only [a] at *
  omega

private def ends := Finset.univ.filter fun x : Bool × Cables R r w link g => fieldBlock w stride link g x.2 x.1 = (u,tile)

/-- At most six intervals cover the whole initial tile, including a partially occupied last block. -/
noncomputable def runs (hg : 0 < g) (small : g ≤ link) : List (Run R r w link g u tile) :=
  let S := ends (r := r) (w := w) (link := link) (g := g) u tile
  zeroRun u tile :: freeRun u tile small :: S.attach.toList.map fun x =>
    cableRun u tile hg x.val.1 x.val.2 (by simpa only [S,ends,Finset.mem_filter,Finset.mem_univ,true_and] using x.property)

/-- At most four of the tile's six physical intervals are cable ends. -/
theorem runs_length (hg : 0 < g) (small : g ≤ link) :
    (runs (r := r) (w := w) u tile hg small).length ≤ 6 := by
  have bound := physical_ends_per_block (r := r) w stride link g (by omega) hg small u tile
  simp only [runs,List.length_cons,List.length_map,Finset.length_toList,Finset.card_attach]
  exact Nat.add_le_add_right (Nat.add_le_add_right bound 1) 1

/-- Every old tile lane belongs to a listed interval whose recorded source is its actual sewn input. -/
theorem runs_cover (hg : 0 < g) (small : g ≤ link) (k : Fin g) :
    ∃ q ∈ runs (r := r) (w := w) u tile hg small, ∃ i < q.width, k.val = q.first+i := by
  cases H : lookup (r := r) (w := w) (link := link) u tile k with
  | none =>
    have hn := (lookup_none ..).mp H
    refine ⟨zeroRun u tile,by simp [runs],k.val-(zeroRun (r := r) (w := w) (link := link) (g := g) u tile).first,?_,?_⟩
    all_goals dsimp only [zeroRun]; have := k.isLt; omega
  | some x =>
    rcases x with f | ⟨s,c,j⟩
    · exact ⟨freeRun u tile small,by simp [runs],freeRun_covers u tile small k f H⟩
    have hc := lookup_fieldBlock u tile k s c j H
    have member : (s,c) ∈ ends (r := r) (w := w) (link := link) (g := g) u tile := by simp [ends,hc]
    let x : ↥(ends (r := r) (w := w) (link := link) (g := g) u tile) := ⟨(s,c),member⟩
    refine ⟨cableRun u tile hg s c hc,?_,j.val,j.isLt,?_⟩
    · apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      exact ⟨x,by simp,rfl⟩
    · obtain ⟨_,hj⟩ := (lookup_some ..).mp H
      rw [cable_ordinal hg] at hj
      have first := (cable_block u tile hg s c ⟨0,pieceWidth_pos _ _ c⟩ hc).2.1
      change k.val = (cableStart s c-tile*g)+j.val
      simp only [Nat.add_zero] at first
      omega

/-- Each source kind occurs once, including the individual directed cable ends. -/
theorem runs_nodup_kind (hg : 0 < g) (small : g ≤ link) :
    ((runs (r := r) (w := w) u tile hg small).map Run.kind).Nodup := by
  let S := ends (r := r) (w := w) (link := link) (g := g) u tile
  let mark (x : ↥S) := Kind.cable (R := R) (r := r) (w := w) (link := link) (g := g) x.val.1 x.val.2
  have free : (freeRun (r := r) (w := w) u tile small).kind = .free := by
    by_cases h : (freeSet (r := r) (w := w) (link := link) (g := g) u tile).Nonempty <;> simp [freeRun,h]
  have eq : (runs (r := r) (w := w) u tile hg small).map Run.kind = .zero :: .free :: S.attach.toList.map mark := by
    simp only [runs,List.map_cons,List.map_map,free]
    rfl
  rw [eq,List.nodup_cons,List.nodup_cons]
  have inject : Function.Injective mark := by
    intro a b he
    obtain ⟨hs,hc⟩ := Kind.cable.inj he
    exact Subtype.ext (Prod.ext hs hc)
  refine ⟨?_,?_,S.attach.nodup_toList.map inject⟩ <;> simp [mark]


end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalTileRows
section
/-! # Length-dependent frozen operands for reconstructing one grouped input tile

A previous group packs `copies` old teams into each of its ports. A retained free
interval uses the ordinary new team/tile port. A physical exterior interval uses
the actual appended cable ID and its genuine low or high endpoint.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

variable {R r w link g V : ℕ}

/-- The sparse directory coordinate needed by a site's interval record. -/
inductive Target
  /-- Pin the old range to zero. -/
  | zero
  /-- Copy an interval in an actual free port of the new network. -/
  | port (ordinal : ℕ)
  /-- Copy a range at the specified end of the appended cable. -/
  | wire (side : Bool) (ordinal : ℕ)
  deriving DecidableEq

/-- Numeric metadata for a single tile-copy range. All positions are relative to their respective port or edge. -/
structure CopyRow where
  /-- ID of the old grouped port in copy-group then tile order. -/
  oldPort : ℕ
  /-- Which original team within the grouped port. -/
  copy : ℕ
  /-- First original lane in the complete grouped port. -/
  oldOffset : ℕ
  /-- Number of consecutive original lanes reconstructed by this row. -/
  width : ℕ
  /-- Sparse port or wire coordinate in the sewn layout. -/
  target : Target
  /-- First lane within that new port or wire. -/
  newOffset : ℕ
  deriving DecidableEq

variable (u : Fin (R+1)) (tile : Fin V) (copies old : ℕ) (hg : 0 < g) (small : g ≤ link)
    (room : r*(2*w+R*link) ≤ V*g)

/-- Encode the physically named new cable or port in the frozen range descriptor. -/
def copyRow (q : Run R r w link g u tile.val) : CopyRow :=
  let tgt := match q.kind with
    | .zero => Target.zero
    | .free => Target.port (u.val*V+tile.val)
    | .cable s c => Target.wire s (FourSlot.pieceOrdinal old V hg small (by omega) room c).val
  let dst := match q.kind with
    | .free => q.first
    | _ => 0
  ⟨u.val/copies*V+tile.val,u.val%copies,u.val%copies*g+q.first,q.width,tgt,dst⟩

/-- The bounded frozen row list for one actual old group-port copy. -/
noncomputable def copyRows : List CopyRow :=
  (runs u tile.val hg small).map (copyRow u tile copies old hg small room)

/-- Six rows suffice even for a tile that straddles a processor boundary. -/
theorem copyRows_length : (copyRows u tile copies old hg small room).length ≤ 6 := by
  rw [copyRows,List.length_map]
  exact runs_length u tile.val hg small

/-- All encoded offsets fit the full port of the previous copy group. -/
theorem copyRow_oldFit (positive : 0 < copies) (q : Run R r w link g u tile.val) :
    let row := copyRow u tile copies old hg small room q
    row.oldOffset+row.width ≤ copies*g := by
  have fit := q.fit
  have bound := Nat.mul_le_mul_right g (Nat.succ_le_of_lt (Nat.mod_lt u.val positive))
  rw [Nat.succ_mul] at bound
  change u.val%copies*g+q.first+q.width ≤ copies*g
  omega

/-- The frozen free-port ordinal is the real port name and each offset is the authentic delivered lane. -/
theorem copyRow_free (q : Run R r w link g u tile.val) (h : q.kind = .free)
    (i : ℕ) (hi : i < q.width) (k : Fin g) (hk : k.val = q.first+i) :
    let row := copyRow u tile copies old hg small room q
    ∃ f : FreePort R r w, lookup (link := link) u tile.val k = some (.inl f) ∧
      freeLane hg room f = ⟨(u,tile),k⟩ ∧
      row.target = .port (finProdFinEquiv (u,tile)).val ∧ row.newOffset+i = k.val := by
  have read := q.read i hi k hk
  rw [h] at read
  obtain ⟨f,hf⟩ := read
  refine ⟨f,hf,lookup_free_lane hg room u tile k f hf,?_,?_⟩
  · simp only [copyRow,h,finProdFinEquiv_apply_val]
    congr 1
    ac_rfl
  · simpa only [copyRow,h] using hk.symm

/-- The appended sparse cable and its side identify the actual bit copied into the old grouped port. -/
theorem copyRow_cable (q : Run R r w link g u tile.val) (s : Bool) (c : Cables R r w link g)
    (h : q.kind = .cable s c) (i : ℕ) (hi : i < q.width) (k : Fin g) (hk : k.val = q.first+i) :
    let row := copyRow u tile copies old hg small room q
    ∃ j : Fin (cableWidth c), lookup u tile.val k = some (.inr (s,⟨c,j⟩)) ∧
      row.target = .wire s (FourSlot.pieceOrdinal old V hg small (by omega) room c).val ∧ row.newOffset+i=j.val := by
  have read := q.read i hi k hk
  rw [h] at read
  obtain ⟨j,hj,hj'⟩ := read
  exact ⟨j,hj',by simp [copyRow,h],by simp [copyRow,h,hj]⟩

/-- A zero-clamp descriptor only covers positions outside the genuine processor array. -/
theorem copyRow_zero (q : Run R r w link g u tile.val) (h : q.kind = .zero)
    (i : ℕ) (hi : i < q.width) (k : Fin g) (hk : k.val = q.first+i) :
    lookup (r := r) (w := w) (link := link) u tile.val k = none ∧ (copyRow u tile copies old hg small room q).target = .zero := by
  have read := q.read i hi k hk
  rw [h] at read
  exact ⟨read,by simp [copyRow,h]⟩

/-- The old copy-index and within-copy offset account for every original grouped input lane. -/
theorem copyRows_cover (k : Fin g) :
    ∃ q ∈ runs (r := r) (w := w) u tile.val hg small, ∃ row ∈ copyRows u tile copies old hg small room,
      row = copyRow u tile copies old hg small room q ∧ ∃ i < row.width,
        u.val%copies*g+k.val = row.oldOffset+i ∧ Reads u tile.val q.kind i k := by
  obtain ⟨q,mem,i,hi,eq⟩ := runs_cover (r := r) (w := w) u tile.val hg small k
  exact ⟨q,mem,_,List.mem_map.mpr ⟨q,mem,rfl⟩,rfl,i,hi,by change _ = _+q.first+i; omega,q.read i hi k eq⟩

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalTileDisjoint
section
/-! # Nonoverlap of the frozen positive old-word fragments within a retained tile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

open scoped Classical
variable {R r w link g V : ℕ}

private def slotKind : Option (Slot R r w link g) → Kind R r w link g
  | none => .zero
  | some (.inl _) => .free
  | some (.inr (s,⟨c,_⟩)) => .cable s c

private theorem kind_read {u : Fin (R+1)} {tile : ℕ} {q : Kind R r w link g} {i : ℕ} {k : Fin g}
    (h : Reads u tile q i k) : slotKind (lookup u tile k) = q := by
  cases q with
  | zero => exact congrArg slotKind h
  | free => obtain ⟨f,e⟩ := h; exact congrArg slotKind e
  | cable s c => obtain ⟨j,_,e⟩ := h; exact congrArg slotKind e

variable (u : Fin (R+1)) (tile : Fin V) (copies old : ℕ) (hg : 0 < g) (small : g ≤ link)
    (room : r*(2*w+R*link) ≤ V*g)
local notation "rs" => runs (r := r) (w := w) u tile.val hg small

private theorem disjoint_run {a b : Run R r w link g u tile.val} (ha : a ∈ rs) (hb : b ∈ rs)
    (ne : a ≠ b) (pa : 0 < a.width) (pb : 0 < b.width) :
    a.first+a.width ≤ b.first ∨ b.first+b.width ≤ a.first := by
  by_contra! overlap
  let j := max a.first b.first
  have ja : a.first ≤ j := le_max_left ..
  have jb : b.first ≤ j := le_max_right ..
  have ja' : j < a.first+a.width := max_lt (by omega) overlap.1
  have jb' : j < b.first+b.width := max_lt overlap.2 (by omega)
  let k : Fin g := ⟨j,ja'.trans_le a.fit⟩
  have eA := kind_read (a.read (j-a.first) (by omega) k (by change j = _; omega))
  have eB := kind_read (b.read (j-b.first) (by omega) k (by change j = _; omega))
  exact ne (List.inj_on_of_nodup_map (runs_nodup_kind u tile.val hg small) ha hb (eA.symm.trans eB))

/-- Only positive-length operands are sent to the public fragment sorter. -/
noncomputable def occupiedRows : List CopyRow :=
  ((rs).filter (fun q => 0 < q.width)).map (copyRow u tile copies old hg small room)

/-- Deleting empty clamp or free runs preserves the six-row capacity. -/
theorem occupiedRows_length : (occupiedRows u tile copies old hg small room).length ≤ 6 := by
  simp only [occupiedRows,List.length_map]
  exact (List.length_filter_le ..).trans (runs_length u tile.val hg small)

/-- All enabled range operands are positive. -/
theorem occupiedRows_positive {a : CopyRow} (h : a ∈ occupiedRows u tile copies old hg small room) :
    0 < a.width := by
  obtain ⟨q,mem,rfl⟩ := List.mem_map.mp h
  change 0 < q.width
  simpa only [decide_eq_true_eq] using (List.mem_filter.mp mem).2

/-- The authentic old-port ranges are disjoint in their frozen producer order, before sorting. -/
theorem occupiedRows_disjoint : (occupiedRows u tile copies old hg small room).Pairwise fun a b =>
    a.oldOffset+a.width ≤ b.oldOffset ∨ b.oldOffset+b.width ≤ a.oldOffset := by
  rw [occupiedRows,List.pairwise_map]
  have uniq := (runs_nodup_kind (r := r) (w := w) u tile.val hg small).of_map Run.kind
  have keep := uniq.filter (fun q => decide (0 < q.width))
  apply keep.imp_of_mem
  intro a b ha hb hn
  obtain ⟨am,ap⟩ := List.mem_filter.mp ha
  obtain ⟨bm,bp⟩ := List.mem_filter.mp hb
  have e := disjoint_run u tile hg small am bm hn (of_decide_eq_true ap) (of_decide_eq_true bp)
  change u.val%copies*g+a.first+a.width ≤ u.val%copies*g+b.first ∨
    u.val%copies*g+b.first+b.width ≤ u.val%copies*g+a.first
  omega

/-- Every original lane is retained after suppression of zero-width operands. -/
theorem occupiedRows_cover (k : Fin g) :
    ∃ q ∈ rs, ∃ row ∈ occupiedRows u tile copies old hg small room,
      row = copyRow u tile copies old hg small room q ∧ ∃ i < row.width,
        u.val%copies*g+k.val = row.oldOffset+i ∧ Reads u tile.val q.kind i k := by
  obtain ⟨q,hm,i,hi,hk⟩ := runs_cover (r := r) (w := w) u tile.val hg small k
  have positive : 0 < q.width := Nat.zero_lt_of_lt hi
  refine ⟨q,hm,_,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hm,decide_eq_true positive⟩,rfl⟩,rfl,i,hi,?_,q.read i hi k hk⟩
  change u.val%copies*g+k.val = u.val%copies*g+q.first+i
  omega

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFreeNetwork
section
/-! # The physically sewn pack with one free argument word per team and grid site

The immutable original processor ordinals give the lanes. The attained shortening
history supplies the receiving host. Every power use and every coefficient are
retained after replacing the individual free leaves by their grouped argument words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries
open scoped Classical BigOperators

variable {D R r w link V g : ℕ} {P Cable : Type} [Fintype Cable] {width : Cable → ℕ}
    {N : Network D P (fun _ => 1)} (B : Bundle N (FreePort R r w) Cable width)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)

/-- Terminal grouped network in the physical team-major grid-site order. -/
abbrev Bundle.freeGroups (hosts : FreeBlock R V → N.Site) :=
  B.layout.packExternal (fun _ : FreeBlock R V => g) hosts

/-- A retained site carries precisely the same free processor bits as its original
grid-site interval. The paired exterior ends have already become cables. -/
theorem Bundle.free_aligned {N₀ : Network D P (fun _ => 1)} (ret : Retains N₀ N)
    (physical : PublicPort R r w link ≃ P) (hosts : FreeBlock R V → N₀.Site)
    (leaves : ∀ p, N₀.attach (physical p) = hosts (publicLane hg room p).1)
    (named : ∀ p, B.ports (.inl p) = physical (publicPortEquiv R r w link (.inl p))) :
    ∀ p, ret.site (hosts (freeLane hg room p).1) = B.layout.attach p := by
  intro p
  change ret.site (hosts (publicLane hg room (publicPortEquiv R r w link (.inl p))).1) = N.attach (B.ports (.inl p))
  rw [named,ret.attach,leaves]

/-- The native slot table may leave unaddressed exterior and tail lanes arbitrary.
Every supplied genuine bit has exactly its original selected value. -/
theorem readExternal_fill (input : FreePort R r w → Bool) (unused : (Σ _ : FreeBlock R V, Fin g) → Bool) :
    Network.readExternal (fun _ : FreeBlock R V => g) (freeLane hg room) (fillFree hg room input unused) =
      (fun p _ => input p) := by
  funext p _
  exact fillFree_read hg room input unused p

/-- Grouping the post-sewing argument rows preserves the full tracked tensor with
all of its named unary occurrences and the sum over the physical exterior cables. -/
theorem Bundle.grouped_tensor {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param]
    [CommSemiring E] {b : ℕ} (t : Tracked Team Param Gadget b N) (values : Gadget → E)
    (hosts : FreeBlock R V → N.Site) (aligned : ∀ p, hosts (freeLane hg room p).1 = B.layout.attach p)
    (input : FreePort R r w → Bool) (unused : (Σ _ : FreeBlock R V, Fin g) → Bool) :
    ((((B.tracked t).packExternal (fun _ : FreeBlock R V => g) (freeLane hg room) hosts aligned).valued values).tensor
      (fillFree hg room input unused)) =
    ∑ y : Ports width, (t.valued values).tensor (B.joined (fun p _ => input p) y) := by
  have val := B.layout.value_packExternal (fun _ : FreeBlock R V => g) (freeLane hg room) hosts aligned
    ((B.tracked t).valued values).table (fillFree hg room input unused)
  rw [readExternal_fill hg room] at val
  exact val.trans (B.tracked_tensor t values _)

/-- One public argument descriptor per original team and grid site, irrespective
of the number of literal and pinned bits on that site. -/
theorem freeGroups_port_count (R V : ℕ) : Fintype.card (FreeBlock R V) = (R+1)*V := by simp [FreeBlock]

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFreePhysical
section
/-! # Contraction at the actual grouped literal and pinned processor slots -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries TeamContraction ParseBatch
open scoped Classical BigOperators

variable {R r w link V g D : ℕ} {P : Type} {N : Network D P (fun _ => 1)}
    {physical : PublicPort R r w link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)

/-- Select the actual stored host of a named original grid block. -/
def BlockHosts.groupOwner (a : FreeBlock R V) : N.Site := h.host (a.1,a.2.val)

/-- The sewn network and the free slot packing use the same retained original
grid-block host at every literal and pin bit. -/
theorem BlockHosts.groupAligned (p : FreePort R r w) :
    h.groupOwner (freeLane hg room p).1 = h.bundle.layout.attach p := by
  let u := publicPortEquiv R r w link (.inl p)
  change h.host (u.1,(teamOrdinal u).val/g) = N.attach (physical u)
  rw [h.attach,teamOrdinal_val]
  rfl

/-- The fully sewn and grouped network retains every tracked use bit and tag. -/
noncomputable def BlockHosts.grouped {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
    {b : ℕ} (t : Tracked Team Param Gadget b N) :=
  (h.bundle.tracked t).packExternal (fun _ : FreeBlock R V => g) (freeLane hg room) h.groupOwner (h.groupAligned hg room)

variable {t d inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    {physical : PublicPort R r (G.program.length+t) link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)

/-- Whatever bits the receiver stores in exterior gaps or padding, the contraction
reads exactly its actual free-field deliveries and sums over all real exterior wire
assignments. No branch depends on the contents of an unused lane. -/
theorem physical_grouped {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [CommSemiring E]
    {b : ℕ} (t0 : Tracked Team Param Gadget b N) (values : Gadget → E) (pin : Fin d → Bool)
    (bank : Ports (fun _ : FreeBlock R V => g))
    (delivered : ∀ p, bank (freeLane hg room p).1 (freeLane hg room p).2 = freeBits G pin p) :
    ((h.grouped hg room t0).valued values).tensor bank =
      ∑ ext : Exterior R r link → Bool, (t0.valued values).tensor
        (fun p _ => Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2) := by
  have eq : Network.readExternal _ (freeLane hg room) bank = fun p _ => freeBits G pin p :=
    funext fun p => funext fun _ => delivered p
  have val := h.bundle.layout.value_packExternal (fun _ : FreeBlock R V => g) (freeLane hg room)
    h.groupOwner (h.groupAligned hg room) ((h.bundle.tracked t0).valued values).table bank
  rw [eq] at val
  exact val.trans (physical_tracked G h t0 values pin)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end
