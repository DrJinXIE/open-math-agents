-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0212
import OAI.Fused.B0197x1
import OAI.Fused.B0211
import OAI.Fused.B0018

-- SOURCE OAI.Computability.BorderVNP.CubePhysicalDeclaredPaths
section
/-! # Broadcast length declarations on the actual cube contraction paths

The public declaration is guessed before the team-private choices. A passing
guess is forced by the path's own packet selectors. Interchanging the finite
sums therefore preserves the contraction and each individual formal coefficient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries MvPolynomial
open scoped Classical

set_option synthInstance.maxSize 768

variable {n d blocks b h K s D : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- Read the tuple of selected ordinary cube summands from a physical path. -/
abbrev pathSelectors (a : Path N cell n d blocks b h K s) : Packet n d blocks → Selector n K h :=
  a.2.2.2.1

omit [Fintype Cell] [DecidableEq Cell] in
/-- Exactly one raw length broadcast passes for this physical path, even if
other paths carry the same tuple of selectors. -/
theorem unique_path_broadcast (a : Path N cell n d blocks b h K s) :
    ∃! raw : Broadcast n d (declarationCap n d blocks b h s),
      passesBroadcast b s (pathSelectors N cell a) raw :=
  unique_passing_broadcast ..

variable {Param Gadget E : Type*} [CommRing E]

/-- The actual network value equals the sum with the public binary broadcast
guessed first, followed by the team-private path choices and their checks. -/
theorem value_eq_declared_paths (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) :
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ raw : Broadcast n d (declarationCap n d blocks b h s),
        ∑ a : Path N cell n d blocks b h K s,
          if passesBroadcast b s (pathSelectors N cell a) raw then
            interpret values (pathTag N cell slot tags x pos a) else 0 := by
  rw [value_eq_physical_paths N cell slot tags x pos values ht, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => (sum_passing_broadcast b s (pathSelectors N cell a) _).symm

/-- Equation (11.2) retains its passing-tag, exponent and gadget counts after
the guessed broadcast is included in the path enumeration. -/
theorem coefficient_eq_declared_paths (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) (μ : Param →₀ ℕ) :
    let record := pathTag N cell slot tags x pos
    (N.value (fun v r p => interpret values (tags v r p)) x).coeff μ =
      ∑ raw : Broadcast n d (declarationCap n d blocks b h s),
        ∑ a ∈ Finset.univ.filter (fun a : Path N cell n d blocks b h K s =>
          record a ≠ 0 ∧ (counters (record a)).1 = μ),
          if passesBroadcast b s (pathSelectors N cell a) raw then
            (counters (record a)).2.prod fun g k => values g ^ k else 0 := by
  dsimp only
  rw [coefficient_eq_passing_paths N cell slot tags x pos values ht, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => (sum_passing_broadcast b s (pathSelectors N cell a) _).symm

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCubeHost
section
/-! # The ordinary field sum after packet substitution in a placed cell network

Each branch uses the actual crossing-cable enumeration. Its bits occupy
disjoint intervals in the padded bins of ordered cell labels. A summand
retains every private bit, singleton, independently opened end, cube
selector, and internal cube wire. The public declaration is then uniquely
determined by these selectors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing Cube Cube.Physical Diagonal.CellEntries MvPolynomial
open scoped BigOperators Classical
set_option synthInstance.maxSize 1024
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits} {F : Type*} [CommRing F]

/-- The packet layout of one selected geometry history. The bin capacity
bound makes the real directory into an injection into the padded slots. -/
structure FieldPacketPlan (N : Network D P bits) (F : Type*) [CommRing F] where
  /-- The actual cells containing the host tensor sites. -/
  Cell : Type
  finiteCell : Fintype Cell
  decEqCell : DecidableEq Cell
  /-- The cell containing each site. -/
  cell : N.Site → Cell
  /-- The cube has one more direction than this index. -/
  dimension : ℕ
  /-- Number of available symbols in each coordinate. -/
  alphabet : ℕ
  /-- Number of blocks per oriented bin. -/
  blocks : ℕ
  /-- Number of demand bits in each parallel copy. -/
  bitWidth : ℕ
  /-- Number of copies in a demand block. -/
  copies : ℕ
  /-- Number of base alternatives used by the cube selector. -/
  alternatives : ℕ
  /-- Supply wire parameter of the cube tables. -/
  supply : ℕ
  /-- Publicly enumerated crossing cables. -/
  count : ℕ
  /-- Public row order of the surviving crossing cables. -/
  order : N.CrossingEdge cell ≃ Fin count
  /-- Product label of each cell. -/
  label : Cell → Label (dimension+1) alphabet
  capacity : ∀ u, load (cablePair order (crossSrc N cell) (crossDst N cell) label)
    (crossWidth N cell ∘ order.symm) u ≤ blocks*(copies*bitWidth)
  /-- Each packet uses its actual scalar table. -/
  table : Packet dimension alphabet blocks → TableEntry dimension bitWidth copies alternatives supply → F
  valid : ∀ i, ValidTables (table i)

attribute [instance] FieldPacketPlan.finiteCell FieldPacketPlan.decEqCell

namespace FieldPacketPlan

variable (L : FieldPacketPlan N F)

/-- The actual slot of an original crossing bit. -/
def slot := packedSlotEmbedding N L.cell L.order L.label L.blocks (L.copies*L.bitWidth) L.capacity

/-- The exact fully assigned post-packet term. -/
abbrev Path := Physical.Path N L.cell L.dimension L.alphabet L.blocks L.bitWidth L.copies L.alternatives L.supply

/-- The public encoded grouping coordinate and all directional row lengths. -/
abbrev Declaration := Broadcast L.dimension L.alphabet
  (declarationCap L.dimension L.alphabet L.blocks L.bitWidth L.copies L.supply)

/-- One ordinary field-valued table entry contributes its scalar once. -/
noncomputable def scalarTags (T : N.Tables F) : N.Tables (Entry Empty F) :=
  fun v a x => gadget (T v a x)

private noncomputable def scalarEval : MvPolynomial Empty F →+* F :=
  eval Empty.elim

/-- Product of the host cell entries and every selected cube table entry,
including the two real zero pins on each unused bin position. -/
noncomputable def weight (T : N.Tables F) (x : Ports bits) (a : L.Path) : F :=
  scalarEval (interpret id (pathTag N L.cell L.slot (scalarTags T) x L.table a))

/-- The complete cube term sum equals the original host tensor at every input. -/
theorem value_eq_sum (T : N.Tables F) (x : Ports bits) :
    N.value T x = ∑ a : L.Path, L.weight T x a := by
  let tags := scalarTags T
  have he := value_eq_physical_paths N L.cell L.slot tags x L.table (id : F → F) L.valid
  have h := congrArg (scalarEval (F := F)) he
  simpa only [Network.value, Network.read, tags, scalarTags, scalarEval, interpret_gadget, id_eq,
    map_sum, map_prod, eval_C, weight] using h

/-- The public grouping declaration which the original row checks accept. -/
def declaration (a : L.Path) : L.Declaration :=
  broadcast L.bitWidth L.supply (pathSelectors N L.cell a)

/-- A physical declaration passes exactly at the value forced by the
assigned packet selectors. -/
theorem passes_iff (a : L.Path) (r : L.Declaration) :
    passesBroadcast L.bitWidth L.supply (pathSelectors N L.cell a) r ↔ r = L.declaration a :=
  passesBroadcast_iff ..

/-- Adding the actual checked public word array to a term preserves its
multiplicity, even when the interpreted field value vanishes. -/
def declaredEquiv : L.Path ≃ {v : L.Declaration × L.Path //
    passesBroadcast L.bitWidth L.supply (pathSelectors N L.cell v.2) v.1} where
  toFun a := ⟨(L.declaration a,a),(L.passes_iff ..).mpr rfl⟩
  invFun v := v.val.2
  left_inv _ := rfl
  right_inv v := Subtype.ext (Prod.ext ((L.passes_iff ..).mp v.property).symm rfl)

end FieldPacketPlan
end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end
