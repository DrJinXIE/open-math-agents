-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.CellPacketInputSize
import OAI.Fused.B0267
import OAI.Fused.B0247
import OAI.Fused.B0193x0
import OAI.Fused.B0068
import OAI.Fused.B0095
import OAI.Fused.B0207x0
import OAI.Fused.B0178x2
import OAI.Computability.BorderVNP.CellEmitRange
import OAI.Fused.B0096

-- SOURCE OAI.Computability.BorderVNP.CellPacketBitWidth
section
/-! # Transport cost at the genuine bit width of the global packet fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open RationalHitting.StackLanguage
open private scalar_records_le from OAI.Computability.BorderVNP.CellPacketInputSize

/-- Each raw numeric field costs at most four bits per binary digit plus four framing
bits. The packet is delimited once before the external Boolean assignment. -/
theorem input_length_of_width (D : Directory) (p : ℕ) (ext : List Bool) {W L : ℕ}
    (hw : (words D p).length ≤ W) (width : ∀ x ∈ words D p, x.size ≤ L) :
    (input D p ext).length ≤ W*(4*L+4) + 1 + ext.length := by
  have hb : (bits D p).length ≤ W*(2*L+2) :=
    (scalar_records_le _ width).trans (Nat.mul_le_mul_right _ hw)
  rw [input, List.length_append, codeWord_length]
  calc
    _ ≤ 2*(W*(2*L+2)) + 1 + ext.length := by omega
    _ = _ := by ring

/-- The one-copy syntax weights determine the word count independently of the numerical
values of global gadget IDs and raw pointers. Only their actual binary width is charged. -/
theorem input_length_from_static (D : Directory) (p : ℕ) (ext : List Bool) {A M L : ℕ}
    (hs : D.StaticBounds A M) (hb : storedMass D ≤ A*(M+1)^2)
    (width : ∀ x ∈ words D p, x.size ≤ L) :
    (input D p ext).length ≤ (8*A+4)*(M+1)^2*(4*L+4) + 1 + ext.length :=
  input_length_of_width D p ext (words_length_from_static D p hs hb) width

end CellSparse.Packet

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryMerge
section
/-! # Quantitative assembly of the site descriptions in a cell packet

The sorted site order fixes the order of the box tables. Public box references are
cell-local ordinals in this merged order. Reported count words are supplied once for
the whole cell. Static factor costs use the table selected by each actual reference.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

variable {ι : Type*}

/-- Combine the ordered site table fragments and wiring fragments into the input of one
cell. The public rows contain the final ordinals of their private box tables. -/
def Directory.mergeSites (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) : Directory :=
  ⟨sites.flatMap tables,sites.flatMap rows,reports⟩

namespace Directory

/-- Nodes in the public wiring fragments before adding the final terminator. -/
def recordNodes (rs : List Record) := rs.length + (rs.map Record.guardMassBound).sum

/-- Nodes in the one-copy factor sweeps before adding their final terminator. -/
def blockNodes (bs : List BoxBlock) :=
  (bs.map fun b => 4+b.factors.length+(b.factors.map fun f => 10000*f.staticMass).sum).sum

/-- Private table mass includes every stored box, even a table with no references. -/
def tableNodes (bs : List (List Factor)) :=
  bs.length + (bs.map fun fs => (fs.map Factor.staticMass).sum).sum

/-- Resolve the site rows against the actual final table ordering. -/
def resolvedRows (tables : List (List Factor)) (rs : List Record) : List BoxBlock :=
  (⟨tables,rs,[]⟩ : Directory).blocks

/-- Exact public row order of all references to the merged box table. -/
theorem mergeSites_blocks (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) :
    (mergeSites sites tables rows reports).blocks =
      sites.flatMap (fun i => resolvedRows (sites.flatMap tables) (rows i)) := List.filterMap_flatMap

private theorem sum_flat {α β : Type*} (is : List α) (a : α → List β) (f : β → ℕ) :
    ((is.flatMap a).map f).sum = (is.map fun i => ((a i).map f).sum).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [ih]

private theorem nodes_flat {α β : Type*} (is : List α) (a : α → List β) (f : β → ℕ) :
    (is.flatMap a).length+((is.flatMap a).map f).sum =
      (is.map fun i => (a i).length+((a i).map f).sum).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega

/-- Public syntax sums the actual row charges of the retained and new sites. -/
theorem mergeSites_recordMass (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) :
    (mergeSites sites tables rows reports).recordMass =
      (sites.map fun i => recordNodes (rows i)).sum+1 := by
  unfold mergeSites recordMass recordNodes
  rw [nodes_flat]

/-- Static sweep charge for the cell, with each referenced one-copy table resolved in place. -/
theorem mergeSites_boxMass (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) :
    (mergeSites sites tables rows reports).boxMass =
      (sites.map fun i => blockNodes (resolvedRows (sites.flatMap tables) (rows i))).sum+1 := by
  rw [boxMass,sweepMass,mergeSites_blocks,sum_flat]
  rfl

/-- Total expanded number of visited factors in all actually referenced boxes. -/
theorem mergeSites_visitCount (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) :
    (mergeSites sites tables rows reports).visitCount =
      (sites.map fun i => ((resolvedRows (sites.flatMap tables) (rows i)).map
        fun b => b.copies*b.factors.length).sum).sum := by
  rw [visitCount,mergeSites_blocks,sum_flat]

/-- Original private input storage is additive across the site fragments. -/
theorem mergeSites_storedMass (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) :
    Packet.storedMass (mergeSites sites tables rows reports) =
      (sites.map fun i => tableNodes (tables i)).sum := nodes_flat sites tables _

/-- Sufficient per-site sums for the static description bound. Gadget reports remain one
cell-wide list and introduce no multiplicity depending on the number of sites. -/
theorem mergeSites_static (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) {A M : ℕ}
    (hr : (sites.map fun i => recordNodes (rows i)).sum+1 ≤ A*(M+1)^2)
    (hb : (sites.map fun i => blockNodes (resolvedRows (sites.flatMap tables) (rows i))).sum+1 ≤ A*(M+1))
    (hd : (reports.map List.length).sum ≤ A*(M+1)^2) (hc : reports.length ≤ A*(M+1)) :
    (mergeSites sites tables rows reports).StaticBounds A M := by
  refine ⟨?_,?_,hd,hc⟩
  · rw [mergeSites_recordMass]; exact hr
  · rw [mergeSites_boxMass]; exact hb

/-- Every original scalar field belongs to one of the specified site slices or to a
single cell-wide report word. This includes the length prefixes of the three lists. -/
theorem mergeSites_raw (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) {U p : ℕ} (hp : p ≤ U)
    (ht : (sites.map fun i => (tables i).length).sum ≤ U)
    (hr : (sites.map fun i => (rows i).length).sum ≤ U) (hc : reports.length ≤ U)
    (hboxes : ∀ i ∈ sites, ∀ fs ∈ tables i, fs.length ≤ U ∧ ∀ f ∈ fs, Packet.FactorFields f U)
    (hrows : ∀ i ∈ sites, ∀ r ∈ rows i, Packet.RecordFields r U)
    (hreports : ∀ bs ∈ reports, bs.length ≤ U ∧ ∀ a ∈ bs, a ≤ U) :
    Packet.RawFields (mergeSites sites tables rows reports) p U := by
  refine ⟨hp,⟨?_,?_,hc⟩,?_,?_,hreports⟩
  · exact (List.length_flatMap ..).le.trans ht
  · exact (List.length_flatMap ..).le.trans hr
  · intro fs hfs
    obtain ⟨i,hi,hb⟩ := List.mem_flatMap.mp hfs
    exact hboxes _ hi _ hb
  · intro r hrr
    obtain ⟨i,hi,hb⟩ := List.mem_flatMap.mp hrr
    exact hrows _ hi _ hb

/-- Generator fields can use the smaller local numeric limit even when the original
packet contains global identifiers with larger magnitude. Only the chosen box table
and its local addressing fields enter each generated block. -/
theorem mergeSites_compact (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) {U p : ℕ} (hp : p ≤ U)
    (hv : (sites.map fun i => ((resolvedRows (sites.flatMap tables) (rows i)).map
      fun b => b.copies*b.factors.length).sum).sum ≤ U)
    (hw : ∀ i ∈ sites, ∀ r ∈ rows i, r.GuardBound U)
    (hb : ∀ i ∈ sites, ∀ b ∈ resolvedRows (sites.flatMap tables) (rows i),
      b.HeaderBound U ∧ ∀ f ∈ b.factors, f.FieldBound U)
    (hr : ∀ bs ∈ reports, bs.length ≤ U ∧ ∀ v ∈ bs, v ≤ U) :
    (mergeSites sites tables rows reports).CompactFields p U := by
  refine ⟨hp,(mergeSites_visitCount ..).le.trans hv,?_,?_,hr⟩
  · intro r hrs
    obtain ⟨i,hi,hri⟩ := List.mem_flatMap.mp hrs
    exact hw _ hi _ hri
  · intro b hbs
    rw [mergeSites_blocks] at hbs
    obtain ⟨i,hi,hbi⟩ := List.mem_flatMap.mp hbs
    exact hb _ hi _ hbi

end Directory

/-- A local field bound suffices for the generator even when its factors use
much larger global gadget IDs. -/
theorem Directory.compact_of_local {D : Directory} {p V : ℕ} (hp : p ≤ V) (hv : D.visitCount ≤ V)
    (hrows : ∀ r ∈ D.records, Packet.RecordFields r V)
    (hboxes : ∀ fs ∈ D.boxes, fs.length ≤ V ∧ ∀ f ∈ fs, f.FieldBound V)
    (hrep : ∀ bs ∈ D.reportedCounts, bs.length ≤ V ∧ ∀ x ∈ bs, x ≤ V) :
    D.CompactFields p V := by
  refine ⟨hp,hv,fun r hr => (hrows r hr).1,?_,hrep⟩
  intro b hb
  obtain ⟨r,hr,e⟩ := List.mem_filterMap.mp hb
  cases r with
  | zero | equal | profile => cases e
  | box id base copies stride =>
    change some ⟨base,copies,stride,D.boxes.getD id []⟩ = some b at e
    cases e
    obtain ⟨_,_,hbase,hc,hs⟩ := hrows (.box id base copies stride) hr
    by_cases hi : id < D.boxes.length
    · rw [List.getD_eq_getElem _ _ hi]
      have hb := hboxes _ (List.getElem_mem hi)
      exact ⟨⟨hbase,hs,hc,hb.1⟩,hb.2⟩
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
      exact ⟨⟨hbase,hs,hc,Nat.zero_le _⟩,by simp⟩

/-- Reading a directory whose source fields are bounded also bounds every generated
header. Missing box identifiers resolve to the empty list by the original directory
semantics. The expanded visit count is charged separately. -/
theorem Packet.RawFields.compact {D : Directory} {p U : ℕ} (h : Packet.RawFields D p U)
    (visits : D.visitCount ≤ U) : D.CompactFields p U :=
  D.compact_of_local h.privateWires visits h.records
    (fun fs hfs => ⟨(h.boxes fs hfs).1, fun f hf => ((h.boxes fs hfs).2 f hf).1⟩) h.reports

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketFieldMonotone
section
/-! # Separate scalar bounds for local wire addresses and global gadget identifiers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- The original factor's gadget IDs are compared as binary words. -/
def Factor.IDBound (f : Factor) (U : ℕ) : Prop :=
  match f with
  | .gadget _ ids => ∀ i ∈ ids, i ≤ U
  | _ => True

theorem Packet.factorFields_iff (f : Factor) (U : ℕ) :
    Packet.FactorFields f U ↔ f.FieldBound U ∧ f.IDBound U := Iff.rfl

theorem Factor.FieldBound.mono {f : Factor} {V U : ℕ} (hf : f.FieldBound V) (h : V ≤ U) :
    f.FieldBound U := by
  cases f with
  | truth ws rs | sign ws rs | gadget ws rs =>
    obtain ⟨⟨a,b⟩,c⟩ := hf
    exact ⟨⟨a.trans h,b.trans h⟩,fun i hi => (c i hi).trans h⟩
  | unary w p => obtain ⟨_,a,b,c,d⟩ := hf; exact ⟨trivial,a.trans h,b.trans h,c.trans h,d.trans h⟩

theorem Factor.IDBound.mono {f : Factor} {V U : ℕ} (hf : f.IDBound V) (h : V ≤ U) : f.IDBound U := by
  cases f with
  | gadget ws ids => exact fun i hi => (hf i hi).trans h
  | _ => trivial

private theorem port_mono {p : Port} {V U : ℕ} (a : Profile.PortBound V p) (h : V ≤ U) :
    Profile.PortBound U p := ⟨a.1.trans h,a.2.1.trans h,a.2.2.trans h⟩

theorem Record.GuardBound.mono {r : Record} {V U : ℕ} (hr : r.GuardBound V) (h : V ≤ U) : r.GuardBound U := by
  cases r with
  | box => trivial
  | zero => exact ⟨hr.1.trans h,hr.2.1.trans h,port_mono hr.2.2 h⟩
  | equal => exact ⟨hr.1.trans h,hr.2.1.trans h,port_mono hr.2.2.1 h,port_mono hr.2.2.2 h⟩
  | profile =>
    obtain ⟨c,w,hist,rs,s,hroute⟩ := hr
    refine ⟨c.trans h,w.trans h,hist.trans h,rs.trans h,port_mono s h,fun r hmem => ?_⟩
    obtain ⟨t,l,a,b⟩ := hroute r hmem
    exact ⟨t.trans h,l.trans h,port_mono a h,port_mono b h⟩

theorem Packet.RecordFields.mono {r : Record} {V U : ℕ} (hr : Packet.RecordFields r V) (h : V ≤ U) :
    Packet.RecordFields r U := by
  refine ⟨hr.1.mono h,?_⟩
  cases r with
  | box => obtain ⟨a,b,c,d⟩ := hr.2; exact ⟨a.trans h,b.trans h,c.trans h,d.trans h⟩
  | profile => exact fun i hi => (hr.2 i hi).trans h
  | _ => trivial

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellEmitAddress
section
/-! # Printing native arithmetic-address layouts on private stacks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (exprBits)
open RationalHitting.StackLanguage (codeWord)

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
variable {f : β → α} {a b : α → NatExpr} {n : α → ℕ}

/-- Change the source of an address computation by an actual preprocessing procedure. -/
noncomputable def preAddr (p : Address ea a) (q : Procedure eb ea f) :
    Address eb (fun x => a (f x)) := fun d => (p d).comp q

/-- Print a fixed lexical index or other constant address template. -/
noncomputable def constAddr (ea : α → List Bool) (a : NatExpr) : Address ea (fun _ => a) :=
  fun d => constWord (exprBits d a)

private noncomputable def litHead (p : Procedure ea Nat.bits n) : Word ea (fun x => exprBits 0 (.lit (n x))) :=
  let raw : Word ea (fun x => (n x).bits) := p.result (fun _ => rfl)
  (wordPrepend (codeWord [false] ++ codeWord [false] ++ codeWord [false]) (framed raw)).congrFun (by
    intro x
    change _ = codeWord [false] ++ (codeWord [false] ++ (codeWord [false] ++ (codeWord (n x).bits ++ [])))
    simp [List.append_assoc])

/-- The private source field supplies the binary literal at every chosen output depth. -/
noncomputable def litAddr (p : Procedure ea Nat.bits n) : Address ea (fun x => .lit (n x))
  | 0 => litHead p
  | d+1 => (wordAppend (framed (litHead p))
      (constWord (codeWord (exprBits d (.lit 0)) ++ exprBits d (.lit 0)))).congrFun (fun _ => rfl)

private noncomputable def binAddr (op : NatExpr → NatExpr → NatExpr)
    (h0 : ∀ u v, exprBits 0 (op u v) = exprBits 0 (op (.lit 0) (.lit 0)))
    (hs : ∀ d u v, exprBits (d+1) (op u v) =
      codeWord (exprBits 0 (op (.lit 0) (.lit 0))) ++ (codeWord (exprBits d u) ++ exprBits d v))
    (p : Address ea a) (q : Address ea b) : Address ea (fun x => op (a x) (b x))
  | 0 => (constWord _).congrFun (fun _ => (h0 ..).symm)
  | d+1 => (wordPrepend (codeWord (exprBits 0 (op (.lit 0) (.lit 0))))
      (wordAppend (framed (p d)) (q d))).congrFun (fun _ => (hs ..).symm)

/-- Native expression serialization for a sum of two dynamic addresses. -/
noncomputable def addAddr (p : Address ea a) (q : Address ea b) : Address ea (fun x => .add (a x) (b x)) :=
  binAddr NatExpr.add (fun _ _ => rfl) (fun _ _ _ => rfl) p q

/-- Native expression serialization for a product of two dynamic addresses. -/
noncomputable def mulAddr (p : Address ea a) (q : Address ea b) : Address ea (fun x => .mul (a x) (b x)) :=
  binAddr NatExpr.mul (fun _ _ => rfl) (fun _ _ _ => rfl) p q

/-- Native expression serialization for truncated subtraction. -/
noncomputable def subAddr (p : Address ea a) (q : Address ea b) : Address ea (fun x => .sub (a x) (b x)) :=
  binAddr NatExpr.sub (fun _ _ => rfl) (fun _ _ _ => rfl) p q

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellEmitStatement
section
/-! # Physically printing sparse statement constructors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open CellMacro.Generator (serialized wire exprBits)
open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)

variable {α : Type} {ea : α → List Bool} {a b : α → NatExpr} {s t : α → Stmt}

/-- Emit a constant command or subprogram. -/
noncomputable def constStmt (ea : α → List Bool) (s : Stmt) : Statement ea (fun _ => s) :=
  constWord (serialized 8 s)

/-- Adjacent blocks are physically concatenated with no recursive sequence overhead. -/
noncomputable def seqStmt (p : Statement ea s) (q : Statement ea t) :
    Statement ea (fun x => .seq (s x) (t x)) :=
  (wordAppend p q).congrFun (fun x => by simp [serialized,wire,records_append])

/-- Emit a physical stack read with a computed sparse address. -/
noncomputable def readStmt (p : Address ea a) : Statement ea (fun x => .read (a x)) :=
  singleRecord (wordPrepend [false,false,true] (p 8))

/-- Emit the instruction that extracts one bit of a computed parameter. -/
noncomputable def bitStmt (p : Address ea a) (q : Address ea b) :
    Statement ea (fun x => .bit (a x) (b x)) :=
  singleRecord (wordPrepend [false,true] (wordAppend (framed (p 8)) (q 8)))

/-- Store a loop body once, with its dynamic iteration count in a separate binary field. -/
noncomputable def loopStmt (p : Address ea a) (q : Statement ea s) :
    Statement ea (fun x => .loop (a x) (s x)) :=
  singleRecord (wordPrepend [true,false] (wordAppend (framed (p 8)) q))

/-- Store both alternative sparse blocks and the native arithmetic equality test. -/
noncomputable def ifEqStmt (p : Address ea a) (q : Address ea b) (yes : Statement ea s)
    (no : Statement ea t) : Statement ea (fun x => .ifEq (a x) (b x) (s x) (t x)) :=
  let delta := addAddr (subAddr p q) (subAddr q p)
  singleRecord (wordPrepend [true,true] (wordAppend (framed (delta 8)) (wordAppend (framed yes) no)))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileEmitAddress
section
/-! # Native descriptors for physical profile ports and scratch rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α : Type} {ea : α → List Bool}

/-- Encode one port's affine address from the three supplied binary fields. -/
noncomputable def portAddr {p : α → Port} {i k : α → NatExpr}
    (hp : Procedure ea Typed.port p) (hi : Address ea i) (hk : Address ea k) :
    Address ea (fun x => (p x).expr (i x) (k x)) := by
  let z := ProfileData.portFields.comp hp
  let b := (Procedure.first ..).comp z
  let strides := (Procedure.second ..).comp z
  let c := (Procedure.first ..).comp strides
  let l := (Procedure.second ..).comp strides
  exact addAddr (addAddr (litAddr b) (mulAddr hi (litAddr c))) (mulAddr hk (litAddr l))

/-- Prefix the affine port address by the number of locally allocated private flags. -/
noncomputable def shiftedPortAddr {off : α → ℕ} {p : α → Port} {i k : α → NatExpr}
    (ho : Procedure ea Nat.bits off) (hp : Procedure ea Typed.port p) (hi : Address ea i) (hk : Address ea k) :
    Address ea (fun x => Profile.portExpr (off x) (p x) (i x) (k x)) :=
  addAddr (litAddr ho) (portAddr hp hi hk)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellEmitBoolean
section
/-! # Private construction of Boolean test fragments

Both the expression parameters and the number of temporary stack bits may be
computed from the packet. The resulting physical generator performs precisely
the sequence of reads and NAND instructions specified by `Term.emit`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
variable {f : β → α} {a b : α → Term} {v i : α → NatExpr}

/-- Change the typed input source while retaining the physical temporary depth. -/
noncomputable def preBool (p : Boolean ea a) (q : Procedure eb ea f) : Boolean eb (fun x => a (f x)) :=
  p.comp ((q.comp (Procedure.first eb Nat.bits)).pair (Procedure.second eb Nat.bits))

/-- Print a dynamic Boolean literal, independent of the number of temporary bits. -/
noncomputable def literalBool {b : α → Bool} (p : Procedure ea Procedure.boolCode b) :
    Boolean ea (fun x => .lit (b x)) :=
  (Procedure.ofBool id (fun bit => CellMacro.Generator.serialized 8 (.fixed (.literal bit)))).comp
    (p.comp (Procedure.first ea Nat.bits))

/-- Read a physical assignment bank bit below the current temporary stack. -/
noncomputable def wireBool (p : Address ea v) : Boolean ea (fun x => .wire (v x)) :=
  readStmt (addAddr (litAddr (Procedure.second ea Nat.bits)) (preAddr p (Procedure.first ea Nat.bits)))

/-- Compute one Boolean digit of a parameter from two dynamically generated addresses. -/
noncomputable def paramBool (p : Address ea v) (q : Address ea i) :
    Boolean ea (fun x => .paramBit (v x) (i x)) :=
  bitStmt (preAddr p (Procedure.first ea Nat.bits)) (preAddr q (Procedure.first ea Nat.bits))

/-- Emit a second operand after the first operand has pushed one value. -/
noncomputable def nextTemp (p : Boolean ea a) :
    Statement (prodCode ea Nat.bits) (fun x => (a x.1).emit (x.2+1)) :=
  p.comp ((Procedure.first ea Nat.bits).pair (Procedure.successor.comp (Procedure.second ea Nat.bits)))

/-- Private compiler for negation. -/
noncomputable def notBool (p : Boolean ea a) : Boolean ea (fun x => .not (a x)) :=
  seqStmt p (constStmt _ flip)

/-- Private compiler for conjunction, retaining the concrete stack offset of the right operand. -/
noncomputable def andBool (p : Boolean ea a) (q : Boolean ea b) :
    Boolean ea (fun x => .and (a x) (b x)) :=
  seqStmt p (seqStmt (nextTemp q) (seqStmt (constStmt _ (.fixed .nand)) (seqStmt (constStmt _ flip) (constStmt _ .nil))))

/-- Private compiler for disjunction. -/
noncomputable def orBool (p : Boolean ea a) (q : Boolean ea b) :
    Boolean ea (fun x => .or (a x) (b x)) :=
  seqStmt p (seqStmt (constStmt _ flip) (seqStmt (nextTemp q)
    (seqStmt (constStmt _ flip) (seqStmt (constStmt _ (.fixed .nand)) (constStmt _ .nil)))))

/-- Compile an arbitrary fixed Boolean formula at a dynamic scratch depth. -/
noncomputable def constBool (ea : α → List Bool) : (a : Term) → Boolean ea (fun _ => a)
  | .lit b => constStmt _ (.fixed (.literal b))
  | .wire w => wireBool (constAddr ea w)
  | .paramBit x k => paramBool (constAddr ea x) (constAddr ea k)
  | .not x => notBool (constBool ea x)
  | .and x y => andBool (constBool ea x) (constBool ea y)
  | .or x y => orBool (constBool ea x) (constBool ea y)

/-- Equality and implication reuse the exact source Boolean formulas. -/
noncomputable def equalBool (p : Boolean ea a) (q : Boolean ea b) :
    Boolean ea (fun x => (a x).equal (b x)) :=
  orBool (andBool p q) (andBool (notBool p) (notBool q))

/-- Emit a conditional guard test on the same assignment bank. -/
noncomputable def impliesBool (p : Boolean ea a) (q : Boolean ea b) :
    Boolean ea (fun x => (a x).implies (b x)) := orBool (notBool p) q

private noncomputable def startTerm (p : Boolean ea a) : Statement ea (fun x => (a x).emit 0) :=
  p.comp ((Procedure.identity ea).pair (Procedure.constant ea Nat.bits 0))

/-- Emit the complete Boolean test and consume its value with a guard. -/
noncomputable def guardBool (p : Boolean ea a) : Statement ea (fun x => (a x).guard) :=
  seqStmt (startTerm p) (constStmt _ (.fixed .guard))

/-- Emit the test and update the signed path parity with its value. -/
noncomputable def signBool (p : Boolean ea a) : Statement ea (fun x => (a x).sign) :=
  seqStmt (startTerm p) (constStmt _ (.fixed .sign))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellFactorEmitFields
section
/-! # Typed factor fields for the one-copy private table printer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.FactorData

open ExactQuantumFactoring.BitStackProgram

private abbrev B := prodCode Typed.naturals Typed.booleans
private abbrev N := prodCode Typed.naturals Typed.naturals
private abbrev U := prodCode Nat.bits Typed.port

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → Factor}

/-- Four real binary-tag branches retrieve a payload field or return its caller-supplied
default. The computational branch is selected by the typed factor's actual constructor. -/
noncomputable def fold {ba bb : List ℕ × List Bool → β} {bc : List ℕ × List ℕ → β} {bd : ℕ × Port → β}
    (p : Procedure ea Typed.factor f)
    (a : Procedure B eb ba) (b : Procedure B eb bb) (c : Procedure N eb bc) (d : Procedure U eb bd) :
    Procedure ea eb (fun x => Sum.elim ba (Sum.elim bb (Sum.elim bc bd)) (Typed.factorFields (f x))) := by
  let z := (Procedure.casesSum a (Procedure.casesSum b (Procedure.casesSum c d))).precompose Typed.factorFields
  exact z.comp p

/-- Evaluate a truth table on the four constructor tags. -/
def tag (a b c d : Bool) : Factor → Bool
  | .truth .. => a
  | .sign .. => b
  | .gadget .. => c
  | .unary .. => d

/-- Compile a constructor-tag predicate. -/
noncomputable def tagP (a b c d : Bool) (p : Procedure ea Typed.factor f) :
    Procedure ea Procedure.boolCode (fun x => tag a b c d (f x)) :=
  (fold p (Procedure.constant B Procedure.boolCode a) (Procedure.constant B Procedure.boolCode b) (Procedure.constant N Procedure.boolCode c)
    (Procedure.constant U Procedure.boolCode d)).congrFun (fun x => by cases f x <;> rfl)

/-- Wire numbers in a one-copy truth, sign, or gadget table. -/
def wires : Factor → List ℕ
  | .truth ws _ | .sign ws _ | .gadget ws _ => ws
  | .unary .. => []

/-- Retrieve the literal list of wire offsets from the selected constructor. -/
noncomputable def wiresP (p : Procedure ea Typed.factor f) :
    Procedure ea Typed.naturals (fun x => wires (f x)) :=
  (fold p (Procedure.first ..) (Procedure.first ..) (Procedure.first ..) (Procedure.constant U Typed.naturals []))
    |>.congrFun (fun x => by cases f x <;> rfl)

/-- The Boolean rows of a truth or sign table. -/
def boolRows : Factor → List Bool
  | .truth _ bs | .sign _ bs => bs
  | _ => []

/-- Retrieve the Boolean table without converting any row to a field element. -/
noncomputable def boolRowsP (p : Procedure ea Typed.factor f) :
    Procedure ea Typed.booleans (fun x => boolRows (f x)) :=
  (fold p (Procedure.second ..) (Procedure.second ..) (Procedure.constant N Typed.booleans [])
    (Procedure.constant U Typed.booleans [])).congrFun (fun x => by cases f x <;> rfl)

/-- Natural-number identifiers of a gadget table. -/
def ids : Factor → List ℕ
  | .gadget _ is => is
  | _ => []

/-- Retrieve all gadget position identifiers in table order. -/
noncomputable def idsP (p : Procedure ea Typed.factor f) : Procedure ea Typed.naturals (fun x => ids (f x)) :=
  (fold p (Procedure.constant B Typed.naturals []) (Procedure.constant B Typed.naturals [])
    (Procedure.second ..) (Procedure.constant U Typed.naturals [])).congrFun (fun x => by cases f x <;> rfl)

/-- The unary wire offset and reported use-bit port. -/
def unaryFields : Factor → ℕ × Port
  | .unary n p => (n,p)
  | _ => (0,⟨0,0,0⟩)

/-- Retrieve the two fields of the unary-use constructor. -/
noncomputable def unaryP (p : Procedure ea Typed.factor f) : Procedure ea U (fun x => unaryFields (f x)) :=
  (fold p (Procedure.constant B U (0,⟨0,0,0⟩)) (Procedure.constant B U (0,⟨0,0,0⟩))
    (Procedure.constant N U (0,⟨0,0,0⟩)) (Procedure.identity U)).congrFun (fun x => by cases f x <;> rfl)

/-- Physically recompute a shifted literal port base and preserve its two encoded strides. -/
noncomputable def shiftPort {aux : α → ℕ} {p : α → Port}
    (ha : Procedure ea Nat.bits aux) (hp : Procedure ea Typed.port p) :
    Procedure ea Typed.port (fun x => (p x).shift (aux x)) := by
  let v := ProfileData.portFields.comp hp
  let first := (Procedure.first ..).comp v
  let rest := (Procedure.second ..).comp v
  exact ((Procedure.binaryAdd.comp (ha.pair first)).pair rest).result (fun _ => rfl)

end CellSparse.Packet.Emit.FactorData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPrefixEmit
section
/-! # Native descriptor emission for one-hot prefix checks

Every output is the compact serialization of the original bounded-loop command.
The symbolic row index and selector are supplied at their actual lexical depth.
The candidate loop stores one transition body for all possible prefix counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

variable {α : Type} {ea : α → List Bool}

/-- Increment a native binary scalar while assembling the compact address tree. -/
noncomputable def prefixSucc {c : α → ℕ} (hc : Procedure ea Nat.bits c) :
    Procedure ea Nat.bits (fun x => c x+1) :=
  Procedure.binaryAdd.comp (hc.pair (Procedure.constant _ _ 1))

/-- Produce the physical row-major address expression of a single prefix flag. -/
noncomputable def prefixFlag {base cap : α → ℕ} {i k : α → NatExpr}
    (hb : Procedure ea Nat.bits base) (hc : Procedure ea Nat.bits cap) (hi : Address ea i) (hk : Address ea k) :
    Boolean ea (fun x => Prefix.flagTerm (base x) (cap x) (i x) (k x)) :=
  wireBool (addAddr (addAddr (litAddr hb) (mulAddr hi (litAddr (prefixSucc hc)))) hk)

/-- Serialize the bounded initialization loop for one flag rectangle. -/
noncomputable def prefixInit {base cap : α → ℕ} (hb : Procedure ea Nat.bits base) (hc : Procedure ea Nat.bits cap) :
    Statement ea (fun x => Prefix.initGen (base x) (cap x)) := by
  let k := constAddr ea (.index 0)
  let z := constAddr ea (.lit 0)
  let flag := prefixFlag hb hc z k
  exact loopStmt (litAddr (prefixSucc hc)) (ifEqStmt k z (guardBool flag) (guardBool (notBool flag)))

/-- Emit the exact NAND implementation of a transition, with the previous flag
supplied by the zero or positive candidate branch. -/
noncomputable def prefixTest {base cap : α → ℕ} {i k : α → NatExpr} {m prior : α → Term}
    (hb : Procedure ea Nat.bits base) (hc : Procedure ea Nat.bits cap)
    (hi : Address ea i) (hk : Address ea k) (hm : Boolean ea m) (hp : Boolean ea prior) :
    Boolean ea (fun x => Prefix.rowTest (base x) (cap x) (i x) (k x) (m x) (prior x)) :=
  equalBool (prefixFlag hb hc (addAddr hi (constAddr ea (.lit 1))) hk)
    (orBool (andBool (notBool hm) (prefixFlag hb hc hi hk)) (andBool hm hp))

/-- Emit the two candidate branches and their common loop. Caller-supplied
addresses and match terms are embedded under this candidate counter. -/
noncomputable def prefixStep {base cap : α → ℕ} {i : α → NatExpr} {m : α → Term}
    (hb : Procedure ea Nat.bits base) (hc : Procedure ea Nat.bits cap)
    (hi : Address ea (fun x => (i x).weaken)) (hm : Boolean ea (fun x => (m x).weaken)) :
    Statement ea (fun x => Prefix.stepGen (base x) (cap x) (i x) (m x)) := by
  let k := constAddr ea (.index 0)
  let z := constAddr ea (.lit 0)
  let pred := prefixFlag hb hc hi (subAddr k (constAddr ea (.lit 1)))
  let zero := guardBool (prefixTest hb hc hi k hm (constBool ea (.lit false)))
  let positive := guardBool (prefixTest hb hc hi k hm pred)
  exact loopStmt (litAddr (prefixSucc hc)) (ifEqStmt k z zero positive)

/-- Serialize the full copy loop and candidate loop without expanding either trip count. -/
noncomputable def prefixGenerator {base copies cap : α → ℕ} {m : α → NatExpr → Term}
    (hb : Procedure ea Nat.bits base) (hj : Procedure ea Nat.bits copies) (hc : Procedure ea Nat.bits cap)
    (hm : Boolean ea (fun x => (m x (.index 0)).weaken)) :
    Statement ea (fun x => Prefix.generator (base x) (copies x) (cap x) (m x)) :=
  seqStmt (prefixInit hb hc) (loopStmt (litAddr hj)
    (prefixStep (i := fun _ => .index 0) hb hc (constAddr ea (.index 1)) hm))

/-- Locally allocated flags use two bounded-loop descriptors irrespective of their number. -/
noncomputable def scopedFlags {n : α → ℕ} {s : α → Stmt} (hn : Procedure ea Nat.bits n) (hs : Statement ea s) :
    Statement ea (fun x => localFlags (n x) (s x)) :=
  seqStmt (loopStmt (litAddr hn) (constStmt ea (.fixed .guess))) (seqStmt hs (loopStmt (litAddr hn)
    (constStmt ea (.seq (.fixed (.literal false)) (.seq (.fixed .nand) (.fixed .guard))))))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileTermFold
section
/-! # The two passes emitting a right fold of Boolean cell terms

Each operand is written at its actual temporary-stack offset in the forward pass.
The terminal literal and one fixed NAND fragment per operand finish the fold.
The identity applies to the framed stream consumed by the private generator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.TermFold

open CellMacro CellMacro.Generator

/-- The Boolean operator used by a right fold. -/
def join (disj : Bool) : Term → Term → Term := if disj then .or else .and

/-- Bytes following each left operand in the forward pass. -/
def between (depth : ℕ) (disj : Bool) : List Bool :=
  if disj then serialized depth flip else []

/-- Bytes returning from a right operand to its caller. -/
def finish (depth : ℕ) (disj : Bool) : List Bool :=
  if disj then serialized depth flip ++ serialized depth (.fixed .nand)
  else serialized depth (.fixed .nand) ++ serialized depth flip

private theorem emit_join (depth tmp : ℕ) (disj : Bool) (a b : Term) :
    serialized depth ((join disj a b).emit tmp) =
      (serialized depth (a.emit tmp) ++ between depth disj) ++
        serialized depth (b.emit (tmp+1)) ++ finish depth disj := by
  cases disj <;>
    simp only [join, between, finish, Bool.false_eq_true, ↓reduceIte, Term.emit,
      sequence, List.foldr_cons, List.foldr_nil, serialized, wire, records_append,
      records, List.append_nil, List.append_assoc]

private theorem emit_range' (depth tmp start count : ℕ) (disj terminal : Bool) (f : ℕ → Term) :
    serialized depth ((((List.range' start count).map f).foldr (join disj)
      (.lit terminal)).emit (tmp+start)) =
    (List.range' start count).flatMap (fun i =>
      serialized depth ((f i).emit (tmp+i)) ++ between depth disj) ++
    serialized depth (.fixed (.literal terminal)) ++
    (List.range count).flatMap (fun _ => finish depth disj) := by
  induction count generalizing start with
  | zero => simp [Term.emit]
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.foldr_cons, emit_join]
    rw [Nat.add_assoc, ih, List.flatMap_cons, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- Exact serialization as two flat maps; the depth of the fold does not duplicate
any previously emitted partial word. -/
theorem emit_range (depth tmp count : ℕ) (disj terminal : Bool) (f : ℕ → Term) :
    serialized depth ((((List.range count).map f).foldr (join disj)
      (.lit terminal)).emit tmp) =
    (List.range count).flatMap (fun i =>
      serialized depth ((f i).emit (tmp+i)) ++ between depth disj) ++
    serialized depth (.fixed (.literal terminal)) ++
    (List.range count).flatMap (fun _ => finish depth disj) := by
  simpa only [← List.range_eq_range',Nat.add_zero] using emit_range' depth tmp 0 count disj terminal f

private theorem wordIs_range' (start count j : ℕ) (a : ℕ → NatExpr) :
    wordIs ((List.range' start count).map a) (j >>> start) =
    ((List.range' start count).map (fun i => (Term.wire (a i)).equal (.lit (j.testBit i)))).foldr
      Term.and (.lit (decide (j >>> (start+count) = 0))) := by
  induction count generalizing start with
  | zero => simp [wordIs]
  | succ n ih =>
    simp only [List.range'_succ, List.map_cons, List.foldr_cons, wordIs]
    have hd : (j >>> start)/2 = j >>> (start+1) := by
      rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (j >>> start)]
    rw [← Nat.testBit_zero, Nat.testBit_shiftRight, Nat.add_zero, hd, ih]
    rw [show start+1+n = start+(n+1) by omega]

/-- Word equality is the right fold of the actual digit tests. Its terminal bit
rejects any remaining high digits, including when the declared width is zero. -/
theorem wordIs_range (count j : ℕ) (a : ℕ → NatExpr) :
    wordIs ((List.range count).map a) j =
    ((List.range count).map (fun i => (Term.wire (a i)).equal (.lit (j.testBit i)))).foldr
      Term.and (.lit (decide (j.size ≤ count))) := by
  have hz : j >>> count = 0 ↔ j.size ≤ count := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (by positivity), Nat.size_le]
  simpa only [← List.range_eq_range', Nat.shiftRight_zero, Nat.zero_add,hz] using
    wordIs_range' 0 count j a

end CellSparse.Packet.TermFold

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileTermEmit
section
/-! # Uniform cell descriptor procedures for Boolean folds

The list count is supplied in unary. Each visit supplies its binary index and the
number of live temporary stack entries to the child emitter. The output is the
framed generator input, including the NAND and temporary-read fragments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator
open ExactQuantumFactoring.BitStackProgram.Procedure (boolCode)

variable {α : Type} {ea : α → List Bool} {n : α → ℕ} {t : α → ℕ → Term}

/-- Form the indexed child input together with its live temporary-stack depth. -/
noncomputable def foldInput (ea : α → List Bool) :
    Procedure (prodCode (prodCode ea Nat.bits) Nat.bits) (prodCode (prodCode ea Nat.bits) Nat.bits)
      (fun x => ((x.1.1,x.2),x.1.2+x.2)) := by
  let env := Procedure.first (prodCode ea Nat.bits) Nat.bits
  let i := Procedure.second (prodCode ea Nat.bits) Nat.bits
  let tmp := (Procedure.second ea Nat.bits).comp env
  exact (((Procedure.first ea Nat.bits).comp env).pair i).pair (Procedure.binaryAdd.comp (tmp.pair i))

/-- Emit the left operand and the command fragment that precedes the right operand. -/
noncomputable def foldBefore (disj : Bool)
    (ht : Boolean (prodCode ea Nat.bits) (fun x => t x.1 x.2)) :
    Word (prodCode (prodCode ea Nat.bits) Nat.bits) (fun x =>
      serialized 8 ((t x.1.1 x.2).emit (x.1.2+x.2)) ++ TermFold.between 8 disj) :=
  wordAppend (ht.comp (foldInput ea)) (constWord (TermFold.between 8 disj))

/-- Count visits on the source input, dropping the temporary-stack depth. -/
noncomputable def foldVisits (hn : Procedure ea unaryCode n) :
    Procedure (prodCode ea Nat.bits) unaryCode (fun x => n x.1) :=
  hn.comp (Procedure.first ea Nat.bits)

/-- Emit the terminal bit at the center of the two passes. -/
noncomputable def foldMiddle {terminal : α → Bool} (hz : Procedure ea boolCode terminal) :
    Word (prodCode ea Nat.bits) (fun x => serialized 8 (.fixed (.literal (terminal x.1)))) :=
  (Procedure.ofBool id (fun b => serialized 8 (.fixed (.literal b)))).comp
    (hz.comp (Procedure.first ea Nat.bits))

/-- A right fold may end with a data-dependent bit, as required for the upper
digits of a selector word. -/
noncomputable def foldRange (disj : Bool) {terminal : α → Bool}
    (hn : Procedure ea unaryCode n) (hz : Procedure ea boolCode terminal)
    (ht : Boolean (prodCode ea Nat.bits) (fun x => t x.1 x.2)) :
    Boolean ea (fun x => ((List.range (n x)).map (t x)).foldr (TermFold.join disj)
      (.lit (terminal x))) := by
  let visits := foldVisits hn
  let left := flatRange (f := fun (x : α × ℕ) i => serialized 8 ((t x.1 i).emit (x.2+i)) ++
    TermFold.between 8 disj) visits (foldBefore disj ht)
  let right := flatRange (f := fun _ _ => TermFold.finish 8 disj) visits
    (constWord (TermFold.finish 8 disj))
  exact (wordAppend (wordAppend left (foldMiddle hz)) right).congrFun
    (fun x => (TermFold.emit_range 8 x.2 (n x.1) disj (terminal x.1) (t x.1)).symm)

/-- Compile the finite disjunction over all labels, carrying the exact scratch
offset for every operand. -/
noncomputable def anyRange (hn : Procedure ea unaryCode n)
    (ht : Boolean (prodCode ea Nat.bits) (fun x => t x.1 x.2)) :
    Boolean ea (fun x => Term.any ((List.range (n x)).map (t x))) :=
  foldRange true hn (Procedure.constant ea boolCode false) ht

/-- Compile the finite conjunction in the same operand order. -/
noncomputable def allRange (hn : Procedure ea unaryCode n)
    (ht : Boolean (prodCode ea Nat.bits) (fun x => t x.1 x.2)) :
    Boolean ea (fun x => Term.all ((List.range (n x)).map (t x))) :=
  foldRange false hn (Procedure.constant ea boolCode true) ht

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileWordEmit
section
/-! # Uniform serialization of a little-endian selector equality

The public label has a canonical binary encoding. Reading its digit first clips
the index to the length of this encoding. The terminal test reads the bit length
of the whole label, so an out-of-width label fails the same high-bit check as
the source compiler.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure (boolCode)

/-- Count the digits in the canonical binary encoding. -/
noncomputable def digitCount : Procedure Nat.bits unaryCode Nat.size :=
  (Procedure.length.precompose Nat.bits).congrFun Nat.size_eq_bits_len

/-- Read a binary digit after clipping the index to the encoded length. -/
noncomputable def binaryDigit : Procedure (prodCode Nat.bits Nat.bits) boolCode
    (fun x => x.1.testBit x.2) := by
  let j := Procedure.first Nat.bits Nat.bits
  let i := Procedure.second Nat.bits Nat.bits
  let k := Procedure.clippedUnary.comp ((digitCount.comp j).pair i)
  refine (Procedure.testBit.comp (j.pair k)).congrFun ?_
  intro x
  change x.1.testBit (min x.1.size x.2) = x.1.testBit x.2
  by_cases hi : x.2 ≤ x.1.size
  · rw [min_eq_right hi]
  · rw [min_eq_left (by omega), Nat.testBit_lt_two_pow (Nat.size_le.mp (le_refl _)),
      Nat.testBit_lt_two_pow (Nat.size_le.mp (by omega))]

variable {α : Type} {ea : α → List Bool}

/-- Read the public digit at the current lane of the operand pass. -/
noncomputable def wordDigitFor {j : α → ℕ} (hj : Procedure ea Nat.bits j) :
    Procedure (prodCode ea Nat.bits) boolCode (fun x => (j x.1).testBit x.2) :=
  binaryDigit.comp ((hj.comp (Procedure.first ea Nat.bits)).pair (Procedure.second ea Nat.bits))

/-- Check the remaining high digits in one call after the operand pass. -/
noncomputable def wordTerminal {n j : α → ℕ} (hn : Procedure ea unaryCode n) (hj : Procedure ea Nat.bits j) :
    Procedure ea boolCode (fun x => decide ((j x).size ≤ n x)) :=
  Procedure.unaryLe.comp ((digitCount.comp hj).pair hn)

/-- Emit one wire comparison at the supplied temporary depth. -/
noncomputable def wordLaneTest {j : α → ℕ} {a : α → ℕ → NatExpr}
    (hj : Procedure ea Nat.bits j) (ha : Address (prodCode ea Nat.bits) (fun z => a z.1 z.2)) :
    Boolean (prodCode ea Nat.bits) (fun x => (Term.wire (a x.1 x.2)).equal (.lit ((j x.1).testBit x.2))) :=
  equalBool (wireBool ha) (literalBool (wordDigitFor hj))

/-- Print the word equality for a unary width, with a binary label and one
address supplied per original lane. -/
noncomputable def wordIsRange {n j : α → ℕ} {a : α → ℕ → NatExpr}
    (hn : Procedure ea unaryCode n) (hj : Procedure ea Nat.bits j)
    (ha : Address (prodCode ea Nat.bits) (fun z => a z.1 z.2)) :
    Boolean ea (fun x => wordIs ((List.range (n x)).map (a x)) (j x)) := by
  let code := foldRange (t := fun (x : α) i => (Term.wire (a x i)).equal (.lit ((j x).testBit i)))
    false hn (wordTerminal hn hj) (wordLaneTest hj ha)
  exact code.congrFun (fun x => congrArg (fun t : Term => CellMacro.Generator.serialized 8 (t.emit x.2))
    (TermFold.wordIs_range (n x.1) (j x.1) (a x.1)).symm)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end
