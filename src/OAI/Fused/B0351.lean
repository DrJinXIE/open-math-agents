-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0334b
import OAI.Fused.B0335
import OAI.Fused.B0205
import OAI.Fused.B0318
import OAI.Fused.B0082x2
import OAI.Fused.B0334aa
import OAI.Fused.B0189

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRecoverChoices
section
/-! # Recovering the choices of a certified representative

After the saved records have been expanded, the old verifier gives each
vertex its canonical label. Each copy of a record then indexes exactly one
canonical patch, and the sorted checked record at that patch recovers every
saved field. The chosen replacement term can thus be read on the ordinary
finite representative of the expanded map.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementChoices

open MapLabels

namespace Checked

variable {N K : ℕ} {ε : ℝ} (R : Checked N K ε)

/-- The common identifier in the record, read at its first vertex. -/
def patchId : ℕ := patchName (R.val.label ⟨0, R.val.shape.positive⟩)

theorem patchName_eq (i : R.val.shape.Vertex) : patchName (R.val.label i) = R.patchId :=
  R.property.commonPatch _ _

end Checked

namespace System

universe u
variable {N K : ℕ} {ε : ℝ} (C : System N K ε) {J : Type}
  (R : J → Checked N K ε)

private abbrev records (j : J) := (R j).val

/-- Precise occurrence, label and record equalities for the recovered
representative, expressed on the original vertices before relabelling. -/
structure Recovered (H : MapRep N) (fV : PatchRecord.vertices (records R) → Fin H.vertexCount.val) where
  occ : J ≃ C.Occ H
  part : ∀ v, C.part H (fV v) = occ v.1
  checked : ∀ j, C.checked H (occ j) = R j
  label : ∀ v, PatchRecord.labels (records R) v = C.label H (fV v)

namespace Recovered

variable {C R} {H : MapRep N} {fV} (d : C.Recovered R H fV)

include d in
theorem name (v) : vertexName (PatchRecord.labels (records R) v) = C.name H (fV v) :=
  congrArg vertexName (d.label v)

/-- Install the actual saved term at every occurrence of the recovered map. -/
def choices (Term : Checked N K ε → Type u) (t : ∀ j, Term (R j)) : (C.family Term).Label H :=
  fun k => cast (congrArg Term (by rw [← d.checked, d.occ.apply_symm_apply])) (t (d.occ.symm k))

theorem choices_sigma (Term : Checked N K ε → Type u) (t : ∀ j, Term (R j)) (j : J) :
    (⟨C.checked H (d.occ j), d.choices Term t (d.occ j)⟩ : Σ Q, Term Q) = ⟨R j,t j⟩ := by
  apply Sigma.ext (d.checked j)
  exact (cast_heq _ _).trans (by rw [d.occ.symm_apply_apply])

end Recovered

variable [Fintype J] (P : StubPairing (fun j => (R j).val.shape.Stub))
  (r : PatchRecord.vertices (records R)) (hc : (PatchRecord.graph (records R) P).ConnectedFrom r)

private abbrev oldMap := PatchRecord.asMap (records R) P r hc

variable (orient : ∀ e b, (P.ends (e,b)).2.val.side = b)
  (types : ∀ v, (oldMap R P r hc).typeAt v = (R v.1).val.shape.typeAt v.2)
  (pass : (tests N K ε).Pass (oldMap R P r hc) (PatchRecord.labels (records R)))
  (boundary : ∀ e, (R (P.ends (e,false)).1).patchId ≠ (R (P.ends (e,true)).1).patchId)

set_option maxHeartbeats 1600000 in
include orient types pass boundary in
/-- Re-reading the certified map on any isomorphic representative identifies
all of the decoded occurrences and their checked old records. -/
def recover (H : MapRep N) (f : (oldMap R P r hc).Iso H.map) : C.Recovered R H f.vertex := by
  let z := PatchRecord.labels (records R)
  let M := oldMap R P r hc
  have hz (v) : z v = C.label H (f.vertex v) := C.label_iso_of_pass H f z pass v
  have saved (v : PatchRecord.vertices (records R)) : patchName (z v) = (R v.1).patchId :=
    (R v.1).patchName_eq v.2
  have witness (j : J) : Nonempty (PatchRecord.pieces (records R) j).Vertex :=
    ⟨⟨0, (R j).val.shape.positive⟩⟩
  have checks := C.partition_checks M z pass
  have inj : Function.Injective (fun j => (R j).patchId) :=
    P.patchId_injective (PatchRecord.pieces (records R)) _ boundary _ saved (fun v => by
      have fiber : StubPairing.idFiber (PatchRecord.pieces (records R)) (fun x => patchName (z x)) v =
          RootedMap.patchFiber (fun x => patchName (z x)) v := by
        ext x
        simp [StubPairing.idFiber, RootedMap.patchFiber]
      rw [fiber]
      exact (checks.2.1 v).1) witness
  let chooseOcc (j : J) := C.part H (f.vertex ⟨j,(witness j).some⟩)
  have id_eq (v : PatchRecord.vertices (records R)) :
      (C.part H (f.vertex v)).val = (R v.1).patchId := (congrArg patchName (hz v).symm).trans (saved v)
  have choose_id (j : J) : (chooseOcc j).val = (R j).patchId := id_eq ⟨j,_⟩
  have part (v : PatchRecord.vertices (records R)) : C.part H (f.vertex v) = chooseOcc v.1 :=
    Subtype.ext ((id_eq v).trans (choose_id v.1).symm)
  let occ := Equiv.ofBijective chooseOcc <| by
    constructor
    · intro j k h
      exact inj (((choose_id j).symm.trans (congrArg Subtype.val h)).trans (choose_id k))
    · intro k
      obtain ⟨w,rfl⟩ := C.part_surjective H k
      obtain ⟨v,rfl⟩ := f.vertex.surjective w
      exact ⟨v.1, (part v).symm⟩
  refine ⟨occ,part,?_,hz⟩
  intro j
  apply Subtype.ext
  let nm : PatchRecord.vertices (records R) ↪ ℕ := ⟨fun v => vertexName (z v),checks.1⟩
  have flags (v : PatchRecord.vertices (records R)) :
      ((R v.1).val.shape.typeAt v.2).root = decide (v = r) := congrArg MapType.root (types v).symm
  have orig := PatchRecord.extract_asMap (records R) P orient r hc flags nm j (R j).property.sorted
  have block (v) : v ∈ PatchRecord.occurrence (records R) j ↔ f.vertex v ∈ C.block H (occ j) := by
    rw [PatchRecord.mem_occurrence, C.mem_block, part v]
    exact occ.injective.eq_iff.symm
  have he := PatchRecord.extract_iso f block nm (C.name H) (fun v => congrArg vertexName (hz v))
    z _ hz (PatchRecord.occurrence_nonempty _ j) (PatchRecord.occurrence_small _ j) (C.nonempty H _) (C.bounded H _)
  exact he.symm.trans orig

include orient types pass boundary in
/-- The old verifier supplies the cap and sphericity needed to put the actual
expanded map into the finite class sum. -/
def recoverToRep :
    let M := oldMap R P r hc
    let hm := C.member M _ pass
    C.Recovered R (M.toRep hm.1 hm.2) (M.toRepIso hm.1 hm.2).vertex :=
  C.recover R P r hc orient types pass boundary _ _

end System
end PortGraph.ReplacementChoices

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementDecodedChoices
section
/-! # Recovering the chosen old terms from the smaller map

The local root, port, and edge checks on the decorated replacement recover
a passing old map. Its occurrence coordinates assign each advertised term
to the corresponding canonical patch of the old representative.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate

open ReplacementChoices MapLabels

universe u

variable {N K : ℕ} {ε : ℝ} (C : System N K ε)
  {I : Type} (R : I → Checked N K ε) [Fintype I]
  (P : StubPairing (fun i => (R i).val.shape.Stub))

local notation "records" => (Subtype.val ∘ R)

/-- Data recovered on the old expansion, in the original occurrence coordinates. -/
structure DecodedChoices where
  root : PatchRecord.vertices records
  connected : (PatchRecord.graph records P).ConnectedFrom root
  types : ∀ v, (PatchRecord.asMap records P root connected).typeAt v = (R v.1).val.shape.typeAt v.2
  pass : (tests N K ε).Pass (PatchRecord.asMap records P root connected) (PatchRecord.labels records)
  recovered :
    let M := PatchRecord.asMap records P root connected
    let hm := C.member M _ pass
    C.Recovered R (M.toRep hm.1 hm.2) (M.toRepIso hm.1 hm.2).vertex

namespace DecodedChoices

variable {C R P} (d : DecodedChoices C R P)

/-- The finite representative of the decoded old map. -/
def toRep : MapRep N :=
  let M := PatchRecord.asMap records P d.root d.connected
  let hm := C.member M _ d.pass
  M.toRep hm.1 hm.2

/-- The old representative with the particular term chosen in each smaller tree. -/
def decorated (Term : Checked N K ε → Type u) (t : ∀ i, Term (R i)) : (C.family Term).Rep :=
  ⟨d.toRep, d.recovered.choices Term t⟩

/-- Reading a term on the representative recovers its advertised catalogue entry. -/
theorem decorated_sigma (Term : Checked N K ε → Type u) (t : ∀ i, Term (R i)) (i : I) :
    (⟨C.checked d.toRep (d.recovered.occ i), (d.decorated Term t).2 (d.recovered.occ i)⟩ :
      Σ Q, Term Q) = ⟨R i,t i⟩ :=
  d.recovered.choices_sigma Term t i

end DecodedChoices

section Decoder

variable {V E J : Type} {T : J → ReplacementTemplate.{0,0,0}} {H : PortGraph V E}
  {num : H.FourPortNumbering} {slot : Numbering T} {z : V → Σ j, (T j).Role}
  (tagRecord : J → Checked N K ε) {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (hv : ∀ v, VertexTest T num slot z v)
  (he : ∀ e, PairTest (fun j => (tagRecord j).patchId) oldEdge (readEnd hv e false) (readEnd hv e true))
  [Fintype E] [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] [Fintype (Copies (T := T) z)]
  (chosen : ∀ j, (T j).Role) (r : V)
  (rootCheck : ∀ v, recordMark (fun j => (tagRecord j).val) chosen (z v) ↔ v = r)
  (stub : ∀ j, (T j).Stub ≃ (tagRecord j).val.shape.Stub)
  (directed : ∀ j s, (stub j s).val.side = (T j).direction s)
  (oldCheck : ∀ a b, oldEdge a b → PatchRecord.stubTest (fun j => (tagRecord j).val) (tests N K ε)
    (recordedStub _ stub a) (recordedStub _ stub b))

include rootCheck directed oldCheck in
/-- The accepted smaller map determines an old map and the correspondence
between its canonical records and the advertised records on decoded tree copies. -/
def decodedChoices (conn : H.ConnectedFrom r) :
    DecodedChoices C (fun c : Copies (T := T) z => tagRecord c.1)
      (recordPairing hv he (fun j => (tagRecord j).val) stub) := by
  apply Classical.choice
  let Q := fun c : Copies (T := T) z => tagRecord c.1
  let P := recordPairing hv he (fun j => (tagRecord j).val) stub
  obtain ⟨old,hconn,pass,types⟩ := exists_passing_old_map hv he (fun j => (tagRecord j).val)
    chosen r rootCheck stub conn (tests N K ε) (fun c => (tagRecord c.1).property) directed oldCheck
  have orient (e : P.Wire) (b : Bool) : (P.ends (e,b)).2.val.side = b :=
    (directed _ _).trans (stub_direction hv he e b)
  have boundary (e : P.Wire) : (Q (P.ends (e,false)).1).patchId ≠ (Q (P.ends (e,true)).1).patchId :=
    (stub_tests hv he e).1
  exact ⟨⟨old,hconn,types,pass,C.recoverToRep Q P old hconn orient types pass boundary⟩⟩

end Decoder

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRecoveredIso
section
/-! # Comparing the recovered old decorated maps

The patch identifier is a field of the checked record. Thus matching the saved
record also matches its unique occurrence on the recovered representative.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices.System

universe u

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) {M H : MapRep N}

theorem checked_patchId (j : C.Occ M) : (C.checked M j).patchId = j.val :=
  C.record_patch M j _

theorem checked_injective : Function.Injective (C.checked M) := by
  intro j k h
  apply Subtype.ext
  exact ((C.checked_patchId j).symm.trans (congrArg Checked.patchId h)).trans (C.checked_patchId k)

/-- Equality of the transported record-term pairs at every occurrence suffices
for equality of the entire transported choice assignment. -/
theorem choice_iso_of_sigma (Term : Checked N K ε → Type u) (f : M.map.Iso H.map)
    (a : (C.family Term).Label M) (b : (C.family Term).Label H)
    (same : ∀ j, (⟨C.checked H (C.occEquiv f j), b (C.occEquiv f j)⟩ : Σ Q, Term Q) =
      ⟨C.checked M j, a j⟩) :
    (C.family Term).IsIso ⟨M,a⟩ ⟨H,b⟩ := by
  refine ⟨f,funext fun k => ?_⟩
  obtain ⟨j,rfl⟩ := (C.occEquiv f).surjective k
  exact (Sigma.mk.inj_iff.mp ((C.family_move_sigma Term f a j).trans (same j).symm)).2.eq

namespace Recovered

variable {C} {J : Type} {R : J → Checked N K ε} {fV}
  (d : C.Recovered R M fV) (Term : Checked N K ε → Type u) (t : ∀ j, Term (R j))

/-- The decoded choices agree with a given old summand as soon as the bare
maps are isomorphic and every saved term matches its advertised occurrence. -/
theorem isIso_of_terms (f : M.map.Iso H.map) (a : (C.family Term).Label H)
    (occ : J → C.Occ H)
    (terms : ∀ j, (⟨C.checked H (occ j), a (occ j)⟩ : Σ Q, Term Q) = ⟨R j,t j⟩) :
    (C.family Term).IsIso ⟨M,d.choices Term t⟩ ⟨H,a⟩ := by
  apply C.choice_iso_of_sigma Term f
  intro k
  obtain ⟨j,rfl⟩ := d.occ.surjective k
  have he : C.occEquiv f (d.occ j) = occ j := C.checked_injective
    (((C.checked_iso f _).symm.trans (d.checked j)).trans (congrArg Sigma.fst (terms j)).symm)
  rw [he]
  exact (terms j).trans (d.choices_sigma Term t j).symm

/-- Two recovered representatives of the same old data define isomorphic
old choices whenever their numbered bare maps are isomorphic. -/
theorem isIso {gV} (d' : C.Recovered R H gV) (f : M.map.Iso H.map) :
    (C.family Term).IsIso ⟨M,d.choices Term t⟩ ⟨H,d'.choices Term t⟩ :=
  d.isIso_of_terms Term t f _ d'.occ (d'.choices_sigma Term t)

end Recovered
end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRecoveredPairing
section
/-! # Exterior wires of the recovered certified map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ReplacementChoices.System.Recovered

open PatchRecord
variable {N K : ℕ} {ε : ℝ} {J : Type} [Fintype J] {C : System N K ε}
  {R : J → Checked N K ε} (P : StubPairing (fun j => (R j).val.shape.Stub))
  (r : vertices (fun j => (R j).val)) (hc : (graph (fun j => (R j).val) P).ConnectedFrom r)
  {H : MapRep N} (f : (asMap (fun j => (R j).val) P r hc).Iso H.map)
  (d : C.Recovered R H f.vertex)

/-- The partition of the target presentation as used in the cut pairing. -/
private abbrev partition (C : System N K ε) (H : MapRep N) :
    Partition (Fin H.vertexCount.val) (C.Occ H) K :=
  ⟨C.part H,C.block H,C.mem_block H,C.nonempty H,C.bounded H⟩

/-- The expansion's outside wires become exactly the cut wires in the finite
old representative, in the same orientation. -/
def exterior : P.Wire ≃ H.map.graph.CrossEdge (C.part H) :=
  (P.exteriorEquiv (pieces (fun j => (R j).val))).trans
    (Partition.cutEquiv (occurrencePartition (fun j => (R j).val)) (partition C H)
      _ _ f d.occ d.part)

private theorem castFields {A : Type} {R S : PatchRecord K A} (eq : R = S) (s : R.shape.Stub) :
    S.label (castStub eq s).val.1 = R.label s.val.1 ∧
    (castStub eq s).val.2.val = s.val.2.val := by subst S; exact ⟨rfl,rfl⟩

include f d in
/-- Read the transported saved stub on the global dart set of the old
representative. Its incident vertex name and local number agree with the
original assembled dart. -/
theorem stub_dart (j : J) (s : (R j).val.shape.Stub) :
    (partition C H).oldDart H.map (C.label H) (C.name H) (d.occ j)
        (castStub (congrArg Subtype.val (d.checked j).symm) s).val =
      (f.edge.prodCongr (Equiv.refl Bool)) (ambient (fun j => (R j).val) P j s.val) := by
  let u := castStub (congrArg Subtype.val (d.checked j).symm) s
  let v := (partition C H).vertexAt (C.name H) (d.occ j) u.val.1
  let q := ambient (fun j => (R j).val) P j s.val
  have h := castFields (congrArg Subtype.val (d.checked j).symm) s
  have hz : C.label H v = (R j).val.label s.val.1 := h.1
  have ho : v = f.vertex ⟨j,s.val.1⟩ := (C.name H).injective
    ((congrArg MapLabels.vertexName hz).trans (d.name ⟨j,s.val.1⟩))
  apply dart_ext H.map
  · exact (actual_owner H.map _ u.val).trans (ho.trans ((congrArg f.vertex
      (ambient_owner (fun j => (R j).val) P j s.val).symm).trans (f.incidence q.1 q.2)))
  · have hs : (asMap (fun j => (R j).val) P r hc).portNumber q.1 q.2 = s.val.2.val :=
      (asMap_portNumber (fun j => (R j).val) P r hc _ _).trans (congrArg (fun w => w.2.val)
        ((namedDarts (fun j => (R j).val) P).apply_symm_apply ⟨⟨j,s.val.1⟩,s.val.2⟩))
    exact (actual_slot H.map _ u.val).trans (h.2.trans (hs.symm.trans (f.number q.1 q.2)))

/-- The actual compiler pairing of the recovered certified representative,
at both ends of each cut wire. -/
theorem pairing (e : P.Wire) (b : Bool) :
    Equiv.sigmaCongr d.occ (fun j => castStub (congrArg Subtype.val (d.checked j).symm))
        (P.ends (e,b)) =
      ((partition C H).pairing H.map (C.label H) (C.name H)).ends (exterior P r hc f d e,b) := by
  apply ((partition C H).cutDarts H.map (C.label H) (C.name H)).eq_symm_apply.mpr
  let a := P.ends (e,b)
  let u := castStub (congrArg Subtype.val (d.checked a.1).symm) a.2
  have hd := stub_dart P r hc f d a.1 a.2
  have hs := ambient_stub (fun j => (R j).val) P a.1 a.2
  change ambient (fun j => (R j).val) P a.1 a.2.val = (Sum.inl (P.ends.symm a).1,(P.ends.symm a).2) at hs
  rw [show P.ends.symm a = (e,b) from P.ends.symm_apply_apply _] at hs
  have h := ((partition C H).cutDarts_read H.map (C.label H) (C.name H) (d.occ a.1) u).trans
    (hd.trans (congrArg (f.edge.prodCongr (Equiv.refl Bool)) hs))
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun q : Fin H.edgeCount.val × Bool => q.2) h)

end PortGraph.ReplacementChoices.System.Recovered

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoiceTag
section
/-! # Forward occurrence tags and their boundary pairing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph

namespace ReplacementChoices.System

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) (Term : Checked N K ε → Type)
  {H : MapRep N} (t : (C.family Term).Label H)

/-- A concrete forward tag is the checked record and its chosen term index.
The identifier in every full old label distinguishes occurrences. -/
def choiceTag : C.Occ H ↪ Σ R, Term R where
  toFun j := ⟨C.checked H j,t j⟩
  inj' := by
    intro i j h
    apply Subtype.ext
    exact ((C.record_patch H i _).symm.trans (congrArg (fun a : Σ Q, Term Q => a.1.patchId) h)).trans
      (C.record_patch H j _)

variable (T : (Σ R, Term R) → ReplacementTemplate.{0,0,0})
  (stub : ∀ j, (T j).Stub ≃ j.1.val.shape.Stub)

/-- The concrete old pairing on the template stubs. Only the per-template
stub equivalence is applied; the wire set and its direction remain literal. -/
def choicePairing : StubPairing (fun j => (T (C.choiceTag Term t j)).Stub) :=
  (C.pairing H).renameStubs (fun j => (stub (C.choiceTag Term t j)).symm)

end ReplacementChoices.System

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementLeftRoundTrip
section
/-! # Decoding a forward replacement recovers the chosen old summand

The forward occurrence and exterior-wire bijections identify the re-expanded
old record assembly with the one extracted from the original map. Each
recovered record carries the same term index as its original occurrence.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementChoices.System

open ReplacementTemplate

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) {M : MapRep N}
  (Term : Checked N K ε → Type) (choice : (C.family Term).Label M)
  (T : (Σ R, Term R) → ReplacementTemplate.{0,0,0})
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]
  (stub : ∀ j, (T j).Stub ≃ j.1.val.shape.Stub) (slot : ReplacementTemplate.Numbering T)

local notation "tag" => C.choiceTag Term choice
local notation "newPair" => C.choicePairing Term choice T stub
local notation "roles" => Forward.label (T := T) tag
local notation "copies" => Copies (T := T) roles

variable (orient : ∀ (e : (C.choicePairing Term choice T stub).Wire) (b : Bool),
  (T (C.choiceTag Term choice ((C.choicePairing Term choice T stub).ends (e,b)).1)).direction ((C.choicePairing Term choice T stub).ends (e,b)).2 = b)
  (old : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop)
  (old_pass : ∀ e : (C.choicePairing Term choice T stub).Wire,
    old (Forward.liftTag (C.choiceTag Term choice) _ ((C.choicePairing Term choice T stub).ends (e,false))) (Forward.liftTag (C.choiceTag Term choice) _ ((C.choicePairing Term choice T stub).ends (e,true))))

private theorem distinct_choiceTag :
    Function.Injective ((fun j : Σ R, Term R => j.1.patchId) ∘ tag) := by
  intro j k h
  exact Subtype.ext (((C.checked_patchId j).symm.trans h).trans (C.checked_patchId k))

local notation "validV" => Forward.vertexTests tag newPair slot orient
local notation "validE" => Forward.edgeTests tag newPair slot orient (Checked.patchId ∘ Sigma.fst) old
  (distinct_choiceTag C Term choice) old_pass
private abbrev forwardDecodedPair := recordPairing validV validE (fun j => Subtype.val (Sigma.fst j)) stub

local notation "decodedPair" => forwardDecodedPair C Term choice T stub slot orient old old_pass

/-- The actual boundary pairing of the old expansion agrees with that of the
original certified map, including the two conversions through the template stubs. -/
def forwardOldReindex :
    PatchRecord.Reindexing (C.record M) (fun c : copies => c.1.1.val) (C.pairing M) decodedPair where
  occ := Forward.occurrences tag
  saved _ := rfl
  wire := Forward.exterior tag newPair slot orient
  ends e b := by
    let convertEnds := Equiv.sigmaCongrRight (fun c : copies => stub c.1)
    have h := Forward.ends_roundTrip tag newPair slot orient (Checked.patchId ∘ Sigma.fst) old
      (distinct_choiceTag C Term choice) old_pass e b
    refine Eq.trans ?_ (congrArg convertEnds h).symm
    let s := (C.pairing M).ends (e,b)
    change (⟨Forward.occurrences tag s.1,s.2⟩ : Σ c : copies, c.1.1.val.shape.Stub) =
      ⟨Forward.occurrences tag s.1,stub (tag s.1) ((stub (tag s.1)).symm s.2)⟩
    exact congrArg (Sigma.mk (Forward.occurrences (T := T) tag s.1)) ((stub (tag s.1)).apply_symm_apply s.2).symm

variable [Fintype (Copies (T := T) (Forward.label (T := T) (C.choiceTag Term choice)))]

/-- Decoding the forward role assignment gives the original decorated old
map up to rooted numbered isomorphism, with the same term at every occurrence. -/
theorem forward_left_roundTrip
    (d : DecodedChoices C (fun c : copies => c.1.1) decodedPair) :
    (C.family Term).IsIso (d.decorated Term (fun c => c.1.2)) ⟨M,choice⟩ := by
  let : DecidableEq (C.Occ M) := Classical.decEq _
  let : DecidableEq copies := Classical.decEq _
  let a := C.forwardOldReindex Term choice T stub slot orient old old_pass
  let p := C.partition M
  let glue := p.oldIso M.map (C.label M) (C.name M)
  let r := p.root M.map (C.label M) (C.name M)
  let conn := p.connected M.map (C.label M) (C.name M)
  have types (v : PatchRecord.vertices (C.record M)) :
      (PatchRecord.asMap (C.record M) (C.pairing M) r conn).typeAt v = (C.record M v.1).shape.typeAt v.2 :=
    UniformDecorations.typeAt_iso glue v
  let root := a.root_of_types r d.root conn d.connected types d.types
  let assembled := a.iso r d.root conn d.connected root
  let expMap := PatchRecord.asMap (fun c : copies => c.1.1.val) decodedPair d.root d.connected
  let hm := C.member expMap _ d.pass
  let f := ((expMap.toRepIso hm.1 hm.2).symm.trans assembled.symm).trans glue
  apply d.recovered.isIso_of_terms Term (fun c => c.1.2) f choice
    (Forward.occurrences (T := T) tag).symm
  intro c
  obtain ⟨j,rfl⟩ := (Forward.occurrences (T := T) tag).surjective c
  rfl

include orient old_pass in
/-- The same round trip for any presentation of the forward slot numbering
and any witnesses of its local checks. -/
theorem forward_left_roundTrip_of_slots
    (num : (Forward.graph tag newPair).FourPortNumbering)
    (hnum : num = Forward.numbering tag newPair slot)
    (hv : ∀ v, VertexTest T num slot roles v)
    (he : ∀ e, PairTest (Checked.patchId ∘ Sigma.fst) old (readEnd hv e false) (readEnd hv e true))
    (d : DecodedChoices C (fun c : copies => c.1.1)
      (recordPairing hv he (fun j => Subtype.val (Sigma.fst j)) stub)) :
    (C.family Term).IsIso (d.decorated Term (fun c => c.1.2)) ⟨M,choice⟩ := by
  subst num
  exact C.forward_left_roundTrip Term choice T stub slot orient old old_pass d

end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementDecoderIso
section
/-! # Transporting the decoder along an isomorphism of passing smaller maps

A role and its port number determine the named end at every dart. Hence an
isomorphism of the smaller decorated maps identifies the exterior edges.
The old verifier makes the saved record on each copy unique. Consequently
the named paired stubs match, and gluing the recovered records gives
isomorphic old maps with the same term choices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate

open ReplacementChoices
universe u
variable {J V E W D : Type} {T : J → ReplacementTemplate.{0,0,0}}
  {G : PortGraph V E} {G' : PortGraph W D} {num : G.FourPortNumbering} {num' : G'.FourPortNumbering}
  {z : V → RoleLabel T} {z' : W → RoleLabel T}

/-- Coordinate change of the numbered smaller graphs carrying their role labels. -/
structure DecoderIso (num : G.FourPortNumbering) (num' : G'.FourPortNumbering)
    (z : V → RoleLabel T) (z' : W → RoleLabel T) where
  vertex : V ≃ W
  edge : E ≃ D
  incidence : ∀ e b, vertex (G.vertex e b) = G'.vertex (edge e) b
  slot : ∀ e b, num _ ⟨(e,b),rfl⟩ = num' _ ⟨(edge e,b),rfl⟩
  role : ∀ v, z v = z' (vertex v)

namespace DecoderIso

def ofIso [Fintype V] [Fintype E] [DecidableEq V] [Fintype W] [Fintype D] [DecidableEq W]
    {H : RootedMap V E} {H' : RootedMap W D} (f : H.Iso H') (same : ∀ v, z v = z' (f.vertex v)) :
    DecoderIso (actualSlots H) (actualSlots H') z z' :=
  ⟨f.vertex,f.edge,f.incidence,fun e b => Fin.ext (f.number e b),same⟩

variable (F : DecoderIso num num' z z') {slots : Numbering T}
  (hv : ∀ v, VertexTest T num slots z v) (hv' : ∀ v, VertexTest T num' slots z' v)

private theorem namedEnd_ext {a b : End T} (h : owner T a = owner T b)
    (hn : endNumber slots a = endNumber slots b) : a = b := by
  have eqnum {w : RoleLabel T} (p : End T) (hp : owner T p = w) :
      slots w ⟨p,hp⟩ = endNumber slots p := by subst w; rfl
  exact congrArg Subtype.val ((slots _).injective ((eqnum a h).trans hn))

theorem readEnd_eq (e : E) (b : Bool) : readEnd hv e b = readEnd hv' (F.edge e) b := by
  apply namedEnd_ext
    ((owner_readEnd hv e b).trans (((F.role _).trans (congrArg z' (F.incidence e b))).trans
      (owner_readEnd hv' _ b).symm))
  exact (number_readEnd hv e b).trans ((F.slot e b).trans (number_readEnd hv' _ b).symm)

def exterior : OutsideEdge hv ≃ OutsideEdge hv' :=
  F.edge.subtypeEquiv (fun e => by simp only [← F.readEnd_eq hv hv' e false])

/-- Root-role vertices give the occurrence equivalence independently of the
particular proofs that the tests pass. -/
def copies : Copies z ≃ Copies z' :=
  Equiv.sigmaCongrRight fun j => F.vertex.subtypeEquiv (fun v => by rw [F.role v])

variable {N K : ℕ} {ε : ℝ} {C : System N K ε} {R : J → Checked N K ε}
  {old : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (he : ∀ e, PairTest (fun j => (R j).patchId) old (readEnd hv e false) (readEnd hv e true))
  (he' : ∀ e, PairTest (fun j => (R j).patchId) old (readEnd hv' e false) (readEnd hv' e true))
  [Fintype E] [Fintype D] [Fintype (Copies z)] [Fintype (Copies z')]
  (stub : ∀ j, (T j).Stub ≃ (R j).val.shape.Stub)


/-- On a decoded old map, two occurrences cannot advertise the same tag. -/
private def copyTag (d : DecodedChoices C (fun c : Copies z' => R c.1) (recordPairing hv' he' (Subtype.val ∘ R) stub)) : Copies z' ↪ J :=
  ⟨Sigma.fst, fun {a b} h => d.recovered.occ.injective (C.checked_injective
    (((d.recovered.checked a).trans (congrArg R h)).trans (d.recovered.checked b).symm))⟩

variable (d' : DecodedChoices C (fun c : Copies z' => R c.1) (recordPairing hv' he' (Subtype.val ∘ R) stub))

/-- The boundary matching of the two actual old expansions is carried to the
same paired recorded stubs by the bijection of exterior edges. -/
def reindex : PatchRecord.Reindexing (fun c : Copies z => (R c.1).val)
    (fun c : Copies z' => (R c.1).val) (recordPairing hv he (Subtype.val ∘ R) stub) (recordPairing hv' he' (Subtype.val ∘ R) stub) where
  occ := F.copies
  saved _ := rfl
  wire := F.exterior hv hv'
  ends e b := by
    let tag := copyTag hv' he' stub d'
    apply (Forward.liftTag tag (fun j => (R j).val.shape.Stub)).injective
    let fam (s : Σ j, (T j).Stub) : Σ j, (R j).val.shape.Stub := ⟨s.1,stub s.1 s.2⟩
    have h := (readEnd_stub hv he e b).symm.trans ((F.readEnd_eq hv hv' e.val b).trans
      (readEnd_stub hv' he' (F.exterior hv hv' e) b))
    exact congrArg fam (Sum.inr.inj h)

variable (d : DecodedChoices C (fun c : Copies z => R c.1) (recordPairing hv he (Subtype.val ∘ R) stub))

private local instance (priority := high) {X : Type} {y : X → RoleLabel T} : DecidableEq (Copies y) := Classical.decEq _

def oldIso : d.toRep.map.Iso d'.toRep.map :=
  let q := F.reindex hv hv' he he' stub d'
  let m := PatchRecord.asMap _ _ d.root d.connected
  let m' := PatchRecord.asMap _ _ d'.root d'.connected
  let mem := C.member m _ d.pass
  let mem' := C.member m' _ d'.pass
  ((m.toRepIso mem.1 mem.2).symm.trans (q.iso _ _ _ _ (q.root_of_types _ _ _ _ d.types d'.types))).trans
    (m'.toRepIso mem'.1 mem'.2)

include F in
/-- The reverse construction respects isomorphism of smaller decorated maps,
including changes of presentation to finite integer names. -/
theorem decorated_iso (Term : Checked N K ε → Type u) (t : ∀ j, Term (R j)) :
    (C.family Term).IsIso (d.decorated Term (fun c => t c.1)) (d'.decorated Term (fun c => t c.1)) :=
  d.recovered.isIso_of_terms Term _ (F.oldIso hv hv' he he' stub d' d) _
    (fun c => d'.recovered.occ (F.copies c)) (fun c => d'.decorated_sigma Term (fun k => t k.1) (F.copies c))

end DecoderIso
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChosenPairing
section
/-! # The recovered list positions and their forward boundary pairing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph

namespace ReplacementTemplate.DecodedChoices

open ReplacementChoices
variable {N K : ℕ} {ε : ℝ} {C : System N K ε} (Term : Checked N K ε → Type)
section Expanded
variable {O : Type} [Fintype O] {R : O → Checked N K ε}
  {P : StubPairing (fun j => (R j).val.shape.Stub)} (d : DecodedChoices C R P)

private abbrev originalIso :=
  let M := PatchRecord.asMap (Subtype.val ∘ R) P d.root d.connected
  let hm := C.member M _ d.pass
  M.toRepIso hm.1 hm.2

def cutWires : P.Wire ≃ (C.pairing d.toRep).Wire :=
  d.recovered.exterior P d.root d.connected d.originalIso

theorem cutEnds (e : P.Wire) (b : Bool) :
    Equiv.sigmaCongr d.recovered.occ (fun j => PatchRecord.castStub (congrArg Subtype.val (d.recovered.checked j).symm))
        (P.ends (e,b)) = (C.pairing d.toRep).ends (d.cutWires e,b) :=
  d.recovered.pairing P d.root d.connected d.originalIso e b

end Expanded

abbrev TermTag := Σ Q, Term Q
variable {T : TermTag Term → ReplacementTemplate.{0,0,0}}
  {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] {H : RootedMap V E}
  {slot : Numbering T} {z : V → RoleLabel T} {patchId : TermTag Term → I}
  {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (hv : ∀ v, VertexTest T (actualSlots H) slot z v)
  (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))
  [Fintype (Copies (T := T) z)]
  (stub : ∀ j, (T j).Stub ≃ j.1.val.shape.Stub)

private abbrev checkedRecords (c : Copies (T := T) z) := c.1.1
private abbrev rawRecord (a : TermTag Term) := a.1.val
private abbrev oldPair := recordPairing hv he (rawRecord Term) stub

variable (d : DecodedChoices C (checkedRecords (T := T) (z := z)) (oldPair Term hv he stub))

/-- The term decoration recovered at the representative. -/
abbrev savedChoice := (d.decorated Term (fun c => c.1.2)).2

/-- The complete checked record and actual term index at each recovered
occurrence equal the smaller graph's original tag. -/
theorem savedTag (c : Copies (T := T) z) :
    c.1 = (C.choiceTag Term (savedChoice Term hv he stub d)) (d.recovered.occ c) :=
  (d.decorated_sigma Term (fun i => i.1.2) c).symm

/-- Re-index surviving cuts by the actual old representative's wires. -/
def savedExterior : OutsideEdge hv ≃
    (C.choicePairing Term (savedChoice Term hv he stub d) T stub).Wire :=
  d.cutWires

private theorem cast_end {a b : TermTag Term} (h : a = b) (hR : a.1.val = b.1.val)
    (s : (T a).Stub) :
    atTag (fun j => (T j).Stub) h s = (stub b).symm (PatchRecord.castStub hR (stub a s)) := by
  subst b
  exact ((stub a).symm_apply_apply s).symm

/-- The concrete forward pairing on the re-extracted old representative
satisfies the boundary agreement needed for the smaller-map round trip. -/
theorem savedPaired : Paired hv he (C.choiceTag Term (savedChoice Term hv he stub d))
    (C.choicePairing Term (savedChoice Term hv he stub d) T stub) d.recovered.occ
    (savedTag Term hv he stub d) (savedExterior Term hv he stub d) := by
  intro e b
  let a := endsEquiv hv he (e,b)
  let tag := C.choiceTag Term (savedChoice Term hv he stub d)
  let convertEnds := Equiv.sigmaCongrRight (fun j => (stub (tag j)).symm)
  have h := d.cutEnds e b
  refine Eq.trans ?_ (congrArg convertEnds h)
  change (⟨d.recovered.occ a.1,_⟩ : Σ i, (T (tag i)).Stub) = ⟨d.recovered.occ a.1,_⟩
  exact congrArg (Sigma.mk _) (cast_end Term stub (savedTag Term hv he stub d a.1) _ a.2)

end ReplacementTemplate.DecodedChoices
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRightRoundTrip
section
/-! # The reverse-then-forward round trip on the smaller map

The ambient map is decoded at its actual vertex and edge names. Replacing the
recovered old representative uses its canonical labelled patches, its actual
cut wires, and its saved term indices. The resulting equivalence preserves
the root, every port number, and the full decoration.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate

namespace DecodedChoices
open ReplacementChoices

variable {N K : ℕ} {ε : ℝ} {C : System N K ε} (Term : Checked N K ε → Type)
  {T : TermTag Term → ReplacementTemplate.{0,0,0}}
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] [∀ j, Fintype (T j).Stub]
  {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] {H : RootedMap V E}
  {z : V → RoleLabel T} {patchId : TermTag Term → I}
  {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (num3 : Forward.PortOrder T) (degree : ∀ j v, Fintype.card (LocalPort (T j) v) ≤ 3)
  (hv : ∀ v, VertexTest T (actualSlots H) (Forward.slotOfOrders num3 degree) z v)
  (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))
  [Fintype (Copies (T := T) z)]
  (stub : ∀ j, (T j).Stub ≃ j.1.val.shape.Stub)
  (d : DecodedChoices C (fun c : Copies (T := T) z => c.1.1)
    (recordPairing hv he (fun a => a.1.val) stub))

private local instance (priority := high) : DecidableEq (C.Occ (d.decorated Term (fun c => c.1.2)).1) := Classical.decEq _

variable (root : StubPairing.Vertex (Forward.pieces (T := T) (C.choiceTag Term (savedChoice Term hv he stub d))))
  (reach : ((C.choicePairing Term (savedChoice Term hv he stub d) T stub)).occurrenceGraph.ConnectedFrom root.1) (mark : RoleLabel T → Prop)
  (markSrc : ∀ v, mark (z v) ↔ v = H.root) (markFwd : ∀ v, mark (Forward.label (C.choiceTag Term (savedChoice Term hv he stub d)) v) ↔ v = root)

/-- Reverse decoding and forward replacement on the canonical old
representative return a rooted map isomorphic to the actual smaller input. -/
def rightIso : H.Iso (Forward.asMap (C.choiceTag Term (savedChoice Term hv he stub d)) (C.choicePairing Term (savedChoice Term hv he stub d) T stub) num3 degree root reach) :=
  smallIso hv he (C.choiceTag Term (savedChoice Term hv he stub d)) (C.choicePairing Term (savedChoice Term hv he stub d) T stub) d.recovered.occ (savedTag Term hv he stub d)
    (savedExterior Term hv he stub d) (savedPaired Term hv he stub d) _
    rfl mark markSrc markFwd (Forward.asMap_portNumber (C.choiceTag Term (savedChoice Term hv he stub d)) (C.choicePairing Term (savedChoice Term hv he stub d) T stub) num3 degree root reach)

/-- The isomorphism preserves even the term index at each role. Distinct
indices giving equal tensors are still separately labelled summands. -/
theorem rightIso_label (v : V) :
    Forward.label (C.choiceTag Term (savedChoice Term hv he stub d)) ((rightIso Term num3 degree hv he stub d root reach mark markSrc markFwd).vertex v) = z v :=
  smallLabel hv he (C.choiceTag Term (savedChoice Term hv he stub d)) (C.choicePairing Term (savedChoice Term hv he stub d) T stub) d.recovered.occ (savedTag Term hv he stub d)
    (savedExterior Term hv he stub d) (savedPaired Term hv he stub d) v

end DecodedChoices

namespace LocalRules

open UniformDecorations
variable {J I : Type} {T : J → ReplacementTemplate.{0,0,0}} (R : LocalRules (I := I) T)
  {s h : ℕ} (code : RoleLabel T ↪ Bits h) {A : Type} [CommSemiring A]
  (value : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
  {N : ℕ} {X Y : (R.acceptedFamily code value N).Rep}

/-- A rooted map isomorphism preserving each role gives equality of the
accepted decorated summands. -/
theorem class_eq_of_roles (f : X.1.map.Iso Y.1.map) (labels : ∀ v, Y.2.val (f.vertex v) = X.2.val v) :
    (R.acceptedFamily code value N).classOf X = (R.acceptedFamily code value N).classOf Y := by
  apply Quotient.sound
  refine ⟨f,Subtype.ext (funext fun v => ?_)⟩
  exact ((labels (f.vertex.symm v)).symm.trans (congrArg Y.2.val (f.vertex.apply_symm_apply v)))

/-- Normalize a returned role-labelled map to its integer presentation.
An isomorphism back to the initial representative also respects its
transported role decoration. -/
theorem acceptedRep_isIso {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : RootedMap V E) (cap : Fintype.card V ≤ N) (hs : M.Spherical)
    (z : V → RoleLabel T) (ok : R.Accepts M z) (q : (R.acceptedFamily code value N).Rep)
    (f : q.1.map.Iso M) (roles : ∀ v, z (f.vertex v) = q.2.val v) :
    (R.acceptedFamily code value N).IsIso (R.acceptedRep code value M cap hs z ok) q := by
  let g := M.toRepIso cap hs
  refine ⟨(f.trans g).symm,Subtype.ext ?_⟩
  funext v
  change (R.acceptedRep code value M cap hs z ok).2.val (g.vertex (f.vertex v)) = q.2.val v
  exact (R.acceptedRep_role code value M cap hs z ok (f.vertex v)).trans (roles v)

end LocalRules
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoicePairingIso
section
/-! # Naturality of the cut pairing of checked old records -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices.System

open PatchRecord ReplacementTemplate

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) {M H : MapRep N} (f : M.map.Iso H.map)

/-- The original map isomorphism restricts to a bijection of the cut wires. -/
def crossEdgeEquiv : (C.pairing M).Wire ≃ (C.pairing H).Wire :=
  Partition.cutEquiv (C.partition M) (C.partition H) M.map H.map f (C.occEquiv f)
    (fun v => (C.part_iso f v).symm)

/-- Both ends of each cut edge are the same numbered stubs of the same
checked records after the change of presentation. -/
theorem pairing_iso (e : (C.pairing M).Wire) (b : Bool) :
    Equiv.sigmaCongr (C.occEquiv f)
      (fun j => atTag (fun r : Checked N K ε => r.val.shape.Stub) (C.checked_iso f j))
      ((C.pairing M).ends (e,b)) = (C.pairing H).ends (C.crossEdgeEquiv f e,b) :=
  Partition.pairing_iso (C.partition M) (C.partition H) M.map H.map f (C.occEquiv f)
    (fun v => (C.part_iso f v).symm) (C.label M) (C.label H) (C.name M) (C.name H)
    MapLabels.vertexName (fun _ => rfl) (fun v => (C.label_iso f v).symm) (C.record_iso f) e b

end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoiceWeights
section
/-! # Summing the actual term indices chosen on each old map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices.System

open scoped BigOperators Classical
open UniformDecorations PatchRecord

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) (M : MapRep N)

variable {w : ℕ} {B : Type} [CommSemiring B]
    (Term : Checked N K ε → Type) (val : (R : Checked N K ε) → Term R → (R.val.shape.Stub → Bits w) → B)

variable [∀ R, Fintype (Term R)] (U : Tables B w)
    (localSum : ∀ (R : Checked N K ε) x, R.val.shape.oldValue U x = ∑ t, val R t x)

private theorem univ_congr {X : Type*} (i j : Fintype X) : @Finset.univ X i = @Finset.univ X j :=
  congrArg (fun k => @Finset.univ X k) (Subsingleton.elim i j)

include localSum in
/-- Multilinearity expands the entire old map into its actual choices of
one term on each canonical patch. -/
theorem eval_eq_sum_choices :
    eval M.map U = ∑ t : (C.family Term).Label M, C.choiceValue M Term val t := by
  let atStub (x : (C.pairing M).Wire → Bits w) (j : C.Occ M) (s : (C.record M j).shape.Stub) :=
    x (((C.pairing M).ends.symm ⟨j,s⟩).1)
  have factor : eval M.map U = ∑ x : (C.pairing M).Wire → Bits w,
      ∏ j, (C.record M j).shape.oldValue U (atStub x j) := by
    refine ((C.partition M).eval_eq_sum_records M.map (C.label M) (C.name M) U).trans ?_
    apply Finset.sum_congr (univ_congr _ _)
    intro x _
    rfl
  rw [factor]
  unfold choiceValue
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  refine Eq.trans ?_ (Fintype.prod_sum (fun j t => val (C.checked M j) t (atStub x j)))
  exact Finset.prod_congr rfl (fun j _ => localSum (C.checked M j) _)

include localSum in
/-- The old map-sum is indexed by a rooted isomorphism class and one actual
catalogue index on each of its certified occurrences. -/
theorem Z_eq_sum_choices :
    Z N w U = ∑ q : (C.family Term).Choices, C.choiceValue q.1.out Term val q.2 := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro m _
  rw [classEval_out]
  exact C.eval_eq_sum_choices m.out Term val U localSum

end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CheckedRoleHeader
section
/-! # Encoding roles from the checked record catalogue -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices

open UniformDecorations ReplacementTemplate
open scoped Classical

/-- A fixed exponent bounds all old record shapes and the full certificates
on their vertices. It depends only on the maximum patch size. -/
def recordExponent (K : ℕ) := Nat.clog 2 (Fintype.card (PatchShape K)) +
    80 * 5^(2*K+2) * K

theorem card_checked_le {n : ℕ} (hn : 0 < n) (K : ℕ) (ε : ℝ) :
    Fintype.card (Checked n K ε) ≤ (2*n)^recordExponent K :=
  (Fintype.card_subtype_le _).trans (PatchRecord.full_card_le hn K)

/-- The same header alphabet accommodates every checked record, list entry,
and numbered tree vertex in a round, with one copy of the width `w`. -/
theorem checked_role_card {n K w c b : ℕ} {ε : ℝ} (hn : 0 < n) (L : Checked n K ε → ℕ)
    (hL : ∀ r, L r ≤ 2^(w+c)) (T : ((r : Checked n K ε) × Fin (L r)) → ReplacementTemplate.{0,0,0})
    [∀ j, Fintype (T j).Role] (hroles : ∀ j, Fintype.card (T j).Role ≤ b) :
    Fintype.card (RoleLabel T) ≤ 2^(w + (recordExponent K+c+b)*Nat.clog 2 (2*n)) :=
  card_replacement_roles hn (card_checked_le hn K ε) L hL _ hroles

end PortGraph.ReplacementChoices

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementCircuit
section
/-! # One arithmetic circuit for every output of a replacement round -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices

open UniformDecorations ReplacementTemplate PlanarPatch Arithmetic.RecursiveBlock MvPolynomial
open scoped Classical

/-- A uniform positive cutoff exists, also for the one-patch case where the
only compressed vertex is an isolated root. -/
theorem exists_positive_systems (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 0 < n → System n K ε := by
  obtain ⟨K, h⟩ := exists_systems ε hε
  let M := GridPin.rooted 0 0
  have hsize : Fintype.card (GridPin.Vertex 1 1) ≤ 5 := by rw [GridPin.vertex_count]
  obtain ⟨z, hz, _⟩ := (h 5 (by decide)).unique M hsize (GridPin.spherical 0 0)
  have hbound := ((h 5 (by decide)).partition_checks M z hz).2.1 M.root
  have hm : M.root ∈ RootedMap.patchFiber (fun x => MapLabels.patchName (z x)) M.root := by
    simp [RootedMap.patchFiber]
  exact ⟨K, (Finset.card_pos.mpr ⟨_,hm⟩).trans_le hbound.2, h⟩

/-- The constants used in the one-round gate/width bound depend only on
the patch cutoff, the straightening list overhead, the number of roles per
term, and the exponent bounding local table expressions. -/
def roundConstant (K c b B : ℕ) :=
  let A := recordExponent K+c+b
  49 + 4*(2*A+16) + A + B

/-- Compile the reconstructed map's local formulas once. The identity in
the hypothesis is the weighted sum over accepted decorated map classes.
It is converted into an exact polynomial identity after substituting the
compiled registers into the next universal polynomial. -/
theorem circuit_of_role_classes {F : Type*} [Field F] {K a n w c b B : ℕ} {ε : ℝ}
    (hn : 0 < n) (hw : 0 < w)
    (L : Checked n K ε → ℕ) (hL : ∀ r, L r ≤ 2^(w+c))
    (T : ((r : Checked n K ε) × Fin (L r)) → ReplacementTemplate.{0,0,0})
    [∀ j, Fintype (T j).Role] (hr : ∀ j, Fintype.card (T j).Role ≤ b)
    (R : LocalRules (I := ℕ) T)
    (value : (v : RoleLabel T) → (RolePort T v → Bits (8*w)) → MvPolynomial (Address w) F)
    (hform : ∀ v x, HasFormula (2^(B*(w+1))) (value v x))
    (identity : let code := roleCode T (checked_role_card hn L hL T hr)
      Zpoly n w = ∑ x : (R.acceptedFamily code value (max 1 (n/a))).Class,
        R.acceptedWeight code value x) :
    ∃ w' : ℕ, 0 < w' ∧ w' ≤ 10*w + roundConstant K c b B * Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'), p.cost ≤ 2^(roundConstant K c b B*(w + Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly (max 1 (n/a)) w') := by
  let A := recordExponent K + c + b
  let code := roleCode T (checked_role_card hn L hL T hr)
  have heq := R.Z_eq_role_classes code value (max 1 (n/a))
  exact build_compression_round (A := A) (B := B) hn hw (R.spec code value) le_rfl le_rfl
    (R.tensor_hasFormula code (Nat.one_le_pow _ _ (by decide)) value hform) (identity.trans heq.symm)

end PortGraph.ReplacementChoices

end

end SpectralBooks
end LinearAlgebra
end OAI
end
