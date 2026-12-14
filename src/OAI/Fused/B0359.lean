-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0352
import OAI.Fused.B0351
import OAI.Fused.B0335
import OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementSpherical
import OAI.Fused.B0334b
import OAI.Fused.B0344
import OAI.LinearAlgebra.SpectralBooks.UniformDecorations.GridUniversalPolynomial
import OAI.Fused.B0333
import OAI.Fused.B0148

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementCatalogue
section
/-! # Shared template catalogue, root flags and table entries of one round -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators
namespace PortGraph

open UniformDecorations ReplacementTemplate

/-- Lists of numbered replacement terms attached to connected, bounded record shapes.
The indexing retains every summand even when its entries coincide with another one. -/
structure ShapeCatalogue (F : Type) [Field F] (K w c : ℕ) where
  length (R : PatchShape K) (hc : R.InternallyConnected) : ℕ
  term (R : PatchShape K) (hc : R.InternallyConnected) :
    Fin (length R hc) → R.RecordTerm hc w F
  length_le (R : PatchShape K) (hc : R.InternallyConnected) : length R hc ≤ 2^(w+c)
  sum_value (R : PatchShape K) (hc : R.InternallyConnected) (x : R.Stub → Bits w) :
    R.oldValue (PatchShape.RecordTerm.worldTable F w) x = ∑ i, (term R hc i).value x

namespace ShapeCatalogue

/-- The constant in the list-length bound is uniform over the old width and record. -/
theorem nonempty_of_noPlane {F : Type} [Field F]
    (h : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    {K : ℕ} (hK : 0 < K) :
    ∃ c : ℕ, ∀ w, Nonempty (ShapeCatalogue F K w c) := by
  obtain ⟨c,run⟩ := PatchShape.recordCatalogue h K hK
  refine ⟨c,fun w => ?_⟩
  choose L u bound value using fun R hconn => run R hconn w
  exact ⟨⟨L,u,bound,value⟩⟩

open ReplacementChoices
variable {F : Type} [Field F] {K w c N : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)

abbrev Index (r : Checked N K ε) := Fin (C.length r.val.shape r.property.connected)
abbrev Tag (N : ℕ) (ε : ℝ) := (r : Checked N K ε) × C.Index r

abbrev selected (j : C.Tag N ε) := C.term j.1.val.shape j.1.property.connected j.2
abbrev templates (j : C.Tag N ε) := (C.selected j).template

def roleSlot (a : RoleLabel (C.templates (N:=N) (ε:=ε))) :=
  (localPortEquiv C.templates a).toEmbedding.trans ((C.selected a.1).slot a.2)

/-- Only the copy of a template's root role can carry the old patch's root flag. -/
def marked (a : RoleLabel (C.templates (N:=N) (ε:=ε))) : Prop :=
  a.2 = (C.templates a.1).root ∧ ∃ v, (a.1.1.val.shape.typeAt v).root = true

/-- The old record predicates have already been checked in the dependent tag type.
External pairs test the original numbered stubs and their complete certificates. -/
def rules (N : ℕ) (ε : ℝ) : LocalRules (I:=ℕ) (C.templates (N:=N) (ε:=ε)) where
  slot := C.roleSlot
  patchId j := j.1.patchId
  oldEdge := PatchRecord.stubTest (fun j : C.Tag N ε => j.1.val) (MapLabels.tests N K ε)
  recordOK _ := True
  marked := C.marked

/-- Read the named ternary or direct table on the ports of one catalogue role. -/
def coefficient (a : RoleLabel (C.templates (N:=N) (ε:=ε))) (x : RolePort C.templates a → Bits (8*w)) :
    MvPolynomial (Address w) F :=
  let e := (localPortEquiv C.templates a).symm
  (C.selected a.1).localTable a.2 (fun p => x (e (.inl p))) (fun s => x (e (.inr s)))

theorem coefficient_hasFormula (a : RoleLabel (C.templates (N:=N) (ε:=ε))) (x) :
    PlanarPatch.HasFormula (2^(PatchShape.entryExponent K*(w+1))) (C.coefficient a x) :=
  (C.selected a.1).localTable_hasFormula ..

/-- For the whole common alphabet, summing over the selected numbered terms
gives the old record's tensor extended by zero outside its original stub width. -/
theorem sum_openValue (r : Checked N K ε) (x : r.val.shape.Stub → Bits (8*w)) :
    padStubs (r.val.shape.oldValue (PatchShape.RecordTerm.worldTable F w)) x =
      ∑ i : C.Index r, let t := C.selected ⟨r,i⟩
        t.piece.graph.openValue t.piece.attach t.localTable x := by
  simp only [PatchShape.RecordTerm.openValue_all]
  unfold padStubs
  split
  · exact C.sum_value _ _ _
  · simp

end ShapeCatalogue
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementCatalogueSlots
section
/-! # Agreement of the forward and local port tests on the record catalogue -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementTemplate

variable {F : Type} [Field F] {K w c N : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)

/-- Consecutive port numbers at each role of the chosen tree term. -/
def portOrder : Forward.PortOrder (C.templates (N:=N) (ε:=ε)) :=
  fun j v => (C.selected j).numbering v

theorem degree (j : C.Tag N ε) (v : (C.templates j).Role) :
    Fintype.card (LocalPort (C.templates j) v) ≤ 3 :=
  ((Fintype.card_congr ((C.selected j).slotEquiv v)).trans (Fintype.card_fin _)).le.trans
    (C.selected j).arity_le_three

/-- The role encoder and the locally checked four-slot lookup use identical
numbers for every incidence, including each end of a parallel edge or loop. -/
theorem rules_slot :
    (C.rules N ε).slot = Forward.slotOfOrders (T:=C.templates) C.portOrder C.degree := by
  funext a
  apply Function.Embedding.ext
  intro p
  apply Fin.ext
  rfl

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementReverse
section
/-! # The reverse map for the checked replacement catalogue

Every passing assignment of catalogue roles gives a certified old
representative and its term indices. This operation descends to isomorphism
classes of the smaller rooted maps.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ShapeCatalogue

open ReplacementChoices ReplacementTemplate UniformDecorations

variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)
  (sys : System N K ε)

section Map
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
  (z : V → RoleLabel (C.templates (N:=N) (ε:=ε))) (ok : (C.rules N ε).Accepts M z)

/-- The decoded expansion for an actual passing smaller map, including its
old root, old verifier, and saved records in canonical order. -/
def decode :
    DecodedChoices sys (fun d : Copies z => d.1.1)
      (recordPairing ok.2.2.choose ok.2.2.choose_spec (fun j => j.1.val) (fun _ => Equiv.refl _)) := by
  apply decodedChoices sys (fun j : C.Tag N ε => j.1) ok.2.2.choose ok.2.2.choose_spec
    (fun j => (C.templates j).root) M.root _ (fun _ => Equiv.refl _) (fun _ _ => rfl)
    (fun _ _ h => h) M.connected
  intro v
  exact and_comm.trans (ok.2.1 v)

end Map

/-- Decode a representative in the smaller role-decorated family into an old
summand with a term position attached to each canonical occurrence. -/
def reverse {h : ℕ} (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h) {S : ℕ}
    (q : ((C.rules N ε).acceptedFamily code C.coefficient S).Rep) :
    (sys.family C.Index).Rep :=
  (C.decode sys q.1.map q.2.val q.2.property).decorated C.Index (fun d => d.1.2)

section Naturality
variable {V E W D : Type} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W] {M : RootedMap V E} {H : RootedMap W D}
  {z : V → RoleLabel (C.templates (N:=N) (ε:=ε))} {z' : W → RoleLabel C.templates}

/-- Relabelling a passing smaller map preserves the old decorated summand
that the catalogue decodes. -/
theorem decode_iso (f : M.Iso H) (same : ∀ v, z v = z' (f.vertex v))
    (ok : (C.rules N ε).Accepts M z) (ok' : (C.rules N ε).Accepts H z') :
    (sys.family C.Index).IsIso ((C.decode sys M z ok).decorated C.Index (fun d => d.1.2))
      ((C.decode sys H z' ok').decorated C.Index (fun d => d.1.2)) :=
  (DecoderIso.ofIso f same).decorated_iso ok.2.2.choose ok'.2.2.choose ok.2.2.choose_spec ok'.2.2.choose_spec
    (fun _ => Equiv.refl _) (C.decode sys H z' ok') (C.decode sys M z ok) C.Index Sigma.snd

/-- Passing to consecutive integer names before decoding gives the same
decorated old summand. -/
theorem reverse_acceptedRep [DecidableEq E] {S h : ℕ}
    (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)
    (cap : Fintype.card V ≤ S) (hs : M.Spherical) (ok : (C.rules N ε).Accepts M z) :
    (sys.family C.Index).IsIso
      (C.reverse sys code ((C.rules N ε).acceptedRep code C.coefficient M cap hs z ok))
      ((C.decode sys M z ok).decorated C.Index (fun d => d.1.2)) := by
  let q := (C.rules N ε).acceptedRep code C.coefficient M cap hs z ok
  apply DecoratedMaps.Family.IsIso.symm (sys.family C.Index)
  exact C.decode_iso sys (M.toRepIso cap hs)
    (fun v => ((C.rules N ε).acceptedRep_role code C.coefficient M cap hs z ok v).symm) ok q.2.property

end Naturality

theorem reverse_respects {h : ℕ} (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)
    {S : ℕ} (p q : ((C.rules N ε).acceptedFamily code C.coefficient S).Rep)
    (pq : ((C.rules N ε).acceptedFamily code C.coefficient S).IsIso p q) :
    (sys.family C.Index).IsIso (C.reverse sys code p) (C.reverse sys code q) := by
  obtain ⟨f,hf⟩ := pq
  apply C.decode_iso sys f _ p.2.property q.2.property
  intro v
  have h := congrFun (congrArg Subtype.val hf) (f.vertex v)
  change (p.2.val ∘ f.vertex.symm) (f.vertex v) = q.2.val (f.vertex v) at h
  simpa using h

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementCatalogueCircuit
section
/-! # The shared table circuit attached to a catalogue of actual record terms -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators
namespace PortGraph.ShapeCatalogue

open UniformDecorations ReplacementTemplate ReplacementChoices Arithmetic.RecursiveBlock MvPolynomial

variable {F : Type} [Field F] {K n w c a : ℕ} {ε : ℝ}
  (C : ShapeCatalogue F K w c)

/-- The degree-four bound on each slot of a bounded patch gives a uniform
number of identifiers for the vertices of each replacement term. -/
theorem role_bound (j : C.Tag n ε) : Fintype.card (C.templates j).Role ≤ max 1 (4*K) := by
  let R := j.1.val.shape
  apply (C.selected j).roles_le.trans
  apply max_le_max_left
  apply (Fintype.card_le_of_injective (fun s : R.Stub => s.val) Subtype.val_injective).trans
  change Fintype.card (Σ v, Fin (R.typeAt v).degree.val) ≤ 4*K
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _ : Fin R.size.val, 4 :=
      Finset.sum_le_sum (fun v _ => Nat.le_of_lt_succ (R.typeAt v).degree.isLt)
    _ = 4 * R.size.val := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ R.size.isLt)

abbrev listLength (r : Checked n K ε) := C.length r.val.shape r.property.connected

theorem listLength_le (r : Checked n K ε) : C.listLength r ≤ 2^(w+c) :=
  C.length_le _ _

/-- A single fixed-width code for every possible checked record, list index and role
at old cap `n`. Its data length uses one copy of the old width. -/
def encodeRole (n : ℕ) (hn : 0 < n) (ε : ℝ) :
    RoleLabel (C.templates (N := n) (ε := ε)) ↪
      Fin (2^(w+(recordExponent K+c+max 1 (4*K))*Nat.clog 2 (2*n))) :=
  roleCode C.templates (checked_role_card hn C.listLength C.listLength_le C.templates C.role_bound)

/-- The polynomial mass over these accepted decorated maps compiles to
one arithmetic circuit computing every entry of the smaller map's table. -/
theorem circuit (hn : 0 < n) (hw : 0 < w)
    (mass : Zpoly n w =
      ∑ q : ((C.rules n ε).acceptedFamily (C.encodeRole n hn ε) C.coefficient (max 1 (n/a))).Class,
        (C.rules n ε).acceptedWeight (C.encodeRole n hn ε) C.coefficient q) :
    let d := roundConstant K c (max 1 (4*K)) (PatchShape.entryExponent K)
    ∃ w', 0 < w' ∧ w' ≤ 10*w+d*Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'), p.cost ≤ 2^(d*(w + Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly (max 1 (n/a)) w') :=
  circuit_of_role_classes hn hw C.listLength C.listLength_le C.templates C.role_bound
    (C.rules n ε) C.coefficient C.coefficient_hasFormula mass

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRoundForward
section
/-! # Forward map for a catalogue choice on a certified representative

Choose one entry of the bounded tree catalogue at every canonical patch.
The two ends of each exterior wire retain the original vertex labels, slots,
and polarities. The occurrence of the old root marks its tree root role.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementTemplate ReplacementChoices

variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ}
    (C : ShapeCatalogue F K w c) (S : System N K ε) (M : MapRep N)
    (t : (S.family C.Index).Label M)

abbrev forwardTag := S.choiceTag C.Index t

abbrev forwardPairing := S.choicePairing C.Index t C.templates (fun _ => Equiv.refl _)

abbrev forwardPieces := Forward.pieces (T := C.templates) (C.forwardTag S M t)

abbrev forwardLabel := Forward.label (T := C.templates) (C.forwardTag S M t)

/-- The tree root of the unique occurrence containing the old marked vertex. -/
def forwardRoot : StubPairing.Vertex (C.forwardPieces S M t) :=
  ⟨S.part M M.map.root,(C.templates (C.forwardTag S M t (S.part M M.map.root))).root⟩

local notation "pair" => C.forwardPairing S M t
local notation "tag" => C.forwardTag S M t

/-- The end of a retained cut wire lands in the occurrence of its old vertex. -/
theorem forward_end_occ (e : (pair).Wire) (b : Bool) :
    ((pair).ends (e,b)).1 = S.part M (M.map.graph.vertex e.val b) := by
  let P := S.partition M
  have hd := P.stubDart M.map (S.label M) (S.name M) (e,b)
  let d := (P.cutDarts M.map (S.label M) (S.name M)).symm (e,b)
  exact (P.owner_dart M.map (S.label M) (S.name M) d.1 d.2.val).symm.trans
    (congrArg (fun q : Fin M.edgeCount.val × Bool => S.part M (M.map.graph.vertex q.1 q.2)) hd)

theorem forward_reach : (pair).occurrenceGraph.ConnectedFrom (C.forwardRoot S M t).1 := by
  have eqGraph : (pair).occurrenceGraph = (M.map.graph.boundaryPairing (S.part M)).occurrenceGraph := by
    apply congrArg₂ PortGraph.mk
    · exact funext (fun e => C.forward_end_occ S M t e false)
    · exact funext (fun e => C.forward_end_occ S M t e true)
  rw [eqGraph]
  exact M.map.graph.boundaryPairing_connected (S.part M) (S.part_surjective M) M.map.connected

/-- The numbered replacement of a single old map and a complete choice of
tree-list indices, using the original cut wires and marked occurrence. -/
def forwardMap :=
  Forward.asMap tag pair C.portOrder C.degree (C.forwardRoot S M t) (C.forward_reach S M t)

theorem forward_portNumber (e : (pair).Edge (C.forwardPieces S M t)) (b : Bool) :
    (C.forwardMap S M t).portNumber e b = (endNumber (C.rules N ε).slot (Forward.namedEnd tag pair (e,b))).val := by
  rw [C.rules_slot]
  exact Forward.asMap_portNumber tag pair C.portOrder C.degree _ _ e b

private theorem record_root_iff (i : S.Occ M) :
    (∃ v, ((S.record M i).shape.typeAt v).root = true) ↔ i = S.part M M.map.root := by
  have eqSlot : (∃ v, ((S.record M i).shape.typeAt v).root = true) ↔
      ∃ v, PatchRecord.slots (S.block M i) (S.name M) v = M.map.root := by
    apply exists_congr
    intro v
    exact decide_eq_true_iff
  rw [eqSlot,PatchRecord.mem_slots_iff,S.mem_block]
  exact eq_comm

theorem forward_marked (v : StubPairing.Vertex (C.forwardPieces S M t)) :
    (C.rules N ε).marked (C.forwardLabel S M t v) ↔ v = (C.forwardMap S M t).root := by
  obtain ⟨i,v⟩ := v
  change (v = _ ∧ ∃ k, ((S.record M i).shape.typeAt k).root = true) ↔
    (⟨i,v⟩ : StubPairing.Vertex (C.forwardPieces S M t)) = C.forwardRoot S M t
  rw [record_root_iff]
  constructor
  · rintro ⟨hv,rfl⟩
    exact congrArg (Sigma.mk _) hv
  · intro he
    obtain rfl : i = S.part M M.map.root := congrArg Sigma.fst he
    exact ⟨(Sigma.mk.inj_iff.mp he).2.eq,rfl⟩

theorem forward_orient (e : (pair).Wire) (b : Bool) :
    (C.templates (tag ((pair).ends (e,b)).1)).direction ((pair).ends (e,b)).2 = b :=
  (S.partition M).orient M.map (S.label M) (S.name M) e b

theorem forward_identifiers : Function.Injective ((C.rules N ε).patchId ∘ tag) := by
  intro i j h
  apply Subtype.ext
  exact ((S.record_patch M i _).symm.trans h).trans (S.record_patch M j _)

/-- The labels and port numbers on a retained wire are precisely the two
old certificate values and the old slot at each of its endpoints. -/
theorem forward_oldEdge (e : (pair).Wire) :
    (C.rules N ε).oldEdge (Forward.liftTag tag _ ((pair).ends (e,false)))
      (Forward.liftTag tag _ ((pair).ends (e,true))) := by
  let P := S.partition M
  let j (b : Bool) := ((pair).ends (e,b)).1
  let d (b : Bool) := ((pair).ends (e,b)).2.val
  have hd (b : Bool) : P.oldDart M.map (S.label M) (S.name M) (j b) (d b) = (e.val,b) :=
    P.stubDart M.map (S.label M) (S.name M) _
  have owner (b : Bool) : P.vertexAt (S.name M) (j b) (d b).1 = M.map.graph.vertex e.val b :=
    (PatchRecord.actual_owner M.map _ (d b)).symm.trans
      (congrArg (fun q => M.map.graph.vertex q.1 q.2) (hd b))
  have number (b : Bool) : (d b).2.val = (M.map.slots _ ⟨(e.val,b),rfl⟩).val :=
    (PatchRecord.actual_slot M.map _ (d b)).symm.trans
      (congrArg (fun q => (M.map.slots _ ⟨q,rfl⟩).val) (hd b))
  change (MapLabels.tests N K ε).edge ((d false).2.castLE _) ((d true).2.castLE _)
    (S.label M (P.vertexAt (S.name M) (j false) (d false).1))
    (S.label M (P.vertexAt (S.name M) (j true) (d true).1))
  convert (S.pass M).2 e.val using 1
  · exact Fin.ext (number false)
  · exact Fin.ext (number true)
  · exact congrArg (S.label M) (owner false)
  · exact congrArg (S.label M) (owner true)

set_option maxHeartbeats 1200000 in
/-- Every forward choice passes the catalogue's actual small-map decoder. -/
theorem forward_accepts : (C.rules N ε).Accepts (C.forwardMap S M t) (C.forwardLabel S M t) :=
  Forward.asMap_accepts tag pair C.portOrder C.degree _ _ _ C.rules_slot
    (fun _ => trivial) (C.forward_marked S M t) (C.forward_orient S M t)
    (C.forward_identifiers S M t) (C.forward_oldEdge S M t)

/-- In the concrete catalogue the stub names of each term are already the
stub names of the old record. -/
theorem forwardPairing_eq : C.forwardPairing S M t = S.pairing M := by
  rfl

/-- The separated cut budget gives the exact vertex bound for one round. -/
theorem forward_cap {a : ℕ} (ha : 0 < a) (hε : ε = 1 / (2 * (a : ℝ))) :
    Fintype.card (StubPairing.Vertex (C.forwardPieces S M t)) ≤ max 1 (N/a) := by
  apply (pair).card_assemble_le_of_cut_budget (C.forwardPieces S M t) ha
    (show Fintype.card (Fin M.vertexCount.val) ≤ N by simpa using Nat.le_of_lt_succ M.vertexCount.isLt)
    (C.forward_reach S M t) (fun j => (C.selected (tag j)).roles_le)
  let e : (pair).Wire ≃ M.map.graph.CrossEdge (S.part M) := Equiv.refl _
  rw [← hε, Fintype.card_congr e]
  exact S.cut_budget M

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRoundTransport
section
/-! # Isomorphism invariance of the actual chosen tree replacement -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementTemplate ReplacementChoices UniformDecorations
variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ}
  (C : ShapeCatalogue F K w c) (S : System N K ε) {M H : MapRep N}
  (t : (S.family C.Index).Label M) (u : (S.family C.Index).Label H)
  (f : M.map.Iso H.map) (move : (S.family C.Index).move f t = u)

include move
set_option maxHeartbeats 1600000

/-- Both the checked record and its list position agree at matched occurrences. -/
theorem forward_tag_iso (i : S.Occ M) :
    C.forwardTag S M t i = C.forwardTag S H u (S.occEquiv f i) := by
  subst u
  exact (S.family_move_sigma C.Index f t i).symm

/-- The old cut pairing transports through the equal record and list tags. -/
theorem forward_pairing_iso :
    Forward.KeepsEnds (T := C.templates) (C := C.forwardPairing S M t) (D := C.forwardPairing S H u)
      (S.occEquiv f) (C.forward_tag_iso S t u f move) (S.crossEdgeEquiv f) := by
  intro e b
  exact S.pairing_iso f e b

/-- Renaming an old map gives a rooted, numbered isomorphism of its two
actual replacements for any transported choice of list positions. -/
def forwardIso : (C.forwardMap S M t).Iso (C.forwardMap S H u) :=
  Forward.transportIso (T := C.templates) (tag := C.forwardTag S M t) (tag' := C.forwardTag S H u)
    (C := C.forwardPairing S M t) (D := C.forwardPairing S H u) (S.occEquiv f) (C.forward_tag_iso S t u f move) (S.crossEdgeEquiv f)
    (C.forward_pairing_iso S t u f move) (C.forwardMap S M t) (C.forwardMap S H u) rfl rfl (C.rules N ε).marked
    (C.forward_marked S M t) (C.forward_marked S H u) (C.rules N ε).slot
    (C.forward_portNumber S M t) (C.forward_portNumber S H u)

theorem forwardIso_role (v : StubPairing.Vertex (C.forwardPieces S M t)) :
    C.forwardLabel S H u ((C.forwardIso S t u f move).vertex v) = C.forwardLabel S M t v :=
  Forward.transport_label (S.occEquiv f) (C.forward_tag_iso S t u f move) (S.crossEdgeEquiv f)
    (C.forward_pairing_iso S t u f move) v

/-- Normalizing the two accepted labelled replacement maps to finite
vertex and edge names preserves their equality up to isomorphism. -/
theorem forward_accepted_iso {N' h : ℕ} (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)
    (capM : Fintype.card (StubPairing.Vertex (C.forwardPieces S M t)) ≤ N')
    (capH : Fintype.card (StubPairing.Vertex (C.forwardPieces S H u)) ≤ N')
    (sphereM : (C.forwardMap S M t).Spherical) (sphereH : (C.forwardMap S H u).Spherical) :
    ((C.rules N ε).acceptedFamily code C.coefficient N').IsIso
      ((C.rules N ε).acceptedRep code C.coefficient _ capM sphereM _ (C.forward_accepts S M t))
      ((C.rules N ε).acceptedRep code C.coefficient _ capH sphereH _ (C.forward_accepts S H u)) :=
  (C.rules N ε).acceptedRep_iso code C.coefficient _ capM sphereM _ (C.forward_accepts S M t)
    _ capH sphereH _ (C.forward_accepts S H u) (C.forwardIso S t u f move) (C.forwardIso_role S t u f move)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRoundSpherical
section
/-! # Sphericity of the concrete forward map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementTemplate ReplacementChoices
variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ}
    (C : ShapeCatalogue F K w c) (S : System N K ε) (M : MapRep N)
    (t : (S.family C.Index).Label M)

local notation "tag" => C.forwardTag S M t
local notation "pair" => C.forwardPairing S M t

section
private local instance (priority := high) : DecidableEq (S.Occ M) := Classical.decEq _

private theorem replacement_genus :
    ((S.pairing M).assembleNumbering (fun i => (C.selected (tag i)).piece)
      (fun i => (C.selected (tag i)).numbering)).rotation.picture.GenusZero := by
  let P := S.partition M
  let U := fun i : S.Occ M => C.selected (tag i)
  have hs := ((P.oldIso M.map (S.label M) (S.name M)).spherical_iff).mpr M.spherical
  exact PatchRecord.replacement_spherical (S.record M) (fun i => (S.record_valid M i).connected)
    (S.pairing M) U (P.root M.map (S.label M) (S.name M)) (P.connected M.map (S.label M) (S.name M)) hs

private theorem rotations_eq :
    Forward.assemblyRotation tag pair C.portOrder =
      ((S.pairing M).assembleNumbering (fun i => (C.selected (tag i)).piece)
        (fun i => (C.selected (tag i)).numbering)).rotation := by
  rfl

private theorem forward_assembly_genus : (Forward.assemblyRotation tag pair C.portOrder).picture.GenusZero := by
  rw [rotations_eq]
  exact replacement_genus C S M t

end

set_option maxHeartbeats 1000000 in
/-- Every actual choice of terms gives a spherical smaller map. -/
theorem forward_spherical : (C.forwardMap S M t).Spherical := by
  have hg := forward_assembly_genus C S M t
  have ha : (Forward.assemblyRotation tag pair C.portOrder).picture.GenusZero := by
    simpa only [HyperbolicObstruction.PictureSwitch.PictureMap.GenusZero,
      HyperbolicObstruction.PictureSwitch.PictureMap.euler,
      HyperbolicObstruction.PictureSwitch.cycles_eq_card_classes, ← Nat.card_eq_fintype_card] using hg
  exact Forward.asMap_spherical tag pair C.portOrder C.degree (C.forwardRoot S M t)
    (C.forward_reach S M t) ha

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementRightIso
section
/-! # The concrete catalogue's right inverse on role-decorated map classes -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue
open ReplacementChoices ReplacementTemplate UniformDecorations

variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)
  (S : System N K ε) {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (H : RootedMap V E) (z : V → RoleLabel (C.templates (N:=N) (ε:=ε))) (ok : (C.rules N ε).Accepts H z)

private abbrev saved := (C.decode S H z ok).decorated C.Index (fun d => d.1.2)


set_option maxHeartbeats 1600000 in
/-- Every vertex of the smaller input corresponds to its original catalogue
tag and numbered role after decoding and forward replacement. -/
def rightMapIso : H.Iso (C.forwardMap S (saved C S H z ok).1 (saved C S H z ok).2) :=
  let d := C.decode S H z ok
  let stub := fun j : C.Tag N ε => Equiv.refl j.1.val.shape.Stub
  let vv := ok.2.2.choose
  let ee := ok.2.2.choose_spec
  let t := saved C S H z ok
  smallIso (T := C.templates) (H := H) (slot := (C.rules N ε).slot) (z := z) vv ee (C.forwardTag S t.1 t.2) (C.forwardPairing S t.1 t.2) d.recovered.occ
    (DecodedChoices.savedTag C.Index vv ee stub d) (DecodedChoices.savedExterior C.Index vv ee stub d)
    (DecodedChoices.savedPaired C.Index vv ee stub d) (C.forwardMap S t.1 t.2) rfl (C.rules N ε).marked ok.2.1
    (C.forward_marked S t.1 t.2) (C.forward_portNumber S t.1 t.2)

set_option maxHeartbeats 1600000 in
theorem rightMapIso_label (v : V) :
    C.forwardLabel S (saved C S H z ok).1 (saved C S H z ok).2 ((C.rightMapIso S H z ok).vertex v) = z v :=
  let d := C.decode S H z ok
  let stub := fun j : C.Tag N ε => Equiv.refl j.1.val.shape.Stub
  let vv := ok.2.2.choose
  let ee := ok.2.2.choose_spec
  let t := saved C S H z ok
  smallLabel (T := C.templates) (H := H) (slot := (C.rules N ε).slot) (z := z) vv ee (C.forwardTag S t.1 t.2) (C.forwardPairing S t.1 t.2) d.recovered.occ
    (DecodedChoices.savedTag C.Index vv ee stub d) (DecodedChoices.savedExterior C.Index vv ee stub d)
    (DecodedChoices.savedPaired C.Index vv ee stub d) v

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementWeight
section
/-! # Weight of the concrete replacement selected on an old map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.ShapeCatalogue

open ReplacementChoices ReplacementTemplate UniformDecorations

variable {N K w c : ℕ} {ε : ℝ} {F : Type} [Field F] (C : ShapeCatalogue F K w c)

/-- Restricting the uniform catalogue coefficient to one template recovers
its local tables, for the direct term and for every pruned trivalent tree. -/
theorem roleTable_coefficient (j : C.Tag N ε) :
    roleTable C.coefficient j = (C.selected j).localTable :=
  roleTable_roleCoefficient (T := C.templates) (fun j => (C.selected j).localTable) j

/-- The old-width value of one position in the checked record's list. -/
abbrev termValue (r : Checked N K ε) (i : C.Index r) := (C.selected ⟨r,i⟩).value

variable (S : System N K ε) (M : MapRep N) (v : (S.family C.Index).Label M)

local notation "tg" => S.choiceTag C.Index v
local notation "templatesForMap" => C.templates (N:=N) (ε:=ε)
local notation "pieces" => Forward.pieces (T := templatesForMap) tg

/-- On the smaller assembly of the chosen records and indices, its accepted
class weight is exactly the chosen summand of the old-map expansion. No
boundary terms from the larger common alphabet remain. -/
theorem mapWeight_eq_choiceValue
    [DecidableEq (StubPairing.Vertex pieces)]
    (H : RootedMap (StubPairing.Vertex pieces) ((S.pairing M).Edge pieces))
    (src : H.graph = Forward.graph (T := templatesForMap) tg (S.pairing M))
    (ports : ∀ e b, H.portNumber e b =
      (endNumber (C.rules N ε).slot (Forward.namedEnd (T := templatesForMap) tg (S.pairing M) (e,b))).val)
    (pass : (C.rules N ε).Accepts H (Forward.label (T := templatesForMap) tg)) :
    (C.rules N ε).roleContraction H C.coefficient ⟨Forward.label tg,pass⟩ =
      S.choiceValue M C.Index C.termValue v := by
  apply Forward.mapWeight_of_paddedTerms (T := templatesForMap) tg (S.pairing M) (C.rules N ε) C.coefficient
    H src ports pass (Nat.pow_le_pow_right (by decide) (by omega : w ≤ 8*w))
    (fun i => C.termValue (S.checked M i) (v i))
  intro i x
  exact (congrArg (fun U => (C.templates (tg i)).graph.openValue (C.templates (tg i)).attach U x)
    (C.roleTable_coefficient (tg i))).trans ((C.selected (tg i)).openValue_all x)


set_option maxHeartbeats 1000000 in
/-- The accepted, numbered, rooted forward representative has the selected
old weight for every choice of an actual term in every canonical record. -/
theorem forwardWeight_eq_choiceValue :
    (C.rules N ε).roleContraction (C.forwardMap S M v) C.coefficient
      ⟨C.forwardLabel S M v,C.forward_accepts S M v⟩ = S.choiceValue M C.Index C.termValue v :=
  C.mapWeight_eq_choiceValue S M v (C.forwardMap S M v) rfl
    (C.forward_portNumber S M v) (C.forward_accepts S M v)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRoundMap
section
/-! # The certified map produced by a round of replacement -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ShapeCatalogue

open ReplacementChoices ReplacementTemplate UniformDecorations
variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)
    (S : System N K ε) (M : MapRep N) (t : (S.family C.Index).Label M)

variable {a h : ℕ} (ha : 0 < a) (hε : ε = 1 / (2 * (a : ℝ)))
  (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)

/-- Forward replacement as a finite representative of the decorated smaller
map, with every term index encoded in its role. -/
def forwardRep (q : (S.family C.Index).Rep) :
    ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).Rep :=
  (C.rules N ε).acceptedRep code C.coefficient (C.forwardMap S q.1 q.2)
    (C.forward_cap S q.1 q.2 ha hε) (C.forward_spherical S q.1 q.2)
    (C.forwardLabel S q.1 q.2) (C.forward_accepts S q.1 q.2)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementLeft
section
/-! # The old-map composite for the uniform replacement catalogue -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementChoices ReplacementTemplate UniformDecorations

variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)
  (S : System N K ε) (M : MapRep N) (choice : (S.family C.Index).Label M)

set_option maxHeartbeats 1800000 in
/-- Before relabelling, re-expanding the chosen trees restores the original
map with precisely its original term indices. -/
theorem decode_forward :
    let m := C.forwardMap S M choice
    let z := C.forwardLabel S M choice
    let d := C.decode S m z (C.forward_accepts S M choice)
    (S.family C.Index).IsIso (d.decorated C.Index (fun i => i.1.2)) ⟨M,choice⟩ := by
  let m := C.forwardMap S M choice
  let ok := C.forward_accepts S M choice
  have numbers : actualSlots m = Forward.numbering (C.forwardTag S M choice)
      (C.forwardPairing S M choice) (C.rules N ε).slot := by
    rw [C.rules_slot]
    exact Forward.actualSlots_asMap ..
  exact S.forward_left_roundTrip_of_slots C.Index choice C.templates (fun _ => Equiv.refl _)
    (C.rules N ε).slot (C.forward_orient S M choice) (C.rules N ε).oldEdge (C.forward_oldEdge S M choice)
    (actualSlots m) numbers ok.2.2.choose ok.2.2.choose_spec (C.decode S m _ ok)

set_option maxHeartbeats 1800000 in
/-- The composite of the concrete forward and reverse maps is the identity
on the old decorated classes. -/
theorem reverse_forward {a h : ℕ} (ha : 0 < a) (hε : ε = 1 / (2 * (a : ℝ)))
    (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h) (q : (S.family C.Index).Rep) :
    (S.family C.Index).IsIso (C.reverse S code (C.forwardRep S ha hε code q)) q := by
  exact DecoratedMaps.Family.IsIso.trans _ (C.reverse_acceptedRep S code
    (C.forward_cap S q.1 q.2 ha hε) (C.forward_spherical S q.1 q.2) (C.forward_accepts S q.1 q.2))
    (C.decode_forward S q.1 q.2)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementRight
section
/-! # The right inverse on accepted finite map representatives -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue
open ReplacementChoices ReplacementTemplate UniformDecorations

variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)
  (S : System N K ε)

variable {a h : ℕ} (ha : 0 < a) (hε : ε = 1 / (2 * (a : ℝ)))
  (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)

/-- Reverse-then-forward is the identity on the actual accepted family up to
a rooted, port-numbered, role-preserving isomorphism of finite representatives. -/
theorem right_inverse (q : ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).Rep) :
    ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).IsIso
      (C.forwardRep S ha hε code (C.reverse S code q)) q :=
  let t := C.reverse S code q
  (C.rules N ε).acceptedRep_isIso code C.coefficient (C.forwardMap S t.1 t.2)
    (C.forward_cap S t.1 t.2 ha hε) (C.forward_spherical S t.1 t.2)
    (C.forwardLabel S t.1 t.2) (C.forward_accepts S t.1 t.2) q
    (C.rightMapIso S q.1.map q.2.val q.2.property) (C.rightMapIso_label S q.1.map q.2.val q.2.property)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRoundRespects
section
/-! # The forward replacement respects decorated map classes -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementTemplate ReplacementChoices UniformDecorations
variable {F : Type} [Field F] {N K w c a h : ℕ} {ε : ℝ}
    (C : ShapeCatalogue F K w c) (S : System N K ε) (ha : 0 < a)
    (hε : ε = 1 / (2 * (a : ℝ))) (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)

/-- Each rooted, numbered map isomorphism transporting the old term choices
preserves the full set of encoded labels on the resulting smaller maps. -/
theorem forward_respects (x y : (S.family C.Index).Rep) (hxy : (S.family C.Index).IsIso x y) :
    ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).IsIso
      (C.forwardRep S ha hε code x) (C.forwardRep S ha hε code y) := by
  obtain ⟨f,move⟩ := hxy
  exact C.forward_accepted_iso S x.2 y.2 f move code _ _ _ _

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRoundIdentity
section
/-! # The replacement identity for the universal spherical-map polynomial

A term is counted once for each list position on each canonical patch of
the old map. Reversing a passing decoration, with its numbered half-edges,
gives the inverse on rooted isomorphism classes.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped BigOperators Classical

namespace PortGraph.ShapeCatalogue
open ReplacementTemplate ReplacementChoices UniformDecorations

variable {F : Type} [Field F] {N K w c a h : ℕ} {ε : ℝ}
    (C : ShapeCatalogue F K w c) (S : System N K ε) (ha : 0 < a)
    (hε : ε = 1 / (2 * (a : ℝ))) (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)

/-- One actual, passing decorated map up to numbered rooted isomorphism for
each old map up to isomorphism equipped with its chosen term indices. -/
def classEquiv : (S.family C.Index).Class ≃
    ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).Class :=
  (S.family C.Index).equivOfIsoForwardInverse _
    (C.forwardRep S ha hε code) (C.reverse S code) (C.forward_respects S ha hε code)
    (C.reverse_respects S code) (C.reverse_forward S ha hε code) (C.right_inverse S ha hε code)

include S ha hε in
/-- Exact one-round equality on independent indeterminates representing all
entries in the old tables. It works in arbitrary field characteristic. -/
theorem Zpoly_eq_acceptedWeight :
    Zpoly N w = ∑ x : ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).Class,
      (C.rules N ε).acceptedWeight code C.coefficient x := by
  have expanded := S.Z_eq_sum_choices C.Index C.termValue (PatchShape.RecordTerm.worldTable F w)
    (fun r x => C.sum_value r.val.shape r.property.connected x)
  refine expanded.trans ?_
  let e := (S.family C.Index).choicesEquivClass.trans (C.classEquiv S ha hε code)
  refine Fintype.sum_equiv e _ _ ?_
  intro q
  let x : (S.family C.Index).Rep := ⟨q.1.out,q.2⟩
  change _ = (C.rules N ε).acceptedWeight code C.coefficient
    (((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).classOf
      (C.forwardRep S ha hε code x))
  symm
  refine ((C.rules N ε).acceptedRep_weight code C.coefficient (C.forwardMap S x.1 x.2)
    (C.forward_cap S x.1 x.2 ha hε) (C.forward_spherical S x.1 x.2)
    (C.forwardLabel S x.1 x.2) (C.forward_accepts S x.1 x.2)).trans ?_
  exact C.forwardWeight_eq_choiceValue S x.1 x.2

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TreeGridCompression
section
/-! # Uniform planar compression and the independent-set obstruction to the tree case

One patch cutoff and one list overhead work for all map orders and all
old widths at the chosen reduction factor. The joint arithmetic program
therefore gives the actual one-step recurrence for all universal tables.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section

open PortGraph PortGraph.ReplacementChoices Arithmetic.RecursiveBlock MvPolynomial
open UniformDecorations Arithmetic Filter
open scoped Classical

variable {F : Type} [Field F]

/-- Under the tree hypothesis, the polynomial for all connected spherical
maps with at most `n` vertices is obtained by substituting one computed
table into the polynomial with cap `max 1 (n/a)`. -/
theorem uniform_rounds_of_tree (tree : ¬ HasNonTreeWireMetric F)
    (a : ℕ) (ha : 2 ≤ a) :
    ∃ D : ℕ, ∀ n w : ℕ, 1 < n → 0 < w →
      ∃ w' : ℕ, 0 < w' ∧ w' ≤ 10*w+D*Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'), p.cost ≤ 2^(D*(w+Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly (max 1 (n/a)) w') := by
  have ha' : 0 < a := by omega
  let ε : ℝ := 1 / (2 * (a : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨K,hK,sys⟩ := exists_positive_systems ε hε
  have noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))) :=
    fun ⟨P⟩ => tree (hasNonTreeWireMetric_of_spectralPlane P)
  obtain ⟨c,cat⟩ := ShapeCatalogue.nonempty_of_noPlane noPlane hK
  refine ⟨roundConstant K c (max 1 (4*K)) (PatchShape.entryExponent K),?_⟩
  intro n w hn hw
  have hn' : 0 < n := by omega
  obtain ⟨C⟩ := cat w
  exact C.circuit hn' hw (C.Zpoly_eq_acceptedWeight (sys n hn') ha' rfl (C.encodeRole n hn' ε))

/-- The numeric recurrence uses the minimum circuit cost of the concrete
universal polynomial at every order and width. -/
theorem gridTableCompression_of_tree (tree : ¬ HasNonTreeWireMetric F)
    (a : ℕ) (ha : 2 ≤ a) :
    ∃ b : GridTableCompression a, ∀ n w, b.cost n w = polynomialProgramCost (Zpoly (F:=F) n w) := by
  obtain ⟨C,hr⟩ := uniform_rounds_of_tree tree a ha
  let D := max C (Fintype.card (MapClass 1)+4)
  refine ⟨gridTableCompressionOfCircuits (Zpoly (F:=F)) a D ?_ ?_,fun _ _ => rfl⟩
  · intro w _
    exact (Zpoly_one_cost w).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (le_max_right ..)))
  · intro n w hn hw
    obtain ⟨v,hv,hsize,p,hcost,h⟩ := hr n w hn hw
    have hCD : C ≤ D := le_max_left ..
    exact ⟨v,hv,hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hCD) _),
      p,hcost.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hCD)),h⟩

/-- Every bipartite graph family of growing order has pinned circuits with the
width and gate bounds of uniform compression in the tree case. -/
theorem grid_compress_of_tree (tree : ¬ HasNonTreeWireMetric F)
    (m k : ℕ → ℕ) (E : ∀ n, Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n : ℕ in atTop, m n + k n = n) :
    ∀ a : ℕ, 2 ≤ a → ∃ b : GridTableCompression a,
      ∀ᶠ n : ℕ in atTop, ∃ W : ℕ, 0 < W ∧
        (W:ℝ) ≤ b.widthConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ)) ∧
        ∃ (r : ℕ) (p : Program F ((Fin (m n) ⊕ Fin (k n)) × Bool) r) (o : Fin r),
          registerPolynomial p o = IndependentSetGrid.contraction (E n)
            (fun i s => X (Sum.inl i,s)) (fun _ _ => 1)
            (fun j s => X (Sum.inr j,s)) (fun _ _ => 1) ∧
          (p.cost : ℝ) ≤ (2:ℝ)^(b.pinConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ))) +
            b.cost (m n * k n + 2*n) W :=
  grid_compress_of_rounds (uniform_rounds_of_tree tree) m k E order

/-- A stretched-exponentially hard subcubic bipartite graph family forces a
finite tensor spectrum to violate the four-point tree inequality. -/
theorem hasNonTreeWireMetric_of_hardSubcubicGrids [Infinite F]
    {δ : ℝ} (hδ : 0 < δ) (hard : HardSubcubicGrids F δ) : HasNonTreeWireMetric F := by
  by_contra tree
  obtain ⟨G,hG⟩ := hard
  let m := fun n => (G n).m
  let k := fun n => (G n).k
  let edge := fun n => (G n).edge
  have order : ∀ᶠ n : ℕ in atTop, m n + k n = n := Eventually.of_forall (fun n => (G n).order)
  exact independentSetGrid_contradiction m k edge order (grid_compress_of_tree tree m k edge order) hδ hG

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BorderStretchConsequences
section
/-! # The matrix theorems from the companion border-stretch lemma

In the tree case, the two-dimensional crossing can be shortened. Border
stretch makes one family of subcubic bipartite independent-set grids hard,
while planar compression gives small exact programs for those same grids.
The contradiction yields a finite non-tree witness in the reference field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

/-- Dimension two of border stretch suffices to exclude the tree phase. -/
theorem hasNonTreeWireMetric_of_borderStretch (K : Type) [Field K] [Infinite K]
    (stretch : Crossing.HasProfileShortening K 2 → ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness K ε) :
    HasNonTreeWireMetric K := by
  by_contra tree
  obtain ⟨δ,hδ,hard⟩ := hardSubcubicGrids_of_shortening_stretch tree stretch
  exact tree (hasNonTreeWireMetric_of_hardSubcubicGrids hδ hard)

/-- The plane and all three finite rank bounds in every field of the characteristic
follow from the two-dimensional border stretch in a single infinite reference field. -/
theorem matrix_theorems_of_borderStretch (K : Type) [Field K] [Infinite K]
    (stretch : Crossing.HasProfileShortening K 2 → ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness K ε)
    (F : Type*) [Field F] (hchar : ringChar K = ringChar F) :
    HasNonTreeWireMetric F ∧ RectangularRankBound F ∧ 3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 ∧
      3 / Real.sqrt 2 ≤ divisionOmega F 1 1 1 := by
  have h := hasNonTreeWireMetric_of_borderStretch K stretch
  exact ⟨(hasNonTreeWireMetric_iff_of_ringChar_eq hchar).mp h,
    rank_and_exponent_of_nonTreeWireMetric h F hchar⟩

/-- A small algebraically closed reference field exists for every characteristic. -/
theorem exists_algebraicallyClosed_reference {p : ℕ} (hp : p.Prime ∨ p = 0) :
    ∃ (K : Type) (_ : Field K), IsAlgClosed K ∧ CharP K p := by
  rcases hp with hp | rfl
  · let : Fact p.Prime := ⟨hp⟩
    exact ⟨AlgebraicClosure (ZMod p), inferInstance, inferInstance, inferInstance⟩
  · exact ⟨AlgebraicClosure ℚ, inferInstance, inferInstance, inferInstance⟩

end SpectralBooks
end LinearAlgebra
end OAI
end
