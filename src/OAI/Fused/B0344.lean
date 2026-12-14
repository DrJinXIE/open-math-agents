-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0333
import OAI.Fused.B0144x2
import OAI.Fused.B0035ba
import OAI.Fused.B0147
import OAI.Fused.B0082x2
import OAI.Fused.B0335
import OAI.LinearAlgebra.SpectralBooks.SpectralBookTheorem
import OAI.Fused.B0144x0
import OAI.Fused.B0148

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.BoundedPatchReplacementOpen
section
/-! # The patch replacement theorem on the original open incidence graph -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph

open SiteTensor ChordGraph PlanarPatch Arithmetic

variable {V E B : Type} [Fintype E] [Fintype V] [Fintype B]

/-- One independent variable for each entry of an original local table. -/
abbrev PatchEntry (G : PortGraph V E) (attach : B → V) (q : ℕ) :=
  (v : V) × (G.Port v → Fin q) × ({b // attach b = v} → Fin q)

def inputTable (G : PortGraph V E) (attach : B → V) (q : ℕ) (F : Type*) [Field F] :
    G.StubTable attach (Fin q) (MvPolynomial (G.PatchEntry attach q) F) :=
  fun v a s => MvPolynomial.X ⟨v,a,s⟩

omit [Fintype B] in
/-- Specialize the independent input entries to any tables over a commutative
algebra. The enumeration of internal assignments is unchanged. -/
theorem specialize_inputTable (G : PortGraph V E) (attach : B → V) (q : ℕ)
    {F R : Type*} [Field F] [CommSemiring R] (h : F →+* R) (u : G.StubTable attach (Fin q) R)
    (x : B → Fin q) :
    MvPolynomial.eval₂Hom h (fun e : G.PatchEntry attach q => u e.1 e.2.1 e.2.2)
      (G.openValue attach (G.inputTable attach q F) x) = G.openValue attach u x := by
  simp [openValue, inputTable]

private theorem card_le_transport {α : Type*} {f g : Fintype α} {N : ℕ}
    (h : @Fintype.card α f ≤ N) : @Fintype.card α g ≤ N := by
  cases Subsingleton.elim f g
  exact h

private theorem contraction_eq_raw_pairing {J D : Type} [Fintype J] [Fintype D]
    {F R : Type*} [Field F] [CommSemiring R] (h : F →+* R)
    (H : PortGraph J D) (A : D → Type) [∀ e, Fintype (A e)]
    (U : ∀ j, (H.rawWiring F A).Leg j → R) :
    H.contraction (A := A) U = tablePairing h (H.rawWiring F A).coeff U := by
  unfold rawWiring at U ⊢
  dsimp only at U ⊢
  rw [contraction_eq_wiring]
  unfold tablePairing
  apply Finset.sum_congr (by ext; simp)
  intro a _
  congr 1
  unfold wiring
  split <;> simp

set_option maxHeartbeats 1200000 in
/-- The large-stub case of patch replacement. The closure uses an arbitrary polygon
numbering with the prescribed boundary order, ending at the designated root.
The symbolic trees and the program for their entries depend only on this numbering,
the original incidence map, and the ground field. -/
theorem large_stub_replacement {F : Type*} [Field F]
    (noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    (K : ℕ) (hK : 0 < K) :
    ∃ c : ℕ, ∀ {V E B : Type} [Fintype E] [Fintype V] [Fintype B] (G : PortGraph V E) (attach : B → V) (w n : ℕ)
      (order : V ⊕ B ≃ Fin (n+1)) (b : B), order (.inr b) = Fin.last n →
      Fintype.card V ≤ K → (∀ v, Fintype.card (G.Port v) + Fintype.card {s // attach s = v} ≤ 4) →
      4 ≤ Fintype.card B →
      ∃ (L : ℕ) (u : Fin L → TrivalentTree (MvPolynomial (G.PatchEntry attach (2^w)) F)
        (fun _ : B => 2^w) (2^w)),
        L ≤ 2^(w+c) ∧
        (∀ j, (u j).labels = (List.finRange n).filterMap (fun i => stubLabel order i.castSucc) ∧
          (u j).Bounded (2^(8*w)) ∧ (u j).vertices + 2 = Fintype.card B) ∧
        (∀ j, (u j).FormulaBound (2^((20*(2*(5*K)+1)+7)*(w+1)))) ∧
        (∀ x, G.openValue attach (G.inputTable attach (2^w) F) x = ∑ j, (u j).eval x (x b)) ∧
        ∃ (r : ℕ) (p : Program F (G.PatchEntry attach (2^w)) r) (out : (j : Fin L) → (u j).Entry → Fin r),
          (∀ j e, registerPolynomial p (out j e) = (u j).entry e) ∧
          p.cost ≤ 2^((c+1+5*K+24+20*(2*(5*K)+1)+7)*(w+1)) := by
  obtain ⟨c,hc⟩ := bounded_replacement_in_format noPlane K hK
  refine ⟨c,?_⟩
  intro V E B _ _ _ G attach w n order b hroot hVK hdeg hlarge
  let H := G.closeStubs attach order
  let g := H.chordWidths (fun _ => w)
  let A := fun _ : E ⊕ B => Fin (2^w)
  let R := H.rawWiring F A
  let table := G.inputTable attach (2^w) F
  let U : ∀ i, CornerTable (MvPolynomial (G.PatchEntry attach (2^w)) F) (fun _ : B => 2^w) (R.Leg i) :=
    G.closedCorners attach order table
  obtain ⟨hv,he⟩ := G.closed_size_bounds attach hVK hdeg
  have hverts := Fintype.card_congr order
  rw [Fintype.card_fin] at hverts
  have hsum : total g ≤ 4*K*w := (H.total_chordWidths_le _).trans (by simpa using Nat.mul_le_mul_right w he)
  have hdeg' (i) : Fintype.card (H.Port i) ≤ 4 :=
    card_le_transport (G.closed_degree_le attach order hdeg i)
  have hload i : load i g ≤ 4*w := (H.load_chordWidths_le _ i).trans
    (by simpa using Nat.mul_le_mul_right w (hdeg' i))
  have hstate i : Fintype.card (R.Leg i) ≤ 2^(4*w) := by
    have h : Fintype.card (H.Port i → Fin (2^w)) ≤ 2^(4*w) := by
      rw [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right w (hdeg' i))
    exact card_le_transport h
  have hUF (i) : (U i).FormulaBound 1 :=
    G.closedCorners_formula attach order table (fun v a s => HasFormula.input _) i
  have hUlabel (i) : (U i).label = stubLabel order i := G.closedCorners_label attach order table i
  have hlab : (List.finRange n).filterMap (fun i => (U i.castSucc).label) =
      (List.finRange n).filterMap (fun i => stubLabel order i.castSucc) := by simp only [hUlabel]
  have hlen := nonroot_stub_count order hroot
  have hn : 0 < n := by rw [Fintype.card_sum] at hverts; omega
  obtain ⟨L,u,hL,hu,hform,hval,r,p,out,hp,hcost⟩ := hc hn (hverts ▸ hv) g hsum hload R
    (H.ofRaw_rawWiring_eq_graphClass F _) hstate U b
    (by rw [hUlabel, ← hroot]; simp [stubLabel])
    (fun _ _ _ => Nat.pow_le_pow_right (by decide) (by omega : w ≤ 8*w)) hUF
    (by rw [hlab]; omega)
  refine ⟨L,u,hL,fun j => ⟨?_,(hu j).2.1,?_⟩,hform,?_,r,p,out,hp,hcost⟩
  · simpa only [hlab] using (hu j).1
  · have hj := (hu j).2.2
    simpa only [hlab, hlen] using hj
  · intro x
    rw [G.openValue_eq_closed attach order table x]
    refine Eq.trans ?_ (hval x)
    exact contraction_eq_raw_pairing MvPolynomial.C H A (fun i => (U i).value x)

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.BoundedPatchReplacementPrescribed
section
/-! # Patch replacement with a prescribed cyclic order on the named stubs -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph

open PlanarPatch Arithmetic

/-- A cut of the prescribed cyclic order lists the stubs in `Fin (b+1)`, with
the last one serving as the root. The wiring alone determines the list of
trees. Their symbolic identity specializes to every assignment of patch entries
over every commutative ground-field algebra. -/
theorem ordered_patch_replacement {F : Type*} [Field F]
    (noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    (K : ℕ) (hK : 0 < K) :
    ∃ c : ℕ, ∀ {V E B : Type} [Fintype E] [Fintype V] [Fintype B]
      (G : PortGraph V E) (attach : B → V) (w b : ℕ) (stubs : B ≃ Fin (b+1)),
      Fintype.card V ≤ K → (∀ v, Fintype.card (G.Port v) + Fintype.card {s // attach s = v} ≤ 4) →
      3 ≤ b →
      ∃ (L : ℕ) (u : Fin L → TrivalentTree (MvPolynomial (G.PatchEntry attach (2^w)) F)
        (fun _ : B => 2^w) (2^w)), L ≤ 2^(w+c) ∧
        (∀ j, (u j).labels = (List.finRange b).map (fun i => stubs.symm i.castSucc) ∧
          (u j).Bounded (2^(8*w)) ∧ (u j).vertices + 2 = Fintype.card B) ∧
        (∀ j, (u j).FormulaBound (2^((20*(2*(5*K)+1)+7)*(w+1)))) ∧
        (∀ {R : Type*} [CommSemiring R] (h : F →+* R) (T : G.StubTable attach (Fin (2^w)) R)
          (x : B → Fin (2^w)), G.openValue attach T x =
            ∑ j, ((u j).map (MvPolynomial.eval₂Hom h (fun e : G.PatchEntry attach (2^w) =>
              T e.1 e.2.1 e.2.2))).eval x (x (stubs.symm (Fin.last b)))) ∧
        ∃ (r : ℕ) (p : Program F (G.PatchEntry attach (2^w)) r) (out : (j : Fin L) → (u j).Entry → Fin r),
          (∀ j e, registerPolynomial p (out j e) = (u j).entry e) ∧
          p.cost ≤ 2^((c+1+5*K+24+20*(2*(5*K)+1)+7)*(w+1)) := by
  obtain ⟨c,hc⟩ := large_stub_replacement noPlane K hK
  refine ⟨c,?_⟩
  intro V E B _ _ _ G attach w b stubs hv hd hlarge
  let old := Fintype.equivFin V
  let order := polygonOrder old stubs
  have hb : Fintype.card B = b+1 := (Fintype.card_congr stubs).trans (Fintype.card_fin _)
  obtain ⟨L,u,hL,hu,hw,hval,hprog⟩ := hc G attach w (Fintype.card V + b) order
    (stubs.symm (Fin.last b)) (polygonOrder_root old stubs) hv hd (by omega)
  refine ⟨L,u,hL,fun j => ⟨(hu j).1.trans (polygonOrder_stubs old stubs),(hu j).2⟩,
    hw,?_,hprog⟩
  intro R _ h T x
  let f := MvPolynomial.eval₂Hom h (fun e : G.PatchEntry attach (2^w) => T e.1 e.2.1 e.2.2)
  calc
    _ = f (G.openValue attach (G.inputTable attach (2^w) F) x) :=
      (G.specialize_inputTable attach _ h T x).symm
    _ = ∑ j, f ((u j).eval x (x (stubs.symm (Fin.last b)))) := by rw [hval, map_sum]
    _ = _ := Finset.sum_congr rfl (fun j _ => ((u j).eval_map f _ _).symm)

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementSmall
section
/-! # The one-role patch coefficient and its circuit

The coefficient of the unique role is the entire old patch evaluated at the
named boundary tuple. The common word width can exceed the old stub width.
Out-of-range tuples read a zero entry from the same batch circuit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators
namespace PortGraph.ReplacementTemplate

open PlanarPatch Arithmetic

variable {B : Type} (direction : B → Bool) {q D : ℕ} {R : Type*}

/-- A boundary tuple in the common wire alphabet selects an old entry exactly
when all its coordinates lie in the old alphabet. -/
def padStubs [Zero R] (U : (B → Fin q) → R) (x : B → Fin D) : R :=
  if h : ∀ b, (x b).val < q then U (fun b => ⟨(x b).val,h b⟩) else 0

@[simp] theorem padStubs_castLE [Zero R] (hq : q ≤ D) (U : (B → Fin q) → R)
    (x : B → Fin q) : padStubs U (fun b => (x b).castLE hq) = U x := by
  exact dite_eq_left (fun b => (x b).isLt)

/-- The coefficient on the numbered ports at the single role. -/
def singleCoefficient [Zero R] (U : (B → Fin q) → R) (v : Unit)
    (a : LocalPort (singleRole direction) v → Fin D) : R :=
  padStubs U (fun b => a ((singlePortEquiv direction v).symm b))

/-- The same coefficient with separate arguments for internal and boundary ports,
as required by open contraction. -/
def singleTable [Zero R] (U : (B → Fin q) → R) :
    (singleRole direction).graph.StubTable (singleRole direction).attach (Fin D) R :=
  fun v a s => singleCoefficient direction U v (Sum.elim a s)

/-- Summing over the empty internal wiring and multiplying over the single
role evaluates its table at the given stub tuple. -/
theorem single_openValue [CommSemiring R] (U : (B → Fin q) → R) (x : B → Fin D) :
    (singleRole direction).graph.openValue (singleRole direction).attach
      (singleTable direction U) x = padStubs U x := by
  change (∑ _y : Empty → Fin D, ∏ _v : Unit, padStubs U x) = padStubs U x
  simp

/-- At embedded boundary indices, replacing the old patch by the one-role
template preserves its open contraction over any commutative semiring. -/
theorem single_openValue_old {V E : Type*} [Fintype V] [Fintype E] [CommSemiring R]
    (G : PortGraph V E) (attach : B → V) (U : G.StubTable attach (Fin q) R)
    (hq : q ≤ D) (x : B → Fin q) :
    (singleRole direction).graph.openValue (singleRole direction).attach
      (singleTable direction (G.openValue attach U)) (fun b => (x b).castLE hq) =
      G.openValue attach U x :=
  (single_openValue direction (G.openValue attach U) (fun b => (x b).castLE hq)).trans
    (padStubs_castLE hq _ x)

variable {V E F I : Type*} [Fintype V] [Fintype E] [Field F]
  (G : PortGraph V E) (attach : B → V)

/-- Every padded coefficient comes from the direct open-tensor formula or
from the constant zero formula. -/
theorem singleCoefficient_hasFormula (U : G.StubTable attach (Fin q) (MvPolynomial I F))
    (hU : ∀ v a s, HasFormula 1 (U v a s)) (v : Unit)
    (a : LocalPort (singleRole direction) v → Fin D) :
    HasFormula ((Fintype.card (E → Fin q) + 1) * (Fintype.card V + 1))
      (singleCoefficient direction (G.openValue attach U) v a) := by
  unfold singleCoefficient padStubs
  split
  · exact G.small_stub_formula attach q U hU _
  · exact (show HasFormula 1 (0 : MvPolynomial I F) by simpa using HasFormula.const (I := I) (0 : F)).mono
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

/-- A common exponential bound on every role coefficient for patches of at
most `K` vertices and degree at most four. -/
theorem singleCoefficient_hasFormula_bound [Fintype B] {K w : ℕ}
    (hK : Fintype.card V ≤ K)
    (hdeg : ∀ v, Fintype.card (G.Port v) + Fintype.card {b // attach b = v} ≤ 4)
    (U : G.StubTable attach (Fin (2^w)) (MvPolynomial I F))
    (hU : ∀ v a s, HasFormula 1 (U v a s)) (v : Unit)
    (a : LocalPort (singleRole direction) v → Fin D) :
    HasFormula (2^((5*K+5)*(w+1))) (singleCoefficient direction (G.openValue attach U) v a) := by
  apply (singleCoefficient_hasFormula direction G attach U hU v a).mono
  have he : Fintype.card E ≤ 4*K := by
    have h := (G.closed_size_bounds attach hK hdeg).2
    rw [Fintype.card_sum] at h
    omega
  have hr : 2^(w*(4*K))+1 ≤ 2^(w*(4*K)+1) := by
    rw [pow_succ]; have := Nat.two_pow_pos (w*(4*K)); omega
  calc
    _ = (2^(w*Fintype.card E)+1) * (Fintype.card V+1) := by simp [pow_mul]
    _ ≤ 2^(w*(4*K)+1) * 2^(K+1) := Nat.mul_le_mul
      ((Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w he)) 1).trans hr)
      ((Nat.succ_le_succ hK).trans Nat.lt_two_pow_self.le)
    _ ≤ _ := by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); nlinarith

/-- One program computes the role coefficient at every padded input. Reusing
the old batch circuit requires only a constant register for illegal tuples. -/
theorem singleCoefficient_program [Fintype B] {K w : ℕ} (hK : Fintype.card V ≤ K)
    (hdeg : ∀ v, Fintype.card (G.Port v) + Fintype.card {b // attach b = v} ≤ 4)
    (hsmall : Fintype.card B ≤ 3)
    (U : G.StubTable attach (Fin (2^w)) (MvPolynomial I F))
    (hU : ∀ v a s, HasFormula 1 (U v a s)) :
    ∃ (r : ℕ) (P : Program F I r)
      (out : (v : Unit) → (LocalPort (singleRole direction) v → Fin D) → Fin r),
      (∀ v a, registerPolynomial P (out v a) =
        singleCoefficient direction (G.openValue attach U) v a) ∧
      P.cost ≤ 2^((5*K+5)*(w+1)) := by
  obtain ⟨r,P,o,hp,hc⟩ := G.small_stub_program attach hK hdeg hsmall U hU
  let x (v : Unit) (a : LocalPort (singleRole direction) v → Fin D) (b : B) :=
    a ((singlePortEquiv direction v).symm b)
  let out (v : Unit) (a : LocalPort (singleRole direction) v → Fin D) : Fin (r+1) :=
    if h : ∀ b, (x v a b).val < 2^w then (o (fun b => ⟨_,h b⟩)).succ else 0
  refine ⟨r+1,P.step (.constant 0),out,?_,?_⟩
  · intro v a
    change registerPolynomial _ (out v a) = padStubs _ (x v a)
    unfold out padStubs
    split
    · exact hp _
    · simp [gatePolynomial]
  · simpa [Program.cost_step, Gate.cost] using hc

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementNewWeight
section
/-! # Factoring the accepted forward replacement weight along its paired stubs -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.ReplacementTemplate

open UniformDecorations

variable {O J I A : Type} {T : J → ReplacementTemplate.{0,0,0}}
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] {s : ℕ}

/-- The single role table, reading internal and exterior incidences separately. -/
def roleTable (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A) (j : J) :
    (T j).graph.StubTable (T j).attach (Bits s) A :=
  fun v y b => C ⟨j,v⟩ (Sum.elim y b ∘ localPortEquiv T ⟨j,v⟩)

/-- Lift local internal/stub tables to the uniform tagged-port address used
by the smaller tensor table. -/
def roleCoefficient (U : (j : J) → (T j).graph.StubTable (T j).attach (Bits s) A) :
    (a : RoleLabel T) → (RolePort T a → Bits s) → A :=
  fun a x => U a.1 a.2 (fun p => x ((localPortEquiv T a).symm (.inl p)))
    (fun b => x ((localPortEquiv T a).symm (.inr b)))

omit [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] in
@[simp] theorem roleTable_roleCoefficient
    (U : (j : J) → (T j).graph.StubTable (T j).attach (Bits s) A) (j : J) :
    roleTable (roleCoefficient U) j = U j := by
  funext v y b
  simp only [roleTable, roleCoefficient, Function.comp_apply, Equiv.apply_symm_apply,
    Sum.elim_inl, Sum.elim_inr]

namespace Forward

variable (tag : O ↪ J) (P : StubPairing (fun i => (T (tag i)).Stub))
local notation "G" => graph tag P
local notation "L" => label (T := T) tag

private def insidePort (i : O) {v : (T (tag i)).Role} (p : (T (tag i)).graph.Port v) :
    (G).Port ⟨i,v⟩ :=
  ⟨(.inr ⟨i,p.1.1⟩,p.1.2), (P.vertex_internal (pieces (T := T) tag) i p.1.1 p.1.2).trans
    (congrArg (Sigma.mk i) p.2)⟩

private def outsidePort (i : O) {v : (T (tag i)).Role} (b : {s // (T (tag i)).attach s = v}) :
    (G).Port ⟨i,v⟩ :=
  let d := P.ends.symm ⟨i,b.1⟩
  ⟨(.inl d.1,d.2), by
    rw [StubPairing.vertex_exterior]
    unfold StubPairing.outside
    change (fun s : Σ j, (T (tag j)).Stub => (⟨s.1,(T (tag s.1)).attach s.2⟩ :
      StubPairing.Vertex (pieces (T := T) tag))) (P.ends (P.ends.symm ⟨i,b.1⟩)) = _
    rw [Equiv.apply_symm_apply]
    exact congrArg (Sigma.mk i) b.2⟩

private theorem read_outsidePort (i : O) {v : (T (tag i)).Role} (b : {s // (T (tag i)).attach s = v}) :
    portRole tag P ⟨i,v⟩ (outsidePort tag P i b) = tagPort T (tag i) v (.inr b) := by
  apply Subtype.ext
  change Sum.inr (liftTag tag (fun j => (T j).Stub) (P.ends (P.ends.symm ⟨i,b.1⟩))) = _
  rw [Equiv.apply_symm_apply]
  rfl

private def splitWireValues (D : Type) :
    (P.Edge (pieces (T := T) tag) → D) ≃ ((P.Wire → D) × ((i : O) → (T (tag i)).Wire → D)) :=
  (Equiv.sumArrowEquivProdArrow _ _ D).trans
    ((Equiv.refl _).prodCongr (Equiv.piCurry (fun _ _ => D)))

/-- The exact product of open weights on a forward assembly. An entry of an
exterior wire is shared by the two saved stub endpoints. -/
theorem contraction_eq_openValues [Fintype O] [CommSemiring A]
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
    (read : (v : StubPairing.Vertex (pieces (T := T) tag)) → (G).Port v ≃ RolePort T (L v))
    (hread : ∀ v p, read v p = portRole tag P v p) :
    (G).contraction (A := fun _ => Bits s) (fun v a => C (L v) (a ∘ (read v).symm)) =
      ∑ x : P.Wire → Bits s, ∏ i : O, (T (tag i)).graph.openValue (T (tag i)).attach
        (roleTable C (tag i)) (fun b => x (P.ends.symm ⟨i,b⟩).1) := by
  unfold contraction openValue
  simp_rw [Fintype.prod_sum]
  rw [← Fintype.sum_prod_type']
  let eqv := splitWireValues tag P (Bits s)
  refine Finset.sum_nbij' eqv eqv.symm (fun _ _ => by simp) (fun _ _ => by simp)
    (fun a _ => eqv.symm_apply_apply a) (fun x _ => eqv.apply_symm_apply x) ?_
  intro a _
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg (C ⟨tag i,v⟩)
  funext p
  obtain ⟨p,rfl⟩ := (localPortEquiv T ⟨tag i,v⟩).symm.surjective p
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  cases p with
  | inl d =>
    have he : (read ⟨i,v⟩).symm (tagPort T (tag i) v (.inl d)) = insidePort tag P i d :=
      (read ⟨i,v⟩).symm_apply_eq.mpr (hread ⟨i,v⟩ (insidePort tag P i d)).symm
    exact congrArg ((G).atVertex a ⟨i,v⟩) he
  | inr b =>
    have he : (read ⟨i,v⟩).symm (tagPort T (tag i) v (.inr b)) = outsidePort tag P i b :=
      (read ⟨i,v⟩).symm_apply_eq.mpr
        ((hread ⟨i,v⟩ _).trans (read_outsidePort tag P i b)).symm
    exact congrArg ((G).atVertex a ⟨i,v⟩) he

variable [Fintype O] [DecidableEq (StubPairing.Vertex (pieces (T := T) tag))]

/-- Read the accepted uniform-table weight on the actual rooted map assembled
from these pieces. The sole condition on its port order says that its numbering
is the one transported from the catalogue templates. -/
theorem roleContraction_eq_openValues [CommSemiring A] (R : LocalRules (I := I) T)
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
    (root : StubPairing.Vertex (pieces (T := T) tag)) (num : (G).Numbering)
    (degree : ∀ v, Fintype.card ((G).Port v) ≤ 4) (connected : (G).ConnectedFrom root)
    (slot : ∀ v p, (num v p).val = (R.slot _ (portRole tag P v p)).val) :
    let M : RootedMap _ _ := ⟨G,root,num,degree,connected⟩
    ∀ hz : R.Accepts M L, R.roleContraction M C ⟨L,hz⟩ =
      ∑ x : P.Wire → Bits s, ∏ i : O, (T (tag i)).graph.openValue (T (tag i)).attach
        (roleTable C (tag i)) (fun b => x (P.ends.symm ⟨i,b⟩).1) := by
  intro M hz
  let hv := hz.2.2.choose
  apply contraction_eq_openValues tag P C (fun v => Equiv.ofBijective _ (readPort_bijective hv v))
  intro v p
  apply (R.slot (L v)).injective
  exact (readPort_spec hv p).1.trans (Fin.ext (slot v p))

omit [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] in
private theorem slot_eq_endNumber (slot : Numbering T) {a : RoleLabel T} (p : RolePort T a) :
    slot a p = endNumber slot p.val := by rcases p with ⟨p,rfl⟩; rfl

/-- In terms of a named representative, its incidence and the recorded numbers
of the paired ends are sufficient to identify the open-factor expansion. -/
theorem mapWeight_eq_openValues [CommSemiring A] (R : LocalRules (I := I) T)
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
    (M : RootedMap (StubPairing.Vertex (pieces (T := T) tag)) (P.Edge (pieces (T := T) tag)))
    (src : M.graph = G)
    (ports : ∀ e b, M.portNumber e b = (endNumber R.slot (namedEnd tag P (e,b))).val)
    (hz : R.Accepts M L) : R.roleContraction M C ⟨L,hz⟩ =
      ∑ x : P.Wire → Bits s, ∏ i : O, (T (tag i)).graph.openValue (T (tag i)).attach
        (roleTable C (tag i)) (fun b => x (P.ends.symm ⟨i,b⟩).1) := by
  obtain ⟨g,root,num,degree,connected⟩ := M
  change g = G at src
  subst g
  refine roleContraction_eq_openValues tag P R C root num degree connected ?_ hz
  rintro _ ⟨⟨e,b⟩,rfl⟩
  rw [slot_eq_endNumber]
  exact ports e b

/-- The same weight over the original alphabet, using the actual zero support
and the actual open tensors computed by the selected tree terms. -/
theorem mapWeight_eq_oldWidthValues [CommSemiring A] (R : LocalRules (I := I) T)
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
    (M : RootedMap (StubPairing.Vertex (pieces (T := T) tag)) (P.Edge (pieces (T := T) tag)))
    (src : M.graph = G)
    (ports : ∀ e b, M.portNumber e b = (endNumber R.slot (namedEnd tag P (e,b))).val)
    (hz : R.Accepts M L) {q : ℕ} (hq : q ≤ 2^s)
    (term : (i : O) → ((T (tag i)).Stub → Fin q) → A)
    (hzero : ∀ i y b, q ≤ (y b).val → (T (tag i)).graph.openValue (T (tag i)).attach
      (roleTable C (tag i)) y = 0)
    (hlegal : ∀ i x, (T (tag i)).graph.openValue (T (tag i)).attach (roleTable C (tag i))
      (fun b => (x b).castLE hq) = term i x) :
    R.roleContraction M C ⟨L,hz⟩ =
      ∑ x : P.Wire → Fin q, ∏ i, term i (fun b => x (P.ends.symm ⟨i,b⟩).1) :=
  (mapWeight_eq_openValues tag P R C M src ports hz).trans
    (P.sum_boundary_eq_original hq _ term hzero hlegal)

/-- Apply the padding identity supplied by every record term's
`openValue_all`. The result is indexed by the old exterior wire states. -/
theorem mapWeight_of_paddedTerms [CommSemiring A] (R : LocalRules (I := I) T)
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
    (M : RootedMap (StubPairing.Vertex (pieces (T := T) tag)) (P.Edge (pieces (T := T) tag)))
    (src : M.graph = G)
    (ports : ∀ e b, M.portNumber e b = (endNumber R.slot (namedEnd tag P (e,b))).val)
    (hz : R.Accepts M L) {q : ℕ} (hq : q ≤ 2^s)
    (term : (i : O) → ((T (tag i)).Stub → Fin q) → A)
    (hpad : ∀ i y, (T (tag i)).graph.openValue (T (tag i)).attach (roleTable C (tag i)) y =
      padStubs (term i) y) :
    R.roleContraction M C ⟨L,hz⟩ =
      ∑ x : P.Wire → Fin q, ∏ i, term i (fun b => x (P.ends.symm ⟨i,b⟩).1) := by
  apply mapWeight_eq_oldWidthValues tag P R C M src ports hz hq term
  · intro i y b hb
    rw [hpad]
    exact dite_eq_right (fun h => (h b).not_ge hb)
  · intro i x
    rw [hpad, padStubs_castLE]

end Forward
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.VNPCharacteristicAlternative
section
/-! # The characteristic alternative via the effective boundary and weighted simulation

This reduction exposes the two remaining VNP constructions behind the circuit branch. The
conclusion quantifies over every field of the chosen characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open VNP

universe u

theorem characteristicAlternative_of_boundary_protocols
    (k : Type) [Field k] (p : ℕ) [CharP k p]
    (protocols : ∀ D : ℕ, 2 ≤ D → Crossing.HasProfileShortening k D →
      ∃ ε : ℝ, 0 < ε ∧ ∃ allowed : ∀ n, Set (PinLayout n (stretchBudget ε n)),
        WeightedProgramSimulation ε allowed ∧ EffectivePrimeDescent k ε allowed) :
    CharacteristicAlternative.{u} p := by
  apply characteristicAlternative_of_borderStretch k p
  intro D hD hs
  exact borderStretch_of_simulation_and_descent k D hD hs (protocols D)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Manuscript
section
/-! # The rectangular theorem from the spectral geometry input

A spectral plane over a field implies the finite rank theorem in every positive format.
The inequalities subsequently hold over any field of the same characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open HyperbolicObstruction

/-- A spectral plane over the field gives the manuscript’s full
finite rectangular rank inequality, including border and ordinary rank. -/
theorem rectangularRankBound_of_spectral_plane {K : Type} [Field K]
    (plane : SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2))) :
    RectangularRankBound K := by
  let e : Option Unit ≃ Fin 2 := Fintype.equivOfCardEq (by simp)
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  obtain ⟨book⟩ := exists_planarBook_prices_of_plane (plane.pullback E E.isometry)
    (fun _ _ _ Q hg => Q.catZero hg)
  exact book.toPlanarBookPrices.rectangularRankBound

/-- A four-point defect in any spectral space over the field suffices. The
complete CAT(0) extension preserves the four distances. -/
theorem rectangularRankBound_of_four_point {K : Type} [Field K]
    {X : Type} [MetricSpace X] (P : SpectralPlacementPrices K X) (a b z w : X)
    (hbad : max (dist a z + dist b w) (dist a w + dist b z) < dist a b + dist z w) :
    RectangularRankBound K := by
  obtain ⟨Y, _, Q, ⟨e⟩, _, hY⟩ := P.exists_complete_catZero_extension
  have he := e.isometry
  obtain ⟨plane⟩ := spectralPlane_of_fourPointDefect Q hY (e.map a) (e.map b)
    (e.map z) (e.map w) (by simpa only [he.dist_eq] using hbad)
  exact rectangularRankBound_of_spectral_plane plane

/-- The rectangular rank theorem and the square exponent bound, for every
field of the characteristic, with formal arithmetic over finite fields. -/
theorem rank_and_exponent_of_spectral_plane {K : Type} [Field K]
    (plane : SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2)))
    (F : Type*) [Field F] (hchar : ringChar K = ringChar F) :
    RectangularRankBound F ∧ 3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 ∧
      3 / Real.sqrt 2 ≤ divisionOmega F 1 1 1 := by
  have hr := (rectangularRankBound_of_spectral_plane plane).of_ringChar_eq hchar
  exact ⟨hr, hr.square_exponents⟩

/-- Sharp's non-tree alternative in one field of the characteristic gives
the rectangular inequalities and both square arithmetic exponent bounds. -/
theorem rank_and_exponent_of_nonTreeWireMetric {K : Type} [Field K]
    (hw : HasNonTreeWireMetric K) (F : Type*) [Field F] (hchar : ringChar K = ringChar F) :
    RectangularRankBound F ∧ 3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 ∧
      3 / Real.sqrt 2 ≤ divisionOmega F 1 1 1 := by
  obtain ⟨P, _⟩ := exists_jointly_convex_spectral_plane hw
  exact rank_and_exponent_of_spectral_plane P F hchar

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TreeIndependentSetHardness
section
/-! # The signed universal verifier and independent-set hardness in the Tree case

The circuit checks a unique program encoding and unrolls the original clock.
Its signed counts are the coefficients of the specified integral family.
Consequently the graph lower bound follows directly from the companion's
border-stretch implication for a two-dimensional shortening.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Filter
open SignedProgram

/-- The signed verifier is a concrete family of bounded-fan-in Boolean circuits. -/
theorem polynomialSignedVerifier : BooleanChoice.PolynomialSignedVerifier := by
  apply polynomialSignedVerifier_of_fullVerifier Hot.parseNet packedStep
    (P := 1000000) (a := 6) (C := 100000) (b := 6)
  · exact Eventually.of_forall Hot.parseNet_count
  · exact Eventually.of_forall fun n r _ => packedStep_count n r
  · apply Eventually.of_forall
    intro n x
    apply fullVerifier_coefficient (packedStep n) (Hot.parseNet n) Hot.tableOfBits
    · exact fun _ _ h => Hot.parseNet_decode h
    · intro y p hp
      obtain ⟨g,⟨hg,_⟩,_⟩ := (Hot.unique_parse y p).mp hp
      exact ⟨g,hg,fun _ h => Hot.parse_guesses_equal h hg⟩
    · exact fun y g hg _ b f hf => packedStep_eval y g b f (Hot.parseNet_wellCoded hg) hf

/-- The concrete universal verifier transfers the degree-component border-size
stretch to homogeneous bipartite independent-set polynomials of maximum degree three. -/
theorem hardSubcubicGrids_of_witness_stretch {F : Type*} [Field F] {ε : ℝ}
    (hε : 0 < ε) (hard : SignedWitnessHardness F ε) :
    ∃ δ : ℝ, 0 < δ ∧ HardSubcubicGrids F δ :=
  BooleanChoice.hardSubcubicGrids_of_signedVerifier polynomialSignedVerifier hε hard

/-- A Tree wire metric gives the two-dimensional profiled shortening. Applying
the signed-witness border-stretch theorem yields the hard graph family. -/
theorem hardSubcubicGrids_of_shortening_stretch {F : Type*} [Field F]
    (tree : ¬ HasNonTreeWireMetric F)
    (stretch : Crossing.HasProfileShortening F 2 → ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness F ε) :
    ∃ δ : ℝ, 0 < δ ∧ HardSubcubicGrids F δ := by
  obtain ⟨ε,hε,hard⟩ := stretch (hasProfileShortening_of_tree tree)
  exact hardSubcubicGrids_of_witness_stretch hε hard

/-- The same graphs work in every field, with stretch exponents transferred
through one absolute polynomial growth exponent. -/
theorem exists_integral_gridFamily :
    ∃ (b : ℕ) (G : (N : ℕ) → SubcubicGrid N), 0 < b ∧
      ∀ (F : Type*) [Field F] {ε δ : ℝ}, 0 < ε → 0 < δ → δ < ε / b → SignedWitnessHardness F ε →
        ∀ᶠ N : ℕ in atTop, DegreeBorderSizeAtLeast N ((2:ℝ)^((N:ℝ)^δ))
          (IndependentSetGrid.polynomial (R := F) (G N).edge) :=
  IndependentSetGraph.exists_gridFamily_of_signedVerifier polynomialSignedVerifier

end SpectralBooks
end LinearAlgebra
end OAI
end
