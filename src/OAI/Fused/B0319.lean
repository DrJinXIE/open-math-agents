-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Geometry.HyperbolicGroups.IndexedFillingValue
import OAI.Fused.B0079x0
import OAI.Fused.B0042x1
import OAI.Fused.B0042x3
import OAI.Fused.B0205
import OAI.Fused.B0190
import OAI.Fused.B0165
import OAI.Fused.B0082x2
import OAI.Fused.B0183

-- SOURCE OAI.LinearAlgebra.SpectralBooks.Comparison
section
/-! # The squared midpoint comparison from tangent sectors

On a Euclidean sector the squared distance from a point of one boundary ray to
a fixed point of the other is a quadratic polynomial. For opposite boundary rays the
triangle inequality forces a sign on the sum of the linear coefficients.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set HyperbolicObstruction

/-- The boundary distance formula in the Euclidean sector with edge speeds
`A`, `B` and equal-parameter separation speed `c`, including degenerate sectors. -/
def QuadraticRaySectors (X : Type*) [MetricSpace X] : Prop :=
  ∀ (a b : ℝ → X) (A B c : ℝ), a 0 = b 0 →
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (a s) (a t) = |s - t| * A) →
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (b s) (b t) = |s - t| * B) →
    (∀ t : ℝ, 0 ≤ t → dist (a t) (b t) = t * c) →
    ∀ T : ℝ, 0 < T → dist (a T) (b 1) ^ 2 =
      (T * A) ^ 2 + B ^ 2 + T * (c ^ 2 - A ^ 2 - B ^ 2)

/-- Opposite rays with Euclidean sectors obey squared midpoint comparison at scale one.
Squaring the triangle inequality first gives the sign without an angle or a division
by either of the ray speeds. -/
theorem midpoint_bound_of_opposite_sectors {Y : Type*} [MetricSpace Y]
    (a b : ℝ → Y) (z : Y) (A B c d : ℝ)
    (hab : ∀ T : ℝ, 0 < T → dist (a T) (b T) = 2 * T * A)
    (hac : ∀ T : ℝ, 0 < T → dist (a T) z ^ 2 =
      (T * A) ^ 2 + B ^ 2 + T * (c ^ 2 - A ^ 2 - B ^ 2))
    (hbc : ∀ T : ℝ, 0 < T → dist (b T) z ^ 2 =
      (T * A) ^ 2 + B ^ 2 + T * (d ^ 2 - A ^ 2 - B ^ 2)) :
    2 * A ^ 2 + 2 * B ^ 2 ≤ c ^ 2 + d ^ 2 := by
  by_contra! hfail
  let gap := 2 * A ^ 2 + 2 * B ^ 2 - (c ^ 2 + d ^ 2)
  have hgap : 0 < gap := by dsimp [gap]; linarith
  let T := 1 + 2 * B ^ 2 / gap
  have hT : 0 < T := by dsimp [T]; positivity
  have hlarge : T * gap = gap + 2 * B ^ 2 := by
    dsimp [T]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hgap.ne']
  have htri := dist_triangle (a T) z (b T)
  have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr htri
  rw [hab T hT, dist_comm z (b T)] at hsq
  have hs : (2 * T * A) ^ 2 ≤
      2 * (dist (a T) z ^ 2 + dist (b T) z ^ 2) := by
    nlinarith [sq_nonneg (dist (a T) z - dist (b T) z)]
  rw [hac T hT, hbc T hT] at hs
  dsimp only [gap] at hlarge
  nlinarith

variable {X : Type*} [MetricSpace X]

/-- Geodesics from a metric midpoint toward the two endpoints stay opposite. -/
theorem opposite_segment_separation {x y m : X} {a b : ℝ → X}
    (ha : IsSegment a m x) (hb : IsSegment b m y)
    (hm : dist m x + dist m y = dist x y) {s : ℝ} (hs : s ∈ Icc 0 1) :
    dist (a s) (b s) = s * dist x y := by
  have hax := ha.2.2 s hs 1 (by norm_num)
  have hby := hb.2.2 s hs 1 (by norm_num)
  rw [ha.2.1, abs_of_nonpos (sub_nonpos.mpr hs.2)] at hax
  rw [hb.2.1, abs_of_nonpos (sub_nonpos.mpr hs.2)] at hby
  have h := dist_triangle (a s) m (b s)
  rw [dist_comm (a s) m, ha.dist_from_source hs, hb.dist_from_source hs] at h
  have h' := dist_triangle4 x (a s) (b s) y
  rw [dist_comm x (a s), hax, hby] at h'
  rw [← hm]
  nlinarith

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SectorRays
section
/-! # Euclidean sectors spanned by rays of linear separation -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Set

variable {X : Type*} [MetricSpace X]

/-- The pullback of ambient distance between points of the ray sector is a seminorm. -/
theorem sectorMap_ray_seminorm (g : IsGeodesic X) (hB : SectorBusemann X)
    {a b : ℝ → X} {A B c : ℝ}
    (ha : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r : ℝ, 0 ≤ r → dist (a r) (b r) = r*c) :
    ∃ N : Seminorm ℝ (ℝ × ℝ), ∀ p q, 0 ≤ p → 0 ≤ q →
      dist (sectorMap g a b p) (sectorMap g a b q) = N (p - q) := by
  let H := sectorMap g a b
  have hdom {p : ℝ × ℝ} (hp : 0 ≤ p) : p ∈ sectorDomain (Ici 0) :=
    ⟨hp.1, hp.2, add_nonneg hp.1 hp.2⟩
  have hfrac (p q : ℝ × ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) {t : ℝ} (ht : t ∈ Icc 0 1) :
      SectorFraction (H p) (H q) (H ((1-t) • p + t • q)) t := by
    change SectorFraction _ _ (sectorMap g a b _) _
    rw [sectorMap_affine g hB (convex_Ici (0 : ℝ))
      (fun r hr s hs ↦ ha r s hr hs) (fun r hr s hs ↦ hb r s hr hs)
      (fun r hr ↦ (hsep r hr).trans (mul_comm r c)) (hdom hp) (hdom hq) ht]
    exact sectorSegment_fraction g _ _ ht
  apply quadrant_seminorm_of_affine H
  · exact fun p q hp hq _ ht ↦ (hfrac p q hp hq ht).1
  · intro z p q hz hp hq t ht
    simpa using hB _ _ _ _ _ _ t ht (hfrac z p hz hp ht) (hfrac z q hz hq ht)

/-- Linear separation of two Busemann rays gives the Euclidean law of cosines
when every finitely realized normed space obeys spectral norm rigidity. -/
theorem quadraticRaySectors_of_normRigidity (g : IsGeodesic X)
    (hB : SectorBusemann X) (hX : SectorNormRigidity X) : QuadraticRaySectors X := by
  intro a b A B c ho ha hb hsep t ht
  let H := sectorMap g a b
  obtain ⟨N, hN⟩ := sectorMap_ray_seminorm g hB ha hb hsep
  change ∀ p q, 0 ≤ p → 0 ≤ q → dist (H p) (H q) = N (p-q) at hN
  have haxes (r : ℝ) (hr : 0 ≤ r) : H (r,0) = a r ∧ H (0,r) = b r :=
    sectorMap_axes g (D := Ici 0) (fun s hs ↦ (hsep s hs).trans (mul_comm s c)) hr hr
  have hzero : H 0 = a 0 := (haxes 0 le_rfl).1
  let e : ℝ × ℝ := (1,0)
  let f : ℝ × ℝ := (0,1)
  have he : 0 ≤ e := ⟨zero_le_one, le_rfl⟩
  have hf : 0 ≤ f := ⟨le_rfl, zero_le_one⟩
  have ha₁ : N e = A := by
    have hh := hN e 0 he le_rfl
    rw [sub_zero] at hh
    rw [←hh, (haxes 1 zero_le_one).1, hzero, ha 1 0 zero_le_one le_rfl]
    norm_num
  have hb₁ : N f = B := by
    have hh := hN f 0 hf le_rfl
    rw [sub_zero] at hh
    rw [←hh, (haxes 1 zero_le_one).2, hzero, ho, hb 1 0 zero_le_one le_rfl]
    norm_num
  have hc₁ : N (e-f) = c := by
    rw [← hN _ _ he hf, (haxes 1 zero_le_one).1, (haxes 1 zero_le_one).2, hsep 1 zero_le_one,
      one_mul]
  have hte : t • e = (t,0) := by simp [e]
  have hdiag := quadrant_seminorm_sq_of_rigidity hX H N hN e f t 1
  simp only [one_smul, one_pow, one_mul, mul_one] at hdiag
  rw [←hN _ _ (smul_nonneg ht.le he) hf, hte, (haxes t ht.le).1, (haxes 1 zero_le_one).2,
    ha₁, hb₁, hc₁] at hdiag
  simpa only [mul_pow] using hdiag

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentNamedForest
section
/-! # First return of the actual tree forest in named dart coordinates

Turning at the vertices and crossing all the internal wires follows the disk
boundary. Reading the named stubs along this orbit gives the cyclic permutation
of the original boundary list.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PlanarPatch.TrivalentTree
open PlanarSurgery

variable {K V S : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)

abbrev NamedEnd (S : Type*) := (t.InternalWire × Bool) ⊕ S

/-- Name the boundary stubs, preserving both darts of each internal edge. -/
def nameEnds (e : t.Stub ≃ S) : t.TreeEnd ≃ t.NamedEnd S := Equiv.sumCongr (.refl _) e

variable (h : [] ∈ t.branchAddresses) (e : t.Stub ≃ S)

/-- The vertex rotation in the original boundary names. -/
def namedTurn : Perm (t.NamedEnd S) := (t.nameEnds e).permCongr (t.positiveTurn h)

/-- The internal forest involution in the names of the closed occurrence. -/
def namedMate (S : Type*) : Perm (t.NamedEnd S) := Equiv.sumCongr PortGraph.cross (Equiv.refl S)

theorem nameEnds_turn (a : t.TreeEnd) :
    t.nameEnds e (t.positiveTurn h a) = t.namedTurn h e (t.nameEnds e a) := by simp [namedTurn]

theorem nameEnds_mate (a : t.TreeEnd) :
    t.nameEnds e (t.internalPairing a) = t.namedMate S (t.nameEnds e a) := by
  rcases a with ⟨w,b⟩ | s <;> rfl

theorem nameEnds_diskTurn (a : t.TreeEnd) :
    t.nameEnds e (t.diskTurn h a) = (t.namedTurn h e * t.namedMate S) (t.nameEnds e a) := by
  rw [diskTurn, mul_apply, mul_apply, nameEnds_turn, nameEnds_mate]

/-- The tree disk visits all occurrence darts in a single orbit. -/
theorem sameCycle_namedContour (a b : t.NamedEnd S) :
    (t.namedTurn h e * t.namedMate S).SameCycle a b := by
  obtain ⟨a,rfl⟩ := (t.nameEnds e).surjective a
  obtain ⟨b,rfl⟩ := (t.nameEnds e).surjective b
  exact semiconj_perm_sameCycle (t.nameEnds_diskTurn h e)
    ((t.diskWalk_isBoundary h).sameCycle (t.diskWalk_all h a) (t.diskWalk_all h b))

/-- Every contour reaches a named boundary stub, including the root output stub. -/
theorem covers_namedContour : Covers (t.namedTurn h e * t.namedMate S) (.inr : S ↪ t.NamedEnd S) :=
  fun a => ⟨e none, t.sameCycle_namedContour h e a _⟩

private def readNamed (a : t.NamedEnd S) : Option S := Sum.elim (fun _ => none) some a

private theorem readNamed_partialInv :
    Function.IsPartialInv (.inr : S ↪ t.NamedEnd S) (t.readNamed (S := S)) := by
  rintro s (p | s')
  · simp [readNamed]
  · simp [readNamed, eq_comm]

private theorem namedWord (out : V) (nd : (out :: t.labels).Nodup)
    (all : ∀ v, v ∈ out :: t.labels) :
    (((t.diskWalk h).map (t.nameEnds (t.stubNames out nd all))).filterMap t.readNamed) =
      out :: t.labels := by
  rw [← t.diskWalk_namedStubs h out nd all, List.map_filterMap, List.filterMap_map]
  congr 1
  funext a
  cases a <;> rfl

/-- First return to the named boundary runs through the output and then the
ordered input names, including the closing step back to the output. -/
theorem onStubs_namedContour [Fintype V] [DecidableEq V] (out : V)
    (nd : (out :: t.labels).Nodup) (all : ∀ v, v ∈ out :: t.labels) :
    let names := t.stubNames out nd all
    onStubs (t.namedTurn h names * t.namedMate V) .inr (t.covers_namedContour h names) =
      (out :: t.labels).formPerm := by
  let e := t.stubNames out nd all
  have hw := (t.diskWalk_isBoundary h).map (t.nameEnds e) (t.nameEnds e).injective (t.nameEnds_diskTurn h e)
  have hr := onStubs_boundary_of_read _ _ (t.covers_namedContour h e)
    t.readNamed (t.readNamed_partialInv (S := V)) hw
  rw [show (((t.diskWalk h).map (t.nameEnds e)).filterMap t.readNamed) = out :: t.labels from
    t.namedWord h out nd all] at hr
  apply Equiv.ext
  exact fun v => hr.turn v (all v)

/-- Every internal edge merges two successive vertex cycles. The final contour
has one cycle and the edge pairing moves two darts per merge. -/
theorem namedForest_euler [Fintype S] :
    2 * (cycles (t.namedTurn h e) - cycles (t.namedTurn h e * t.namedMate S)) =
      ((t.namedMate S).support.card : ℤ) := by
  have ht := (cycles_equiv _ _ (t.nameEnds e) (t.nameEnds_turn h e)).symm.trans
    (t.cycles_positiveTurn h)
  have hdisk := (t.diskWalk_isBoundary h).cycles_eq_one (t.diskWalk_all h)
    (List.ne_nil_of_mem (t.diskWalk_all h (.inr none)))
  have hc := (cycles_equiv _ _ (t.nameEnds e) (t.nameEnds_diskTurn h e)).symm.trans hdisk
  have hs (a : t.TreeEnd) :
      a ∈ t.internalPairing.support ↔ t.nameEnds e a ∈ (t.namedMate S).support := by
    simp only [mem_support, ← nameEnds_mate]
    exact (not_congr (t.nameEnds e).injective.eq_iff).symm
  have hcard := Fintype.card_congr ((t.nameEnds e).subtypeEquiv hs)
  simp only [Fintype.card_coe] at hcard
  have hr := t.card_internalWire_add_one h
  have hi := t.internalPairing_support_card
  omega

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TrivalentNumberedTurn
section
/-! # Vertex rotations of numbered trivalent pieces

The assembly's rotation depends only on the numbering of the local ports of
the occurrence. Substituting the output-left-right numbering yields the
positive turn of the named trivalent tree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv

namespace PortGraph

universe u
variable {S : Type u}

namespace OpenPiece
variable (O : OpenPiece S)

abbrev Ports (v : O.Vertex) := O.graph.Port v ⊕ {s // O.attach s = v}

/-- Gather the ports by owner in an open piece. -/
def localDarts : (Σ v, O.Ports v) ≃ ((O.Edge × Bool) ⊕ S) :=
  StubPairing.piecePorts (fun _ : PUnit.{u+1} => O) .unit

/-- A cycle through the numbered ports at each vertex of one open piece. -/
def slotTurn {n : O.Vertex → ℕ} (num : ∀ v, O.Ports v ≃ Fin (n v)) : Perm ((O.Edge × Bool) ⊕ S) :=
  O.localDarts.permCongr (Equiv.sigmaCongrRight fun v => (num v).symm.permCongr (finRotate _))

theorem slotTurn_port {n : O.Vertex → ℕ} (num : ∀ v, O.Ports v ≃ Fin (n v))
    (v : O.Vertex) (p : O.Ports v) :
    O.slotTurn num (O.localDarts ⟨v,p⟩) = O.localDarts ⟨v,(num v).symm (finRotate _ (num v p))⟩ := by
  simp [slotTurn]

private theorem rotate_cast {n m : ℕ} (h : n = m) (i : Fin n) :
    (finCongr h).symm (finRotate _ (finCongr h i)) = finRotate n i := by
  subst m
  rfl

/-- Replacing a slot count by an equal natural number preserves the turn. -/
theorem slotTurn_finCongr {n m : O.Vertex → ℕ} (num : ∀ v, O.Ports v ≃ Fin (n v))
    (hm : ∀ v, n v = m v) :
    O.slotTurn (fun v => (num v).trans (finCongr (hm v))) = O.slotTurn num := by
  ext a
  obtain ⟨⟨v,p⟩,rfl⟩ := O.localDarts.surjective a
  simp only [slotTurn_port, Equiv.trans_apply, Equiv.symm_trans_apply, rotate_cast]

end OpenPiece

/-- The assembly's occurrence rotation is the rotation of the single numbered piece. -/
theorem StubPairing.pieceTurn_eq_slotTurn {J : Type u} {T : J → Type u} [∀ j, Fintype (T j)]
    (P : ∀ j, OpenPiece (T j)) (num : StubPairing.PieceNumbering P) (j : J) :
    StubPairing.pieceTurn P num j = (P j).slotTurn (num j) := by
  have he : StubPairing.piecePorts P j = (P j).localDarts := by
    ext ⟨v,p⟩
    cases p <;> rfl
  unfold StubPairing.pieceTurn OpenPiece.slotTurn
  rw [he]

end PortGraph

namespace PlanarPatch.TrivalentTree

open PortGraph

variable {K V : Type*} {S : Type} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)
    (h : [] ∈ t.branchAddresses) (e : t.Stub ≃ S)

/-- The literal trivalent incidence piece with its boundary given original names. -/
def namedPiece : OpenPiece S where
  Vertex := t.Role
  Edge := t.InternalWire
  graph := t.internalGraph
  attach := t.attach h ∘ e.symm

private theorem namedPiece_localDarts (v : t.Role) (p : (t.namedPiece h e).Ports v) :
    (t.namedPiece h e).localDarts ⟨v,p⟩ = t.nameEnds e ((t.namedDartEquiv h e.symm v) p).val := by
  cases p with
  | inl p => rfl
  | inr p =>
    change Sum.inr p.val = Sum.inr (e (e.symm p.val))
    rw [e.apply_symm_apply]

/-- Turning to the successor of the numbered slot in the assembly is the
positive turn in the trivalent tree's named contour. -/
theorem slotTurn_eq_namedTurn :
    (t.namedPiece h e).slotTurn (t.namedSlotEquiv h e.symm) = t.namedTurn h e := by
  ext a
  obtain ⟨⟨v,p⟩,rfl⟩ := (t.namedPiece h e).localDarts.surjective a
  obtain ⟨i,rfl⟩ := (t.namedSlotEquiv h e.symm v).symm.surjective p
  let n : (v : (t.namedPiece h e).Vertex) → (t.namedPiece h e).Ports v ≃ Fin 3 :=
    t.namedSlotEquiv h e.symm
  change (t.namedPiece h e).slotTurn n ((t.namedPiece h e).localDarts ⟨v, (n v).symm i⟩) =
    t.namedTurn h e ((t.namedPiece h e).localDarts ⟨v, (n v).symm i⟩)
  rw [(t.namedPiece h e).slotTurn_port n v ((n v).symm i), Equiv.apply_symm_apply]
  rw [t.namedPiece_localDarts h e v ((n v).symm (finRotate _ i)),
    t.namedPiece_localDarts h e v ((n v).symm i), ← nameEnds_turn]
  exact congrArg (t.nameEnds e) (t.positiveTurn_namedSlot h e.symm v i).symm

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordContourSmallReturn
section
/-! # Boundary of the one-role replacement

Every dart of a direct term is an old named stub. Its vertex ports are numbered
in contour order, so one turn already reaches the next stub in the old word.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape
open ReplacementTemplate PlanarSurgery

variable {K : ℕ} (R : PatchShape K)

/-- The direct term turns through the named stubs in their old contour order. -/
def singleTurn : Perm ((Empty × Bool) ⊕ R.Stub) :=
  Equiv.sumCongr (.refl _) R.contourStubWord.formPerm

/-- Cross all internal wires in the one-role term. -/
def singleMate : Perm ((Empty × Bool) ⊕ R.Stub) :=
  Equiv.sumCongr PortGraph.cross (.refl _)

@[simp] theorem singleMate_eq_one : R.singleMate = 1 := by
  apply Equiv.ext
  rintro (⟨e,_⟩ | s)
  · exact e.elim
  · rfl

private theorem contourStubWord_successor (hc : R.InternallyConnected)
    (i : Fin (Fintype.card R.Stub)) :
    R.contourStubWord.formPerm (R.contourStubEquiv hc i) =
      R.contourStubEquiv hc (finRotate _ i) := by
  rw [R.contourStubWord_eq_ofFn hc, List.ofFn_eq_map,
    formPerm_map_apply _ (R.contourStubEquiv hc).injective,
    ← (finRange_boundary _).turn i (List.mem_finRange i)]

/-- The single role's actual local port numbering gives the stated boundary turn. -/
theorem singleTurn_numbered (hc : R.InternallyConnected) :
    ((singleRole (fun s : R.Stub => s.val.side)).piece).slotTurn
      (singleNumbering _ (R.contourStubEquiv hc).symm) = R.singleTurn := by
  let O := (singleRole (fun s : R.Stub => s.val.side)).piece
  let num : (v : O.Vertex) → O.Ports v ≃ Fin (Fintype.card R.Stub) :=
    singleNumbering (fun s : R.Stub => s.val.side) (R.contourStubEquiv hc).symm
  apply Equiv.ext
  intro d
  obtain ⟨⟨v,p⟩,rfl⟩ := O.localDarts.surjective d
  obtain ⟨i,rfl⟩ := (num v).symm.surjective p
  change O.slotTurn num (O.localDarts ⟨v,(num v).symm i⟩) = _
  rw [OpenPiece.slotTurn_port, Equiv.apply_symm_apply]
  exact congrArg Sum.inr (R.contourStubWord_successor hc i).symm

/-- The contour has one orbit whenever there are any darts. -/
theorem singleContour_sameCycle (hc : R.InternallyConnected) (x y : (Empty × Bool) ⊕ R.Stub) :
    (R.singleTurn * R.singleMate).SameCycle x y := by
  rw [singleMate_eq_one, mul_one]
  rcases x with ⟨e,_⟩ | x
  · exact e.elim
  rcases y with ⟨e,_⟩ | y
  · exact e.elim
  have hb : IsBoundary R.contourStubWord.formPerm R.contourStubWord :=
    ⟨R.contourStubWord_nodup, fun _ _ => rfl⟩
  exact semiconj_perm_sameCycle (j := Sum.inr) (fun _ => rfl)
    (hb.sameCycle (R.mem_contourStubWord hc x) (R.mem_contourStubWord hc y))

/-- The empty forest removes no vertex cycles and has no moved darts. -/
theorem singleContour_cost :
    2 * (cycles R.singleTurn - cycles (R.singleTurn * R.singleMate)) =
      (R.singleMate.support.card : ℤ) := by simp

/-- Every stub is marked, so this cover also handles the dartless direct term. -/
theorem singleContour_covers :
    Covers (R.singleTurn * R.singleMate) (.inr : R.Stub ↪ (Empty × Bool) ⊕ R.Stub) := by
  rintro (⟨e,_⟩ | s)
  · exact e.elim
  · exact ⟨s, .rfl⟩

/-- The first positive return word at a direct term agrees with the record. -/
theorem singleContour_onStubs
    (cover : Covers (R.singleTurn * R.singleMate) (.inr : R.Stub ↪ (Empty × Bool) ⊕ R.Stub)) :
    onStubs _ _ cover = R.contourStubWord.formPerm := by
  apply Equiv.ext
  intro s
  exact firstStub_mark _ _ cover (R.contourStubWord.formPerm s)

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordContourReturnForest
section
/-! # The record contour on the assembled piece's port names

Reading a port name identifies the internal wire pairing with the opposite
in the record. Relabeling the vertex and forest permutations therefore gives
the same boundary walk and cycle cost in the assembly coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape

variable {K : ℕ} (R : PatchShape K)

/-- The recorded port rotation in internal wire and stub coordinates. -/
def pieceContourTurn : Perm ((R.toPiece.Edge × Bool) ⊕ R.Stub) :=
  R.endEquiv.symm.permCongr R.contourTurn

/-- The retained internal wire pairing in the piece coordinates. -/
def pieceForest : Perm ((R.toPiece.Edge × Bool) ⊕ R.Stub) :=
  R.endEquiv.symm.permCongr (swaps R.contourForest)

@[simp] theorem endEquiv_pieceContourTurn (x : (R.toPiece.Edge × Bool) ⊕ R.Stub) :
    R.endEquiv (R.pieceContourTurn x) = R.contourTurn (R.endEquiv x) :=
  R.endEquiv.apply_symm_apply _

@[simp] theorem endEquiv_pieceForest (x : (R.toPiece.Edge × Bool) ⊕ R.Stub) :
    R.endEquiv (R.pieceForest x) = swaps R.contourForest (R.endEquiv x) :=
  R.endEquiv.apply_symm_apply _

@[simp] theorem endEquiv_pieceContour (x : (R.toPiece.Edge × Bool) ⊕ R.Stub) :
    R.endEquiv ((R.pieceContourTurn * R.pieceForest) x) = R.contourPerm (R.endEquiv x) := by
  simp only [mul_apply, endEquiv_pieceContourTurn, endEquiv_pieceForest, contourPerm]

theorem endEquiv_insideMate (x : (R.toPiece.Edge × Bool) ⊕ R.Stub) :
    R.endEquiv (Equiv.sumCongr PortGraph.cross (Equiv.refl _) x) = R.opposite (R.endEquiv x) := by
  rcases x with ⟨e,(_|_)⟩ | s
  · rfl
  · exact (R.involutive e.val).symm
  · exact s.property.symm

/-- In a family of assembled records, the right-hand alternative is the action
of `StubPairing.insideMate` for this occurrence. -/
theorem pieceForest_sub (x : (R.toPiece.Edge × Bool) ⊕ R.Stub) :
    R.pieceForest x = x ∨ R.pieceForest x = Equiv.sumCongr PortGraph.cross (Equiv.refl _) x := by
  rcases R.contourForest_sub (R.endEquiv x) with h | h
  · exact Or.inl (R.endEquiv.injective ((R.endEquiv_pieceForest x).trans h))
  · exact Or.inr (R.endEquiv.injective ((R.endEquiv_pieceForest x).trans
      (h.trans (R.endEquiv_insideMate x).symm)))

/-- The relabeling identifies the support with the same set of numbered ports. -/
theorem pieceForest_support_card :
    R.pieceForest.support.card = (swaps R.contourForest).support.card := by
  apply Finset.card_bij' (fun x _ => R.endEquiv x) (fun y _ => R.endEquiv.symm y)
  · intro x hx
    exact mem_support.mpr (fun h => mem_support.mp hx
      (R.endEquiv.injective ((R.endEquiv_pieceForest x).trans h)))
  · intro y hy
    refine mem_support.mpr (fun h => mem_support.mp hy ?_)
    simpa only [endEquiv_pieceForest, apply_symm_apply] using congrArg R.endEquiv h
  · exact fun x _ => R.endEquiv.symm_apply_apply x
  · exact fun y _ => R.endEquiv.apply_symm_apply y

/-- Merging vertex cycles into the piece contours costs half the forest support. -/
theorem pieceForest_cycle_cost :
    2 * (cycles R.pieceContourTurn - cycles (R.pieceContourTurn * R.pieceForest)) =
      (R.pieceForest.support.card : ℤ) := by
  rw [cycles_equiv _ _ R.endEquiv R.endEquiv_pieceContourTurn,
    cycles_equiv _ _ R.endEquiv R.endEquiv_pieceContour, R.pieceForest_support_card]
  exact R.contourForest_cycle_cost

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordContourReturn
section
/-! # First return of a numbered record in assembly coordinates

An assembly dart records its wire end or its stub name. Transporting the old
contour along that identification preserves its orientation. The literal first
return on the right summand is the cycle on the recorded list of stub names.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape

open PlanarSurgery
variable {K : ℕ} (R : PatchShape K)

theorem pieceContour_step (x : R.Dart) :
    R.endEquiv.symm (R.contourPerm x) = (R.pieceContourTurn * R.pieceForest) (R.endEquiv.symm x) := by
  simp [pieceContourTurn, pieceForest, contourPerm, Equiv.permCongr_apply, mul_apply]

/-- The assembled piece still has a single contour, with closing ports identified by name. -/
theorem pieceContour_sameCycle (hc : R.InternallyConnected) (x y : (R.Wire × Bool) ⊕ R.Stub) :
    (R.pieceContourTurn * R.pieceForest).SameCycle x y := by
  obtain ⟨a, rfl⟩ := R.endEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := R.endEquiv.symm.surjective y
  exact semiconj_perm_sameCycle R.pieceContour_step (R.contourPerm_sameCycle hc a b)

theorem pieceContour_covers (hc : R.InternallyConnected) (h : Nonempty R.Stub) :
    Covers (R.pieceContourTurn * R.pieceForest) Function.Embedding.inr :=
  fun x => ⟨h.some, R.pieceContour_sameCycle hc x _⟩

private theorem read_endEquiv (x : R.Dart) :
    ((R.endEquiv.symm x).getRight?).map Subtype.val = Option.guard (fun x => decide (R.opposite x = x)) x := by
  obtain ⟨z, rfl⟩ := R.endEquiv.surjective x
  rw [Equiv.symm_apply_apply]
  rcases z with ⟨e, (_ | _)⟩ | s
  · change none = Option.guard _ e.val
    simp [Option.guard, e.property.1]
  · change none = Option.guard _ (R.opposite e.val)
    have hne : R.opposite (R.opposite e.val) ≠ R.opposite e.val := by
      rw [R.involutive]
      exact e.property.1.symm
    simp [Option.guard, hne]
  · change some s.val = Option.guard _ s.val
    simp [Option.guard, s.property]

/-- Dropping the wire summand from the transported contour recovers the recorded names. -/
theorem pieceContour_read_word :
    (R.contourWord.map R.endEquiv.symm).filterMap Sum.getRight? = R.contourStubWord := by
  apply List.map_injective_iff.2 Subtype.val_injective
  rw [R.contourStubWord_values, List.filterMap_map, List.map_filterMap, ← List.filterMap_eq_filter]
  apply congrArg (fun f => List.filterMap f R.contourWord)
  funext x
  exact R.read_endEquiv x

/-- The positive first return on named stubs in the old assembled piece is
exactly the cyclic permutation of the canonical filtered word. -/
theorem pieceContour_onStubs (hc : R.InternallyConnected)
    (cover : Covers (R.pieceContourTurn * R.pieceForest) Function.Embedding.inr) :
    onStubs (R.pieceContourTurn * R.pieceForest) Function.Embedding.inr cover = R.contourStubWord.formPerm := by
  have h := R.contourWord_isBoundary.map _ R.endEquiv.symm.injective R.pieceContour_step
  have hr : Function.IsPartialInv (Sum.inr : R.Stub → (R.Wire × Bool) ⊕ R.Stub) Sum.getRight? := by
    intro s d
    exact Sum.getRight?_eq_some_iff.trans eq_comm
  have h' := onStubs_boundary_of_read _ Function.Embedding.inr cover _ hr h
  have hword := Eq.mp (congrArg (IsBoundary (onStubs _ _ cover)) R.pieceContour_read_word) h'
  exact Equiv.ext fun s => hword.turn _ (R.mem_contourStubWord hc s)

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.OldAssemblyForest
section
/-! # The forest and stub order of the reconstructed old map

The rotation of the old numbered map agrees with the rotation read in each
record. Its forest consists of the wires retained by the recorded Kruskal
order. Thus its returns to the stubs use the recorded positive boundary word.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {J A : Type} {K : ℕ} (R : J → PatchRecord K A)
    (connected : ∀ j, (R j).shape.InternallyConnected)

/-- Disk contours obtained from the sorted old records and their internal wires. -/
def diskData : StubPairing.PieceDiskData (pieces R) where
  turn j := (R j).shape.pieceContourTurn
  forest j := (R j).shape.pieceForest
  subpair j := (R j).shape.pieceForest_sub
  oneBoundary j := (R j).shape.pieceContour_sameCycle (connected j)
  cost j := by
    have h := (R j).shape.pieceForest_cycle_cost
    simp only [HyperbolicObstruction.PictureSwitch.cycles_eq_card_classes] at h ⊢
    convert! h using 1
    congr 3
    exact Subsingleton.elim _ _

theorem diskData_stubTurn (live : ∀ j, Nonempty (R j).shape.Stub) (j : J) :
    (diskData R connected).stubTurn (pieces R) live j = (R j).shape.contourStubWord.formPerm :=
  (R j).shape.pieceContour_onStubs (connected j) _

variable (C : StubPairing (fun j => (R j).shape.Stub)) [Fintype J]
    (r : vertices R) (hc : (graph R C).ConnectedFrom r)

/-- The reconstructed old map uses these same local rotations, including at
the original ends of cut wires. -/
theorem diskData_asMap_turn (x : C.Edge (pieces R) × Bool) :
    C.dartEquiv (pieces R) ((asMap R C r hc).num.turn x) =
      Equiv.sigmaCongrRight (diskData R connected).turn (C.dartEquiv (pieces R) x) :=
  dartEquiv_asMap_turn R C r hc x

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end
